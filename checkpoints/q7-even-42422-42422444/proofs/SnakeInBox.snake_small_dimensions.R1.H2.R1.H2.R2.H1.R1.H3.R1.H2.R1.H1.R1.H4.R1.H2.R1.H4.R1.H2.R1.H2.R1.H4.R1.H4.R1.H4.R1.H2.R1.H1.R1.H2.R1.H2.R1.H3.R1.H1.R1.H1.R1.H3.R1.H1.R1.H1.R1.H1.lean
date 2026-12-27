import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36789 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3424599) (lf 9076536757075279380502) (lf 2113542)) (node (lf 7315267629) (lf 1117005968225271886) (lf 7315267629) (lf 7315267629)) (node (lf 129207314784459) (lf 8855274924974350483510) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 76974940848136) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907479523460) (lf 954852740864573456) (lf 7748515301152875118618) (lf 774704907479523460)) (node (lf 29140480991253) (lf 9372026932528314974224) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 891801246032773128) (lf 14027432137) (lf 14027432137)) (node (lf 1135041812513849524) (lf 7748524298456525225992) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832446984199) (lf 116561319460894) (lf 1107993268392067110) (lf 47832446984199)) (node (lf 1548349) (lf 6862972507520915324956) (lf 1548349) (lf 1548349)) (node (lf 135804653068499) (lf 115459526115348) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105585) (lf 7748308128972945932302) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915343) (lf 963869287243235380) (lf 111063962566726) (lf 52228882915343)) (node (lf 2105521) (lf 981883680853491742) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 108862456250406) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 882795691481792532) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 10066739222) (lf 1543626759)) (node (lf 1062952877965025444) (lf 981902379597906006) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 114912724082829) (lf 9371864826031473524794) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 891787497707831304) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9961593105864873598982) (lf 819744752580083736) (lf 909817289648685092) (lf 9961593105864873598982)) (node (lf 31339772796967) (lf 963853888912605208) (lf 31339772796967) (lf 31339772796967)) (node (lf 133604958691475) (lf 675616918576742412) (lf 133604958691475) (lf 133604958691475)) (node (lf 140204310192311) (lf 9395404812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48929945346069) (lf 927833893154439208) (lf 1108015258624950310) (lf 48929945346069)) (node (lf 12685058205) (lf 8043618171436002656284) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 882794047717539862) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 882783596853903374) (lf 3383707) (lf 3383707))) (node (node (lf 1351843) (lf 954870335600754742) (lf 129756465823826) (lf 1351843)) (node (lf 117111478853765) (lf 1080976068271767582) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587343) (lf 141303082745906) (lf 17114587343) (lf 17114587343)) (node (lf 3162419) (lf 311316) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740205152083120300038) (lf 3449251) (lf 8707809041183276679190) (lf 9740205152083120300038)) (node (lf 3288719405) (lf 684626310210977808) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 9372081008709192351820) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 7231817306008113594376) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072136) (lf 89620666892316) (lf 9002893903664964468772) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 7822320290746845429784) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632900) (lf 1107974028415385612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16711884985) (lf 945832893064986636) (lf 16711884985) (lf 16711884985))) (node (node (lf 50029859676187) (lf 927836092177694764) (lf 1107994367903711282) (lf 50029859676187)) (node (lf 12819325111) (lf 9371909845535072895004) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 891801247240732698) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 9002902898769591320590) (lf 3277077) (lf 3277077))) (node (node (lf 25841275035655) (lf 963877535123947578) (lf 25841275035655) (lf 25841275035655)) (node (lf 963883583378350274) (lf 7822320299542938452008) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105567) (lf 1157540566243360838) (lf 2105567) (lf 2105567)) (node (lf 3547567) (lf 1098987168514752532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3473791) (lf 90170288537626) (lf 1155085)) (node (lf 16174686381) (lf 963849490866094096) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 88520216551438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 945830694041731080) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004497941) (lf 1116982328255512604) (lf 9076861023945032040484) (lf 29139004497941)) (node (lf 16711622825) (lf 918820090991067164) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003847) (lf 88520752545812) (lf 65426781003847) (lf 65426781003847)) (node (lf 1720445434923499582) (lf 9076743917160580661260) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 51129237069845) (lf 954870335063883822) (lf 7748524331441874059332) (lf 51129237069845)) (node (lf 1056825) (lf 900814488306286622) (lf 1056825) (lf 1056825)) (node (lf 120410684874907) (lf 945846087204503585) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 909809593067159572) (lf 3440925) (lf 3440925))) (node (node (lf 10920724719606218129416) (lf 1144024267454660680) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119310502125705) (lf 9372080991117006307372) (lf 119310502125705) (lf 119310502125705)) (node (lf 974887) (lf 14093533217) (lf 974887) (lf 974887)) (node (lf 3293515) (lf 16509747220) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597587) (lf 3539291) (lf 891795194289373206) (lf 1597587)) (node (lf 7315365933) (lf 963886881576763476) (lf 7315365933) (lf 7315365933)) (node (lf 1053962173398212802) (lf 9371864823832450269238) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1639371844329504812) (lf 6051171642093026263048) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 918828892453707908) (lf 981891930814890000) (lf 9076689881661633511450) (lf 918828892453707908)) (node (lf 64324987297813) (lf 7379400274593406222360) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 1157540562082611208) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511255) (lf 9076707886164538376200) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10256777044239291965446) (lf 119859854393374) (lf 1062958370958917670) (lf 10256777044239291965446)) (node (lf 8389107771) (lf 7379508363183486566428) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164759) (lf 134148203487252) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227907) (lf 7453178238191565750286) (lf 3227907) (lf 3227907))) (node (node (lf 86441664234464075638292494) (lf 1080962877555081268) (lf 115462009143366) (lf 86441664234464075638292494)) (node (lf 1630403) (lf 900822184887795742) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 115459526115366) (lf 6376087583) (lf 6376087583)) (node (lf 3506473) (lf 1062939679260966932) (lf 3506473) (lf 3506473)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 9002893895968383074326) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 1144031964036055126) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 9150566947541339553850) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175161551) (lf 9126969352) (lf 16175161551) (lf 16175161551))) (node (node (lf 113261375783055) (lf 918823944382414872) (lf 1107975676205776932) (lf 113261375783055)) (node (lf 65424633159703) (lf 7527046284777389129752) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929206034056162730178) (lf 738678858970333196) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1144050661371592886) (lf 7305604284502109274124) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 84628054252200188107194376) (lf 981891932425502760) (lf 16509747238) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 9371783744745506291740) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 1157536164975558678) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 1062927584633077774) (lf 3178765) (lf 3178765))) (node (node (lf 160531650773029) (lf 981891933365026870) (lf 134156257230956) (lf 160531650773029)) (node (lf 918844288368394372) (lf 981902372551442462) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 778273) (lf 2105394) (lf 778273) (lf 778273)) (node (lf 3326259) (lf 115454224252948) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 9076861016248450646038) (lf 110510650499205)) (node (lf 3288703017) (lf 6862891436130552741904) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 9372062998708729348180) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132188794928) (lf 84671522357256) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 114908697059465) (lf 810737553593761820) (lf 9002902910864219226148) (lf 114908697059465)) (node (lf 8120639541) (lf 9371909843336049639448) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 141296773791758) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329366077) (lf 891789696731332620) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1270064576834273307) (lf 981891932693938220) (lf 1098989367538040882) (lf 1270064576834273307)) (node (lf 17114325175) (lf 9371927859933582409756) (lf 17114325175) (lf 17114325175)) (node (lf 9150562459341049888920) (lf 10335035418) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3326231) (lf 9076707889463073259534) (lf 3326231) (lf 3326231))) (node (node (lf 2751782919) (lf 1116994973108994106) (lf 2751782919) (lf 2751782919)) (node (lf 1646665) (lf 9371765739143089799212) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 1157559257941311558) (lf 1777825) (lf 1777825)) (node (lf 3260741) (lf 1062960569982205972) (lf 3260741) (lf 3260741)))) (node (node (node (lf 42334217805837) (lf 734172510832263184) (lf 909811792090546202) (lf 42334217805837)) (node (lf 8855234388183685070992) (lf 9371720687753653223440) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965263) (lf 1319041) (lf 7583965263) (lf 7583965263)) (node (lf 1675405039931916340) (lf 9127116808) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1243022086335823893) (lf 94568939094046) (lf 107756703334438) (lf 1243022086335823893)) (node (lf 4094124083) (lf 981870486713778204) (lf 4094124083) (lf 4094124083)) (node (lf 65427317907479) (lf 90162369667092) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114783935) (lf 135249326424076) (lf 17114783935) (lf 17114783935))) (node (node (lf 85837127663781805736280084) (lf 981891932828155950) (lf 9002920942854914785348) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 981879282806915102) (lf 1564857) (lf 1564857)) (node (lf 122060489179290) (lf 1098968479837356068) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408159) (lf 1107967979624251412) (lf 3408159) (lf 3408159))) (node (node (lf 12416524453) (lf 963882483530252364) (lf 12416524453) (lf 12416524453)) (node (lf 119310502109321) (lf 9371765743541136310324) (lf 119310502109321) (lf 119310502109321)) (node (lf 16174882985) (lf 1108015261510713452) (lf 16174882985) (lf 16174882985)) (node (lf 3457357) (lf 7231817313704694988822) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13221568645) (lf 3440993) (lf 1098960780235423766) (lf 13221568645)) (node (lf 97318390243469) (lf 1080980471888609364) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688525) (lf 9371900852629469298742) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104127639725) (lf 7453124191697502322696) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 89620398456856) (lf 111061009776666) (lf 25840603766799)) (node (lf 134702859460773) (lf 774702701744472088) (lf 134702859460773) (lf 134702859460773)) (node (lf 50033618231379) (lf 1107974028146950152) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775538391) (lf 115457848393736) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100065759912082) (lf 139648916504606) (lf 945866977925742630) (lf 100065759912082)) (node (lf 4094009373) (lf 7379517370382741323804) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 141303753916436) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 738668406764765198) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1135014320561684532) (lf 9002956974950468698186) (lf 1318945)) (node (lf 46734412161093) (lf 963872580610506782) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 135250735710246) (lf 8523604047) (lf 8523604047)) (node (lf 3260715) (lf 3355754516) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666164743) (lf 3178869) (lf 7748524306153106620438) (lf 22541666164743)) (node (lf 4228243495) (lf 1144034163059310682) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 9372080998813587701818) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114685647) (lf 7231799291609604079624) (lf 17114685647) (lf 17114685647))) (node (node (lf 9346855575561) (lf 963859940656201752) (lf 945846087204618276) (lf 9346855575561)) (node (lf 104465954168982) (lf 6862999526919656341528) (lf 104465954168982) (lf 104465954168982)) (node (lf 8929206034056095482002) (lf 882782497342234636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259286072) (lf 7305649320498383061004) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 119309428007049) (lf 783720904101576748) (lf 1062957271447273522) (lf 119309428007049)) (node (lf 4228341791) (lf 8043699236229295472668) (lf 4228341791) (lf 4228341791)) (node (lf 5973286937) (lf 1157559254720086038) (lf 5973286937) (lf 5973286937)) (node (lf 3260687) (lf 909805195020877838) (lf 3260687) (lf 3260687))) (node (node (lf 95119098552453) (lf 1144014371850010678) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834058006599) (lf 1144034160575987742) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 1157554859760517188) (lf 729169) (lf 729169)) (node (lf 3473719) (lf 409620) (lf 3473719) (lf 3473719)))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 135249997512726) (lf 110511187435657)) (node (lf 7583703081) (lf 756683904920043536) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 9372081014206750490710) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974449) (lf 7453223270889304653832) (lf 1974449) (lf 1974449))) (node (node (lf 7674566190327676371080) (lf 900809546141335580) (lf 8707773020082839044132) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 9372062965723380514840) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109380) (lf 738678859104550926) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14020102025498287898684) (lf 9395650572) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 120409073885339) (lf 1144008874291871788) (lf 1098993765584617522) (lf 120409073885339)) (node (lf 516153) (lf 783718697226534942) (lf 516153) (lf 516153)) (node (lf 52232909905995) (lf 90170758316068) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473689) (lf 115458251046926) (lf 3473689) (lf 3473689))) (node (node (lf 3691307015) (lf 918844288233209928) (lf 3691307015) (lf 3691307015)) (node (lf 12101460473106039095304) (lf 8043699245025388494892) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990891) (lf 13288611910) (lf 1990891) (lf 1990891)) (node (lf 3375433) (lf 1062964968028782612) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1207006484530167821) (lf 774708755769425936) (lf 1107970178647638042) (lf 1207006484530167821)) (node (lf 168229171789875) (lf 8043618164838932889616) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448785) (lf 88519813005320) (lf 5436448785) (lf 5436448785)) (node (lf 134706483601589) (lf 1098953083654127624) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 98966985670686) (lf 129749620244518) (lf 1237015)) (node (lf 4228341787) (lf 1144000075715035164) (lf 4228341787) (lf 4228341787)) (node (lf 103367511432038939215052822) (lf 17247289364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105473) (lf 891790796242714638) (lf 2105473) (lf 2105473))) (node (node (lf 87971467575436) (lf 1144009973803499566) (lf 9002956971651933814852) (lf 87971467575436)) (node (lf 1548473) (lf 918829986595848222) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 3355754529) (lf 8389369947) (lf 8389369947)) (node (lf 3522847) (lf 882790193923571732) (lf 3522847) (lf 3522847))) (node (node (lf 828759099802157192) (lf 1135019267223158860) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7969930299079227113608) (lf 7822320306140008218676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16107765928) (lf 16375881844) (lf 16107765928) (lf 16107765928)) (node (lf 3162451) (lf 9076491721079005593622) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1006706695) (lf 3539297) (lf 909809593067388950) (lf 1006706695)) (node (lf 130304812884133) (lf 1135023667417153620) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 9372062982216054931510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 675614712372822024) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43433863667727) (lf 878296495538143256) (lf 135250265948186) (lf 43433863667727)) (node (lf 134152768102564) (lf 900803493189894168) (lf 134152768102564) (lf 134152768102564)) (node (lf 185823505596499) (lf 725157614727577612) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775308983) (lf 6051171644292049518604) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117659959222418) (lf 819747502097350696) (lf 1062964968028782630) (lf 117659959222418)) (node (lf 12685107373) (lf 7379535384781250838556) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 738678859641421846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 9002749776382260445198) (lf 3449251) (lf 3449251))) (node (node (lf 270353) (lf 918834390481076278) (lf 134153975529546) (lf 270353)) (node (lf 178126521434181) (lf 1135009369000722462) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070927) (lf 107762944606258) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 115454224154644) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 7748542320551616135190) (lf 40134926016521)) (node (lf 11879702671) (lf 1135043456478969976) (lf 11879702671) (lf 11879702671)) (node (lf 43435743043599) (lf 8855419052257054507084) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654084772014) (lf 9002686722688942260232) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 44531361882121) (lf 1080953530968047640) (lf 7305793448880598712356) (lf 44531361882121)) (node (lf 1107989974287310998) (lf 7896026202248525037592) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158341) (lf 945844441829752844) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130777) (lf 76969169698828) (lf 16712130777) (lf 16712130777))) (node (node (lf 7969822190145161576584) (lf 878301994438541356) (lf 909835981346619442) (lf 7969822190145161576584)) (node (lf 8523341879) (lf 8043735265026314502172) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 738678859909857306) (lf 16711885015) (lf 16711885015)) (node (lf 3457297) (lf 9529868302) (lf 3457297) (lf 3457297))) (node (node (lf 774711505958748292) (lf 927843788759089210) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5839118407) (lf 7822230227550390878248) (lf 5839118407) (lf 5839118407)) (node (lf 663585) (lf 1107993268392067105) (lf 663585) (lf 663585)) (node (lf 3440961) (lf 1062957271447273492) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900803498022609028) (lf 3539325) (lf 7305649328194964455450) (lf 900803498022609028)) (node (lf 11879702673) (lf 837748699420672016) (lf 11879702673) (lf 11879702673)) (node (lf 14966972615) (lf 9372063014101892137072) (lf 14966972615) (lf 14966972615)) (node (lf 16577896691) (lf 74770146443272) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403111059) (lf 954870333855924252) (lf 9002956954059747770404) (lf 10403111059)) (node (lf 12416622761) (lf 783712100156686364) (lf 12416622761) (lf 12416622761)) (node (lf 134154915848388) (lf 945844441963970574) (lf 134154915848388) (lf 134154915848388)) (node (lf 1153060609204256956) (lf 108861046964236) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 981886983818403986) (lf 900815593925050414) (lf 15838576690) (lf 981886983818403986)) (node (lf 499761) (lf 963862685005709342) (lf 499761) (lf 499761)) (node (lf 12765570287955624935450) (lf 891802890870751265) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277083) (lf 82465922400276) (lf 3277083) (lf 3277083))) (node (node (lf 26940786647049) (lf 981894680869027912) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 8855419034664868462636) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990819) (lf 1157554860700041298) (lf 1990819) (lf 1990819)) (node (lf 3539273) (lf 1099008059235991572) (lf 3539273) (lf 3539273)))) (node (node (node (lf 95118293049477) (lf 837759150552727568) (lf 945840589646479386) (lf 95118293049477)) (node (lf 31339638579221) (lf 9150485859658302554128) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027448525) (lf 141296371286024) (lf 14027448525) (lf 14027448525)) (node (lf 139104664330421) (lf 7453367386077380771848) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 30238247673863) (lf 109962102112286) (lf 909834881834975270) (lf 30238247673863)) (node (lf 104466222637210) (lf 6862963500321660567580) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415303) (lf 107762944606228) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056881) (lf 5682272792713718054926) (lf 1056881) (lf 1056881))) (node (node (lf 17044242358287) (lf 918833290969448500) (lf 134153572876356) (lf 17044242358287)) (node (lf 1515697) (lf 837768490630152222) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 107762944606246) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 1062934181702746132) (lf 3309861) (lf 3309861))) (node (node (lf 19998916652) (lf 963883580894396494) (lf 19998916652) (lf 19998916652)) (node (lf 181425459003467) (lf 9298113875234985246772) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906726091) (lf 630578715964833800) (lf 15906726091) (lf 15906726091)) (node (lf 3342675) (lf 7305649325995941199894) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 1204357) (lf 3473751) (lf 90170020102166) (lf 1204357)) (node (lf 4094009381) (lf 1135020366734786638) (lf 4094009381) (lf 4094009381)) (node (lf 129207314800843) (lf 9297996782744185028662) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722466349) (lf 639585915219591176) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918820095555379332) (lf 963859940119330832) (lf 107762474844186) (lf 918820095555379332)) (node (lf 64324987412517) (lf 9372080975723843518480) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 1157533965012746248) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982617780) (lf 8707754990291166740488) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10256632915856673923078) (lf 117658683621406) (lf 13153894438) (lf 10256632915856673923078)) (node (lf 4094124085) (lf 7379481341585722294300) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631447) (lf 141301337702420) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 9076473702282449567758) (lf 3162371) (lf 3162371))) (node (node (lf 52231030431771) (lf 963877534721294388) (lf 8707809067571555745862) (lf 52231030431771)) (node (lf 2105505) (lf 837769590141796382) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 108860308766758) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 891802890870751252) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 7305793441184017317910) (lf 2617368583)) (node (lf 1062946280693858444) (lf 1080981569252753494) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871749) (lf 8043708259921224646714) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930401964) (lf 945830694041583624) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 113811198713999) (lf 837759151089598488) (lf 945846087204519972) (lf 113811198713999)) (node (lf 30239992635415) (lf 981868287690522648) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410953375891) (lf 1157507577001721868) (lf 120410953375891) (lf 120410953375891)) (node (lf 1144050661371822294) (lf 7453160222693544607756) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 84626873552489231146975240) (lf 954870334661230632) (lf 15838576678) (lf 84626873552489231146975240)) (node (lf 16980091061) (lf 8855274910680699322396) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 1157532866440626198) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 891790796242862094) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 963870386754863158) (lf 134154512400466) (lf 1351717)) (node (lf 117111747289221) (lf 1144026463994478622) (lf 117111747289221) (lf 117111747289221)) (node (lf 778333) (lf 141303619682354) (lf 778333) (lf 778333)) (node (lf 3227955) (lf 107756703334420) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205152083657170950) (lf 3473785) (lf 9002956946363166375958) (lf 9740205152083657170950)) (node (lf 3288719401) (lf 7379382255796850196496) (lf 3288719401) (lf 3288719401)) (node (lf 14027448523) (lf 9372026966613175435342) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200706608) (lf 7305604282303086018568) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 82209907429036952849055752) (lf 107212852936732) (lf 107763145932836) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 8043681219631762702360) (lf 8120639543) (lf 8120639543)) (node (lf 102762089264516544363790356) (lf 10805673996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445854497302812229816) (lf 1062926485121449996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50031738724379) (lf 954857689941966892) (lf 13288128562) (lf 50031738724379)) (node (lf 12819325103) (lf 8855419025868775440412) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 1157540563290570778) (lf 16711885001) (lf 16711885001)) (node (lf 3293461) (lf 9076689875064563744782) (lf 3293461) (lf 3293461))) (node (node (lf 3154452519) (lf 981886984287633466) (lf 3154452519) (lf 3154452519)) (node (lf 113263121064130) (lf 9372026945722454507560) (lf 113263121064130) (lf 113263121064130)) (node (lf 1826977) (lf 1062958374515998790) (lf 1826977) (lf 1826977)) (node (lf 3178821) (lf 1107994367903711252) (lf 3178821) (lf 3178821)))) (node (node (node (lf 24740957921293) (lf 3506559) (lf 84665751093274) (lf 24740957921293)) (node (lf 11879653521) (lf 981863889644011536) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 10805583892) (lf 1712209) (lf 1712209)) (node (lf 68727597867061) (lf 1062924286098194440) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190542357) (lf 1134996726765027356) (lf 129753378816036) (lf 46731190542357)) (node (lf 16711622809) (lf 927827290380025884) (lf 16711622809) (lf 16711622809)) (node (lf 47834326425623) (lf 141297310679060) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720445434923302974) (lf 115458116829196) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 33537051025421) (lf 963865988708352046) (lf 9076689904751377694788) (lf 33537051025421)) (node (lf 401441) (lf 918828887084204062) (lf 401441) (lf 401441)) (node (lf 122060489244874) (lf 945846092506480676) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473693) (lf 945838390622994452) (lf 3473693) (lf 3473693))) (node (node (lf 97318121808009) (lf 954875282128011340) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 8043618181331607306286) (lf 13490512009) (lf 13490512009)) (node (lf 581671) (lf 14094180434) (lf 581671) (lf 581671)) (node (lf 3342667) (lf 6051225692985136201750) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 106663500726404) (lf 3318163) (lf 909809593067290646) (lf 106663500726404)) (node (lf 7315234829) (lf 981901277938794580) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 7822347328837284118582) (lf 1679437) (lf 1679437)) (node (lf 1639378441399271468) (lf 639585916427550728) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7527046286980976582788) (lf 1080953530431176720) (lf 108861986488346) (lf 7527046286980976582788)) (node (lf 93091568025198314593337380) (lf 8043483061248158040088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948497) (lf 1157554855733985288) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511223) (lf 111059801817096) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100615582834835) (lf 131952334995486) (lf 1098987168514752550) (lf 100615582834835)) (node (lf 4094074925) (lf 8043591149838238384156) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 134151224066068) (lf 135804653068487) (lf 135804653068487)) (node (lf 3252619) (lf 7748326143371455447054) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550798358) (lf 1116991674574110772) (lf 129755660517446) (lf 86441664369572614550798358)) (node (lf 1663171) (lf 918836583665713182) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 129753177489446) (lf 6376054863) (lf 6376054863)) (node (lf 3522857) (lf 1098968476816801812) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 9076680872263355498518) (lf 4765048839)) (node (lf 1433647) (lf 1080983768276009050) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 9298140900131284402234) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734799) (lf 6051207670890045292552) (lf 17114734799) (lf 17114734799))) (node (node (lf 113261375783055) (lf 927831143637172248) (lf 11006165028) (lf 113261375783055)) (node (lf 93696104730989123407757334) (lf 8855211858086892765208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8043744303020015894674) (lf 1157515273583230988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1144050111280234678) (lf 84671790792716) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 101715094462601) (lf 1080956280485314600) (lf 891820483057057842) (lf 101715094462601)) (node (lf 1564735) (lf 7822320292945868685340) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 945844442500841494) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 1107963581577871374) (lf 3244301) (lf 3244301))) (node (node (lf 160532187643941) (lf 1080963977066709046) (lf 135255768875116) (lf 160532187643941)) (node (lf 954873085387358340) (lf 1080983764853276702) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 761945) (lf 891820483057057825) (lf 761945) (lf 761945)) (node (lf 3391797) (lf 129749620244500) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 129752439291926) (lf 92919001325701)) (node (lf 3288702993) (lf 7379400270195359711248) (lf 3288702993) (lf 3288702993)) (node (lf 14027448463) (lf 9372081013107238862932) (lf 14027448463) (lf 14027448463)) (node (lf 1974509) (lf 738665108229881864) (lf 1974509) (lf 1974509))) (node (node (lf 114910844559503) (lf 819744752848519196) (lf 9076689887159191650340) (lf 114910844559503)) (node (lf 3825541145) (lf 9150666008041444212760) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 1157507577135939598) (lf 134704738771155) (lf 134704738771155)) (node (lf 14020102025498824900700) (lf 909804095509250060) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1270064576834289691) (lf 1080958479508570156) (lf 1107996566926999602) (lf 1270064576834289691)) (node (lf 17114325167) (lf 9372026939125384740892) (lf 17114325167) (lf 17114325167)) (node (lf 1794139) (lf 10805788698) (lf 1794139) (lf 1794139)) (node (lf 3375385) (lf 111060204470286) (lf 3375385) (lf 3375385))) (node (node (lf 30239724199943) (lf 1135009371618508858) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 7527109346167288709164) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105553) (lf 1107994370789785670) (lf 2105553) (lf 2105553)) (node (lf 3293509) (lf 1098989367538040852) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1206988891270283277) (lf 89619861585936) (lf 945840589646381082) (lf 1206988891270283277)) (node (lf 32439284441139) (lf 7379508356586416799760) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 725156514947497992) (lf 5436465169) (lf 5436465169)) (node (lf 1675407238955171892) (lf 891787497708077064) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1243039678521868309) (lf 107213926793246) (lf 108856349179942) (lf 1243039678521868309)) (node (lf 33539064487963) (lf 1080949679992324124) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426780905495) (lf 90170758299668) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310257855) (lf 693632409685622798) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85837127663781805736280076) (lf 1080959579020197934) (lf 9076707919149887209540) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 810743593928343582) (lf 1564849) (lf 1564849)) (node (lf 120410617757850) (lf 11006148641) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440927) (lf 10066509844) (lf 3440927) (lf 3440927))) (node (node (lf 11342749833) (lf 981896879892283468) (lf 11342749833) (lf 11342749833)) (node (lf 13490495625) (lf 7822257255745224917044) (lf 13490495625) (lf 13490495625)) (node (lf 16711753897) (lf 1157560360003092588) (lf 16711753897) (lf 16711753897)) (node (lf 3490125) (lf 7305604289999667413014) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 11074117765) (lf 3473761) (lf 1107967979624382486) (lf 11074117765)) (node (lf 130304007577765) (lf 1117009266760155220) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 9298122883533751631926) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 7748272096877392019464) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789811215) (lf 107212584501272) (lf 115459056353306) (lf 43432789811215)) (node (lf 103366442524836) (lf 783709901133430808) (lf 103366442524836) (lf 103366442524836)) (node (lf 1522266157846528083) (lf 10805641224) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775538359) (lf 129751499767816) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117657945956498) (lf 774711505823563816) (lf 1098989367538040870) (lf 117657945956498)) (node (lf 8389107757) (lf 7896026204447548293148) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 1318932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326211) (lf 7453223274187839537166) (lf 3326211) (lf 3326211))) (node (node (lf 270367) (lf 1144013272338382900) (lf 9076743951245441122378) (lf 270367)) (node (lf 1459212463857270853) (lf 981886979388424222) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 141303753916454) (lf 6375989279) (lf 6375989279)) (node (lf 3309867) (lf 107756703236116) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852209159) (lf 3277173) (lf 8707754997987748134934) (lf 40133852209159)) (node (lf 3154436111) (lf 1135039058432458864) (lf 3154436111) (lf 3154436111)) (node (lf 1062963875027697804) (lf 9372026963314640552008) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114685615) (lf 7305586267904576503816) (lf 17114685615) (lf 17114685615))) (node (node (lf 26939175854093) (lf 963877532842246168) (lf 1062939679261081636) (lf 26939175854093)) (node (lf 135252682408119) (lf 7379508360984463310872) (lf 135252682408119) (lf 135252682408119)) (node (lf 1744981) (lf 882794047046451212) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125068344) (lf 7453223273088327909388) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 828750302635278472) (lf 878297596391964716) (lf 1098986069003108402) (lf 828750302635278472)) (node (lf 8523341883) (lf 9298077833243826683932) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 1157560354231730198) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 945833992576712718) (lf 3375377) (lf 3375377))) (node (node (lf 99517145063557) (lf 1144021519950659638) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302198343) (lf 1144046255204073502) (lf 5302198343) (lf 5302198343)) (node (lf 1056857) (lf 1098986069003108385) (lf 1056857) (lf 1056857)) (node (lf 3350935) (lf 891820483057057812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3441021) (lf 738675003834531866) (lf 110512261177481)) (node (lf 7583703057) (lf 774698303697960976) (lf 7583703057) (lf 7583703057)) (node (lf 14966972619) (lf 9298239996915272777818) (lf 14966972619) (lf 14966972619)) (node (lf 16174948529) (lf 7748371176069194350600) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252850316) (lf 918823944650850332) (lf 9002920925262728740900) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9372080980121890029592) (lf 12416639145) (lf 12416639145)) (node (lf 118761551708356) (lf 88520215805966) (lf 118761551708356) (lf 118761551708356)) (node (lf 114852675792886373586534460) (lf 107761535320076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102265051635858) (lf 810743601377476654) (lf 1108000964973576242) (lf 102265051635858)) (node (lf 516145) (lf 837761893560287262) (lf 516145) (lf 516145)) (node (lf 52232909840411) (lf 141298250334244) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490073) (lf 129751902421006) (lf 3490073) (lf 3490073))) (node (node (lf 10846928735012546469894) (lf 954873083104755784) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12101460473106039078920) (lf 9371864818334892130348) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1925315) (lf 17248600134) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 1098993765584617492) (lf 3424585) (lf 3424585)))) (node (node (node (lf 95118293082253) (lf 783715955024183312) (lf 10335076378) (lf 95118293082253)) (node (lf 168229171806259) (lf 7822320286348798918672) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965257) (lf 141296371138568) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 1107960283043086344) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 17044108140551) (lf 100066497314846) (lf 135247849472038) (lf 17044108140551)) (node (lf 3959840795) (lf 6862945485923151052828) (lf 3959840795) (lf 3959840795)) (node (lf 119311441748167) (lf 10804936724) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056895) (lf 909805195020632078) (lf 1056895) (lf 1056895))) (node (node (lf 103364831715482) (lf 819754099167117364) (lf 115461874925636) (lf 103364831715482)) (node (lf 1548465) (lf 954858784151683102) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 8657453094) (lf 6241869853) (lf 6241869853)) (node (lf 3178789) (lf 891797393312530452) (lf 3178789) (lf 3178789))) (node (node (lf 3959808045) (lf 1144026466477916236) (lf 3959808045) (lf 3959808045)) (node (lf 1663051) (lf 7822338320538517733428) (lf 1663051) (lf 1663051)) (node (lf 16644636840) (lf 17248977012) (lf 16644636840) (lf 16644636840)) (node (lf 3227987) (lf 84672461881366) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1543577607) (lf 3244397) (lf 945838390623223830) (lf 1543577607)) (node (lf 130303739076749) (lf 1144030864524427348) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 9372080996614564446262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 738665108095533064) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448981879765196806) (lf 783715955561054232) (lf 90163309232164) (lf 9961448981879765196806)) (node (lf 134153036538020) (lf 918817891967811608) (lf 134153036538020) (lf 134153036538020)) (node (lf 120410953392339) (lf 88520081440780) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310421719) (lf 7305550241306580729868) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1253401) (lf 837761900606865448) (lf 1098993765584617510) (lf 1253401)) (node (lf 12685107357) (lf 7527109337371195686940) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061472918) (lf 141297310810134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3482023) (lf 9076536752677232869390) (lf 3482023) (lf 3482023))) (node (node (lf 1319069) (lf 927841589735833654) (lf 135253487173706) (lf 1319069)) (node (lf 178126521466949) (lf 1144016568389681182) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587355) (lf 108856349179937) (lf 17114587355) (lf 17114587355)) (node (lf 3457325) (lf 129749620146196) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926082057) (lf 3375481) (lf 9002920917566147346454) (lf 40134926082057)) (node (lf 12819226767) (lf 1144050655733727352) (lf 12819226767) (lf 12819226767)) (node (lf 100948774286038799349235726) (lf 9298140910026889052236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957100495022) (lf 9076473698983914684424) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 82208726765350394861289480) (lf 1116982327987077144) (lf 7453367401470543560740) (lf 82208726765350394861289480)) (node (lf 135252682399894) (lf 9371765728147973521432) (lf 135252682399894) (lf 135252682399894)) (node (lf 46734814781461) (lf 1157540562351046668) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 882782497342275596) (lf 16712130745) (lf 16712130745))) (node (node (lf 972878685320454280) (lf 837764099630121004) (lf 945864778902454322) (lf 972878685320454280)) (node (lf 4228243487) (lf 9298113862040845713436) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 88521021112346) (lf 14564384921) (lf 14564384921)) (node (lf 3490065) (lf 107761669537806) (lf 3490065) (lf 3490065))) (node (node (lf 810740302977712260) (lf 954865386523361338) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5839052807) (lf 7379517376979811090472) (lf 5839052807) (lf 5839052807)) (node (lf 106390194915959185433296928) (lf 13154656324) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473729) (lf 13153894420) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900812294115631236) (lf 3359103) (lf 7453223280784909303834) (lf 900812294115631236)) (node (lf 16174686383) (lf 900799095143383056) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 9372081028500401651824) (lf 122609439662223) (lf 122609439662223)) (node (lf 16443662547) (lf 882780298319020040) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 963859940924637212) (lf 9076743930354720194596) (lf 14161207443)) (node (lf 12416622745) (lf 810733698323562524) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1062938032275816462) (lf 1761367) (lf 1761367)) (node (lf 140754468896956) (lf 9076707888363561631756) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 119859250946194) (lf 918829992434565166) (lf 1108019656671526962) (lf 119859250946194)) (node (lf 499745) (lf 981877083783626782) (lf 499745) (lf 499745)) (node (lf 122610245066955) (lf 891802896977936420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 82466727706644) (lf 3293467) (lf 3293467))) (node (node (lf 89462576903014139050622984) (lf 981894683016511560) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027399367) (lf 9298140892434703007788) (lf 14027399367) (lf 14027399367)) (node (lf 1597603) (lf 1098993765584617505) (lf 1597603) (lf 1597603)) (node (lf 3162443) (lf 15838576660) (lf 3162443) (lf 3162443)))) (node (node (node (lf 112710479093893) (lf 900809545336029200) (lf 1062934181702942746) (lf 112710479093893)) (node (lf 33538661834789) (lf 9298059812248247402512) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 88519813251080) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982863572) (lf 7748515291257270468616) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 47832447000599) (lf 109964249595934) (lf 945863679390810150) (lf 47832447000599)) (node (lf 104466222637210) (lf 8043555121041219354652) (lf 104466222637210) (lf 104466222637210)) (node (lf 119311441649815) (lf 108862456250388) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105599) (lf 675618011981463566) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870935) (lf 927840490224205876) (lf 135253084520516) (lf 34636696870935)) (node (lf 1515681) (lf 900818886352863262) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 107760797122598) (lf 8389369933) (lf 8389369933)) (node (lf 3326245) (lf 1107970178647539732) (lf 3326245) (lf 3326245))) (node (node (lf 19998916654) (lf 963883583041880142) (lf 19998916654) (lf 19998916654)) (node (lf 181425459019851) (lf 9372026952319524274228) (lf 181425459019851) (lf 181425459019851)) (node (lf 1925323) (lf 630578717172793352) (lf 1925323) (lf 1925323)) (node (lf 3391829) (lf 7453223278585886048278) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 1335429) (lf 3359067) (lf 82466727837718) (lf 1335429)) (node (lf 3020201997) (lf 1144027565989544014) (lf 3020201997) (lf 3020201997)) (node (lf 1053955576194228418) (lf 9371846809433940754486) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 68726792233005) (lf 5534662808028219293704) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401540) (lf 963877532305375248) (lf 7748524308352129875994) (lf 918828891648401540)) (node (lf 64324987412501) (lf 702645106767003672) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432081) (lf 909815644542287880) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 108860778528776) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044749778950) (lf 117660831105054) (lf 909835981346619430) (lf 10256777031044749778950)) (node (lf 4094124077) (lf 8043564128240474112028) (lf 4094124077) (lf 4094124077)) (node (lf 135804116164807) (lf 129753177489428) (lf 135804116164807) (lf 135804116164807)) (node (lf 3187075) (lf 82472901722126) (lf 3187075) (lf 3187075))) (node (node (lf 34636696838159) (lf 981883685752750132) (lf 9002956972751445442630) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 981884780365135902) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 141300532297766) (lf 6376087631) (lf 6376087631)) (node (lf 3424553) (lf 909817289648668692) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 7453367393773962166294) (lf 4764852231)) (node (lf 1062952877965025420) (lf 1117010366271782998) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 112713566560397) (lf 8043735281518988918842) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399170220) (lf 1098953083653881864) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 11678122127) (lf 878304192119652376) (lf 1062939679260983332) (lf 11678122127)) (node (lf 65424633258023) (lf 1080947480969068568) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605092909203) (lf 725164211797442572) (lf 133605092909203) (lf 133605092909203)) (node (lf 1144050661371822262) (lf 9076473701182937939980) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 84628054252200188107210772) (lf 963862690173468712) (lf 1108019656671526950) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 9150422815860589019164) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 891795194289332246) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 909805195020779534) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 963877534855512118) (lf 135254024044626) (lf 29140078370853)) (node (lf 954875284611965122) (lf 981897974504865822) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 778329) (lf 141303753916466) (lf 778329) (lf 778329)) (node (lf 3277107) (lf 108856349179924) (lf 3277107) (lf 3277107)))) (node (node (node (lf 84122371432581) (lf 3506553) (lf 9076743922658138800150) (lf 84122371432581)) (node (lf 3288719377) (lf 9371630615761105649680) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 9372081009808703979598) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188794928) (lf 7748326140072920563720) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 79724190736521) (lf 756694358065217564) (lf 7748524313849688014884) (lf 79724190736521)) (node (lf 3825639465) (lf 8855355973274968883224) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400632852) (lf 17248124940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072701) (lf 1107962482066243596) (lf 2072701) (lf 2072701))) (node (node (lf 50031738740763) (lf 954870334929666092) (lf 945866977925742642) (lf 50031738740763)) (node (lf 17114325179) (lf 9150566931048665137180) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 1098966830100152346) (lf 14564270233) (lf 14564270233)) (node (lf 3326229) (lf 108861181181966) (lf 3326229) (lf 3326229))) (node (node (lf 30239321546759) (lf 981891933633462330) (lf 30239321546759) (lf 30239321546759)) (node (lf 117661167575234) (lf 9372080988917983051816) (lf 117661167575234) (lf 117661167575234)) (node (lf 1777873) (lf 1157554859894734918) (lf 1777873) (lf 1777873)) (node (lf 3195205) (lf 13288128532) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42333143965709) (lf 3539327) (lf 882790193923670042) (lf 42333143965709)) (node (lf 16174686377) (lf 1134986279256309776) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 141303082745889) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 1098953083654029320) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 1144003926019784732) (lf 134151425392676) (lf 46732801155093)) (node (lf 9150418326558640242840) (lf 954848888546902044) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426781003799) (lf 88521021014036) (lf 65426781003799) (lf 65426781003799)) (node (lf 14093889002893308837950) (lf 129751768203276) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 51129237069837) (lf 963877534318641198) (lf 108864805060676) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 954857684640038942) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 999919527894007962) (lf 1157554857613033508) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 1062931982679457812) (lf 3490077) (lf 3490077))) (node (node (lf 11879653541) (lf 954875284275494988) (lf 11879653541) (lf 11879653541)) (node (lf 14027399365) (lf 9372026949020989390894) (lf 14027399365) (lf 14027399365)) (node (lf 16712081609) (lf 17248698450) (lf 16712081609) (lf 16712081609)) (node (lf 3391821) (lf 693636808537489430) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 9463472261) (lf 3375457) (lf 945838390623125526) (lf 9463472261)) (node (lf 59926403915789) (lf 981901280086278228) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 7896161326730020814902) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 639585917232857096) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 1144003925214478352) (lf 7748542322750639390746) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 9371648634557661675544) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855378520966094717072) (lf 1098966828892192776) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 66528440148023) (lf 9002956938666584981512) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118207768879251) (lf 136350381572126) (lf 1107994367903711270) (lf 118207768879251)) (node (lf 4094074909) (lf 9371756723147742019612) (lf 4094074909) (lf 4094074909)) (node (lf 122609976533143) (lf 141303619682324) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 9076491716680959082510) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614550798350) (lf 1116999922052169780) (lf 134153707094086) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 927843783054671902) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 141303082745894) (lf 8523604055) (lf 8523604055)) (node (lf 3162411) (lf 1107975676205760532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3506545) (lf 107762206408726) (lf 1122313)) (node (lf 3288719399) (lf 1117012567442522202) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 9371927876426256826426) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734767) (lf 675614713446580232) (lf 17114734767) (lf 17114734767))) (node (node (lf 13825851535) (lf 954852741401444376) (lf 891802890870865956) (lf 13825851535)) (node (lf 135802102669463) (lf 9371720692151699734552) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 88520081588236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 738667307253137420) (lf 2039929) (lf 2039929))) (node (node (lf 119307280507017) (lf 1116985077504344104) (lf 909834881834975282) (lf 119307280507017)) (node (lf 4228341815) (lf 8043681221830785957916) (lf 4228341815) (lf 4228341815)) (node (lf 5973385241) (lf 1157540563022135318) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 9529769998) (lf 3293453) (lf 3293453))) (node (node (lf 160532187676709) (lf 1116992774085738550) (lf 135256305746036) (lf 160532187676709)) (node (lf 954875284410613892) (lf 1117012562409111582) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 761937) (lf 1157533969039278148) (lf 761937) (lf 761937)) (node (lf 3424565) (lf 134148203626516) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110511187370117) (lf 3375485) (lf 9076897045045469675542) (lf 110511187370117)) (node (lf 7583703085) (lf 8043483056850111528976) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 9372026971011221946454) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177905) (lf 738665109035188232) (lf 16175177905) (lf 16175177905))) (node (node (lf 97316510998665) (lf 837759151358033948) (lf 108862657576996) (lf 97316510998665)) (node (lf 8120639529) (lf 9372026936926361485336) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 725164211931660302) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020102025498824900668) (lf 945832893065084940) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 102814874558611) (lf 1116987276527599660) (lf 13556596786) (lf 102814874558611)) (node (lf 1144019321196298414) (lf 9372062967922403770396) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 51133398278219) (lf 10335821850) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408153) (lf 8707809036785230168078) (lf 3408153) (lf 3408153))) (node (node (lf 3691372583) (lf 1144016570873266234) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964745) (lf 8043618180232095678508) (lf 48933166964745) (lf 48933166964745)) (node (lf 1712289) (lf 13288128545) (lf 1712289) (lf 1712289)) (node (lf 3342661) (lf 1107996566926999572) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1207006483456327693) (lf 107212047630352) (lf 1062934181702844442) (lf 1207006483456327693)) (node (lf 1378133375436881971) (lf 7379517363785671557136) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436448841) (lf 1157502079175065608) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 909801896485994504) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1243039680132481045) (lf 95668450738206) (lf 111055640870950) (lf 1243039680132481045)) (node (lf 4094124059) (lf 1116978477548159004) (lf 4094124059) (lf 4094124059)) (node (lf 103367511432038939215151174) (lf 141298250317844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114587327) (lf 78067875872782) (lf 17114587327) (lf 17114587327))) (node (node (lf 85837127663781805736230924) (lf 1116988376039227438) (lf 111063828348996) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 837765192095219742) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 11007172644) (lf 6241869909) (lf 6241869909)) (node (lf 3473695) (lf 738675003700232212) (lf 3473695) (lf 3473695))) (node (node (lf 11879653513) (lf 981896882039767116) (lf 11879653513) (lf 11879653513)) (node (lf 14027399305) (lf 7896044232040197341236) (lf 14027399305) (lf 14027399305)) (node (lf 16644964552) (lf 15839010924) (lf 16644964552) (lf 16644964552)) (node (lf 3359055) (lf 7453178242589612261398) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 13221601413) (lf 3490145) (lf 10066640918) (lf 13221601413)) (node (lf 130304007577741) (lf 1117009268907638868) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 9371909859828724056118) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 9002650693891923230728) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863553039) (lf 756694357796782104) (lf 129752707727386) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 810731499300306968) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823237144659) (lf 17248092168) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672215) (lf 134149546344456) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 963870386017198226) (lf 783718705078321192) (lf 1107996566926999590) (lf 963870386017198226)) (node (lf 8389107741) (lf 8043600157037493141532) (lf 8389107741) (lf 8389107741)) (node (lf 8191327264458147414166) (lf 2105364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3350935) (lf 7748371179367729233934) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 837769597188259894) (lf 115462277578826) (lf 270365)) (node (lf 1459212463857270853) (lf 1080966172666970142) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523603999) (lf 1318950) (lf 8523603999) (lf 8523603999)) (node (lf 3326251) (lf 108856349081620) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541666230281) (lf 3309941) (lf 9076689879462610255894) (lf 22541666230281)) (node (lf 4228243471) (lf 1144046257687216240) (lf 4228243471) (lf 4228243471)) (node (lf 1062963875027648652) (lf 9372081006510169096264) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114456239) (lf 7453160220494521352200) (lf 17114456239) (lf 17114456239))) (node (node (lf 26939175854089) (lf 981874339165716504) (lf 1107975676205875236) (lf 26939175854089)) (node (lf 1107989974287310998) (lf 7896017195049270280216) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48933972369477) (lf 891789696731193356) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130805) (lf 8707601870102859120652) (lf 16712130805) (lf 16712130805))) (node (node (lf 972865490711134344) (lf 810742501865848876) (lf 1107993268392067122) (lf 972865490711134344)) (node (lf 4228309039) (lf 9371864809538799108124) (lf 4228309039) (lf 4228309039)) (node (lf 14564384981) (lf 10805755926) (lf 14564384981) (lf 14564384981)) (node (lf 3408145) (lf 1062927584633176078) (lf 3408145) (lf 3408145))) (node (node (lf 99517413499013) (lf 900822190994817082) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839069255) (lf 1144052852273938462) (lf 5839069255) (lf 5839069255)) (node (lf 729121) (lf 1098986072023400516) (lf 729121) (lf 729121)) (node (lf 3375425) (lf 909834881834975252) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261243017) (lf 3473789) (lf 738675004639838234) (lf 110512261243017)) (node (lf 11879702701) (lf 783705503086919696) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 9372026973210245202010) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177937) (lf 9002749773083725561864) (lf 16175177937) (lf 16175177937))) (node (node (lf 7674638256168252850312) (lf 927831143905607708) (lf 9076707901557701165092) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 756690501989810204) (lf 12416639129) (lf 12416639129)) (node (lf 134154915848402) (lf 882783596853862414) (lf 134154915848402) (lf 134154915848402)) (node (lf 139104664527037) (lf 7453376395475658784780) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119857237680274) (lf 819750800632234030) (lf 14093533234) (lf 119857237680274)) (node (lf 516129) (lf 900812289282998302) (lf 516129) (lf 516129)) (node (lf 50033349713947) (lf 882795691481792545) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522841) (lf 693636807732150292) (lf 3522841) (lf 3522841))) (node (node (lf 1384489) (lf 963880282359513160) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 9371900847131911159852) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925283) (lf 13557309514) (lf 1925283) (lf 1925283)) (node (lf 3457353) (lf 1108000964973576212) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112710479126669) (lf 810737552788455440) (lf 882790193923768346) (lf 112710479126669)) (node (lf 1482805) (lf 7896107262643771342864) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 725164211529007112) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028021) (lf 9127215112) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650343447) (lf 102265520603166) (lf 409638) (lf 30238650343447)) (node (lf 104466222637210) (lf 7379454319987958022172) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415315) (lf 17247387668) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056893) (lf 1098956382188765198) (lf 1056893) (lf 1056893))) (node (node (lf 846764701413228684) (lf 837768497676632116) (lf 9003074065242245660740) (lf 846764701413228684)) (node (lf 1548449) (lf 981880382318559262) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 17247387686) (lf 6241820749) (lf 6241820749)) (node (lf 3227941) (lf 909811792090447892) (lf 3227941) (lf 3227941))) (node (node (lf 163831125229612) (lf 1144026468625399884) (lf 163831125229612) (lf 163831125229612)) (node (lf 50033081294923) (lf 9371864822732938641460) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549610152) (lf 16510099574) (lf 136355549610152) (lf 136355549610152)) (node (lf 3277139) (lf 738672804811276310) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 2617319431) (lf 3309933) (lf 1098960780235522070) (lf 2617319431)) (node (lf 130304812884109) (lf 1144030866671910996) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114897932) (lf 8043681238323460374586) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399416012) (lf 74769340989448) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9961593097067841052678) (lf 878297595049787416) (lf 882795691481808932) (lf 9961593097067841052678)) (node (lf 1098981675520925860) (lf 927825091356770328) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 118211795902611) (lf 141296639574028) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204310421687) (lf 8707502790911056789516) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 13745439023113) (lf 900812295390167080) (lf 1108000964973576230) (lf 13745439023113)) (node (lf 16980091067) (lf 7600896313666168111132) (lf 16980091067) (lf 16980091067)) (node (lf 9076798001593970114710) (lf 141297310908438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 90169483231246) (lf 3514795) (lf 3514795))) (node (node (lf 1319065) (lf 927848737836482614) (lf 9003074072938827055186) (lf 1319065)) (node (lf 117111747322053) (lf 981894675969933342) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 108862456250418) (lf 14967038159) (lf 14967038159)) (node (lf 3506477) (lf 134148203528212) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740061028098951421958) (lf 3408249) (lf 9076707893861119770646) (lf 9740061028098951421958)) (node (lf 104465417232526) (lf 1144052854756982908) (lf 104465417232526) (lf 104465417232526)) (node (lf 12322848423588720623630) (lf 9372026965513663807564) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139654084542638) (lf 82472499068936) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 82209907356971112272592904) (lf 1134996726496591896) (lf 7748515306650433257508) (lf 82209907356971112272592904)) (node (lf 1515577) (lf 7379535382582227583000) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 1157554856002420748) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114393) (lf 891789696731234316) (lf 16712114393) (lf 16712114393))) (node (node (lf 1269787) (lf 900814494413422636) (lf 1062958370958917682) (lf 1269787)) (node (lf 8523341871) (lf 9371900838335818137628) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 882794047985975322) (lf 14564368585) (lf 14564368585)) (node (lf 3522833) (lf 7453376396575170412558) (lf 3522833) (lf 3522833))) (node (node (lf 810742502000967812) (lf 954870335869190202) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027664488512367419398) (lf 9371765736944066543656) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1827033) (lf 17248583748) (lf 1827033) (lf 1827033)) (node (lf 3506497) (lf 945864778902454292) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900812294652502148) (lf 3383707) (lf 9002749782979330211866) (lf 900812294652502148)) (node (lf 11879686313) (lf 918813493921300496) (lf 11879686313) (lf 11879686313)) (node (lf 13893165199) (lf 9372081032898448162936) (lf 13893165199) (lf 13893165199)) (node (lf 16577880275) (lf 891787497707978760) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 981874339434151964) (lf 115459727441956) (lf 14161240211)) (node (lf 16711622837) (lf 837755296490438684) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587207) (lf 1157554856136638478) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754468831420) (lf 111060070252556) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 1286173) (lf 927837191689322542) (lf 16375513138) (lf 1286173)) (node (lf 466993) (lf 783720896249823262) (lf 466993) (lf 466993)) (node (lf 122610245066907) (lf 1157533966891794468) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 882787994900283412) (lf 3375389) (lf 3375389))) (node (node (lf 10920724719606218145828) (lf 1080973872671359048) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 114912455614601) (lf 9372026947921477763116) (lf 114912455614601) (lf 114912455614601)) (node (lf 133056612024482) (lf 1098993768604794962) (lf 133056612024482) (lf 133056612024482)) (node (lf 3244363) (lf 1108019656671526932) (lf 3244363) (lf 3244363)))) (node (node (node (lf 112711552835717) (lf 918823943845543952) (lf 10335174682) (lf 112711552835717)) (node (lf 33538661834773) (lf 9371846788543219826704) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948559) (lf 141296371384328) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982863540) (lf 107761266884616) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 30238650327047) (lf 113260637044766) (lf 1062957271447273510) (lf 30238650327047)) (node (lf 12617998490) (lf 9297933718055750565916) (lf 12617998490) (lf 12617998490)) (node (lf 135804250415255) (lf 141300532297748) (lf 135804250415255) (lf 135804250415255)) (node (lf 2105597) (lf 675618012786769934) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915351) (lf 954862087988478004) (lf 8707773038774536716358) (lf 52228882915351)) (node (lf 2105529) (lf 927840484519739422) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 141300398063654) (lf 6241755165) (lf 6241755165)) (node (lf 3162407) (lf 10334978068) (lf 3162407) (lf 3162407))) (node (node (lf 1417261) (lf 981897979403911246) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 9372080995515052818484) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 7453115184498247565320) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 7748371183765775745046) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1335443) (lf 3490139) (lf 882787994900414486) (lf 1335443)) (node (lf 7315234853) (lf 963886879429279828) (lf 7315234853) (lf 7315234853)) (node (lf 1053962173263995074) (lf 7896125297933001785398) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1639378441600868428) (lf 5682236760618164142088) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 918828892453732493) (lf 981874338628845584) (lf 9002902905366661087258) (lf 918828892453732493)) (node (lf 33538661720085) (lf 6862891440528599253016) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948553) (lf 945844441561317384) (lf 16174948553) (lf 16174948553)) (node (lf 8523817079) (lf 7748542312855034740744) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777044238889312262) (lf 119857706909726) (lf 945864778902454310) (lf 10256777044238889312262)) (node (lf 4094124061) (lf 6862999529118679597084) (lf 4094124061) (lf 4094124061)) (node (lf 118211661586583) (lf 141303082745876) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 693632410490978318) (lf 3195139) (lf 3195139))) (node (node (lf 86440483642843358226989070) (lf 981891933230809140) (lf 9076743949046417866822) (lf 86440483642843358226989070)) (node (lf 1614019) (lf 1144014369366392862) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 111061479538726) (lf 8523604059) (lf 8523604059)) (node (lf 3457321) (lf 945846087204503572) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617434119) (lf 3441009) (lf 7748515298953851863062) (lf 2617434119)) (node (lf 1062952877763625100) (lf 1135024764781297750) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871693) (lf 8855419042361449857082) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114734827) (lf 1107960283042840584) (lf 17114734827) (lf 17114734827))) (node (node (lf 13825605775) (lf 900809545872900120) (lf 1098968476816818212) (lf 13825605775)) (node (lf 65424633258007) (lf 7379454317788934766616) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605361344659) (lf 738667307118895116) (lf 133605361344659) (lf 133605361344659)) (node (lf 1117028513516011702) (lf 693631310979350540) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 84628054252200188107210760) (lf 981877088682983464) (lf 16375513126) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 9297996768450533867548) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 1157533965952270358) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 945833992576614414) (lf 3293449) (lf 3293449))) (node (node (lf 1315079681447624741) (lf 981884785264377910) (lf 9076897092324469669996) (lf 1315079681447624741)) (node (lf 7822338331541218279556) (lf 981901273039798302) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778321) (lf 1318962) (lf 778321) (lf 778321)) (node (lf 3309875) (lf 111055640870932) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92918464454789) (lf 3539321) (lf 115458787917846) (lf 92918464454789)) (node (lf 7583703087) (lf 702640708720492560) (lf 7583703087) (lf 7583703087)) (node (lf 14027448519) (lf 9372026969911710318676) (lf 14027448519) (lf 14027448519)) (node (lf 1657395039200477232) (lf 9076491713382424199176) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 114908697059469) (lf 774708756574732316) (lf 8707755005684329529380) (lf 114908697059469)) (node (lf 3825639449) (lf 9371864807339775852568) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400518164) (lf 88520215658510) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329366109) (lf 9395552268) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1270046982769180699) (lf 963864889196724268) (lf 1062960569982206002) (lf 1270046982769180699)) (node (lf 12819292335) (lf 9298140883638609985564) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 1157560354500165658) (lf 16711884953) (lf 16711884953)) (node (lf 3277079) (lf 7748542316153569624078) (lf 3277079) (lf 3277079))) (node (node (lf 3691323431) (lf 1080966176089964602) (lf 3691323431) (lf 3691323431)) (node (lf 117661570228418) (lf 6862999537914772619308) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105561) (lf 1098987171535028294) (lf 2105561) (lf 2105561)) (node (lf 3227973) (lf 945866977925742612) (lf 3227973) (lf 3227973)))) (node (node (node (lf 42334217707533) (lf 734170311808974864) (lf 891797393312628762) (lf 42334217707533)) (node (lf 16174686353) (lf 6862963493724590800912) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 134151224172660) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 1107960283042988040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 92369915805726) (lf 135250937036836) (lf 46732801187861)) (node (lf 1531963) (lf 963856087935860764) (lf 1531963) (lf 1531963)) (node (lf 65427317907527) (lf 141297579147284) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783967) (lf 134149814779916) (lf 17114783967) (lf 17114783967))) (node (node (lf 85837127537679366701088780) (lf 981880387217866798) (lf 7748542345840383574084) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 963864884028997662) (lf 1564861) (lf 1564861)) (node (lf 122060489244826) (lf 1098968476816801825) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359007) (lf 1098960780235292692) (lf 3359007) (lf 3359007))) (node (node (lf 101716168319113) (lf 963882481382768716) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270277) (lf 7896026217641687826484) (lf 14564270277) (lf 14564270277)) (node (lf 16712081577) (lf 1157559260491448428) (lf 16712081577) (lf 16712081577)) (node (lf 3440973) (lf 693636809342795798) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 11074084997) (lf 3408225) (lf 1062931982679588886) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 1080980469741125716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 8043735279319965663286) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 7305550239107557474312) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 17043571204103) (lf 734172511369134104) (lf 9076707896060143026202) (lf 17043571204103)) (node (lf 134702591025317) (lf 756688302966554648) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 1157559253780561928) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 9076743914961557405704) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782161559) (lf 138549404860446) (lf 13288128550) (lf 118209782161559)) (node (lf 8389107765) (lf 6863008536317934354460) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068439) (lf 135250735710228) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293443) (lf 84671925010446) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550765582) (lf 1135006073083625524) (lf 135253218738246) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 954865381221548062) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 141303619682342) (lf 6376054815) (lf 6376054815)) (node (lf 3244331) (lf 11006148628) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 7453376400973216923670) (lf 13745036271623)) (node (lf 3288719375) (lf 1135026963804553306) (lf 3288719375) (lf 3288719375)) (node (lf 1062963875027697860) (lf 9372026955618059157562) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16174932143) (lf 675614714251886600) (lf 16174932143) (lf 16174932143))) (node (node (lf 1187857) (lf 954870333587488792) (lf 909817289648783396) (lf 1187857)) (node (lf 135802505322647) (lf 6715425574329711493144) (lf 135802505322647) (lf 135802505322647)) (node (lf 8929206032956583854226) (lf 88520081686540) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 113643749955258445950812216) (lf 7231862344203410636812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119309428007063) (lf 1144006675268616232) (lf 945863679390810162) (lf 119309428007063)) (node (lf 4228341807) (lf 7822338307344378200092) (lf 4228341807) (lf 4228341807)) (node (lf 8120901705) (lf 1157554856673509398) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 891790796242960398) (lf 3244303) (lf 3244303))) (node (node (lf 99517413531813) (lf 1135007172595253302) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1135026961187029022) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 945863679390810145) (lf 761889) (lf 761889)) (node (lf 3359031) (lf 135247849472020) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 134150485868566) (lf 92919001391241)) (node (lf 3288670225) (lf 9371648630159615164432) (lf 3288670225) (lf 3288670225)) (node (lf 13893198023) (lf 9372062999808240975958) (lf 13893198023) (lf 13893198023)) (node (lf 1974481) (lf 7231862342004387381256) (lf 1974481) (lf 1974481))) (node (node (lf 114908697043081) (lf 878304192388087836) (lf 7748542328248197529636) (lf 114908697043081)) (node (lf 8120639513) (lf 9298275989428408090648) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771141) (lf 738668406630522894) (lf 134704738771141) (lf 134704738771141)) (node (lf 14020102025498824769596) (lf 1107962482066341900) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 120407060603027) (lf 1135001675037114412) (lf 1062964968028782642) (lf 120407060603027)) (node (lf 516157) (lf 9372080982320913285148) (lf 516157) (lf 516157)) (node (lf 51133398212635) (lf 17248239642) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424537) (lf 9076743918260092289038) (lf 3424537) (lf 3424537))) (node (node (lf 3154436103) (lf 918844286085726280) (lf 3154436103) (lf 3154436103)) (node (lf 12101460473106039095364) (lf 9371783753541599313964) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1153043564894748832) (lf 13288874054) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3342663) (lf 13556596756) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1207006484530069517) (lf 756694357259911184) (lf 1098962979258679322) (lf 1207006484530069517)) (node (lf 168228903354419) (lf 9371765723749927010320) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965261) (lf 725157614459142152) (lf 7583965261) (lf 7583965261)) (node (lf 139104664576181) (lf 945830694041829384) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1243039680132513813) (lf 107214061027358) (lf 115454224252966) (lf 1243039680132513813)) (node (lf 4228341811) (lf 1134992876326076444) (lf 4228341811) (lf 4228341811)) (node (lf 103367511432038939215151126) (lf 10804838420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061708849987774) (lf 78068681179150) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 103914386186381) (lf 1135002774548742190) (lf 8707809066472044118084) (lf 103914386186381)) (node (lf 2105535) (lf 900815587817930782) (lf 2105535) (lf 2105535)) (node (lf 6241869901) (lf 17248321572) (lf 6241869901) (lf 6241869901)) (node (lf 3490079) (lf 84664945688596) (lf 3490079) (lf 3490079))) (node (node (lf 12416524425) (lf 1080976071694614604) (lf 12416524425) (lf 12416524425)) (node (lf 14564270217) (lf 8043618184630142189620) (lf 14564270217) (lf 14564270217)) (node (lf 16644964520) (lf 17248911468) (lf 16644964520) (lf 16644964520)) (node (lf 3457359) (lf 8707556839604143472662) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 13221798021) (lf 3514795) (lf 891795194289471510) (lf 13221798021)) (node (lf 103915460010125) (lf 1135023665269669972) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 9372026953419035902006) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 78074452492296) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43432789794823) (lf 774708756306296856) (lf 134150754304026) (lf 43432789794823)) (node (lf 134153036562613) (lf 837753097467183128) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823505580115) (lf 639588115115261964) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672183) (lf 135249057988616) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117659959230615) (lf 810740302842593320) (lf 13556596774) (lf 117659959230615)) (node (lf 12685107381) (lf 9371765730346996776988) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571222) (lf 738672804677034006) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 8707601871202370748430) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 900819991971561526) (lf 129755928952906) (lf 270361)) (node (lf 178125984563269) (lf 1116994970222805022) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070935) (lf 2105382) (lf 14967070935) (lf 14967070935)) (node (lf 3375405) (lf 111055640772628) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852274697) (lf 3342709) (lf 108861718052886) (lf 40133852274697)) (node (lf 11142112670088899641358) (lf 1144046259834699888) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 9298113888429124780108) (lf 1695823) (lf 1695823)) (node (lf 139654084772046) (lf 7748308125674411048968) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 26939175837705) (lf 981891931351760920) (lf 11006263332) (lf 26939175837705)) (node (lf 135252279746710) (lf 7379517368183718068248) (lf 135252279746710) (lf 135252279746710)) (node (lf 51132995625029) (lf 891801246301208588) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554777) (lf 90169349013516) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 972878685320454294) (lf 819749701120606252) (lf 13153894450) (lf 972878685320454294)) (node (lf 4228309023) (lf 8043708243428550230044) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 17248206870) (lf 14564384969) (lf 14564384969)) (node (lf 3440913) (lf 1098956382189010958) (lf 3440913) (lf 3440913))) (node (node (lf 6641602578041397330052) (lf 918836589504331834) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528711) (lf 7379508369780556333096) (lf 4899528711) (lf 4899528711)) (node (lf 1056849) (lf 1157559257807093828) (lf 1056849) (lf 1056849)) (node (lf 3408193) (lf 945863679390810132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 756688309946753156) (lf 3506557) (lf 7231862351899992031258) (lf 756688309946753156)) (node (lf 11879702697) (lf 810727101253795856) (lf 11879702697) (lf 11879702697)) (node (lf 13893197967) (lf 9372081016405773746266) (lf 13893197967) (lf 13893197967)) (node (lf 16175177905) (lf 90169080578056) (lf 16175177905) (lf 16175177905))) (node (node (lf 7674638256168252833928) (lf 954852741669879836) (lf 111061680865316) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 774704900767727644) (lf 16711622839) (lf 16711622839)) (node (lf 134154714497220) (lf 891790796242821134) (lf 134154714497220) (lf 134154714497220)) (node (lf 140754468897004) (lf 8707754992490189996044) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 119859250954395) (lf 837765199141748782) (lf 1099008059235991602) (lf 119859250954395)) (node (lf 499769) (lf 927833887449874462) (lf 499769) (lf 499769)) (node (lf 12765570287955625000986) (lf 882795697723179044) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244315) (lf 738672804676943892) (lf 3244315) (lf 3244315))) (node (node (lf 22542605918217) (lf 963880284506996808) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 9371909854331165917228) (lf 13490512069) (lf 13490512069)) (node (lf 1990851) (lf 17248632906) (lf 1990851) (lf 1990851)) (node (lf 3490121) (lf 14093533204) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552868493) (lf 819744752043212816) (lf 909811792090644506) (lf 112711552868493)) (node (lf 31339638579237) (lf 8043681215233716191248) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965201) (lf 738678858701897736) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 7305793433487435923464) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836387863) (lf 107214866432030) (lf 891820483057057830) (lf 47830836387863)) (node (lf 12752224443) (lf 8043537106642709839900) (lf 12752224443) (lf 12752224443)) (node (lf 119311441748119) (lf 107756703195156) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056889) (lf 9529622542) (lf 1056889) (lf 1056889))) (node (node (lf 103364831715468) (lf 900818892459933748) (lf 129755526299716) (lf 103364831715468)) (node (lf 2105533) (lf 819754091852234782) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 107756703236129) (lf 8389369941) (lf 8389369941)) (node (lf 3260709) (lf 945840589646282772) (lf 3260709) (lf 3260709))) (node (node (lf 19998818348) (lf 954876383787122766) (lf 19998818348) (lf 19998818348)) (node (lf 181424653697099) (lf 8043735278220454035508) (lf 181424653697099) (lf 181424653697099)) (node (lf 1941739) (lf 17248993398) (lf 1941739) (lf 1941739)) (node (lf 3293523) (lf 738672805616582678) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 4764803079) (lf 3342701) (lf 1107967979624480790) (lf 4764803079)) (node (lf 846773498580074636) (lf 981902377450422358) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306155323595) (lf 8043699252721969889338) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135039063399415980) (lf 74770146295816) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9961593105863934074886) (lf 810737553325326360) (lf 891802890870767652) (lf 9961593105863934074886)) (node (lf 1499191) (lf 954846689523646488) (lf 1499191) (lf 1499191)) (node (lf 120410819158163) (lf 725162012774154252) (lf 120410819158163) (lf 120410819158163)) (node (lf 135805995245751) (lf 76968364245004) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31337759301653) (lf 918826693899681832) (lf 14093533222) (lf 31337759301653)) (node (lf 12685058221) (lf 7822257242551085383708) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 882787994900373526) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 78068681326606) (lf 3547567) (lf 3547567))) (node (node (lf 1319057) (lf 954863187500105782) (lf 9076861049233799479378) (lf 1319057)) (node (lf 112713432342661) (lf 981896874993221662) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 115459526115378) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 135247849373716) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205143287027277830) (lf 3424633) (lf 111060741341206) (lf 9740205143287027277830)) (node (lf 1450033) (lf 1144052856904466556) (lf 1450033) (lf 1450033)) (node (lf 12322848423588720590862) (lf 9372062994310682837068) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139653681889454) (lf 693629111956094984) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 82209907429036952849072140) (lf 1144003925751349272) (lf 8707745998485074772004) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 8043618169236979400728) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 1098966829160628236) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114361) (lf 909804095509151756) (lf 16712114361) (lf 16712114361))) (node (node (lf 32437673631771) (lf 918828892922937388) (lf 1098987168514752562) (lf 32437673631771)) (node (lf 8523341855) (lf 8043744272225569259548) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 891797393312587802) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 8707754993589701623822) (lf 3178773) (lf 3178773))) (node (node (lf 30239724216359) (lf 963872585778118714) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 8043618178033072422952) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827025) (lf 945864784204152902) (lf 1827025) (lf 1827025)) (node (lf 3522881) (lf 1062958370958917652) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812294652559497) (lf 3441023) (lf 9076536759274302636058) (lf 900812294652559497)) (node (lf 11879686289) (lf 954842291477135376) (lf 11879686289) (lf 11879686289)) (node (lf 14966972559) (lf 88519813898248) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 909801896485896200) (lf 2007157) (lf 2007157))) (node (node (lf 115459056910483) (lf 981891931620196380) (lf 9003074047650059616292) (lf 115459056910483)) (node (lf 12416524441) (lf 900805692213149724) (lf 12416524441) (lf 12416524441)) (node (lf 52232641470487) (lf 10805690382) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 9002956940865608237068) (lf 2089087) (lf 2089087))) (node (node (lf 15944730714125) (lf 954858789453594670) (lf 16509747250) (lf 15944730714125)) (node (lf 466977) (lf 837764092583575582) (lf 466977) (lf 466977)) (node (lf 122610245001371) (lf 909817295487451172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 891795194289242132) (lf 3391773) (lf 3391773))) (node (node (lf 10920724719606218145800) (lf 1135017068199903304) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270279) (lf 9372062976718496792620) (lf 14564270279) (lf 14564270279)) (node (lf 974919) (lf 1108000967859552338) (lf 974919) (lf 974919)) (node (lf 3260747) (lf 16375513108) (lf 3260747) (lf 3260747)))) (node (node (node (lf 112711552966797) (lf 927831143100301328) (lf 7305793443383040573466) (lf 112711552966797)) (node (lf 64325524299827) (lf 9371864802941729341456) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448465) (lf 882794046778015752) (lf 14027448465) (lf 14027448465)) (node (lf 1117027414004367540) (lf 7453376393276635529224) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 47832447049751) (lf 116559171977246) (lf 1098986069003108390) (lf 47832447049751)) (node (lf 12752216218) (lf 9371720694350722990108) (lf 12752216218) (lf 12752216218)) (node (lf 122609976631495) (lf 115454224113684) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105593) (lf 7453160223793056235534) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870927) (lf 954870335466537012) (lf 9076707920249398837318) (lf 34636696870927)) (node (lf 1450145) (lf 963869282075574302) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 108856349081633) (lf 8389369885) (lf 8389369885)) (node (lf 3211559) (lf 90162503909396) (lf 3211559) (lf 3211559))) (node (node (lf 3288703013) (lf 981897981551394894) (lf 3288703013) (lf 3288703013)) (node (lf 129206509478091) (lf 8043618185729653817398) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 8707493781512778776584) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 9002749780780306956310) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p36789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bec60d83150afe1c0460b847704a6066437f8c190de22e1a94cc6fd0df6306c18a857f0e02305c23b825303321bfc60c86f10cc214ac5c3c6b3107a20fc38b87190ebe1cdc408816b017e16ec0c08b86a50b1bec3808c170dfa306c3008bc92556190c01686ff18321bc42e3838306fa0ddc1c7839d1822198429585770d6620f438b87fb098e04ec55d80e3253147de37d8701182e1bf460d85ff180a32f4032927d162d190e60286fb0dfe30643808c170dfa306c4d889b30b96171c32186010bfe2f2460492ab25464a7c21a806100ee01fc5378b170332094c2bf8315250a1cd438b875f02d605b494e84d30a4a14cc60a8abb093a47dc95052ab8df61bfc60c85c707060df416792ab255304ec55d52a38df61bfc60c8c110a561bf460d86610e02305c32185ff181218045e48c050de20e041bb86b3107e1c6439b92a3251a323c53782530d064a1411481af0bdd4a8e37d86ff1832304429586fd1836198437886b3107e1c6439b8701182e190c2ff8c090c022f2460285cb25464a141f58434a50b018403b8a6f03324a12321cc050df61bfc60c8701182e1bf460d86f119164a8c32188270e3220fc95592a91822198429586b2a5531bec37f8c19180a322c95583e30e02305c9518643104e1c643c28dc5255214cc55d8055177a178c0ef52ab859a0b3c5de805515754aa66028c8b07d61bec3808c172546190c4138719107e1bfc60c86f10b8e4a9e35992a58cbe1362321c6fb0e02305c3788642a54709441298bbd00a629ba950c5c707060df409d529f980a1bec3808c170dfa306c1ce8c090bfe0fac645529d827a301437d86ff18321c0460b86fd18361bc42e585c707060ddc26c81730cbe2c5c359929302be20fc30085ff0e322f246048737086a01dc537929584a64a1623b80c2980b17dc37d86ff18321c0437e85c70c3a4a1494a852b0a5e3044602839d09a54a6e12984770c914a5e18786d2a52b4a1438086fd0bee187430f86fb07060ddc94a929725332c5c03f8176a52f17f437d86ff18321c0460b86fd18361bc42e3838306fa15fc18a86d32526213c1ae82cd059e1c5c5de8abb104a04ec324805508e6301294ac6fb0dfe306437e8c1b0b8e197c33084d518214a4e18a857f0d661b4c948c83d251f2144427528d8b960e0c1c0807701ad1316330852b0aee1acc262923310794a16942928aa5134a241cd528b8dfe1c042f752898f9a1dec0d652878ef21f2e40587caa50b1c0437e85f70c3e1bec37f8c19183626c44d9837d2506486c5f486631be54a0e32d85dca5031c7c3aa527f997a08146b2527d87060ddc0bb527b86ee0dbc17c52798e021bf42fb861ca4ef0bdc0ad527589321fd600087f510421c32939c1fb23621fca938c11d0002010c3918702a4df1df4391c8490e4549b628383c6a4d703740055269851206b2933c6fb0b42173a57ed26706120c1457e526795f20c4c593526586ca1ac491d87b8a49f1204927414d829a002a931c32124c3066c0b952358b7648d4263525f8de615b492ec5bb2402216c406525b8642066c0a78172a4b30e3428a525783360c6c1a08384a4ab0d1c158525386f249461b4823ca49f0e741f8524d8a7a13521eac38708f616641ea85cf07fa14f41d64ced873a10c2675cced19d60e12925c3fd08c149263db836487ab11ec1ea85cea48f0e1c1d55227a44e0d92922c1a103e1490e32c86a487ab0f54230524185463e7a91fc6f30dee2b4291ec71f103148a619c9228a4771c6441f52398b761d7c428880ea46f21443cc5235901e48ce42887fa902b1c7440a85baa463432c27190daa45f0c4c915522d8b7a1182915c57b0c0a083c20e879d0fd7205c3f55229857e1a3c1b29201244f1ed442dc85d10b5489686e855521ad488e24b814b0fe61d5e41c8756a443097418f81af195332ac6548384a43f097418f81af043d35be6b68d6f070948760ce920f0b8e0e123d6c16d051a1d8442087aca43706bc18f829482670674099521999de33c41c2521786820bd290ac3890015484e3ac879190421e42908c40b07ed04e60ce85450271483e0ce8138a41b125c905c3f924131f743f9520790721cba372c6f30b1a1b92902c389089e10221e0c3890781480e37985910dc9480637986e4a3ff21443af51fd8df2191c8fdc365105220ac3dd47ff90ba1ffa8fcc8230fdb21743f643c787120f1a3fbc4970e231fdc335871110691d1e4108746a3ef172c005801123eb003421a51f3a3e207ea3cac23303f51c5638a8794a3e31e4c387c0010e221c3a8e1d1c303f547268e483fa8e131c2400051ef8022002a3eec8390fb91e3e3e188490f411c2e3c781a90e161dd23bdc7150ef547b61c58015084a0eb28f5c7730f1947a68de87f0a36b00048da81ac8e7f212439f414982be05228f3c27123ba125a8f2c80b0fed478e41087f4a3c30f5c2f651df893209cc8eec7f710161e9a8edc2a523a9476600a800aa3af057c07751d5854634ca8e9c2a504e547463d0877390921dca8e7c28304e11ca64248728a39b20843d251cb87f2472600087dd238f20e438451c5a37e0e5a8e1c7930fc3202c3f051c1881a0fe28dfc7db237b21243e151bb8dfe1bec28286a2a37306ac8dbc001236b1dcc4248702a367057c03851b190721e3a629c6030c0a314a3bfc84b0efd46be23982510c8d) (ReplayFast.packedGroup 6 0xa5c26a817317f6311c58686631a191e5e69186fb0e02351c5668a35146e0df41bb8be500161e5c14b87010dfe1bf437d85c70b820df41b78d29056219ec1ff80fb189a12745e485168f2f1c0437f86fd0df62fec91c86fd0df61c0462d86ff18b2198c3cb52398cfa34a638086fb0b8e17041be836f0cb2196c15c85172471349e1be83770539348e38086ff07020df4009800d03e217ba5f2cbe51a4d332e32f829697cb346c5f28ccb0df61c0451b845d078618dc2fb85fb07ae34a469785cb1a4610bc206818497cb1c0437d838106de0234119823d17c9349e68d85e31a4d4a7e0cb812901864a5e3a788410e6d48e662680fb07fd351e8fb92970e021bec37f8c592472043408580d917662d2c62683ff0d521a346178d46a52f4a5c38086fb146a28dc005529d8ad23152617c37706de04fc17a8c2e8f5f21743d752998cbe198c14b8bfaa52f171c1c1837d001a04ea91cc38306ee47dc06c8172a3ef0e0c1be85c7026d47760ca81410b12475691c816a9bd70b3c3578129108a36de40b87529b4b323c1e58db69b4717dc31b4da1862a05b26c7c663252d1e5e6d18d8f06fa0dbc69882b10f2d364e632880c9b1b16ec39cc74f1082204238dc71b0e71359638f88089917208c632c85d0ecd30fe2fb8638987b04a46e2816c98431bfc37e86fb0cb21a8c352867d09b60a7c13a8c05892a47741374ba38dfe1bec5d14bf59a5e36841be836f056a37ac15383fe97a71bfc37d837d06de0ac41598659174714443514a7f8dfe1bf42ec867c8f571c0437e86fb0f5629fc62d41bb834206ea59acad10d1a2b22563c6ff0dfa1bec62e868d18a129fe3018be08f571c0437d87aa93eb1c0437f85f48f5b36948ea8d928f5717fc3028bdc830b061493c86fb0e0230f437e8c410f5618046048bd28f5749e46d081851aca1bec3d58bf50502341a3d5c37d06ee0a4a3cdc3eb07511e6694381aa8f2f0a8c1ff47198e3e1cf2146c381030a1bec93c86fd18821c0461e837704522f4c300927e830b4a2c37f8701030a17b2145c6ff0dfa171c33e86830cb6134a0c2cc0500c2068c37d86fd18821c0461e828b005a014c53f819904a611dc06187350e2e1e640c28bf5035e2f4c3008313041d061637d828b00aa2b1c0298a7f0dfe30fc37e8c410cc60612145c6fb0dfe30fc37e8c4106fa0ddc145865f0cc60a5c5fa428b980a004c03081a30dfe1bec61f86fd1882171c1c1837d051629fc1468b35011215fc18a81af17ea0b2438c80e11b191c660ca87ac851b172c1c0838301aa02346028061034649e437d86fd18821c0461e86f10b8e0df41bb807317a60934300831318ca322c10787970f361c8438d876710aa04ec68381730da62b1c08e813d0b4606245d1428b980a004c057828b035e0212145c6fb0b8e0e0c1be8bf51b1a061637f86fb187e0b2437e8c41061e1c0461e82530332301400981a313ea27cc378838306fa0ddc1b78533030a038459a8173051a1c5c3d5828b23ee0d943dc8719107e1abc342814d0016308406c826b056a0ffa8fbc6fb17461bec4fa89f3066247da146c6ff0df630fc16486fd18820c3c3808c3d04a606644fa89f30de21edc1b2814d18420cc45d141858dfe1bec61f853305921bf4620830f0e0230f423b82530332301403081a30de20a343d587170e6a1d343db80bf024a0d940c28ba2a51b172c1c1838100a6035a602c6fb0dfe1c041c1837702ee2cd460285ee9b1b04ec5634c058df636345fa92790dfa31043808c3d0b960e0c1c081af036607ac5e980d7180a29fa6c6d2790dfe1bec61f86fd18820df41b782750cc64a646f3867d1b4219646f5928d1b194a661bb927907021bec3808c3d0dfa3104300822517a54a3615982a507fd4a161cb9287035147de0a68c209b8b1d7c428874c98331c6c4144c178a664a4a60ac38106ee002c0da8c11801a08a2604c38106ee0882602c15d03fa1804031808b19792fa638086ff0bde01542f64bc98dfe1bec35247d5908620ac3ea4b0d81ca038c5864bbd8026002a58bc00d001526ce4d983d29577068c14e49b3871e13623c5c71f0f150ffe1ff86438e021bfc2f643ff980a1bec37f8c190e02305c37e8c1b13660ffc60485ff0c8630443308de70f8636c433d865b1bb212ec68347c38dfe1bf41be83770d060eb400b82928c871f0c1c786fb0e02305c1ff8c0908de1bf460d85ff0af61bfc60c86f106fa0ddc3218061083a1f943f487170e36209442a864906b2093412886d317922ef432f866317d229be0d7829c8c871bec1ff8c090c8600b42e583830702035c8fb8a6e8f87190c01685c70b960fc437d8701182e1bf460d83ff181217fc602838306fa341c09d84d31576047469780db0a0e0452382c0d900150ffe58b8c05250a379c20583ff0792301437d86ff0dfa171c2e086830cf609d432c865b1bd637646d0826f0f421c143e183971b620f5c6e2851309c230521ffcc05162e4a146f38643005a1bec4d889b30b96171c1c1837d073a493c2178d070276134c55d865b023a177469783ff24d94a1637d86ff18321bf460d85c70cbe19846088b87873a136258bc643005a301437d8701182e1bf460d85cb0b8e18049558bc9251a29bc942843500c201fc58b929918224a749528b86a53b190c01686fb0dfe30642e3838306fa14cc9544b878dfa)) (q (ReplayFast.packedGroup 6 0x1a7e37d86ff0e02316437e8c5b016603c418a857f0b8e0e0c1be8b86880702cc07886fd0df61c0462d83150afe1bfc62c85c707060df45e1813d080600b434f8c47170f2e1c2958195059e038c390c1291b8a05a234fc40317861c0437d872118aa158405985c70d3e134c38086fb146a28dc8f7469f8ac203c438086fb146a28dc2e385c107060df41b78003026e134c5d98acd01ea03dc1ff8c4d056a145434f85dd07b210041d444038e021bec3908c55016603c43cb8a35146e172c1c1838106fa0ddc1b780d7243a2a045668bb301ea03dc1ff8c4d056a1a7c2ee85f9080610041128c43014e06143d5809319b91c8638086fb0e4216245d9480586ee0dbc17b4721978604f41f986fd0df61c0462d83150afe1bfc62c86f106fa0ddc2ac88050e42213494c86ce97871c0437d8bb31786351c62a4bc3816603c437d87010b8e0e0c1be8b8717861bec38085c101662ecc07b8c4d19ce311c24d856699cf038c6734c2f816603c48fb4bc38df61c046178bb2970f04dc56647fba5221aba3dbc49b09a502d61bb8381043e1c0437e81850c4a1eac93f40b38dfa1bec3808c5b062a15fc37f8c590de20df41bb80b30e2e213c05a87b70bfa363c3698bfb0cbe0a723dbc0b50f2e1c0437d838106fa0ddc1b7822917ba1edc3fd820719511fee3db86fb0e021e5c1bb8381016a08a41058bdc8f6f1bec38080b501661c5c42786fd18b60c542bf86ff18b21bc46c786d317f6197c69340b5816a49e438086fb0dfa316c37f8c59062a02cc38b884f0afe1bc405a85fd0da61984623865f0f6e171c5c340b58f6e02d400780b30e2e1fec37e86fb0e02316c2bf8797146a1bfc62c85cb07020ddc5e18435071e0e7462386610a56131c0718acd00aa08940dc4bc3830a48ac0c2879707020ddc5e18cbca4571e5c38086fb07020ddc034822517b9328e3a9871d108a1aca5e1c2250f551ede05a81eb13e902d605987170ebe1bf437d870118b615fc0ca87970dfe31642e583830702035c540922b0cbe198c5fd8bc31b42018c5ee81af13ea1bec38080b30e2e1edc05a8c4697871c0437d87b7188e172c1c083830f2e035c54087e50dfa316c2bf85c706fa328c09d84d9159a0e3c1ce818500ca11c45e1841ca4571c0437d80b30e2e1edc623884f0ebe1bf462d83150afe1bc436985fd245602d46514bc38f5631b40d780351785328e37d870107060df42e3813b159a03845fd85cb07021e5c06b8a81186627d465181af00c62f72915c6fb0e02172c1c083830f2e035c54086fd18b615fc0ca8da100ca0a3421a839d18661bec38085cb07020e0c3cb80d71502171c1be813b18e600dc56647b78df61c042e5838107061e5c06b8a81109e1fec3af86fd18b60c542bf81950dfe316437886610a561b4c2fe87b71b42131c032838f086a0a323dbc7010df6171c1c1837d01c61eda651c6fb0e02172c1c083830f2e035c54085c706fa31b401b87b782762b3205ac6fb0e02172c1c083830f2e035c54080b5073a06140328cc4816b1bec38085cb07020e0c3cb80d7150202cc38b884f0dfa316c2bf86ff18b21bc42e383f10bde02d4031806517ba0a340d7843517f617f46c740b58b8e0e0c1be8ca30276134c26c80db0a0e2f4c08a40b38dfa1bec3808c5b062a06543cb86ff18b21bc42e585c707060e043a6883d01662fec05a8acd0a660b3c0938125005a038c06b8c47150200d401b8bc318661edc0d181af17ba018c953824b071e0e740c2847124551ede378837d06ee4a8205ac5c707060df409b87970df61bfc38085cb07060e0405a8a8101ae013c02885f4816b1bec37f870118b202d46269239059a1edc5e152398df61c040598bfb016a313437d87010de220f437f8c590a4a171c1c1837d06ee04ec91c800f25430a7432f86b2a4730df437d86ff0e0231642928a35146e1bc41bb800b24720a5c32f86ae8f6f0e0c1be85c702761bec37f870118b2149440786fd18b615fc0ca86f100aa30cc23a85bb0b1e2eca05ac6fb0e021edc37e8c5b062a065437f8c590de2043c5d983ff05860cdc1b286fb0e0202cc5fd86ff0b8e0e0c1be813b016a4a84540804f0be94a863cb87010df6093c1258bc3243e2f7205ac7010df6014402a8a81049e2f0a059c7b70ed21d3437e86fb0e02316c18a81950f2e1bfc62c86f10b960e0c1c082c91b922b3495085a50a4a31348fb810f17660ffc19b8365031e02340698a81016a1c0437d83530166063c5d940b58df61c0437f8c59254214bc6198525189a16943a68dc9159a0b243db87690dfa316c18a81950f2e1bc4651810f17660ffc19b8365031e093c05a8bc300aa31b2950c6fb0e021bfc62c82c90dfa316c331883d24871bc435952398df61bfc3808c59021a042c626868d07fd372616481950a6603840924da5832e15fc0708da09a8f05046a7478790561e1a61ec197187934a637f86fb2485348e37f86fd099a196c33d4be586ca049c3dc874f90821d3a5e4cda51b912c363dc83648f2f1c0437d8bb30df61c043cb8d23146e28d40058d47159a2c3432f86ff18b20b3c29986f117921c5c41e86b297931bf437d870118b60ddc3cb8d23146e28d400580d9070605cc5a583150afe351c56680db032e01842e0875f02d605042b38c54961b1bf437d870118b61bfc62c85c707060df41bb80db01b2) (ReplayFast.packedGroup 6 0xe8c1ce8c4107fe05dc06b8b4f1506372401a806517fa2f1490f840287ff02cc23786fd0df628f451f86f1070617041bb80610e0a05cc5a7857d0b76106c1f9856518ae15442a98d4287471bf437d8a3f0c860e7c378865f07060df42e3813b15a61bfc62e824d01e22d241bb8c4b075a038c5a7817301b20e8a1cfc39f07421f0a126c6430dfa1bec37f8c5d0cbe0e0c1be85c702762b4c16786f10a661acc41f8841104e1a0c1eb928b07fe0efc62280b308d20a2c37e86fb0de20df41bb8293035e2f84126864687ff1bec37e838306fa171c09d8ad30dfe0ffa341c6430dfa1bec1c1837d0b8e04ec56985cb07e2348c341469f8dfe1bec35146838b8e170428a86ff0df60ffe14686590d450a3637e86fb06fa0dbc1464313859a0b3c5e2805515a50a3615a871d183506d62bf8da116521b4a05ac1b5016a0e2438086fd0df6172c1c1838106ee05dc18980d90d0606143128403051a035c34f83ff00151a7e37d828d0022011434f850702251a0e1d1871688071c0437e840303090e8e37f86fd06fa0ddc1ff800b0746005c149868287ff0df41bb81a1052629fa189c31317a60ffa3afc38900220f641d4469f8f56376468386fb0b8e134c6d884bb167a01a45ea4313836a0a7c69483131a461c5c0c287ab0dfa1c0434f87178b9610c421a85f90ebd1a7e3128bf486270a7c694838306fa171c09b837702ee06d432f80b30dfe1bec2e0851706261c743b286010e2e2d3434f8b408ecb1bfc37d8bdf17ae1a7e346869e8e2f0a7c69485c70b82145c32f81b506ee0e0c0bb837d026e0c4c38e8197016a04f41c487010dfe1bf437d86f10e2e2cd462780e301f6312469784d313ea189238ec6fd0df62b1c34f8c508e2f1bc4566431381661bfc37e86fb0de22ab45468ad115a62b2451b83130afe0b0c30085250ff61b4a0dac0b50cbe0e2437f86fd0df61bc42e385c107060e041be8377044a087c2fe81a102ee06d400580d901ba2e6c09b8b4b151a2b44569857f062a1b4c4278717107a1c741ff8d290586145c5648a370a4a1aba38ec6fb07060df41c480b506ee0e0410f85c7034206d400580d9026e05dc5cd8b4b151a065437e8ad30afe0c5409e82250bfa197c37886d310ae1c743b2816b01ba172c1b782b5149e196401685dd01ae184c522806503092e6e05a838906ee0e0410f81a1036a002c06e80d90dfe1bf41be836f1a3a34b45cd8d1d053e34a48ed8d1a9697046c1bb8381043e0e2405a81a1036a002c06c80dd16960e0c0bb82250bfa197c37f86fd0df61bc42e385c1023a293c1ff8d2901f6145c6288c4f159a2d02527c3770702087c0da86ff0dfa171c1be836f056a196433e867b243e12cc2698a4f1912308463e4b4b8dfe1bf41be836f19ea338c6818b4b17370ffc15a8b878cb23084259867a96970a7c1538d291a212d260cb82cf0a66328c0924b358afe0c5436981691653215c57fc8170ec92b361678c16950319642ee4a4f87b2017251bc6ff0df62cd24fac39d078906d60da801705151a7e07d8d32816b49ec05a44e989d22d24594814515e113a634f8a36893f0e242ee40b586ee0e0c0ba83890dfe1bf437d85cb0b820e044fa85690ace1e5c32d89cd016a19f433d849f0016003c0da8a4f01ae13a2527c5cb08021d7c6918434816b0ddc1c0821f01661bf437d8c31179e180405a927f08021d7a4fac79706ee0e0c0ba89f5149e353a534c39d0869293e37d8a37985a05045cd49f58df62ca43cbcd4f05e636a238fc71f0ee11d7e38086fd0c3d13a638086fd030a18943d584e88d3f050c09f8bb089d31bec1c08377197a0894146c28d149e01a4534428d80ca019c57f40b38e021bec1c183770f2e02cc0bb8b4a81730f6402c40b38f2e1bec38085cb07060e041be837706de02cc078828d01ae48745408acd017206140328c6d023a3272201c6250f5632f205cc6fb0dfe1c0462c838106de0ddc1be80b301e20a3490e8acd0b960e0c3cb80d71502100c37e8c5b017213a43308663188e2fec6768c3313ea00dc636806314de2f72274c5cb0f2e100c21985fd0df61bfc3808c5907020dbc1bb837d016603c4146921d159a0b3c29986fd18b61bc494940b98b961e5c2018431086617f437d86ff0e0231641c0836f06ee0df405980f1051a487456682cf0a660e0c06b8a810dfa316c18a857f032a1bc42e385c10cbe348c369884f0e2e203c41e86af0d0a145c62684e509d232ec64480b90b750a3620180b301e21bf437d870118b60c542bf8797146e1bfc62c86f10b96171c2e0802d0d3e311c6178acd0a660b3c5d9865f0ebe0a346768433086217f426686d3109e1c5c41e86af0d0a145c62684e509d60f146e0475f832a1bf437d870118b615fc18a8b870ebe05ac3cb838106ee01a45ee82250df61c0437e8c5b0afe0c546178acd0dfe316429982cf1766197c05980f10de20df41b785fd0da6213c38b883d0d5e1a1415a83ff054e0aa46ba4bb38dfa1bec3808c5b0afe0c540168b87185e2b3437f8c590a660b3c39080e117f60df41bb82968ebf1bec380802d185e2b3437e8c5b0afe0c545c386ff18b214cc167872101c22fec1be837719961d7c38b883d0df61c046178acd0dfe316429982cf24851c860ca8720970f100c38086fb0b822e1a34fc4030df61c042e0869f170f04f45d981412539))) (q (q (ReplayFast.packedGroup 6 0x89239dc3150da11ce6632874a8e3b00443cd4717821e0b5403c46f18b7e10ca34fc5370b3a11ec2e746258bee18fa2a9c5e50bce016a20ec39108da1072250c5bb1b26063a24ec18b0aae35943b843ff8a4e03dc09243a1833201942be816c87070654188806302d90a3614182891f4905ce16785330b761ce409240798a7604da026c3ff093a01e404686fd0df628f451f80b307060ddc026802d018a002c54183a10332094c23b80c1169e1ccc0b9814d029e217409e8c31176a315c3b383310b120632026c04d06fa0ddc37d86fd0b8e0a3426c8c4b0dfe317437886fb0dfa0e0c1be85c702762b4c026828d09b2312c24e8a3d147e0ddc6478d0d01c604745a78d310e0a05ca24ec28d001a004c2a943ff8dfa1bec93e8b4f07430a3402686fd0df6171c1be837709b2312c1d080e70c490e8637e86fb009a171c14684d918961bfc62e837d06ee1bc4686428d851a013437e86fb0dfe31741c185cb0b8e0e041be83770022005400b817701ae0a7409d8b4f15062ff456980e11a1a31cc332803718960e8461a428d8dfa1bec51e8a3f00160ffc02686fd0df61bfc62e83830b8e0df41bb86431a1a0fac09d8ad3051a1c5a1ffc6fd0df60e0c2e3837d0c860fac09d8ad3051a312c07183ff169d0a3602685c709aa128424e80db0d3e0a32045c7010dfe478203cc08b00f2190c1f183d70aa7013437e86fb0706171c1be8377053a04ec2a984d917fa2b4c68680e51895100e16681e0811701e437e86fb0dfe1c041c185cb0702022c54180d507c617b2045c07901160f8c045800f015e0c4e0f5805a811701e402686fd0df61bfc62e85c706fa0ddc045806100260c4c61a84031a1a0f5c26c871798961bc633286248beb19748dd44038dfa1bec0308313186a0e0c1be85c702762b4c03c804d07fe2d3c0718c4b07ae1362189c6fb0dfa0e0c1be85c702762b4c02686ff18ba02cc01b86f1191e17d4639408b8df61bf41c1837d0b8e04ec56981a3009a0ddc0bb808b169e038c0708c4b17fa1364189806317c206bc9454313871e1bf437d86ff18ba02cc1be836f18da1bc401a8c35178a0e74910840280f3013437e86fb0706172c2e3838106fa0ddc18980d5150601e409d817715a62d3c04580e10c4b0a5c5fe408b993a31cc0588cc880f7109404140798dfa1bec03c8b4f00c2172c1c083830626035454186ff18ba02cc2e3837d02762b4c03d8625071e1bc461a8717006a2f140458cfd0bc633c238bc3130df61bf42e58381070603545418079169e18942e380b30dfe3174030837d02762b4c1c786f1186a01ec3808c73011617ba378c53308ee094c0cc803701860f4c39e86838f821f62312c6fb0dfa0e0c1be85c702762b4c02685cb07e2136461a8c4b006e038c639407b809a1bf437d85cb0b8e005400983f10aa62f2461a40798dfa1bec51e8a3f0d06002c00a807b00f218945f046838dfa1bec3418c350b960e041c1831301aa2a0c001804d0dfa1bec51e8a3f0706171c2e0837d06ee04ec0b98ad30e0a03740a7803709aa145462b8c891896124462846838626171c2e583f1002a0ffc37d86fd070628f451f837d06ee0dbc09d817315a61c146718bb501ea0ac460d43ff809a1bf437d8a3d147e0e0c2e3837d06ee04ec0b98ad3001603749268297189603945fe408b809a1bf437d837d06ee2d3c07180e118962ff41ce829d035e022a189c6fd0df61bfc62e86430626190c34183eb07fe1bec37e871d105220ac42186ff18ba1bc438b8bc500aa07ac56985330aa61aca38ec0b30de2191a38bc1d52515189637d86fd18820134059870103fa180c3128de71b6217d468345b181c615e461e43ff805a013437e86fb0dfe317405983830b96171c1c085b10b5a11dc2378a831882034c029805100ee01d40308bc515a62f845a782cd062230f407183fe8d0702cc37e86fb04a2094c5e28053150517d602686fd0df6171c1c784bf07fd154e02686fd0df61bfc62e85c706fa0ddc14e84d917fa199462543ff89b2312a1d1c82d049b205c39d40b584a611dc05f404d8cbe1bf437d86ff18ba1c04378838306ee02d40268643074605dc5a783ff15a60b3c29986b3107e210439b8827049a4a342f7424d832a00b405986fd0df61bc41c083771506015c1298477253607ac12680c287ff2fa405a43a3816a1bf437d83a317d22b4a1d1c061016a00b432f86fd0df61bfc62e80b30de2065c16785330d6620fc420873707464a5454143a38dfe02d4321870100a617ba026c0b5005a197c37e86fb0dfe317451e8a3f01661c04378838306ee000c008800d051605dc5a78195009a30d42fa84730a5e012c0238ad315060b3c12986b3107e210439b882701864a6c03185fd182a2f82026c6fd0df60ddc1c1800d02ee2d3c0ca800f005a197c37f8c5d01661bc41c0804d00922b4c54182cf0a66094c23b86b3107e210439b882701864a6c126c0630bfa08a45f040b58cbe1bf437d86ff18ba1bc41c185cb0b8e0df41bb813b15a6190c12680f116920e8c14583f1016a0ffc009829287ff1bec37e8ad3147a28fc1c185c706ee1c140b98b4f01c6312c26980db00150e8e37e86fb0dfe31741c1837d0b8e04ec5698533059e197c37886b3108a205c3a98197049a03c40938643107e2104408883d10a21f9451f85cb07020ddc1c78d23073e) (ReplayFast.packedGroup 6 0x46c491cc7a9176501be105806ea45707ac1f185f0a4430e4c90ec49524370f2426d83c4a417102c1d64d0d9a1a1f8a8fbc2f30f4933c61f58cf0a3df152c1fc87db237a0e6a8f0c40d0735477600d8bd58e1234b43ee8bd4a3b709cc8ecd1cd0e19474e2b6839aa3a3003402e51c785e609ca8e2c2d70d85379e6f38082a377111c1ed83c2a35f0a9c1394ca3886e328c1e142bb83f21e4413842b785760da415b4deb85e6474a6f3c325044112762c4849c9bb30f5c1d44dc98a9612bc2598dc198b60e6a6d8c0210e25368626683ac9b271e4c6c7c7cb0fc20e5c5eacbd507ed35d61528e2e9acb17c42f682e10d85351e00a83a89a8713342568003075934ce8de83969a6312543f987f10fba46f41fb8bd5072534be90584989a5b316c1cb4d2980361c32693c27504dd33d667a83f69a4712f424a4bfd8aaa2ff268ed20907f531b61538c6c9a371fd424a4d11878e0f1421b83c9238a0fda686c71503ed341e1eb83c29a07075c0d44cf599ea1f7a67ec70d096633d68f1849499e300449234ced8ede0d92673c4370159338e2a58a7e99bb0f5c1e24ccb85023e52664c015248e14d42e74cbd8a721b0a651c3c9185d2ab61fb840b155a0e9264ec2831f39323e1408f9299130e1c2ee4c7d97be3e52639d1bf07ed31b6141826e98bb179431c4c5ba37a000262cc2b318af0b540894c5580561c3a628c2070359313e11981f6989b005c8f287e10aaa0fe424b840b09660eb2625c1d50371312600c8712988f047400d8c45820e310e3a3870c988300643874c3b8e1e1e9c1374c398e261f8c1fb4c359832191a619c28504dd30c61948176907b20f494786ce985f10341cb4c2d881a12ec1cd4c219096306e1fd8c1789b610dc1e34c158aaa0f0c1e2843709b62ff61fd920910952d362aa8b4c97f70f0c3f984370fba0fea5fac01b0e1d2fa68f2877897c311741e14bdf85022f225eec4bd050a30125ebc22b03ed2f561e4843707852f4e25d8b4a979f006405887090e5601ba5e4c26f178b47440d64bc385e62b1a5dac7c71026182a5d9c2f304e207e413a81fd03792ec640a88628c0f1b1432086069737005c1d64b4f802e06f25a6d20b10952d2e24a8b49a3d20e6a5a0c3890e092cd620983f690a3155417983fb04e61ea43f1484b8aaa1262424c7e107f521063228c19101d1a0e2988682893b064c24e48398666497a0b9c19702e506d60ca81b490671bdc6f548318ae64772415c2d324a916c629685b09043065459a44c58dea13123aac52d0ea9206e37b8b4887ff065c1ff441d8aea107239dc6f50e75205e37b8d8e901706546d0480785a60ac2359c6f70d651ac637b86b082d706540b54169832a05a20b3c19502cd05b60ca816c8dc71bcc37146e18de61b8205dc199017502f60cc80bc8d5f1bdc35746cd8dea1b32061c199018502fe0cc80be8253065c0944125832e0492091c1970245049e0cb81268d9f1bd436746d38dea1b4a365c6f50d951b4637a86d08c8b1be432247d7902e201a3d9c8170fad1dbe40b876e8e271ecc38947a98f661ea23a4c7b30e911d163d987448eb7202c3ad474390161d0a396c80b0e591c9e40587268fdf20ac3f747e990561fa23cfc82b0f3d200642088008fa721043e947e590a21f9240cc82110651d6641087588e8320843a048139072206a395c8390e551c9642587249023212441845bb903216ea407c8130b75203640885ba8f7b203c2dd47bb901a16ea1b2c7bd06c91c0e3dd836480031c0c00047138e26000259ec38723b106260c981888317064c0c5418d832606320c3c193030d03060cc80c0831f064c0c7464988e619223b8c5990ee11d9637e87648f371bf43cd47d9833e1f6203dc01500f501e60ce80788757005c1d5439f870e0e7a05ac19901692ca637c929a95a714f49274ad1890233b2566c2d92435035e0cf80d681a3067c06840d5833e03521d4c3870751034e0cf80d282e3066c0b84175833605d2202c38b08090e9e1c383a6875b0e1c1d644ad871a12b2255c38d095512a61c684a895931be48d743a5870e0e921e2c38907890f0e1c483c2895f0e3425744b1871a12c2204c38b081104ee0ce813a826b067409a4137833a04da203c38b080d1b0e37f86c2837306840dc41b7834206da0dec1a103791bbe37d86ee8dbb1bf436e46db8dfa1b6a36cc6fd0db11b5e37e86d68f57067c3d5471d870e1c7238bc19d0e2d1ee60ef83650f721e164208784958f09cc3c881f88f7f0d942dd923d0f7d2ab625984948f6b1ed41b247c186ca1f043df47a584e607ec3c8c7910f492a3622e83c6950703140424a7f81b2056a533c0db05691c363868000949f178c6e9409f8162027a522c00d0e091c1e3838000946f28dc6cb48038fde20ac4014a3f89b60a7c3544a3d8b8215a406e8562946f36a41518d3690bb134c33d47ad90ba346c3d682a71ae927d606c811880a7014c053485d8f5a0a941548d1c909f2f2c57c806514cd20fe66284131bdd20a6049809516e91cbe61d8c390c022f42050c1790042028400091c70e5d1d560ca80e3059604a2341c12907a21a0c3aa47fb864a05da324c6f904a219223ecc25f01a51f0e2cf85128f57122c13380d48f370ca436e477188f2492a3b3c4810b9d191e37c86468ecb19e436d47538dfa0b7433a86c282ef066c0bb473d84be)) (q (ReplayFast.packedGroup 6 0xb8c09d47998a6e151408a47978a8e04da3b3c00d02ed1cbe28883c68e03371409246ff86461b7237ec42d1a8d1bee32585ed0cea187a354c64b0c861a7e1a586368c87192c31d45f58c961882026c04d1991173e02687668b97013434f43d5809a0f521c2c04d24ad0bfe02685ce85fb01341c2429b85fa0d9c17f429985360dc414c45c798b60e622e0c07700b50e7e9758bae87030504593437d97d2125a0c2c7a904e1022e3cc8398809b022c6e9804d0bf64b42045c5e31b2d01360458dbd18f2365c0c2804d1a6e375c52787010dfe1bec2f785ed07c6075464a8c2f003a1f143bf85e11bee1aa45d1829f0ba249fc0e94377841607da145c595067e4972026c28b009a03c40c28a4f0b8e0df493c920f192a0ddc08e8d1486ef1c0437f86fd159617fc567436f867e1b8a145c08b0c860f246de8a4f07c6325400d8d2c816734a43a38102809b02cc02680f1187e172c2e385c106fa0dbc14585f506ee10bc1cf86590a2e0ad46fb8d8507010e7e37f86fd0b8e21721bbca4f0dfe1bf42e385c106fa0ddc00b839f05260f1433e86590a2d17d61458c3f0dfa172c2e3837d06ee37cc6f2808b085e13446de8d85097230dc331829717e50e06344868b180d0a2e52785f518a60132059c04d01e20a2c41f86ff0df61eb44028a3d02ae353c3cb8de5155602cc51f8de50f5a28f46eb8a4f0166136c1e3843710a236a2059cdd70aaa061452785cb070212645fe8b4d0fe610dc20592792362020c39780d5016607da555cde51bae293c2e385c10a2e37dc1e38689086e2ff23cbc805149e17d46fb868b0f2d1eb63d68bda8f2f293c2fa81850e021bf41be836f01ba1e5c15a8da9180630043008ac69553216c3714a3796622e7c09f8c1e907f03c41458c3f0b9610cc51b8a3d100a055c41f4a378f5a32aa41fccc5187e375c41f85c10ad2353c2e58433030a0e041bb836f044a0bec5e8820b0ebe05145e5475f95ae2da40a18b5e85170ddc9308bf9030a0a2c300860503fa03c43d680dd1bca34542e3837d026e49f45278dd70e021d7c03a8ba118262b123afca4f187e172c5ec8084851703c45fc87ad1b5203746f28d1524fa293c554807f146e2aac3d3826f04ea198c6f9828b170e1d7c6fb84e525b92aae0c28a4f1bae1f2c5fa8c950ebe30b46de4a3781e228da554cbf90b8e0df407887ad026e345455580dd1bca293c61f85cb17b22aa2555c185149e1c042ff927918122aaa554c185149e375c5b18aa9182703cc08e925f192a1d7c6de4bf9809a2fe45edca4f07121bf45ed4bf98dfa171c1be837701ba34546f28da918262e1c6f9829709aa0a1425e8bf89827379407886fd0b8e17041be836f0a2e37dc15a84e50d16304a5edc00b17b606848ea894e9bdf031402c4cab949e0e2461f86fd00162f6c0d0894f011232aa045c08b149d314e3438df68f5b061452783890e021bfc37d837d06de002c5ed85d905621a943d689370c0226aa5edca4f071230fc5ed800a9813047464a4bdb83423022026ca4f0b9630fc0c2804d17b3022c2174185987e37ba026c04d03092f4638086fd0e5e2f445ed85ff17b11cbe0fe87010dfa314c39752f7859e14cc35888438c8e306442152f5802e06e25c3c6ff0dfa2e1a938c01b24e1293e5278d96a5e708ac68652f1854609ba977c7cb07311aa637f86fb0d514bb60ea85eea5d730ac09f8b46a5d3141c2584d85987e36146f7472f8e021bf43974a83801a2a0a973c555092d4b9691d880ca5c7473413740b3845602b2026c0b30bfe0132970cb91170603ec54b52df884a101296dc221010149fe1158638a4f3102c3af8d84a3ab30fc1c0837d06ee0dbc6f782071add470e3429200995749fc103820b195536b60bb81529b0b375c2068dbc9afb0654188806923a9320e1228c829aa7470c1fb4c83831a030438d876c987f30fc63cc3c90c8530fe61f822b0e021bfc37e8d53011617b41f585f70c3e07f463c8c831b0a07dc00e91f098f3178c63c81f7003e47c26aec2890355354e38086ff0dfa172c2e385ef0bda075496d83f103d617dc93c861f081607f46be92851aa6178c6ae4d7d9b5a178c6be52dd9a6e34546238c949a1b34341fb52db987e1c0437d838106de08f42fb845d0c6d4b6620583a4a5af17dc2ee52d5a37a0e62969d2c10c894b4638086fb089e18da967c1d503fa06a2966c40f17a54b2e0d085dc8e171c2c0fc52c9a51e1ef2963cb29074602d2424c8490f254b161fe85628d53144435452c3840a1dcc0d452c19832218295fc5f9084e101261fc7010df630fa95ec5f908094aee00b83a8a573015416f813aa56f0f242f852b5868e0b5415952b3815a029c958c25901ad4abe00e8e80a55b00740138e32a55706e40dd82bb83fa09d415d4d27853e349a954c40d07360fe4259854b095d4a9e8f881f8a54b057c038872b0e114a8e1548efc989707f4625526b871a49aa950c0b100dd32ee65d8cb90709490e8f881f69a63490c3e387dd07ee10dc69883c6a53b12e47ce529b800246f48f05299837606e413a81fd04de1e440fb52958a8204da949d23b0d654a4600e8712a44f489c371528d8fba0fe2945c4bb1f2949ee7ca925f98b630b20f4c1e924ab0a3c0dd524f890a1f62626cc4d249b1e4c3d38bb2a4970f24696524387260f241e28d3189b634c291ec7f30ff2) (q (ReplayFast.packedGroup 6 0x1edc5448a7319c215e42968111069e2c240cf8a5b033a290c0cd8a4b03220db43808a7d0b2a063c00c8a6d15660b2c0ec830d024a2cae3a78b0c96131da43b591ff0e9e05b41ab81248e031a84601434f869e0d44380816c9607067c52d819b1496055453b814119c92a261bd81b306ea0db41bf801319d6003463880bb154e33e454481d724312b0e2ca833f03192a260cf8a5b033a290c0798a88957b067c52d819d1486044c53a80f719c12a261ba837b06fe0db46758a6d833e066c0008d2d0ee6102c53681a885f70dd41b682fa8efb0c5436740bb9a2606cc55380bb033a2a640cd8a89001a004c001877d1582054c55e813f18ea34e4561801d1a752b0e559800101ce4b52560c37506da0bda559c0010ee6067c0cd8d2d035a102c536c1fd010d1df663f8d570efa29b4690801b00021c8c02181d71af129b60ce819b15120dec1ba81130f6e2b04073829315651df60ce8a9903362a240aa8ac3028234f205dc1b3001a004c55380030efa02ec63f802f023a348453682811b3129b60ce8111053e30ec6cc40bb8366004c006877d160629b40708b090366004c1bd83750176023c59540bb806a093c16580bb0e6e1e140e481de96570a4c5bd4b118d6a17ca536c1b30026003458180350efa0dec0cd837514da31ea584c19f03361c4c0008d2d0f9a1dcc2058399010e03940fe81ac96071df41bd819b06fe2eec95e4a6d85260a04584477d86f6066c1bf8c77006a4af463b803506f60dfc0708bb706f60dd414941b3954e0dec0cf819b06ea0dfc1b68cb319821df452d8adf24de2d5464d80e117762dec0d98ca88efb326c0018cc10efa03cc64f819b033e2c0c5258caf033a044414f8a6d04e61e9c3e58aa71966038c1cc4b038efa067c0478c99014e32b42f1845d196d29b6001819d19821df40798c9f02262a9c659819b05ce2f040a98ca5028a2cb464d87b7195a2cac2f184bb196e141c65c477d833e066c3be8a6d14952bd697787a68efb326c6608aa719660dec1ba837f06da2c0c9378cad14da2c4457a829f18d6074c007877d195246f43b9839901ca06aa937c19f033a075401a805f18d533060cd819d14da2a225e0c00303360b9c09f815319492eee07180e1011529b65368c9a9607067c6604a6d833e0674581805f18d632b45538cb30b920dec1b6926f14da2eec5e082b90be61ad49684bc197762f04581819f033a017c6358cad154e49bc5368cb300060dec1b681130f6e2b0425d8cb910ba0aca3dbc5c90f6d2f060ce8a990006066c0aa8ac3028232925ddcb03033e067402f8c6b195a2a9c9378a6d00061724071811d193e044c5dd80351782178c2698507196d2eee2e4837b033e0db453984d3156f14241594a6d833e06745dd8ab7006a29b2937c003033a49ba968c4d9197e12fc5604b03995a000c0ce8c9b160649be14f8111193e0a8c6574bf18d4a189c2f64b0383aa067c0ce8b0314862a645f88cc1845602440528c9897e32a9c659837b06ea0dfc1b68bf118d6003c654926f03a6178c0138cb70bc2327c1e28511198149be3c1877d0f961dcc1cc80e703552fc600e804324de074a581c1d5154e32cc00185c906f60dd41bf836d033a038c070808b1952003c0d98c6b17e204742698c9f0226141c2f18cb695eb00b45538cb306f6067c0cd837f033a292c544802f006a2bd4581822b16220a7c0f88cad0366074c64d8b090f0603949774b11833a066c5448adf0006044458880f5193d2c0e0cd8adf033e2c0c5254aa786f6067c0cd837f033a005c008801518d62a9c5258a89006a4af60f88af4960702949688b02954f004400a8c6b257a075455352bd8022005464d801706f60dd41bf92bd01c20a4c5dbc1f1176d4b460488c98a57b005400b92bca52f1c943834aa7802a005c5539297257b326c1b6837f06f60dd4654819d052632bc1408ab2a52f326c1bd819f06ea038401a829314d52a9e64d837b06ea067455380e105262eda6a3c47f1a8d00ce3a187cb0e1e03b40198398a4ff004c10d81bca4fb03646d6422787c60f0a111c22306e6089a93cc025087230e292bc2d10375482602e80570a6e122417f51e984a611dc323451d859e14cc09392970181146628e85bd0a3147561c683890716167423085c50a2537de1c683890a6e144a6f9c389071611ec2304de588e215d44064219859e1aba10bc53d0a6a0f12109c21904260bf2108c211042e0bf26ebc4951ba747a41cc4dc588a210126dec5fb1b53115c2024d9789c612526c2c7450f99353e24480d49a8f096405180d29a6f0d243774d15802e0eb420392bb0a7a166423d82fe99930f0c1e38c018b2e3002662c40f072d32ae96486ce992b003c0f381b898f3003c0f381ba98b706e418f81ba98a7144408a4c3f862e06f2609c3210111302608e8042980f16642ce84b09807166c3774c018a6e173a5fec3fb241212625fcc31b02a249825f9c437015e02a25edc25d06320bf25ecc4bf07312f4669d815f19dd2e8e1cd91e9092d2e861e4805e973f0bdc0a94b87833e02923b2c017064618543b283ac96bf187c5a6c3230db52b3e2ce82fe959710341fb4ac5818a0034555ca830106293e1929260947f18dc0518638947b1a648e2485d81b6142432e84ac907f4a3c36848058b3e0d2435086ee8fe7108c95e47c5864e186c36e47ad8a8e) (ReplayFast.packedGroup 6 0x67455f819b16422e4c0c8865f0cee19d461292eb0af214b465544c386a21d4436384c3033a2afc0cd8b21033e29c45c9819106ea0dfc1b29249161a09346db85a5251e1e1460e85b3177e00d43aa8c25098e1b6497585e50afe1cec0f08c27034611dc30080c3179a018411445b386a21d4436384c30b651d465c9819b067e0cdc274863317fd1b1e0cd835116422e4c1ba830d062a2fbc57f92ea8b67067455f819b1642067c538819106ca16942f58c1c8b4b36dc12685311821131e32f867325d615fc36744c3833e29c41278253177e179c6134351833e06440cd8aa30d8e04fc1838a6306a216942d985ab0a5a149c2988533174e2ea45ce8bad09861a7427484c70ea21f04127825316b617a45d54751859617ac5ad44c78b920dec432885924021a14361865f0ce6131a34ec5c306da1a5437744c383360cb41998b85070718cc27443518d8e04fc0cf8a63060e2a8c1bd819103360dd41a88b5b006a093c165838309d2130c5d586f908ee1a741968b850c662eb43a8929f0186038439b8b8124761e1435984030cbe2aea3a8c2cb049e00d40cd837506fe0184031815f0ebe04a4114875103461e1c201469d8596093c01a83651656093452544c3833e298c0c8862b0c5a2e940558b7508d620a41978c6125a10e0e55182cb033e04fc531824f006a0c1c0c886f306662cac3e0836502be219412680c30b4e1b8a1a8c6c7027e067c5318aa30322066c1ba84c307060d4416082cf058e2e145d68b810bce2eac23b863309d21a743428699175216349008863102a4b6c57fc6750db11a7609f819f14c60c1c2e48753238a4b6c5d7865f0d9e2bfc42a46338b860db434b86ee87071b1c09f819b07060cbc196833316ea2e1427486330d3a0dec1b682b28d3b241c484869d0bb92bfe60c91e887071b1c09f84c3033e298c0c8819b06ea0e0c122825316ea2eac2f4862f0c5a2e745d284e908ea164436e86e325b62ec21c1c6c7027e130c0cf8a63060e2a8c0c88b0d06ca1d3c1268c11173a0e0c2f58bac898f1b3c5d743838d8e04fc1c18b811546067c531819109860c1c586874f06ca09346088b9d0bd22eac57f87c10ffa21641ba8cc70db2197c33c8ba70af20e821c1c1910d8e04fc2618307161a1d3c55180e1070604a21d0c0e302520e84263802f1a59331e3638307027e066c96d8baf0e761b3c33186010cbe2e04566875e982300dc23a8b478252292e0af80c289871be437b8bab0bce2eb21c1c6c7027e0dd41c186f50dba2eba1c1c6c7027e2a8c0cf8a63005e1c4c3e687f9006e2e7407083070322066c3e08b0d06ca1ff43a78aff024a0e8451b8383174e0e5424cc39d1b750e0e1d0819f0b9a15e41c1816d00c22f3c21a8433198e0e3c52584c319f6138c24c4b2b806a093c59581288d8f066c36386e1168d2d1634392008dc30dd436e46c783362ba41988aa3061230445a282cf0a66066c2e1836d1bda1b8437784e903362ba42ca86f5033e29340c893031686094c23b87c10f7e211c36386b2a607066c57485950dea067c52681910dc6217c431886524761f0435982450d8e2c1440a862f08d62cda370c6f50336067c52681910d0a1ac441d884710b61f041228253160a2d0c31686e109d130466088aa2a3eb19dc59c4c119bda066c0cf8a4d26062d0c2ff8601146e2bec6088c93006e00d459685eb15ed30460cf85cd033a30442f583eb23ea015a608c19f06ea0dfc0ce805f00b207ac60853038336067c526819d0bce179457b930180be00d464952ff822e03d469a52fd833e29641298b94a5f7066c5cb814116490e060cd8380a5f3066c0ce8a8702822a5a977c0b502be049296ecb45027e2eb296dc13f0afe2eba551c19b033a2a8c09f8a8aa5ab1bdc167853325ca1ac2968c0c10e361c0a95ec0f5058233b40c7438187022e62860c37f06ea066c0cf92da9f030f0c1e383c909b6375a639cf811f1612ec8604c2d881a31cc6164f81897212f47c0521987c630528f5c205035147460ca81990326291c0288ade9b23165c28a4d79832a06640354d3b81a6474406a4d3980fe05da267c4cf05fd348621184069a33081c0fc4ceb80561c4a670c3c508f60f1a666d1eb0359330618f829299730c9c12a821e995b101c23c84088ecb086c93f842d0c421d943114ca9871a196c9654c9b81de050c1384c7f8fc60fea635c223127d318e0018154978b19ec16e8680978313249234bbb8976125a5dbc505078d2c262fd840887570e1c1d54b03840a475c0d68abd8e821dda559c7f30b32101a553c19f03360dd42e6837f085e021c53e82209513000c0414a7d833e066c009808294f713948ef4a799b9629de2f08d8094eb178c2ef8d9094e7138c15191de94db067c0534a6b833e292e22880a6948733642b08ccc8f6f0f2402c476183ae4a123aec5e31a751c061bd837506fe0db465d856119490d3e14081d9978a09c205dc3cb017506ce35a867c82d305a40c58c650eb902ee2e4819f033606740018aa70366004c05d8a4b1486296c0ec80e301c229cc53584d90cee19e432f8a7914f60b3c29983150afe0d3c3db8a77028205ac9498760869f067c52d819d1486066c525811314ea03dc68c8d21177607542f941d9833e02ec0ce8a430336292c0d9800d00262a9c001837b06ea0dfc1b68c7118c633e46758abd1606))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4458346cb83362b7419f8589070215c45ce86ca973302ac32f86ff0bfa066c0a181451182230c5c284e90b0e0ccc5cc8aef06121b345cecaa910992e660ce819b150a19cc33a8ae515b62e460728d129687066c5a1813f17552e3601a82cb0186058c3e04b858b860db43778b838bee2a02595c6ff165630a21cfc6ff03360e7a5bac33324012d6e39f8000968f04fc5854b2b83364b72587c6ff03362ffc5c18141161d2c9e15289948e230a0c38884949603192c2f64aff87ae1bf255dc5f70c9618e2551c65d0a0a12c2536c25308ee47ec41e4a698c9602aa525c4571611218622b840890831dbc4319200907b094c322482984a611dc420480b8bf2109c20347bd87164b2a3bec5cd07160e1c21746ff8336055c6a546e18bf6101a363c19f033a07ac02b45b388ae29b22acc5710ab1131e0f581b888071ad42f6428b8d6a17ba114c2331a190496167853324c902ae0cd81571a96067c0cd8125015605140a18a4704522bac12984770516100c27483330b65100e145819b024a02ac0a2819f0286291c1148aeb08ee1be40c8837506a247a441688150ae21b7457743518336067454285270a662b9c34e8aec8517066c09280ab02860514145830906062bbc37f8ada851702ac09281450286066c2c384e90b0a2b8c31a8ad9065e0674542858315ce1a7457682cf033e291c1148aeb08ee094c0c891fc845304940558143028a066c11485870b0a13a43158ae284530494055814502860a2c114819b0dc22bbc18485710dea067c523819d150a064440a880d10ae1e243e986cf06a22b7c01b83d3071e100c57685e700be324a201c65f0336172433084d915c90d4632f819b0dc22bbc0cf8a47033a2a141bd83750bca17a45768ad50cc600d4127840315762b6a145c19d03362a14298853315be17945764229815604940a2814303361b8457783090dea067c523819d150a06442d3846b08ea2b8c56f862b0c5e17942748ad915da0ccc12282cf244d02ae092819f0322066c1ba92f901562b7452c8c6905164bec16782290b4e11dc2358b95171a18ac31786dd09d22db41c0833d048a0c549134229824a4be414592fb0a660b3c634819b01562b742b9819f14b206441a884e90b0e20542dd88630e324a0411486e306a630443648b89006a17a45a9435198d2049497c828b25f614cc0cd80ab15ba15cc0c884c70b764a0438c8815108a0b3c0cf8a5906a22e343be862d0dc22db43598381048a02543308c11017e2e3c3638b888efb02ac634812525f20a2c97d853303362b742b98191098e20544168b9525fa191a364d2810e322d1a263c0ab024a16145c683518c5608a605592fd172a049497c828b25f614cc167819b15ba15cc0cf8a590dc247a41c0882d104a0c54126928f02c21cec32f86610cc617fc3008b8f16f22e2c114875e851731a405581250336131c1a8828b0b06161c5c8869d09d10d46055812525f214b42988b8f17121b1c2f292fd172a131c0cf8a590bd62d4c01a80c3049a0d42363c19f14b2066c56e85cd00c201945348b8a898f067c52c83a188ee11d45ca85e517110a2e092819b01562b742b9819f14b24be40c888150f7a16ec42b878923fe48cc38c928105162e542f385e516a62e2412782cb18210a2e092819b01562b742b9819f14b24be41ba85cd0c82094c145865f0db20e0439d85ff0c022e2c3af83a1171e08a45bc82c71b4a30440308a69171108a60cf8a5906f60dd41148061018600d414e81af16a508a61ba85cd06fe08a421a81af073a17c21d0c19f14b2066c56e837506fe038c333880b16f2018411481a3035e2d4c01a82cb03c10a2e0cf8a5903362b741ba877d17321b643398675171e2de4163830d18220e82055c19f033604940a08a49098e2c8c23b8253015613a414585890b671b8c61a8860898f066c05584e90de60a2c0cf8125028229242c492f9033a1b84371838110be218c43285711bda48ec26392fb0bce17949808af2898f067c0cd8a4903220b3c29986b3102a1b2423587c1163a09143178b008157067c0cd8125028229242638b230c5a18ac58080ab0122337a263c19b024a050497c819d098e4bec319869d25fe2c3a263c19f03360504524847704a61be42c492f9032214cc263819b06ea15c436e8b26898f20541a8c82d0c8d0a2e0cf819b024a050452492f906a60cfc0bf817b06760cdc2748b01161e18b43198b2325f611dc28e802f006a1c3c3c181d31b2904960cd835117260494613828b06df0cfc19d84e90c5a2f8a145c19b06a22c845c98125184e1b8497583150afe067455f828b185214cc1678c69033e29c40c8836f09d21654371886310ca20543e0846b048a130e611862f17c50dbe0cf8a7117260644316862b17c6308c122859308d61efa0c1c59506dd058641e86b2824b06741a88abf051630a4634819b1642067c5388b9303220dd40b986dd25d502d60c1847704a61efc1b2816102ca09346db80b502f204920c1c253030505ce1298533059e0c540b98183830606040be8365049a36dc9774173862a15fc23b82530a660b3c3df85bb02fe05ec38c80b502be05ca145cc6906a2067455f819b1642067c5388b930b920dec0c883750d8e130c16582c1058e2efc5ff8bef0bce18cc61384e908ee165426386d90d8617ac9758685183a15fc298828a898f) (ReplayFast.packedGroup 6 0x14b436186731671069e29982cf17c905f60cd80b515d2067c526817316420cc40ce8a8b032200d401b8af7165a17ac59586f7059e05f20b6c19b016a2c8437f82ed033a066c05a8a8b02e6067c526816d006a2bdc01b8b2d0bd62cac16786f716422ba4198819102fb2c3491d819d033602d45458af7165a17ac59582cf0a660dd436d865f0d6505b60b9816d033602d45908ae90662067c52685c903220304126817d034e2cac0da8753161631a41818364834f066c0cf80b5149a05b4574819d15160dec1b6851d01e203d415a8b1482fb066c0cf80b5149a05b4060873310b609345908ae90662067454586ff0d0a069c595851d01ea03dc0be8b15167e480435084e8834f05cc0cd80b516422ba41988191036a31a41b28303034d06d60ce819b016a2a2c16381a782c62c2a0b9c16d033602d459086ff15d20cc40cf8a4d073e05cc2d1857b0aee28dc59c81a709d206d41b780c10e660d8442d91c286df06740cd8a8b033e293401b802f165a34b424c4361833602d4590839f06121bd45748331033a2a2c05585fd0b920dec0c88735049a4a3c1b286cd059e197c3618b2a836b02d40cd8ae9033e29340498b3701222c1437f81a709d205b459080ab0bfa18bc0c192d31685069e0cd80b515d2067c52681a7166e06d40488635160906d605a819b034e2cdc1cf81730aee2ce437f857b146e168c59083090dea05b45748331033a2a2c0cf8a4d03224af458a863316560b3c38183650e361dbc060818f005a00dc07b8b2d167e0efc56941a7833602d41cf81730aee2ce437f857b146e168c59083090dea05b45748331033a2a2c0cf8a4d0322024c95e8b150c662cac16787030e361fbc06080bf005a00dc0308b2d15a22b4c1f983af087505ce1cf819b016a2c8418486f502da2ba4198819d15161bfc05585fd0b920dec0c886d1109a215c42c885b0f820b0416782c7162a2cac585863309d2165490088150d0a14b48fa86c282db066c05a8b2115d20cc40ce8a8b033e293437f80ab0bfa06442db85ad08e211dc51b8b430c3218541cf8afd0da221643e082cb059e2bdc0b2c5e7165502d637f80b505e6369a0b1c3750cea1b6a05ac6ff01560dec0cf819103360db40ce89c513862e4c55f8a7102c6069c0da8b2b0dee14cc0b68b8509d20cfc2ca80b5184e17dc0b28c230c5e2f8c540824501224af41598b0e82cb064437f8b93033e29c40ce8abf036a2cac37b8533034e058c0cd80ab02da270c4e28b8509d20cfc05a8c270b2a0e742fe846b012605941258bcd0c2e0e7c2bf881510ae1b4a0b2c7030f7e1c6c0b280be82db067455f81b516561bdc0cf8a7117261bfc0c8837502da309c0b9876282db2e4c37f819b06de06d459586f7034e0e740b1819f14e202ac2fe8191033605b43e084c310b22f340318cbf010e18541cf857f0da505b60ce8abf036a2cac29986f7073a058c0cf8a7117261bfc05585fd0322066c1258245179a2f8c0b686190c5a0e7c60f84e90afe1b4c2388595259106d60d3839d02c6067c538819d157e1bfc05585fd03221d440da8c6714da309c2f385e5177e017c01a8c8c836b1bfc3a881a7073a058c0cf8a71033a2afc5c989c3138a02ac2fe819103362e1427486f314d2309c12980b50f8216ac2968859184a1b4c3398c2a834f0e740b1819f14e2067455f8b930dfe02ac2fe819103360d8416082cf058e2c3c5958bef0c6613a42ca81a70cea19dc1cf8c250afe14b407186d3036a215c0318065102a2f3451b84770c32309a0d3c19d157e0b3c59582cb177e0d741ba85e7184e1b6c0d3839e873b0dd432f839d0ec71b6c615439d971a2cac3308c250cc62fbc0ce8abf059e2b340cf8a710ec62f34031824b0cbe058c37f80ab0bfa17241bd8375053a13640d1839d041e30742d2879c971b067c5388763179a092c0d38c270dea058c0ce8abf0dfe06443a885e70bca2efc60e82cb0b4a0d92566c19f14e21d8c5e6824b034e309c031819d157e066c60f8087159a2cac2f385e524de2efa566c19f14e211c43b18bcd00c6092c32f85c906f60dd4331866117de309414e84d903460e3c91747638cbe067c538837b06ea05b41cf84c3049e094c5df8c270bce2cac3318a6f17dd130e0b6839f033e29c45c980ab034e309c30c8c1f08e201943b1871b017e024404984c28ec7067c53880ab02da0e7c0d38c270c32307c032819d157e0dec1ba87631b4a0a5c5f741a78afe1bd40b1819f14e2067455f8b930dfe02ac2fe8191033605cc23b8b2b0ea22ca4416882f183209343e08b8d05822efc58785eb0c66307427485310b2a203a0b6c163033e29c40ce8abf0156185c30d8c27183e01942be81a70ec605b456680e117dd2b361bd8375052d069e0cf8a7108ee094c05585fd183219120b1c6ff033e29c40ce8abf01560d641888163061a0c545e68bef1856185c6138ba7006a069c5df865f15992e9e0cf8a7108ee02ac2fe8ba5818609344168644834f2f34055861117de067c538819d157e270c4e28035005e2efc38781af0ef2069c2ee866f1ad12e76369847125912e660cd819f149a2c8437f80ab0496094c57d8617168519b60ce819b151619b43378b39161603946794b918dfe2e64365814125f219cc5c780e31a251b2e37f8b9925f202ac32f85fd033623344678b8509d21b2c3398675163e)) (q (ReplayFast.packedGroup 6 0x1bdc0c880f308e22054422816281e702d437f802f0282066c055811711ea23dc5c284e90b0e067c52c8573011e4be416785330dee17f45c580f302461864306875f0622018c61e80e116f216c42ee8671171d048e0cf8a5903222e5497e847702d903ce5c4819f14b214cc37b803502ca2d4a017c6ff016a4be40cf819b149203cc01b802f1632048c2b7856d163634b424c8b1e824702d437f819b15ba067c52492f90156045c46688cf170a13a419f85890cbe023c16785330dee06440918173108a211c40a87c108e211dc58d8b230c32185457e41738a66058e34382188247066c0cf8a490dfe02d497c80f3006e2c6401a8af304a617a459140f383361bfc0558117119a233c5c284e9016a2b742c4819f1492197c04792f9059e14cc37b85fd032203cc0918b2302c60d641258af90c32185c58d8b9d0701058e0cd819125f2067c5248add0b12048c591833f02c605ca091c25308ee05ca079c19b15ba1bfc0558117119a233c5c284e9067e02d40cf8a4925f2023c37b81910ae215bc2b6854f036a0e0458d8b1f1baa2c8c30d86790846094c57c8b071b760c2c1cd81a70f9a03cc3894117816a1bfc1ba81230ae2045a091c19f033602d437f8123028229240bd8b230b12023c97c85330dee02ac2fe8191105105ee0cd80b50dfe048c0a08589011e4be429986f7015606440da817b15e606042dd88150e32215c1438af9049e091458d4287836a066c2fe837b06ea185c1c0881714de2c1a127c19f033629241258067018600dc2f48b18848b06d42fe819b0c32185457e86d10701060605a86ff024605040cd819f1492023c97c82cf0dee02ac238846b16362c7430c8af90c56092c274833f02c505ee05586ff016a023c97c82cf0a661bdc0a0819b033e29240c892f90b1206d40c08471163618541c0861915fa00d412785fd02c61b440bd88530e9e049a0dac19b0ae215bc1c086151635060601a824f02e705cc2dd87190181058e0cf819b149217f40c885ad08e22c6c30c861515fa0e043e088590da1048e0cf8a590dfe02ac0cd816325fa092c122875f16da18645c584710c5a1bfc05a819b09d2161c56e8573011e4be429986f7015617f40c88375102a215c0914165833e29640c885e902c905fe01b847502db1b242dd4163816a066c56e8573033e296404786ff25f214cc37b80ab0bfa06440b1864b02cb20a45ca41638dfe02d405585a70bfa058c322864b1729058e0cd8add0ae617f41ba8825251e048e39d81178db60e02047c0b50dfe02ac2fe819f0322066c0ce808f028215cc0a18a59152e2e5c08b85eb0bce2e241d08b9525fa14c437c8b29105a169440a82c10b0e0e0c5874117816a1bfc047814102862e5c0ce8a97033e29642b980ab0bfa2d4c01a81170cbe2e441c083150da6214c3a78755171e19dc5bc80e11a25045e37f80b5011e050c0ce8141152e067c52c8035049e2e5c47b88f5015617f42e4837b03361b0c1d081230186018c032875f1716184c2ee86930d224b8408b8d348247067c52c85c90742067454b8035049e1cdc126874f0fa620b43aa8645171e2e542f28b890a6226ca047c0b50dfe02ac2fe819f033605b4365808f02c64be4524812302ca11dc23a8b230bca2c620b2c19f033629245798035049e05940604123833e066c5248af3006a093c1658add06f617f40c8837502f205fc3258b230df22ca4536882d105e36dc3c5812303c2068c143829d160d05f628883c482cb067c0cd8a4915e600d41278add0b1217240c8819d0e6e093438c87d3105a191459185e500be2c6462f853107a616ec1c7856d09b22c7a0b1c0b502ca1a1437f80ab033605140be8ad502c6192c5754163833a066c37f80b5028a2a140cf8a47006a093c16580ab0bfa064437c84771652208c416882f10b609343c580c1018607840ef80230e1a1c243a0872b02c60d445ba84e882c736dc1658815025215bc2b691d7034a01c2047c6ff016a05b405585fd02c617ac0c0819f0322066c97c8a4915ba2c8c58c85890df2094c23b8b290a6200dc416824d0f66205406083d30ade15b40478dc0830302d437f80ab0bfa067c0c8819b033a05145238a8515d62b7c37c825308ee2ca42988037105a306412687b301820f441e980250e261f340be880f0ade474a0bec0b50dfe066c2c3858309d21a74573416d83364bec0a28aec82cb02d42e4837b0d961b0a0b1c19b02c6179c5924163816a1bfc0cd81450bce2bb205ac6ff033e066c05a8b21149a058c127825315ee2d0c0b280b502c61bfc0cd8b21033e29341298b4302da093c57b835d15d20674545836d0a6605f409380f101ea201c58a417d816a058c5cc839f0336067c526824b15f602ac37f8b2104a62d0c30c8b310af60d642fe883f0e9905ce0bc81811b1a049a0b6c19b033e29341278af7033a2a2c01b85e91659058e0cd80b515d20674545819f149a2c8446e88df0dfe02ac1bd837502e605b40bc817d06ae0c14175830315f62c2c3088163165614cc0da8127006a2bdc0d7829d0cda17720dac19b016a05b4574819f149a02445828093166e18d459086ff09d206041988aa90e9505f60cd86ff016a05cc0b68ae9033e29340488b0501262cdc31a84e90de606040bc8b210662067454585c906f606440be81a7165606d43da8b0d10b61d3c90081270d0a) (q (ReplayFast.packedGroup 6 0x37025d5c4bb076f1bec1db871294931cfc3d043bb94920bcc5c643b787760edc6eb4ba984c6092a42bc4bb09723f623ebc7d710ad2e9e14181d985e608140ec4b9d81b23dba5ccc4bd1b2d2e5e3c5882e972b14f42a0835c97270bcc42c4b91850206aa4d9c6c513652c9600f8b24971b1e4c0fc4b858f26313a5c0c02500563c820c2c2f303092dde84182f3226d2dd62f1900696db0a046284b5b85e6473c3c88d18968f03140404b45804a1c4a5a1c207167f0bcc0fc4b398972370259bc4bb1b812cc67ab80d91ed92cb67bc80d91ec92cae08d80ec90ab007c42a4b25805238ba37fc4b90dfd2c8e02c8057079207549424b2189c649d255ec289097a2af258ec28501d92af60768abd1ab900c601880ec9637047400d8289097e2d6c0764b1987962f6258ac4bb07311c661e584bb0e320e6257ec0c500062bf2587c4bf23392c2e2aa8570960b12f42b84afd86ba2bee127805a95f30a2425f80ed1b0a0e6a57bc13300ad2bd625f8dc095e7096417e4ae9897212ec7e04adf83fa2a0a56ec457257d2b6e25e85a6826704cc09b854500b52b4e29a84d295a349840404acd8b3215a255fcd8f0ef12ad60d6877915671f2c8f28ab1a43a0e62557c50707892aa600e8a8b881a2f52538c4090b2e159a537c00307c60172536c31f044129a610391b4949b066c0cf8080949300a43874a3d862e0a5251bc555241926ce0d6860b10261dd2467d25b011121668ec827090ab0f2c696484d85e619da423c34b0d4920fe1038bc8907b10bc044483988420bfa419c083149e0212414c82910662b6c0a18b80906705145a34829960e2fbc0a08b7887c30f841e2482586364982410c409195a2b3a3fac2f315ea09c23e3c26f01f603b23dfc7cd07311eee5f38b7701ee2aba3d7cbed16f203dc55847778eee2dfc07a8ab48f3b3bf41798ef88f2f193431b477781fe03ec54a476381060c94042475f84b2035239bc7371dea0a0479b475589e60f7c1e2475383561d469718776843b1c7c4234215843a085417e473b840e49a239bc28305123bba399c55505e6479a38dc55507f11c663e491e31b2d1bfe14184950e221fc43b991bd035a18141cd46fb8ff21f3424a83b507311b461ef84fb07891b36221842108091b2e3d4871303a209ba364c40d040e1b2c000870f0ee61e4c36446cb9b26073c0fb46c9840e07dc0e181a88d8f0f8c1e246a9804e2f5234ec55523951a4e01391d90d0f0a0c9784683a3c2103494687c68cf30bcc8ec91ce8cef081c6668d188ce30a7c353466d8d721a8a321c567005d18ce328823c8c231c3c103877924d1183620284090816152c5d145bb889e2eda2d2c54b0b4916de22784050b63332420445ab889e3e022d3c02909c6346a2d2c40b080d160e205924a8ae31fd424b451d832e4af2274c6f3245104960cb8124898717dc37d44998afa35f2235c1970d0510ee2c38838877f003c36343a1832e4b521cfc1991bc90e7668a84048707065c41941a788f2069a0c0c65b03010e06169925686df108c5594361834231aa1aec00d1bdd0d6637a8820811f14cc04743578bf234821a8c3e7178108662998218862b036c97443098bee190a182c5f70d510bc61928d3885db14e451e42eb85c61e5a14ec34518050a1e2a292b8849f0b7c09b424b88fe034a122c3270db906d632585ee834f11ec1d44181899a12b40bfc003248d05ee1b58379056105ce29786b082db095411e416585b60a5a0b1c013043606e2091c2470c8d045e12b80f3868e08f205ac37906e60a4a055c12705561ebc3a5408f859e1ac2017c19b015617f437f80b5005e050c0a2811709d2023c2d185a70b0a2b8c0798aef06121b4442a8c190336067c523862b107a2baa079c19b0dfe045c27480b5005e05140a180ab1182230c1ba8b850db5023e37f802f05e2066c37f808f016a00bc0a1819d028a2a14299819f148e1bdc05585fd024620bc0b1875f060a092c07985ad0ae215bc5778ae10c2a191457540f390b217f40c8819b0b761b440798aee82c7066c0cf8a470322058c2dd847108ee2b8430c8aea82c7066c0b24123811e1bfc05a802f028606740cd8145150a0b3c0cf8a470dee02ac0c881630ebe048c0b2c5710ade2bbc30d8ae082471bfc0cd80b5005e05140c8808f0dee050c0cf8a47033a2a1416781630ebe14cc05585fd02462bbc30b882915d5058e182824b0f81048e04786ff016a00bc0a1819d0336051454282cf0a66067c52386f7015617f40c883090da21f0442b825304962054575875f08e218645704117811e1bfc05a802f028606740cd8145150a0b3c299819f148e1bdc05585fd0322161c199811715de15c418486d110ae216440a87c108e211dc1258ae115d618643af4117805e0ccc05a8587011e1bfc0a1819d0336051454282cf033e291c37b80ab0322045c2b78ae10c2a186c575875f04a60c14913411781561bfc05a802f0286051407983330b0e023c0ce819b150a14cc37b81910f76216c5a240f38336067c523847108ee2b8430a8aea805f023c37b80b50dfe02ac2fe819f0322066c97c8533059e045c32f802f028215cc52c88f511ee2e14274858701e600dc23a817f024620541ac824b10ae1b4c3af8617070103ce05a819b0dfe02ac08b802f028223d447b8b8509d2161c0cf8a590ae6197c04792f90a66) (ReplayFast.packedGroup 6 0x1e3e08f84bb0d063e0422e92051e2504860f583e3024229ba08fc11f223e047c3c7844f0b6e160c113801d190d1e3e3c7811f155230942068c1d1e0211741138acb1c6d30760118bd49553047c2f08aa9250a4512554c5e1027a037c55481d1039e47da554ca8b23261cbc179845d0e1e3d1c3cac7930f291e3e08f878f155216dc2c18a6b004233622c1c44f0bf60f0c2c1840495532aa4888840d17aa008400d8f27222a3982554c02715522a2c8a24aa9804e0a8c001870f0f4e09bc13a81bb03d646545548e9095fb1ad40de8245848a19f23c7c0f1023e358c867840d251a2f52314c6c707c62bf2090c2eb0be5047e354811f01ba18a461a81210bc23dea314c11f01b61e3c60e8f61081a314456586291c312b2e00e8bd48c53002400386c70c5230a23c7c11f0f1e2b2c0048007081a49945ea84a50036009c2ee86291c392b2e7cb8acb0bc23f32565c505078e2a3421b84151de51e3e7c2840d17aa009c7bf411f823e1aa600480072501047e06e811f0f1e2f3483b840d0d52418a3c7c0db023e03743c78c25081a3f9468885050bc23fc23c7c11f01ba002400381211596309c2068cc7054e17843c7906f0cb6177431490d2998f103406e86a920e1309e06e908f0bc241a2565c11f01ba4182090c00301b60024003865d0a0a17741e283c70c621a8c35586bb0bd61ad41588367052e06ec613840d0241047e06d8009000e047c5658cc720321034932900517aa129400e85dd0c5238ba565cacb023e00240038e451cbe10349328bd5094a006c01385dd0c52396272fd14b0bc243b2722d0b50bc2426a565c11f01b6141492583c7203210dc22e8f31082a43b208fc0db023e2b2c72285e12029391606d9050985312942ee4acb823e036c004800700061974282924b0bba0f141e38c290c62117435186ab1dfe402c2f5829f04664a6208fc009000e047c5658e450bc2397c206926517aa129400d85dd1cd218a611386292455397e00185e1054e0bcc56391af03fa1e9c0dc8bf503d6397a722ce45081a2f54010801b004e3cac733911588ba089a722d11510330a8c01388189597047c1798e450bc246bc3d387cb0fc22b2c8504e45a1aa10345ea80271c89047e004800700061974282924b0bba0f141e386c7023e18c435186bb0bd61ad40dd8c5b052d047e282865d075e394400d82f3023d434e8ee8e3ea15347343c98bb29e17006c0138e5e8ce30d24158411f823e1c3486991cd0d6a19c41394e45a142492c8544d639ac616da604c01b181138de72280d91c6d3c0678580d91e014a3e14881bc99474444565cca315952bf657e835ca51b3ff401390a2a50b492c8a945b78bf616da940d26f094a3dda937c5fb0bb949962068d10a4971034925525b9fe20a8c83852578d8a09d434048198e1e2062925c13d24663442847d08f01ba464a919c5110a0a037a842cf5f01b63ef2818d03101b2036c84250319fd60374818522f850a4322341c5550d0548a625d8d30a44f1444546521da1da081c5c2520d8ef6474a5c2c023170948160118d8ca3f71dec5b651f589721cca2d5c4bb0b550e4e1c98494a3b7074438751d780461c4a8e9c4bb1b09473e14291c7854630ea3c7c4bf18661e3c8f051c585523eba8e1c2a323b520663d391c6882b08cc05041218a0a344208fc285097e37043868713082a1d048e688190f9a03b413786690732047c090811d054e1f5635887d507a1470621582fea18304748608d28a37f2b2c8df91e08cd703b433586690dea04928cec11d01d909b6179826ca1831d04076508d86e204da83cc40d1b1e1e4c5a1505b881a363a7f3c40b072d3de626d8f77889e0f1a22dc45b08920bfa7bac54b24092bf629d8afc9ecb0f2460a4bd783fa2f5a7aac28501f130862aa87f90fc6308268ec5551a3a2eea07cc0ed01f209ba79bc2ff1e43142c77ec459078d3bd625c8d8c9bdf12ec6994ded897636326cac4bb1b2916963fc8dc10b4a2eea5c2c70f170937960138dc08727136c2a583c5080e0f2420583929bab1034698471b881a1c6a6e2c38f0bfa34326d2c2c50f7136566d88d849a6711747c04bd389b62a320a5c75902951c6e38d8c150fb60f2469947c797a60e6c3e687450f521f1a2d8ca6b0b6136363898d858ff21f345584d7d89762aca69cc7cb23ca34861cd8d198b4a125a68ac13d01bd3436001844f0b6e10142e690c108692ec65d8818299e70f7c27c83c499cf08345e745b19b8a11442d84ccd8b8a10bc5624cc98aaa4702663d0b101b63fda655c4bd092d31fe133826500b531ae2068af498d310e45a28c7e98cf406406c9076979b2f3406e80db1fcd0ede25c83b698c3451406e9076907b171441e4c5f9ff6036482d4c519eb2036c7cc4b9d973a3d62425c84b07720fea3f3c3d30fa61f9a61ec22b19cd30d67cc80dd1edd1e461798b3f0f22473a615c439014130a686780db1ff5309e86780dd20b5309661280dd01b63fb2612d08d01b240e2611cfc701ba3dd260fc2f3254d30767ab80db1f0d306606e8f86982348ec0474bff8976169a5e0cbff1782036c7aa4bff827a03745e04bef9eea03647b04bed89724b9a5f3c20b00e12f96179820b03f12f8e102834f85e60d3a5ecc20523692f3680d80d920f12f067b180d91eed2efe144820d23692ede1449156975f08149344bad882e)))) (q (q (ReplayFast.packedGroup 6 0x1efe2078d308d971c4c93a87e31835190e2fb811f1fb5160e321817d0b061b2c00480070f7e177432c8b2c966312fc8c84b2d8792447c7eb91a3050212fc04581d707c63a423dfc583023e2cc2321d0470b071b2c0048007165a177432c8bdf17da1cbc0be83c90b06190c2d887bf030b0a040c2464383460a641c784d7027a15ac32182810976474c5fb87450f52326a5f6cbdf000e002459685dd0cb21b2c82784b91f022fb481f8441089a308a5f6c28323e92f7e0038009165a177432c86cb17be03640be90730792425c25c82830116075c1f18e4897bf40547b581c58502474c3bd87a9172209bc0e28712965b1b2c5ef872f0a2217ec61485f70feb047c596828123a61dec3d48b9104de071c80780d920d91b2e004800717da03640be83c90d9630942ee865921263f5c8d18285097e1fd2612c11f0d962cc62fb91a08d972fb40be83c90e5e10dc5988009000e30942ee8659089e1b2a3dfcfdf1dee12e48eb87be8d971b2c3218d1d23320a140c2c18523a5190e7e786431fbd1b2e06c8f7d212e0a1436591d2984b17ec5f6872f0a2203646128c298bee047c2e884370c621aac14f8c291a3a465a614c8511f9130962fb811f21292fb65f6904684e707341394c239a6a33cc17f4bef9eca190a5f6cb31200604847b58e3d2522474a5efc009000e174496b811f20952cc680a87c7223e160c39749b3803239a23e3d01501b241ca321c4b91ba62fb217cc36d06ea0be43214583886e113c2c146838aaa445a2c1cfa11a3a445a252c1d71c91070610381a9038207da08fcf7b0d06160c8768c290b061294341811f0a0a2a3490e8f308b071a0c4d990f4894b160c34184a5228a1c6e8768c1d23a61b2622e91d71e61160e2c1871b0d0643bc2f092848d5346bc01091d88d07047c2528281109a160e2c186a90f8d160e34180dd091e047c2c18c610d92418a2c1c11f094a1a0c06e8b310b052f06153925a9663081c5ef82a320e51f1e08f8b310d071a0c3e38bc122892f362698c5e9783047c36490ee8ea31d445c847c78d06465434184a5023e47ec3f187cd0d92328a341c583094a474c60e84370d06117425d91bf1b623cc2341c4a50976047c14087c70816105c20691d30502000c3a2877b0f5203bc0d6826f02ba07f415180891d7d160e2c18c25179a129408f860b96da416c3bc4583894a12ec2c18dd518cd160e08f84a523f6474a252cfb1000e002430585dd0b06196c32e84a51782047c3548a8d24ca3bcc7e68fcb00424764636458397de04f43418bef0b06047c6118d632221308e83c811e97df160c5f78c230c16047c0d18dc497df160c08f86c91869182e5e08583023e397c5f782a70c1630d282fcfd701ba3df272fc583023e358c4d985fb18452fbe5e08583023e30d409e8b430f261c3c82d80211f2e3bb42288f9f24660f1a5e0c5831782047c6b18c50978700840bc8e5f0e19182e1038bc28b07160c2f08fa08b07182c2c18fe09663068c5984583823e068c2fe838f17de1b242c18fce97df047c10380070012177432c8bef1f9e417c69c8779035a41be1418fde83eb08ac0fa505f800e00242ee865925393dee1c785fd023e068c2c14bef881a4a74698460b8c162fbc4d985fb1f992fbe7cf860b823e182c5f78d63840e2d0c179879323b62b1a5f7c11f040e26cc5f78f81170a17ec22e8ef297df047c10389b30ba212cc25c85fb17de3f2c1518bc9156309d462f49b38d92047a305c9b30c15052e010817902961c324d9c11f109a2d6c5a182750f261f2c8f2905b136612cc55849b38ba2317c2fd91128c17182c7c08437237e3e5c2288d631b09182e25984b90c1617ec7cb481d84ea26ca305c11f040e17442068d8f1f3a1de440e81ad24ae182a7b0cf7b01b23da2789cd510b6d397e3a381089a1b417c06c900096630e3c2fe85838bf6343208fc11f0b062cc472f8f1299df33bc2db4f138b563c4a783cf0701b23bea7a3cc491c7d3cae77d8c491c593c4e5ce80f1091e39126b1cb9d1b623bb2598c11f0b062cc4789840d1ac63cac9148b9c9e57047c2c18b310e363c4e6b180031f2e402c06c906921da474c77fc7152471358e6b18eff081a03c409091dd1c393c06386870f21513bfe6b18f969b2b0be40174d639ac63652554c4bb1551365660e845d1b2a3c92598c11f1dfe3c047c2871b16613c0608f84bb1baa160c8504eff9f1e047c25d8dd5183a11746ca8f129dd7196462f4583823e123c2c18e5f0b56391406c8ce50b6d397e2fd813d091e309e2278c269c8b00240038a8a9a1f343c2db4e37a402063c688c71f10c9307625d8f809597408406c907c9517113c2fd85b7078e17741b6837f0b861724535823d0a2e1a6c31f4683889e17ec6134583823e2a2c3418d1117de10342c180d90bc23dec397845d183a3baa2c1ca8b0d06047c2c18d1117de10340908acb1c3134466888d63881a48a2688c4bb23a63e0468880d908ba475c7844d1188ba475c77f4683823e1c6c3418fce98bf1ad433f468389763e0434191d323ae11747a54a8b823e009c5458c5e998f09d40764c5f9f9e30b60138dec985317848a54c2794e20f1a2c1c5831f1d1e3e32c86b50d45160e2c1878e95530a143e3478f8f1e047c25d8aa91f0210dc6168c5e9553047c013925f21ad1e3e3c785838b6e160c535802319a1) (ReplayFast.packedGroup 6 0x3b45e180270c861c4c93a82e70ff2152c24a815b09763dca5e1c5d50b62443a5dec0f10a320adc88682a713452e7611987a494df0f247f347a38e8203aa364c1a1177918a617982710f4646c459f410982121b2431448618a962182364c65f0052169c2598a6e8c5304245fb85a682131b245f68c2d173a0bcc5f784e5054e2f0c31485551e4a042488a8f0a986b334c2db4b9d97de13941538bc3173a089c084801b1cd130b640c9128981746dc6814bef804e0422364c6c918162fbc6168659186a12cc25d8c5f04ea30a47d04c2d985a12ec7ef4c359616009c00d92191cd130b65858027224d1b266058c350d92196461684b318be09d4614910e986b12e4616cb0b004e443a613d1bb1e6d30760f5800f0375306e2ce86aa982f1fe43e68d2097ff115c5ff4c0b9816206488b4c0b827a123c2fd8c2717d92fde25c8bf697ff125c2a58b0897ef20648934bed9032443a5ddc179121129be38691cd14dd2ece1c5800a8ce31ad462f86a70d460b443384b9d9e5a114488741b38cb206ca1c9c00307252aa62ef90f287c31b141f048118ff21f3425c8d2087c307f431142e583de0b920e5c5e122fd03b60e583e101da1e842f187c68f43422c06c903681db03b40e5914317fe3ec2076c0ed17fe03b42f18fa081db072c7e284bb0012001c887802701da177496b85fb23164a6c8c040ed83963f142f082a3231e03b432c918c89bf14d435343a18326065c08140ed89760a145ee8aa91866137c3d387a10e861f2c40880ef01da0e64334857d08da0e82090c02705460482581cd390f4d2b2e5408fc29517138424a43e187c2178c5d58fa087c3072c1f0910e8b4b115c7a243e18396450c7e284bb15164334001923d1776152c1f08b090bf6115c2d28f4495170bcc140884d0e662c0c8f3918b23023b642a5880a94f7177c8af4a6f85e620640848271224e44a4467c2751dd51fd622b85828e37196435a867a8d932064885469b8bc24502314c2a714f516ae2fd8a80889b07ac0b143e18aaa46021cac5e10bc63f0a0e5c48f03950e4e40584270436233c93f41cb8726072c07880970012001c54590ed072a3e9a1c9c09703960e4c60e91d308ba1c4c6d880271e3d0e4e1c98f91004e192c00380090bee17745ea85e108163ebc310862903fa2e147774393823e3eac60e91d308ba36c479a41cb812e0e4c60e844f0e36307421b81ca872b30748e9844f0d910e4e04b8fb08397347456541c58c9617c2090c2811875025e09085e1089a025c8d24121a23e025e0908097072a11340e282a30bc22fdc87341c5838a178408f90e11a1a17dc0e590d5072616c48eb8f1a83970bcc25d855514de2c2c5dd81cb24e5061616982b282432fb404b410989ca0a9c38692750e8e47340848145235d03e627d83e0812f0e5404b8fa1097642ac14091d30e8a1ea407c8712812f3e842d58fa1072a113434d813d01be061425d811f2142429417985551616488c68e809702423c4234dcc6716920a0425d91d30ef634c420587f50bee192c34d81ac96933fd406c90528d3707f431045a58976008c8eb85a48b0712ec20284090816152c5a443958b0603c472283948b07305c2f08395089a000c60585f90b622e741c987150f522ecc086869b01b2160a5cecb9d0729305e1ca800319de306c2fc85b107261c543d48bb31e0e043460b8f2a9837047c6c585b6872712ec3fc87cd07262eea605c11f1bd216da5cec44d1a1d2d265a48bba872b2e741ca8c2d1815303e115830898170e545f6c44d0bc23f821cac395222d1f7e00d811d020d0e567d084bb089a2e7407882b71836302c15384e5072a125421b87f90f5209bc13a927f0fbe2fb4207810d1bf5302e5f6810d1ccd1f7e25d83f70fb61f7c8de91e324410e5625d838f07860f1c1e484db0a6e145c24a85970fe2134c8de8c0b181e0fd41ca4b9d973a11340018c1d23a61c543d48c4908ba2ecc0868c350bc2319e83480d92015312621b8d1d18921784086845d18693126086845d1e563c1c60bc0d91e8d29be2aa82f310a2305c8ef41218bee192c624410d82421b1c0f5810d14dd318600e86ca973b11345ce8fcd0bc23e5a5cec44d173a30542268c6118ce17841f18e1c98cf0f8c7134c618aaa113408f86cb003a00647cd85f70c9640547768c4988ba2a3418286370a1a1bba5cecf610bc22e7261ac7a90e2a000c2c180d917661a6e7238c491e19160e71d8c491e0511362c1869b08992f3632c8bcc9853009c8e345838d363092226c009000e2e0c2c1844d223e468c01391ce984b047c8d04c2385462fde140826f0f52474a34dcc23089a160c34d8009000e4b5c2fb8ded004e00843148f2c97bf17dc314469b97be047c5fb869b044d2f7e25d811f17be448c0eb90e29847160c2268c23185200240038b8301e204846124c298b062fb42264c258976474c3a287a90e263d5474a4c23889a160c60dc11f183a1a6e8e9871308ba1a6a5fbc11f1d252fb625d8003023a2f7c69481d50e82331c0dd4bdf803634a400091e30e46125490d8c08889b160c0788d1508992cb62078bd4889b113482f469b804e00847944643804e470a314c45d151a192c34d8636889b160c3218cf3000e00242ee865901e2344c7ef84b91f0211347e78d851a621c4c207802100363a8477b86291c511136220844d05fd)) (q (ReplayFast.packedGroup 6 0x1f5e1d081768aaf0c6c0fe81b70326155c3678b528aaf07f40db81f30d9e064c5aa8b5116b2351c1e08b57074f0ec465a82051ab1012e1d0871705aa05c40cc819314c205dc19283290642294c52b83a70a8204dc2ab800f00962944367c1a51ad5155e0c9819910da21ac38243a78326066452b8a6510da21ac09e85af06b6297c3338557029e298c1d387d70d9d053e0a7800a8aaf064c0cc8a5714ca297c3338011001e012c5c58a51034a33a46b384bb1ac2196c34043a78b5e16a42488556874305c416a8717104a296c006819903260e84435886d0e0a05340998a59105607cc52a43a182e20b5438b882514b605bc0c88193018a01440668075070a0bf41a383a111ee07cc47743a183262dbc5b8800d05aa0a7c1d08b730a8204dc0858a451a2e07cc47643a1832612cc1c883a719aa29744768705074129761198d768743347c1d08cd494b700340cc819314a623a44758b6700a201d4522926b00162d845b1814f252a2da45b283a719fd20960b8800d0e2e0b540cc819300fe01cc52e886b10da298452281370a8a150452d83a724d6297c1c88d1f1b5e138c1e28daa82e320940cb8199032605c400680c5148202945c482d5021620ac0994b898332064c435886d0015240648088ff001523ee47c88fb00152dbe5c481f316dd2e2e65882051aa92dce5c781f316e52dc65b881f317152d76103820b194d209668a8825009e01145278171019a2d74667836724c1360e47488eb0015345e47a88f70015333e16a83850322064c14f82fd064206dc68b81f311ea23dc5a98ccf16f1345e16a819311d223ac005810b05612d764128171019a293c0c9926106ce0c8468b823d16b9345e9308a4f1a2a20940278045036e05c40668193053e0d9c11e88ef16a223b45b58ccf801606940858ccf0742345a533c4ab095219745334825904a05c26bcc4911bc120960cc8193001a293c5298ad1104a0d9c1b98a5903e608f452a4d15832e06640c98a411a2a34c6192807302e934560cc8193032e29045488d15152e07cc6988a929a87096411e47d980e61f6269cc1f3152534c612c80f29a134a4c42943a180420e82133c48b04cd33fe1c884911b5d33de67b8daf19fe12fc6ed4cf79a1233dc25e8db29a1312e425d8d089a4306946654d1d86420a4a68cc0230e1d310e19282fd04ba310a68ac31b242d310e12f80568743310c1d04d0f864205da686c197032a06640c98a85008a291a3ddd1d91bd51dde3bb87ba9a070f942f84cef8b360bfa669d08322e615548b64ccba44a4182341d11f0d0641ca663c3fd0ad1328e65190fb21fe12f47c94ca399464a747cc4ca3897e12ec88d45178a32145c29b83c284cf099c0694c9b8cb612ba63ec34704b60bf2633c64b18bf188430e8c49864e1b6a61ac65b099a12b2616c5351041309e29a859705fd2f0e5e1867a96972d2c92349f188f6180623e85ec86c327c41b0860113dd2ffe20783f8825f04b40978bf78be62fbe2f6826524892fb62a3811297870c8c1494bbd82aa0a6a5d1c31705252d2e1d68c01095d2c0e16981f095970b64430c2dd0be51f264bb897b076226023bfd2470dff14d417f46938dce1a92338c4250751027e903809e820f08145c241018bc617ec013810109721c4c6e087f91a310406083810103420e2c2f0918d1502463a080c5e30bf604048668107804e1bfa080c1010bf6001413d86930716178401386ff020e115c204854b080a102c5d182a30efe19c213dc2a3004e09ea3bfc28109762c0c137477b8e720632080c5e30201147619b851c89d31634274471199e6309a091c46902450dbe2fc836e8173004405c46cd8cb6350a235c5fb0d990406080801b08d617ec37fc44f081210142a5840b0dfd11ae23590cc8dff49d469684db07920f02338cacb15d111ae08081d70546006c5fa86430ef21e0c68181f303a509ee3838c290efe08cc0e981a51709041e7a08a811e85040608081071e26427a083c10104f64332080c101071603b400581071ef209ec1c580ed0016175461a80211eea49d213dcf7904f50e6e13a8c2884f7009c321927505ce152c01785b6820f17540838f2300421c4c9458c16820f17540138693020e136c2728713182e12cc25d80f11f8219c47e141078546009c08480ed020e12ec013864324ea0b9c2a5815b1ee504061c580ed0016175407885b104f6136c2728101219636a41cd84b3097219c4864439b88160e6c3e491e317fd040627284db0baa16c4078846b221a040425984b90ce2442a080cc170f521bfc08087128dff332c137446b8baa13942d885d908d519c62ec867088d71a4c0138c290e2609d41408c1709663f0462f918e820f305c6eb8b4b0e921ea4236810704de0b1c140846a84f703b41c5800b04f60e2c076800b0baa16c437f909f004e49d42a58a4a8dff0e2c076800b0baa16c424788611d7a39745de80c51786442c25c86ff0e222d2c3bd91090d8a102c2a9861c978716c435a928b0ef7305c6eb8b4b0ef60f2420585f3259e2a0a430c02710c249d2558c55f081109ee2ea85b1178613945f687130baa16c45f784b3097209ec2ec909f219643245588c2884f700043b9870923621cac1028bd923d635e40fb81f904ee09ec12181c3065e360c3dc4bef8ff2218424b4bed804e040484f820518f92f0e2ea85b10212) (q (ReplayFast.packedGroup 6 0xf241d547398ff2007c38941878e72061a461d297007922960768d9e913b067c0cd800d010522666a0889399f6057c65b47598e1a1d640a4486d8ac21eca05dc5c90b9a0ebc05d4229833e066c5268229010502ee1f880ba90a7102c6964849871a49ba3c5c78b01b60dec1b6819d02262adc088475185021d42417c423075120961bd837506fe0db46b747fb83ae46e23ebd2450be51ef667c82811aad1ede14f84db18091e2e3c587b385f2066c1ba836d173d1e2e06c82f98b860be23bec3d702f91d9e2078af48ec3104c61c47318bbe324238bc4e309d6377a369c1b50449192617d86490da51c062a592748da7170c1ba836d05ee158c01746cf833e1174053464983360dd41b680dd173d184e0cf819b151116be42481f6877f07c42f842fb8b8615a42dc407d80fa002a0fac01d181506c61c781fd0816066c1ba85cd06da08a421883bf03620ff40178649005e0b9c1bd819f06ea0dfc1b680ed05f6036406e8d2b190e32ec00d8bcf0e1e33643c981f501490bee17d802e83630efc1ba837f0452089430985cd071e10c40fe840b033e06c40768409014e16bc2a585c30ace036c66f86a1179e324a350ccaf193e3294179814a8b5f04f406e8a430e022f3c64341b186ea0dfc11482250c2617341c78431043e170c0cd836d036210243de865b05ee16ba0d8c6a106fe0dd4114821f03620efc2e6838f08620e2c11286190c2617241bd92cb0be217bc1f886c30d220f1a350c5cd071e08a4218838b06fe0dd410f81a1001519260aa82f48b5f054c2b343bf84520dfc1ba83bf043d129e3db8d2c845308a41c7821b154e16a43be807d03fa129c2d745b9958200ba253c1a1094d16d66498bf51a6916be0d085af001603b46c48b8519b116be1c785b3154d129e00584a70bb916a61ba836d08020bdc017422980fa08a4205837506fe088421386190b51129e1ba836d094d08a62e6838f07e610c403e842f0c32184c10d81fd08160db42da816d0c7610dc2d78d51045233422d7c37b06fe16bc0f883f70fb646f495b83968b6b067c053840b03fa10dc9798b868b5f07f42d745a983fa357c2d785a8894f03742538d948b5f067c0ce8b228b5332146af837b06fe07c46c392b70ec10f4616f80788783150409a436386b604da1afc53f09590d6e29d8541095906be0d7868086ab0da41b3829285731a9c377426785b604da0f0c3a909a5042e8c09189013715548454045878201140ca81931a1a230c460809b0016042c1a3819185aa0ac204dc195008a064c1e088c11186343404d86850016042c15b410f876210fa04dc1e110a6064c0ca8045005a0f0404d8d0d23a2066452380c50192013c56a810f15d6230446182d50b7216d42d7835f06b6002c085929515ca06441e9838f07222b841758aed086a17f430a8aef0cc21b4a0c8c10b0f6621140c841e1808a0f04686819503262304461800b0216078434282b683c348ec0ca81930b6a0d7c0c8c6b105d62bb2087c19503262b641b1835f03c2070c0ef409b878201140ca8199032600b404d8a4723a2013c1338ad515d6043c571824b1a8e097c56c8ad7032207863c28827159106461b1835f03be07841198205192d043e0c981950b7216d40c88af115920d2416a882d0f660f441d88ae7021e1a8415c41918b720d8c1af83550b52191c411882f10b61e2c90085e103bd040e96086e281370654022819307820664523804f15aa03348e8809b005a040c0ca819315aa16e42da836306be077c3c487b3076a0f4204dc09b078201140ca81910332064c52380cf15ce14ec567410381e6070c56c409b813606540c9804507821c5c573409b89b60f1c1e08045032a064c8e88ae30762335c0228193032a192446088c3053e026c0108d25148a34fc8fb8d9a813706640228193032a192446088c3053e026c39887470eb2040c5228d3f1b360bcc0a34103832e064c0818d248c9308cc6bf43c1808a065c0ca819315090e061b882f6836f095c02b4171809605360a6800b112e07cc44d414d913207cc44e404b914622940054045832e01140c981991482012c0398a91019a03140b8800d112622440a68a9703e603cc549404b8326065c022804b0ff62a42025c04b001e064c0cb8045112622440b881b7029a2a5c1e08d38836f07f4025800f070206640c98197008a2904449889102e206440db8321029e2a4c0f9814d152d012e0c98197008a224c44881710c920e84548804b02ee0c6c1908a97152a07cc54983c10d9e2a3a1e0c70510550e86192821e8097064c0cb81991482011c5478049153200440018191005a2d745c5876706360c8454b815b152a07cc0d28a9319d20e846a38aa5153a122c0258a9f184e2a841e083b11ab1012e0cc8193032e29041c884bb153635842b0804a8c9306640c98197008a29041b9825f04b22a4454981f3152e1d9c0b88193032e0114449889102990e9e12e821e87430d8c1af8649172e07820a7c34715e5012e2428430808b012c02283a1074e053c16a81930a8204dc0bb810b064a360a0a7c3a7009601141d081710e2e0b540c9817706ce0c9447488eb16ce2d940a78a671af22da22abc25f043d0e9e025804f008a0b540fe83a7064206e414943a783fa012c028804f008a0e8438b8193036e1f5c18d855716f62dfc5bc81f316d6351c5be83c1074d) (ReplayFast.packedGroup 6 0xbda05ac1a101691d767b38f9d05463eb23acc3490d450b3616686b08183094c060473186e60de414b4717900a18fa380c701078d01ee08981190a8201ea388c20503591b460aa831b05ed141e93683150a0e1b44380c59919c20bf237fc32924c11b3e3678e4d1caa0a1470d46cf8d9e39c41448e1e8d9f0a0c1408e248c930f941d446198b3a0ea423c85c28c272b3425845cf8cb61334017404d875210a402645cda33e178488c414d829a012c40d89c8829b17340a681f3103625322e6c89b103625b22e5c99b133a002a017c02f095917264e789d10bb900be0178b4a829f00bc0a745c3805e1dfa2ddc02f0dfd16e60178c7c8b6f00bc61645b5805e20822d9c02f19dd16a60178c26899f00bc62144a7805e1c42251c02f2381116e017845a892f00bc41c444f805e16da10ac02f0429100601784ce842300bc1084213805e084a1ecc02f24110f560178c00873b00bc5ed437f805e0e72026c02f00990dee01785ce86eb00bc2e5436d805e0f5217fc02f24cd0bf601782fe85f700bc17e42f98de60ce4586419f802e06e495d86190be102e6089807b85aa04ea038c3d9155d00be32488f700e200a403d88ef01720b9c017854b033e378a05cc07b11de23dc05c8d890c86367a05cc07111ee138c01480b8833f2c8447b40b98e0216e2038c84901720be40cf87131b3a1fe432482f9033e01ec09e8759092e0be40cf88f719f601c46148d8080e30be40cf88f700f604f43ac84e51b9612f46e3865900e212cc13a82810d02356c5a787c51735067e038819d89b6337205cc071033e06742da80b90d9e1e4217cc2f90b6a01ec09e864905f249d43ac42f98c9201c40cf8a6b033a02e43c8807b11de49d46f14229823a230a03dc07b1bea08a42ef8a76856b10e41fb422980e20bec2278d068337108c2fc861c80f701c41c3878b06f6067c0cd836d05620bec03d82f90cba17ec2ee8229056a16ec44c42b586da16cc3c5837b056208a41ba82f5005e152c038819b033e01ec30985e317a108a647b819b033a232c44780f5118102ee43b81bf10e501c605d807114a219220d8c64b0c3d02ee05d86490b52128a05dc1b10f16170c324807111de172405d8515027a36ec47b837b03360db40ce80ed0f7a1d6468084d304520ad438b8ddf054e2c4c55c80e3181908a647b8649017601c409e8dbb01da1d6401488ef1a020e2c251840b15021eca0d8c64910da01c205dc64900e2128c0cd80bb02aa0ff41e183c90c9229ac251819b00e205541fe82270f22214c6dd40bb8c9201c44778dbb012e1ef2038c0bb00e21924251837506da0bd41e183fd005d02ee32484a300e229ac6dd840b07920f8c3c88d2c80e319241c584a31b7606c420588f70f1617242e185cd00e210d40308a47113a29341148003080200a405d8dc118e212cc25d84bf190e0dfc6464401800636ec324838b0946102c47b878b0b92170c67d8c811ab6006c4278dc1096612ec6df837f8cb6326c25684011502146a074c11d1a521d04074407180e206841bf8a4114f101c61bf875d1ab636ec32484a3084e102c0cf819d00e207542da8d811a5a075c5d08c8080e332dc251840b23d608143bc872d112601c21bfc37f094e29d2263c00f098d129e25188f7005236ec205819f033a290400284a686ff19242fc838b0b920dec2e6837f07e222943988a810d6a1f5a452ca5311ee00a46dd870f0f4e295445283cb1922323463b8c6d18f529562e685c907e20dec1bf8a41248a0712520c6490bf20e2c5204a538c9217e41c581a10e6229062ee865d05f11cc66dd88a507961cc23aec75d1a81229647b80291b76214c251484f9b76128c20588f7023a02ec57c8dc68f231e4447b48498a9616e2412c205179d1ece57a8ddc8f5f103c6e047918036008463747599b7e23bc6a046a183fa4a9a2dac8f7004e00a46c044d98a96472204fc09f0e11128e2e4837b06ea0db417b87591b4e0a5c26c84a30b6a1a840cd819d14a61e446a28d0b02be2c7c54380e5160d1e4652987910f6633923c8c19b1a26057c25f8b1e8d43066c6da8d3d19f20a14529815f160d16d62518da70eb2067c0cd85b51b6a32cc69e808714fa07f43c88d568b6b1d646618d130f16067c0cd8087045222740fe85b50ef237c493488248c271e2c3508c9889470dd4251836d05ee2902251c75906ea0db417b802f06f6000c309884901ba128c14b8da71a2600bc2a588f7033a294c3d782850502351465f8d6902921d6c92647b3897e0a145f547598eb21ecc424cdbb01da378a3dec8a51b311d661ba836d05ee066c424815306ea0db417b82fb0eb2369c47b819f0336294c3de8ca51a7a021c44e81fd18ea2fd45c647bd833e066c4278cb3010e29f40fe87bd0c51213e017854b11ee067c0cd8cc3113a020c64980bb1b9e052c5358cde8eb30dd41b682f71b4e352c6dd82fb14a601841ba837f0eb217e44278ca9043d213e529819f03362954102884e94ab32a46b64759805e152c47b814b00c20dd41bf822514aa336c5358dc300521d646824a55882e082c5e548498c92001c32d884894a70bcc6a54a51800e21b2477c0dd11dd290e10281f6913b0034521889c948f00145264a45968a1f8a436c19b10da0552477c19b11dd290e0d88a4c8453004c1144a418336054a47bc78b1a6923be2b0815491d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc35f81a105ae0b8c15e837111f6228445588b9161e22fc37983391122064c32586d9044222f444b830f034a092417c87b50f0a216c63281dd24060aa40c748fb8d760de4578802d01aa262405f86bf05c20b5c17181970076297c2f28a9f11f603d447c48fb961e278419c86f30b020234003800503420af41b883790c9623ec36c8221031e277c49e8c65061e09243da4b0f8c5a02b252fc5d9000e06844d58af9078e045451180fb15ae1a3c51a859b096223740eb82a51fed26260168af1017e0b7416b82e306f2227c52f803b10ea25dc06a854305fa2c3c2f28988961f16044bd889f12e61904128846915f2260407d808d11e2191c19b8c8b031d2c3643a897b12a602a40df80951c152bc6517925315e22c1e24480a695e30b84570c64f0be12b5644d803510e528be2ea864f0c75203672c8e650506392a208c5d50c9e18da05fc6bf05c20b5c17186bb15aa2b8405f82e115c2248435d86bf15aa10441718895032e0b7448b82d71232001c2ea81a1057a0bf42c08af10bca24ac37c846915f204544928a2f0a4e2b5c093868f0e961d3c4978c65101a166c204892711ce2bac2a7833703152be62ea8af38b3e18da578c005034201743674ae195aa0b7417089170d7e0b5c1718aef15c12b5620882dd05c2245c35f800505ae0b8c29c854300ba2b52577c47b15db11f42f84aeba0763fec141901895cb122c31b4ad5912a001c0d08115145e208e7158e2f050638e2208c6bb05c20b8c44a8ae515aa1b0416b86bf017f02fc2df80072376044428d40bf9242118c44a81970baa24942c585270c9e18ec4958d6524a61be42448481011a21bc48f825323d2208c41687ed049a205421e8411017d2b9636082dd05c2245c171889505ae246435f85d9000e068417e8ae10d762b941e38115124a28bc56b868f125e166c25888dd054a2b9e80b84e120352b9636086bf05c20b8c16b82dd122e2b8417e8581112a24642ea859f11ce24bc07a833715ca24742f2863695cb239c01683c9006e17c443787ab011a2b8e0c7876f10c6060a570c2fd0bb20bfc60d88951232001c0d082fd05fe1674497811111c6249456cc68f15af407c800828320992b5623f847b10de2b3e01b891c95930a9c1518e66958300e44534ab7934e261413589c2955f248448e83b11249274e01a803b10f514b6296853113a52a9e929863a954b299c17e4aa185460a947b44a9f923200ec4cb4a2f923203ec492498f92820ec44a348e391c6268c07a890291c703dc07d88f291a3234446d83b111a9223e07280e111ad05a600380051142227c45488ad11622244025888f0aea297419b80ff060e04fc0b44573935e263c45e8a2f121e272c4718573066e03d4183813f01c205a254ec0a324a522960d08919114a34844d34a9b8b3a167c31f48dda012404c270900c918b22540df889a914b24dc03988ca8623231c46488c511ba0694452430d860e0c441868bc690830bbc2ca82f31082062a54ac58f0b2a28a2547c66505921aba532c1a105251e963d2845f0bc61e942cc859d14ca457c0038a8f152a04641ed83c520692a5600382b7022629d416a82b30682255c0ad82f3213129963d2859914ca178c5478a9d08b24502547c23308b23d0a532c45f0f4b2a541e38a8f015a29d45328a95151e02b453a82b704562a7c0468581000e0a8c47987a506620b9c179818d0ede218c90089b10b362a6a54fca95078e2a6254aca8f0b2e02b41158a9522be2a7607882b7000e0a8c4d388f30f4a0b9c0a28a9b82b6426254aca8f152a02b2532ca6520692a662f19140952f178c8c34a958b2e001c549815b22be414484c850305e646942aa89c29527001c14d83430da12a3e2ea85e3151e165c2cf8a93045618dc12d823d06862a548c7850d20a12a56003815b22be0a8c8fb909895272a3c2cf8a918baa18fa547c5e3078e463a544c6330c6d2a1e1ef82fc94f317640038a78950b268c1d8899694fb095c11e4a798a7a14dc2564a77888e0bf253ac00702264ad408c43dba0260f6c535c5e3206929962f1901294c7176400384ad0b2e12ba1edca6314ca411453383db05f9299e2ec800709fe0f1c2cc84b094cb404c532801d07c638ea532c3d720561c4c8e98f6894c7404c2f183df20692986102924294bf00dc01a89770bd6245a52ec0e701ca223a52dc47f0105285e51c8a170cca263a52cc5d903420a6416d8bc294af001c00289c30282345a52ac54505be2fba529c25d2489294600380ad02a60d0c526c31d05ed291e85990df050a3e22452c00703422292477c1a111dd229666588a502b1290663990bd21b212fc7c349d1834242dc179906084bf00140d082230632097a461c28120dd097e041825f0441215e4e888c310ae2c3a4e8d16f22ea12f47dc499d834209744ce49cf8342267618c821e929b0b7c0028089010609740279244902f0b2440b86631a1123de19381a10c2e23be130822091873ee442b8fd0918323041408bb691833eac1418fd8914b001c5de489d8632056244cc2051d85224e179820722b121b62f1911e90a744c42079146909f3b441798eaa909306841038eaf081a3aca41cc1a11a3920862f1810a9037272c4e4866113751f5e02a924480cb018c032893e8f7b175431d47b3805a049a3c8c2f700951e2e0d08205217e103c868477f862e) (ReplayFast.packedGroup 6 0x2cce5998f67205212ec8214b338dca3d8c25f9026965f3ffc7fb82851ead1b9625e84b91eb90d662ba83588aff1a3c37244e18b7a4b1220cc4e11ec50d66236841881cf199c07383588afb16345c545798afa15fc2bb8579166515fe2be8b2f0afe30da2bec5750af615f459d4419872210625c7c5990c7d2e36140828920392e2e379925c8ceb0c8c33a4b898c2a10ba547c95306762a3a070c0e101c625f2407caa11eb52036236857510191fa62ba8529101e1fa420e4b879f523eb425c8fa290033e1c7e982831f511b9619c86e489df20042774b7f8722163437983390d1e36e492e4b7d8de61634347925c8c1f183c36e467585ba19d414a4b7b8a6e14e45804b798b7e171428a4b738d6a100c2f9826503e12dc62668c9a86df0dbc20084450fe51fde25e82890fed2c1e23d8b069627111420244ab878a18641e1404d802a01321dec3cb003e0ef41fd84db0a960e6425984aa8db31b645898a7e96df15845254a7788b229da587c47f161d2dae94b803e96d313cc17e484b8aaa1f848f2884a96cf165c2b44b659c26381470681091c0d2d8e2e2922c96c3095411092bf043d2d761de849107f52d6625683c719c2166410b82fc96af0a048a884bb22652d561a1839c8b5b01442d64b538b3211e417e4b518b3a170a0d3c0110d8e33c411385350b3a069c17e44df8a7e137a5a5c4251b7929261378a4923392d161b3837304792c8e08f921491d7005c5a781b904ea07548ce8c09096623aa590c65d095a13d417e4b1f82b60554589c31b02ed2c3e051875e961b095c92881f095f3017494a83aa95e3108c6de48019002217a577c039055a1a9a0d5c77903552bae2db84ae95b303240534ad5878e338417f4ac18b32158a2d6c2591a9d168e048833b0b4616b46414a9d80a204e2087c467021d0b2633282c8951f165404c8e36887f0b7c0f8412388d2048c8fc843e94bf0cdc2c9818e82d32a840b48f5893a70d2c377498d85020a1482e49898bc641ca47dc61d19721882462c53705f922f618e82fa91730e341c583a38b36158a060d1e907460302413c0090b3a044a170c2e105f5208e411897f0cc62852411c6670cc22632406c529072248d21f3c3e7248d1e462a385ec8f0b0cc40c6477781ea0b04093452b8a562a3a3aac37301ad0b8e1718547241d1b666318704821f162c08744778d2a32f2060c47701811b0636090c704163ac2360c207040a3b5a35fc53b05f90b2616486b28c8f03dc093420fa49248dc10745738cba1404258451d862e0d0c17d44ff8c96368a268d1bb0eaa0bf427f8efc85f31fcc1ab836d105d0b5e26482fc817f17ec212837e80730b8416e82d705c6001c2ec86bf017e00e417c85bf0b7a16642d0859d114a12c4268857311422a7c2f2851c8ae71764355857311c6224407f88b08ae706842b98647006a227c45f8ad91161191e0d0888d11062b6443a4573805a06841bc8a9d01aa116c2b981d7037e40044b8868f12c515ce0d088dd1fea401480882831301147601685d506f2228401a8877147e0352268c2f90d7e0b5c01c85a10bb2167435582e3114a00142ea82e105ba134402b805d153a3172268c1a109a20c3440687771c5913460d088a112e6238c41143118a8611ec17e430f95da0bf217cc03905c21b0457782fc83bf274c560886682d30a9c92040bb8baa1b9c31b403980721afc00281a105c20b7416b82e30d7622940ef80bb0bca017418686cf12e502ee0ef82e305ae2bc436088a501761aec01c80bf0d7e0b8416e816905f20c3636c8d751c750be61bc8af101760b8c16b82dd05c21afc05f86c10d7605a406a80d705fa22844b982f9135505a66b282fd114a16042ec80070baa068415e837106f20da41f5863b0c6e494c2cf859b011a031425884090db60bdc10f84d10862056c930831102d215cc18688e30dea14741878973134e266457583f513351476128824912950c3e187851d1215077e01c80bf0d7e00140d082e105ba0b5c17182bd0f2225cc4cd880d00ba17944d5825108d2077c3c288270c8d1e4657886c105fa1aec01c86bf000a175417082d705c60dc41b4879100ba0fac2f28af305fa176400385d50c6e166c20484b105ee13440ad86831946282a0b8c007000a05c2452c00702211e460038e591592044471640bb807202fc35f800503420b8416e82d705c6015c05d880d12e62c3405392528177029c05d46d995920aa473940bb817e0b5c92980bb05ae02fc92986d905c60b84002805700721afc0d082dd0f2225cc4aa80951c2a38241418e0c8f2306843678b0c8db3266c0df895c83bb2314450403995e202fc17186c105fa077436c88670072229c2f280a70baa2a9a36ccaf10d820bf40ee8989017e1afc2ea82d705c6274c35d85e515e600d443b85d9000e06841e38115110603ec56b868f111a166c25880a711ba494c0df8ad483bb262405f8007000a0b5c17182bd06e20da40ee86d9114222ac234889103261e44128832d10630c0c8fe46d986f22bc401680d503ba035c4c482f98c822be405f82510df2160404680610d7e176400385d505c20b5c15e837106d218dc2cd86db05ee1024258815b05f20c3c4cd89a311e6269c45284690a4e20c2187c1970df2001c002851d11fa345c234832d23f90be6181830f139507762c0837915e200b406a808d1312)) (q (ReplayFast.packedGroup 6 0x341601180211a092fa66ae8be91a4534268aa85552299341600c8e2c9a03008400d8e0a8fff336c02d44ed8ffe13b267fc4db1a4533ee25e90c099f30a7c61d4a37881628da594c40d23c20e5c25983c907d1194632885ee8b6714f42d941e189360782081c103165132de12b81f095f3095412c8ad08583004457c40ab858202aa5b5c01b16d5229e37988a69953197c6544c37978230da5edc33f17b513be2c684ee98ef16fc9594c678bee319a5e0c0f1178131b62598cb696a731dc63643ab80220eaa323c5270c8d16ae1c585aa86170cfc1854521896614821c9c38b072513862708b529713120c5c44671802a19c2663c599198d33be18e86dc99d314f41bd4ce58d6a196433d83231dd5337e06c811299b7088c12e8de699b30bec10881e525e92dae08e8b6a99af000c2554bb18a720bf2454c5e31d3d229e0c98595176122461a38110901b18bc2f64197832e224445388ad247e22fc40688a899ab01d421a4cd185820b3c4d6420384061f02667d253052523a64748941012621c2661c4810be118ce1a1863297972f2c10282071d3932fe2ea863b09161d3265ec2f323e5250e49a889701ca250a0cbc193032e224265bccb7142e19844c54cbb807232f265cc3fd085d2d5e2ea82fd15ca29f45ab4ae588962b944644a7d868629f265bc667142d31ce49b81a512e53176002805b18ba03260648c7296af18e423e863e91ff3e742f18fc0885710ac042430b8b2a063a120c28916ad04964a1895f11fe267c4568a1314360c2c12083370d161bdc0924cb5800e0444478897312fa227c07a8b328d7f016c1ec847f0d7d32ce2f1875c996314dc24482fc8a2f14e429d86a50222145a657c2a317392bce479899b0132255247ac59d15e5238652980390bd9235e29b853914a62dec2f6837111dd2326053887f88be295a27cc4f905f921ae2e184308e9b21ac47e887f01222572164c8f510f202444ab41678e9a36dc8ff884502ce232447082c911ad329e17e853b194d32a65c384bd097e44ba653c0d301a2098c1ec4ca585462ccc4be826b1375327e0f783d88e6b112c05340bd817a4b1c39a89dd141e27bc3f2841c99371a5428d4c9995962fda64bc00511ee18540424c9384ba17c2648c4790c75323617e85390be5322e0d08e4b040a37ea447c24704a621ca070c88f01c22322643c6990be50a3660d913f051a42b2637c54714a9297652e84e490cf06644334acf8c5617b2433c19710cd29761548a3b9d4a0a8c7674895854631ba070c88f01c2227a0efc1df10de2b3c44a475d994626ec4a181f312bd03ee00381150bb21a9c51d80fb1176227c45688a10cca223c3ae40fb81f626b44b9899f0cca03947ee40fb834203ec809880f15ae03844644a3b800e045451289a3140e26043328a5d0eb9263e81a8ad70f91252e1e384e503420aa407d90352002407c4a5880e911f297444788ac927f26044b9886985521392032c86900ca24fa344c689147628924a5c2810f911a263448a290d16268a0a6c007000a0532469cec30bc63b5a463c98f127901964348065118d21a64348063129521a6434806711a5252e032887c8c0b18144a54c8583423b0c75a81d71bfd0196032806910e1320e4388037112d32060d08263009e07c2577c5d915dd253e03092c68c07019c30192c69297252c2ff894e98fb0b7c6214c7b8342220c438887f10f60ec43604c778c9e17bc2f6825708f628ba63acb0d0c7531ce2ea847f1a8618ea638c44b0baa02a4245863a8197112c11c80cb015131be8a084e322a531b632781a10bde17b41f681f095b3068412b81f115b208f2435cc6d11da02544354c6d8132024c4394c63a01610e477d4c5d800a122c243805a95cf246407f88e693c7404c1198f0291bb029423f80ac8af715dc2bd89e28833175423c847d0c3904062ec85470d4e001c1ad83c509ca00142a092470342040480f9001208a40ac20c8a5909760a044be4101800a150492385d9000e0d6c01385e3230e458c8a08101054645fc4cb899f072212448e544eb94b219fa272c8dd09ca4434271911c89cb1394275910685530a941548ae697d72fac471889098af23b407b889a94ab29542f94c438be6121c2f74c379fca0a947f84c2da52a281a613cb8d1eb5306e60d828105063f0260dd22f1f051a26344868d136128ee51d868f135930369518f1e8f4b1e9481e4c0b81fe0bcc4df4701878a15143804c058232315c60045218a4230144ea4a33868e18fa302c6030c0a28ca523c1a11182291a604c47f00b528f60d08a3c980b14a42918a0694af112c17e414394ae050c09f890683071b8c0c1858d120530061a082b297d7136c47180ff11412f6e2ca8e36901b16544064bd18b2e0bf25e7c5df20e12d7608c82ea8c0f40d481e84391e0513be34784ef0afd0fa638d860708050eae1f483ab0a82016237dc7130f9e1f8c5ae86fa97973a641058f16905f108c417853d07592f1e34b8d368fef0c441e243e18cba12c21bec7f707c20df49344bc38e3a33c41f584c7183a07ac03b805f177b0b6c94a45c18e3a0fac26381eb0b810e4e00981a10726002a5dbcb35082602c43ed872900dd2e8606280a496332c649438d5c973f0984145419f83d60fac0cf4b97803e1c3a255c3d709552e2e1c6865d25ad2cee86c8285216110667af84191ed1) (q (ReplayFast.packedGroup 6 0x185455343b394f20f0c22284930e62171403885d9000e00140d08299076612b43e4853f04d6126c15b817b0d460d2415882d300ba34ec0ef86ce89372a144cd43b383420a642ea84090ab611142498a79093613d41d980e124c20d9c1b98d6c87670adc1e1873100e205a44cd83b3132d124e53c83c30baa1024038829b000e00140d089b5009626e42498299015225d41d889bf093613d44dd82b701ca05a44ca44938b8a01c414d85d9000e132c2568b21137614e415b867b132a1bfc0b480e31199119e4a1822b03e605c44dd80e512e911962ea844308090d7e1af82fc8857088c49d44158d1643ca1ccc95b12be0e444ac439788f6354218ac205040e213c4058d828383176400385d515d612c20d4c4590e61031e2f187308153068414c829b0e620a344ba407183523b440549159038201c495f8599101501c60e0907d018e01c489b856b062a43d42f18efd22850c568a68d0922aa136c2ce859f073227f45188907096a12dc45384651b2a1f6c8de8467072d07060e0907d018e4554054915900e244dc0d48ed121ea0014251856705fa202c8a68d0913d60c5426d83990722276465884870856221c51581fd170a4b1a1ccd0f509261fc43fc91bd19d60e648a183c917f50706063915501524564038913703523b4483e85bd0ace202c8a68d0903820c5687a85e3150e450a0e0c4db0a6e14d44ec8a0b072234ba063c5d9000e188c06385bd0ad212bc29a84b0818f188c87a85d9018e07042b4831508a107060638623015245642ec80070a0612c4309859b09fd031e20a81c100e244dc0d48ed121ea408438987cd018e298c53384b3228637941cc83cb08162b1473a40c783523b4417e80c70e691056311914d038201c489b907d21ea3ce411984d9204210540bc8c2b2286299c5ea856907ea241a26cc623229a07042ec80070e2a299c2819143096210e426c47158c461764003856909620c542848a7b2285188e054915903523b4483e90f5257e109c21b8add1e7210548108d75088b1764003835b09ee044a054c1a1216e01c489b81a91da243d42ec8007000a081c054915503821c4c5c281f519c23ce473a914d088a031453c835b00b111162ea8445080a10242ad8496838343d42ec85d5004600ac0138f392286408453383150b6215a2054c1a1216e081c038913703523b4483e90f50baa123c5c281f51e7239d406280a90056009c8a190210b62362c8a68d090ad610344f540a9a1ea068485b8207170a3ce438787130f261f8c0fb8cc90456453422b80a880e306a476880050baa01c48ac842d038207f404486ff0c4507060d48ed121ea068485b8b851e722b140fa8e7480e30a6c83e81a91da201c48aa90f5034242dc10381f5170a39d479c8ac5081610948a68d950d3a1f6c3f187730e2a0702038cfb121ea068485b85d9000e001401784cd22ba0a6414489751b0e45644498a6903ea00ac0138e75228601c48104d878bb2001c002802f099a132487a85d50dfa10b462f848705fa299c228c5e3228506a60d4913708a200141d48d8721ea068485b81f507d639d2228c1a9226e361c83e90f5081611448a1802b1b1136568a68d0907f1114600284aa8353361c83e90f5034242dc0d4840b03ea39d4228802300563ce48a18d8b004e40826c5c0f908b63592228cd871b1106a60d090b71b0e41f487a81f51cea06a42288d898e121cac6c44451a1ea008c01580271e72450c81080f908b6089a0d4d0f5034242dc6c381f51cea175420b840f22b2453420384050b32159c0d48d190e1e3ce40158451228506a66c381a1216e1de40d481d5038a0fbc6ba4d89a3663ec22dbc65d095e16dc1f04d878342081485b4d83a2b20bcc84a4c2581da30926c0c48705f92c8632e8b210ab612ba682c4431a09312626686cd06ea0e920cdc5f903363124310445588f60bfa222c44508a935fe24580a89af316cc1b6863e9aeb17ec2028407088635aa05cc0b902312f461108763044501ee06d807a8ebf12143af4a498f8a1b741918b4e8e63422c1799142844b1cc418f82248953133432d84a88fa30a8c52444ed89da1f42285c013176513e628584f887ab0eb41ea92468b6b17e420f8bd10b6935be27d82fc842717dc2fa83090c960c1410988fa9a73217428484b323de0f82670c7e31a712a1e6708a87078935b6377823d0c7d35ae2ad82fc9ad3107c17e4b3b85122cea6b3ce2d1cc2042471f4d6587860f1c286837a8f1b4b0c3c64d6185022f626afc6bb03de06d26aec29105f520be1eb8be086df108c41783ad06de135240eceeb103a1c6a6adc5410229356629c85ec9aaf135492342e184ba0b826aac00f03712fee2aa8bfb0925354629e82fc9a9f1784770470b840e1c2a326c64d0c71352e5a2863a9a8f08ac8f94bb5a3c210345da4d458036102c8da90c101d207f41c8815d16d6021e05780869a8348345c84abf881e2afc8f54d3f8976305a69ec7090e261f7469cc7cd255134d629d8bd0917b0d0c45e4b7d8a462df2695c2df009e483a692c38924b1011e023804f113e002a690c04f0221347e2c9818c9a3b01dc9274d158b26062a65bc2d3196d344e29b85148beb17dc2fa4be782be2f9a1d1c3a302b534368f6867125be14f422ac45505f9342e26584f50951341622982fc9a0334140138d009a0b341477d801d1c09) (ReplayFast.packedGroup 6 0xbf213bc3dd00e20bcc14d85d90ace0ba44e182fd0a7615042a389bf137627242488143119a498c13b867f0cca468a1eec06308a6018c0a08493000e0a6c03882f3000a345c2cc89c30b3a140c08c829f173a3d2c2aa8f5086cb0bf4230853b0a8a0f121aac5990b690ba62ea85bf0ace32b213bc97511e205144c241418bb2001c603406380e20504179806282d706845a28cce80c70504031810993121cc2031c10900c6299c1e3850d0ce104260a0807105e605ac031814102121764003827706b60bf4787909108721cc41e1926d07ba32fc929813884ef0504031849302d61364787909108721cc439785e1213105ae0318569028201c40d089fd06aa10242498ccb21260bbc17484d91a923c3c8488d4d01e208cc01185510a9a257453088fd03161da43b791ff10c605ac37188d5140a498c1a5897b047a09dc11f83648813018c2b4835513fa04242ec800706b60bf478790730466257420880630ad2001c2ec84b1028220144e9869f0a1212d21aac14105e601c2031c5d50812050408480631a6a16d41e3855b0b361cc4277820380e20a6c2ec80070d56046425a8203134630dc6058902840701c4271817585e6424a031c5d5081210140a08109034216fc2e284210906121420f84810ace088c42783c30e621ef45a292530c6e05d44e9834b15b23174907850918f6234403188c68283042414d85d5034226e40a084050812080c4ab84970b9616d4210841f06aa10aa2e5c1410baa1024101859b0c7d16d62ec80070ace0d6c17e435583fa0f1c2ea840503421084242841f09020d5463d4497834234d429d85b508421214111887912760d5604a8bca840717540a08409080a0a6c4dc810903422d145b0893b06aa18dc10184831a690d56003829b000a345c2ec81a10b360d2c2b38d4306b621e424b8d6901262f2a101c29b137e001c00281411a2e064c0d08b4516c224ec03885d9139a0d54379833f132a1aac08c80ff0d1e15fc809900110ca07fc150820282830a6c4dc81090bb2001c0028d17028215a45b387010b3626fc4e685cb06aa2654355811901fe1a3c30345cb828215a42cd8a908283042438a853b0282167c17e85cb0a7628bc17e45cb8b3e494c4e9834b0d2a2b64621414182121c5429d829b138626e400380051a2e164c4e68a91067e494c37188630ede04dc0788b45067e0a6c68a81410b951c5600385d9096219c408c871506aa2a4238ac715000e1764258867102321a5c38b80f3022e194238bc71502120a6c4dc89bf000e176425889c3078e042c1d889b50a8a175431d86e71b011c5608480070bb212c4338811905aa29d41598349152104262ea81090b7218fc00385d511222a222dcc0070a4f044c402811089df18fc1aac5d5168a494c2dc86368213042414d8007000a175438a848f06aa012c68b8717138615a45b3859b137e273407b85270c7e1cd427789948e2f0a6c4dc8007000a345c3af85d90a9612c44dc89570132175478280f50e2e26523afc54b000e0a6c0028d17168a1cd44ca80f50ebe01c40038fed186e3be421c8aa31fd51d7e0a185cba4c223321aac71502120d5425a85cb0e6a1a7e00385d90a9612c4257853500e20bcc8488f0f20e60a8c4cd88f307ea10e404989990e6221dc2428aa48b9712d42a58071000e0bcc8488f0f20e60a8c1198af312ba0adc55184390e6112d603882f31fe50d5608484b50f3a172c5b389fd120e024c44383550132259a1aac5d506aa1a7c6a14355a4a62d14038829b0342096c2dc823d06aa2ada2e5c715091e04242ec80070baa12c41e385690e62166c5488b4524a618dc2dc85cb0bc6318a2e5c007000a27e42e58a051156149c27744b58e2a042425a856914ce165c3af87308fb7315c4b1475f821201c417990911e1e41cc1198439096e257439ac17b01e512d638a85d9000e175425888b5120e03d44d3817b100a12d238ac1090ce315ac14d8007000a1364311c9c31a2e13fc281c5030aaa3d440bc90468a073d2c0bc903e89ff124c0388ff3195e3c3a26cc49300e20bcc4e88ff304f63c3a249c56b00e20a6c34189c306470bcc839410980e20a6c2ec80070baa1024191856714e2166c1e3811309b21aac08484e5137e268c1798c368213136408485d5064629c4003811300e212dc24944d98baa0c8c53880070812159c089859b02f612d6079863e8927175453883c70812159c2cd85d915222d1492986370b721794355868914d504262ea83230812159c2cd86370baa101400284b500b2102419185670b7e124c13180d3084a29c40038113078e166c03885d90bce1a8c15b868909b2440488e9013021241c226cc00702260adc0388a6b096f238c1518beb157112d624985d5064610242b3859b03422c3431f44938baa0c8c20485670b361014002805d09261d7c5484493800a01742ea832314e2001c204856702260f1c2cd854b0342077c2f985f10072192c25a84930ce2088c25b8bcb118e383a25bc1a104460f1c2ec874d11d22d142dc86c119161aac186849a896b0f1c038829b0bb22d946b3874d168a16e4355830d132a126c398449380e22ddc73b8e5b1c6229cc73d43238baa1024202855b06460dec00282fd090a01640d084830be22c3451743b383be3812191c5d5080a176400381a10766132c25685390cfe19ec19186dd0526)))) (q (q (ReplayFast.packedGroup 6 0x9fc10c414580c60a6c0478957047603f4342808d000e001401c8699056226fc078858d1a2e0cfc71b408f8dbe03f4342806305361754115833d18e218fc22b845f159a0bf44e185872402217c91d86b90536018c22f82fd01fa1a142ec8007000a2724351853b011e012a07ec0710536176400380051a2e03f44e681450c6a274c1a585bd0b3e166c56a89bf021229d42588b09132a139407f82a50f49051614d80fd139a001c0028d1700c601c44ab80ad014a237422b845f0c560bfc5668d370dde271c28f89c3132a0da41b582470b12050c5e080f5181614ec4514143853626544ab833b00c602340388007000a06840c7876b0eda1d3c3cf8237054206fc48d8c8103e21ecc02540fd800e0a6c0028d1700c602342ca833f01fa050c4ca82b701e22b8a0a1c0070536001468b833f0b2a018c0468071054e2b8a07ec0070536001468b833f0b2a018c04680712402218c3b7830b031a03c415b899501ea03f460588a30a76351c0544109800e316415b4103852619fa054c0ad11ba167417e406385360514084806306ea16740a1844305fa14e4054880d12ad02a614d81450212018c2ce814308860bf429a89bb0a720dd40028b51089e040c003804b0152345c0ba899501ea26d4038818b0a32278c0e082a5198e401c1c889b6831727242ec86850d4a18ac4e38247081105d6081829b000a001c0a2804b00c604241ba89b50a6202a468b859d0286201439a82b70d3227344ab868513920cf42ca82cf0886480417e885f0a6a48ec4dd86af0a56197c40d8b4d12e905160a1807105e641cc2f1844f0e6104260a1806308a6040c031829b0bb2001c0c58145095a0e5c08489bf01ee26d405483b5206d042608180a9096a0c5439a87db00e20bcc08441458316040c14d8567049603dc398817509c6287c4818145131105d60ba807081ef001c00280f70095092e054806302860ba417e835506ca05ec39a85d50ace101c14d81a1096a0f7421283570496088c1648bcb12750f762ec83dd08231a8c31586e905620b4c2f7440988e64bda1eec53f0d6e2ccc4dd43658bb21ae435343558316040c054807105360adc18a84b5132a26fc27282a520a10c564718beb1161062e7bb81428153040c00381130206001c088806306ea050c0818005015211fc23e82e900b214242f882d3248a0dac0c240a980c616741ba818b05fa111427d84fd0a7202a413bc2d30be502a60a185d500c616742b3840705fa14e429a8375000a2d4414d85d903420acc1b3836b04ee3474149867f196602a213bc103000a068402c81f10be5062e0a1810300c6001c92984431122114c17e8113022213f415941438206018c0038143031609dc18a811284ef018c081818b08f6001423f80590286068458681df04ee39a218ad253000e224408882b30d3227c213bc0630286062c223847b08fe040c038829b0e6a09dc15180c71329062e0a180630c5e062c1ba859d042f356417e418b842e124c03181430c6a040c038829b0bb2001c0c581130e6a12dc35584b5164e1e920c5c2170926018c0a18635020601c42308315078a29d415b8311096e1a241ed41438206018c0038143042e124c0c581130b3a35bc230421780c6176400381410c262da4230418b8316050c031810300e20a6c10b82a306aa0d942ce846105fa13cc26c43658536018c08181430316085c03882a306aa1764003861309b10d5600380050096265415b83150b3a03de4df80f71a2d0c562ec846109f21fdc3514217853612d44ab82331e09062e0a18063159a040c14d85d9000e001417f85b916c6085c257818b096a188a0c5c5d900c62b34003814305fe2d8c10b84af0926040c2dc807105360a8c0c5880509b226520c5c0630b422a1a0a1c063020601c42ec80070b7e171423f847b028616e453b818b178e09dc64d8613096e124a13bc00500b20a6c00384b51c7a06a602589b5006e21e20c5c9f100c5050e031847d0baa18e2084c10920e5040e0a1810300c6110c317845305fa15143c841438206050c03185d9000e09dc0d49073021223b40c5835b02820bf422080c6831701c417789d120e60fcc2ea82e906aa101c18a8967126216243e2896f0ab2202438f827b031506a614d8957059208cc23f835508a607044e182fd20d614ec2a081a884ef050c78741a9937e12444dd410382863c3c081829b0352255c03182c9046611fc249814106c906a62ec8063000e050c08181a906ca11ec23c82770c26136c2479073159a046c03882ef02123c3c4b388ed12b6008c2b7849d0546311213bc00507522ddc839909302123c3c4ac895b0046178c38983911b0a1cc20d4c063131206a2084c2331e1d040e0a180630206042422c844706c9040e14d8063000e001468b822b028610dc0388103136e11e41b2859d0282124c27f81191aa60a7c5ce8f0882070a6c0318635139a0cfc0c9862f138e2b344e1856f08de09dc081887884ef18d44e69253168a11fc2d6814f06ca26d44ca859d16fa26fa081c29b168a018c31789c704ee2b344e18635139a0cfc2c4810284ef17f42ff86dd1395050e031807105360bcc1ee8277159a0d9423f8143119a10241648b4524c1102614d807105e609dc0318acd07ba0d9423f847d138e11e44db8143119a21e43018a4f127509de1ee80630bb2001c13b835b0886) (ReplayFast.packedGroup 6 0x38b2031c071048e00e4029822b0b3a176416c85ed011e18ac17e86a50a3e14d403180f702c2235c23341619542471440740f786e200e42ec867f0db6091c15e89ad132a25cc4cf89af060619942bb816080c739a480a811d1f41014e2ec806312b2014c07b8071113605cc4aa8203030e00e416c824712da17b44a989570c5609ac4b886a50829080e2ce85f30a720c3a0c3c1a103e2098c43980371cd105ce0d082b702f61a6458185f281ef018c4ac808d008204f4002802d01ee017444d88ed0a6203f44aa81730682201a07ec33701ea061c3bb40f78b3a001429d82fd08fe0f4402d40538bc6014a031c0530bc6028c03180710152077c73440a98342095c406803903e1014e02980a901ee115c2ce8563221e13cc22d40f78082001c06bca9302b502a602980d712aa01c444d845d01ee4022038c59d01f9014e22e805300e200140d0806312ae080c02e805906ba02a413189cf12622dec36042038a7602a2031c0050146016429d88c880a7112c06b859d0baa0bf429d820300c616c427980530ac62a4c4ac889b12aa0c3401d8037122a21cc1319245048f0da41c040638b3a0bf429a85390bb2068403142038b3a0bf429c80d70bb2074e56786a481af0adc34c89f101ae07061a082f703070dc4158407185ce01c415b869913e2035e0b9817b056e1a640a288050b3a0bf428f853509ea035c40682b70d0a25644b6889b10e60b3c23a80370fa9035e0468041027a001c05180d712b225c4476895f02b6054c03080751586158c4ad83990ed20fcc23685750fca106a0b9c2b70d3205143428805011a010409e8007000a017402c815b105611fc2d4896d113625c4476852d059e2b0c10e86b0828b167429d81438c020bf2038c59d00e203f629d8a5680e3167452b82e700a640dc29c853500e220344aa407180e2028c44d80f781ea23b2038c5d9000a068402c8063993220344a9867f0519014e2ce8041000e17542d8845b09e6012e2b1815a808303dc0258063028a03dc0258203048e03dc025804103ae070411380fc8083050c03181a1030601040298cb68083060c0a182570316091c11580f7009601c445284b5004e0a8c0e988a10f024734343817300720b644d689730a660a0402085e10705010607b80710096060c0a182570316229425a82a30456009c0e987830e4e0f240318041015e029a0b9c04b0306050c12b80f702e649120c5c2df0fad060e0c580f70096018c0468071000e2484473833103060a7c15182a514be12d43b7811910c6167c901892e8307062c0c185bd01ee012c48c824b096a3594063424b81ee012c07882b71e42031a0c1c91f0baa1014490818b0b02012c031808d00e20bbc179909107ea249c5b3859b11ce24bc3c28d110305091e4e8804a8383012c03882f31c91062e07b804b03160bf48dd80c68317062c0a180630476070402580f704070f0c06341c18bb217540d085430bd20fbc29b8637196e0ae20c5c04b031600e462185f305fa0f7c07e418b8286018c11d8007014e063417e818b05660ac427e86b90226063e2a285f2831b1224570418b828603dc0258071031614e435c854714ea12dc25a418b8286012c2f785f30c5a0f7c6588a7904061cc20b9c227018d03f607e8730828b1174063414380c6012c0a180fd08ba1cc20a1c0ad00c503f62f180f780960c8c038408f88fa35fa025c0630536023c07b804b138e18ac056404b853603f42ec804b011e1b9c03180f718e20bf426f89bb0a3e26544ab83350d0a02340388007000a175432082470c76115c56689c3095e124c15181bf1236051443c82631a2e16240c781430ed600e416c923b139214ac4ba414580c603dc087c0af014903de14d808f0c6a26e407b89bf0b1603f437385d900961ba415c899500c6023400380051a2e0cdc07f818f0eda1fbc08789b50a862c1c17e40f78536023c31a89b90c5a271c23486f901fa1b9c02589950d0a018c0468007000a1a544e482c31a2e029c0c98593066e32c44da81730a5e20ec42287ed18ca205421e818d07e6153c2b489c2811f0a6c4e6808f12ae012c2ec80fd0d4a1aac29c899506721a14031808d00e2001c00285d51a2e2324572859501460bf490089b90a02218c538876f09260a8c52f404b81fa1a14031808d0536001c00280f706a605144e4818b100a273468b808f0b2a255c900823b10be218c3b7830b01e20ac416a8c110095051607e829b0d2e05144e6418b81ee03f414d85d90d5a1a8c0c586350c56255c12389c6831703f42ec86ad0d461ba407b80630536062c15880ad05a618b448d8251138d062e14d89b901fa176435686a30dce26fc292868500c6023400380f102ea26d40898b070a8a0bf20bac58b0762043c40184f081ef0a6c07e8175139a1a5c4e48805137e149403186e9000e03dc1588113031602b4052862b190217ba0c5c0fd0d0a018c14d86350c5a26e405389c7190211a448d8843059903de003829b000a345c07e8175139a1a5c4e486f7100a26fc3428063011a01c415e82d505a2012c07b897503160cec4ab86350c5a26e44e3846925ed062e2c78193031e1dac632874f0f6a09f41ff417581fa1a14031808d00e20a6c00380050de6023c4ab823b028a272468b81930b2a0cfc900885f10c6216c91d876f061603c415882bd05aa0b443da804b12ea)) (q (ReplayFast.packedGroup 6 0xb8c62e82fc80e300dc03882ff0a8e2b3a038c03705be171409b4037808e05cc01b847f00e2028c2d08345032d028e03881a1014605cc01b826303e2010400381450b32055418d823f06ba05da11fc0710382011c0a283150b322a4c020800702aa17643558037014617545d48075080e18e42f382178d1206a63d29012828b01c40e085d9008e1aac17380a3034200dc23f814503aa175417e81a914fa0c5410186390c961a24824870b200106a603881c10bb2011c35582e702e6028c0d0803704c607c40a283c506ba0c541018689206a404c8008ea50056061e10292a680e305cc051803708fe0514023812905fa06a411f82b7042e061c0384203847e0adc18a8005034214fc35e92470532080a038c263175208f4038423f8bb219b210bc1a9056e085c406834c842f0adc1b381a9006e11fc09482fd02e606840a28047000a14fc35e9247052a0c54101ccb516662b5c503899f0d1e286a0d4c03708fe04a417e81730342051402383c50082001c002863502b6054c27083a9032e0d9c1a48365062a18ac2f681870a7e1af43ec829516661d7465a8a07133e0aa456b41978bb20ac415c81970ddd00de0b981450146011c0208007000a01649228bef06d60dcc0bd82f7006e065c2218ac102b500de0b980a3000a0164922836b06e60bdc094817b04ca08fc52980a9008e1bbc0d480b5006d06a60028059000e080c04780f70352001402c808f10ce0c0c10b81f31905085e4f084e913a9080e4338955132e22844ca8877135611d4163832f106100de002805912e625dc44f8875006e023a0b9c0a3008e00e41698369048e04a42ec86a70dde05ca0e9c31520a1061e0948041000e061a0a2c145008e17642f6862b0d460adc0b9c31502e31a248284145828a028c02383c5000a175401c85e703a611e423f8059248a294c1b98621010a1b740928e630bc63a0a0a2c04701460f1400285d5005a051401c85e703a64914529847908fe0dcc0bd8621010a1b7409283152066178c8074145814600b40548007008e1764256814103aa0f140d08bef0bda0dc4169824708fa18ac35382fd0d121324265864b11de05c40a2811d1fc105167b4902b209a40d458c9000814705cc0518145008e17cc01c81d305620d1c46e417381460704020800702b6051405181c1025205ca0c3c15b02e7115c2b140a3808e05140b98315014611fc046800500ba0f142f98197030e05840e9803b09ca0aa4828403b924a22c401d89d483a71764003814106bd061e18a8e331c5a061c0ee41978bb21aac35c82fe830f38b4020813d011e38ec48c8955134623cc27382cb04621dec3234173828a17c431780a4828b001402e814503be011c1e28173062a38cc2f18e2c82e717c423e80470bb20adc0e0812905fa18ac336416783821aaa0a2c0470baa11fc58780d50f560dac1b9817b05ee04a417e863906ca1bba094c041000e16640ad40478b3a011c6468aed008f0f4402341258baa18843028360808f00142ce8041000e068402382fd08fa11e423f805911c217b4042803903e20dac1b982f71b59014e233817112be03944a940478b3a14e40a28bef0bda18ac00280530b8a0164653806103da20340168535008e18642ec8007034201c4173818706ce0a4c33f86db02522fe43ec84af196a04945998a41194609043218b86825314d429c851f008204f4003815501c205cc2bc819702ce334409441878082001c00282fb073a0c6c0aa808902e71dc427984e080e301040038153069a01c20a2c5390b8a014c00286190082001c1bc8371048e056c0a9817703de03542f6864b11ae32e404240f792b2226c01b887280c7178c146404780a6001430c859d0082176c2ec800703421cd415b817b0d320704169815b02a61a140f8802d0bda11f417e84f90b52147c29d84f50ee2016458087d90f3619ec41c875d0bc60a344bb8047131625e423682cf0fa9014e02080070342014c15b817b0d3207040a2806305a607c4158835d06ce36b2031c053190e0ada029c59d000a018c35f80530bb203dc2f3862b0d4903de2ce844b042d018e2ce80630a72295a031c06317ed014e031859d01ee0bf429c805317ed058654f88a0811f0c340478e5880e305bc17d40538b3a03dc17e853900c6014c11585ed02c201c4315834c80e30d9c17e853b06ba00b40d0834505260bf429a853b0a72147c0468041027a176400380050cfe05dc36d815501c201c4247856110d6065c668812902e61d2c07e8c65158626c20b0c59d01ee0bf429d800500ba018c0f6835d005a14d429c851f011a010400386ef05f60c040b08317063a0c6c0aa80e100e2123c2b0886b0af2061c0cbc8ad18da065a0c3c041027a33440b9872101fa232a0b0c0630b3a03dc17e853b000a01740f682fb005a14d429c851f00a608ac0468041027a001c0ad8153099e0c841948071091e05c4668817301fa26b44b9899f02c226ba0b9c007000a24344788901121e058607284c480e3175428c85b10ac5018e029822b0b3a01040038371048e018c03880f705fa14ec1ae8dac80e31674020800718e2115c17e84f50095018e01c85d903a600e403880631176228412388a306d216742ec86ef01ee22fc17e868b0a6a22b42f982d9113e19fc135866522b5018e01c80630be503de2ce85c50892146a047c30d1592) (q (ReplayFast.packedGroup 6 0x18840548329186219d425686db05c201845e6832b14ea04641a480450186288c51a89dd121625ac44585230de6163404885a30941030e4478645105a09343f580c310f6220420e887c849f00140a6847f00b611e423e85d50342020c12784190c420c9c1d3424f800a11e423f808308fa0f1402080070342088c032812f0dba092e18e8152825f0684111812e847f001423c847f010611f402a8039034219d46608419031701940928ee4829b1eb402a412f824a234a07cc041000e16640aa40a988f211f402a85d5083219cc62f4063806e001c094811906820bda02ac12f00aa00140a6805d03de018a051cc6d008e25f2031c0a9006e001402a814d00ba068440680a301f201042ec800719be044430c853509fa13dc0c28c0106ce054c532867f02ee01cc3ae80630481053602a8037000e04442f980f785a62fba054c0a300aa00dc07885d9000a06840c5853b0a6a016411f80a917de2b2c1b882470cfe1b6c46b82410d9e011c07b8467029909064ba895303e624d211fc0550be5062e01b804119be04be0518055025e00da0a1c6d102b5028e02a80a3048e050a051c0550146050e094814281470154051859d028505061b5837305ed03fe18d815105ee2a4c1a2863881cf273c1b582f6814700dc2ec8007023230043518b5305fd015601b85d9000e0dd423d805505fe0bf43518c05025101561ba80370082151466f404798da285c3318a12806f011c15b85d9006e0dd40e0812906221042023c03706ea176402386ab0d4e16841884047806e0dd402a81d5008e028c2a186890c5617ba051c047006e11ec1ba85d505fe0bf4344859901cd011e02a8047006e0dd405180ff0b7a29e411f83ef031503fe0518055006e0dd407f8315038e404a07fc03708f60bf40948247026d028e023803708f6028c12582fd0b32050409480ff134e2a4c479824700a225540528877048202442488f4e84970fbc01b40a380aa011c01b837501462fac0c5c1a1202640040eb8e3a81ff00dc1ba831501fd028e01b847b0a8a04e417e82470251015601b847b06ea062c48c85eb01461a2407f824b05fa04a418a824700aa04e2125c03706ea062c48c85eb01461a2407f80470a8a2faa051c47b0b420bfc05186ee847f2a1c0cbc89509c9062e023803706ea010400381970b321684094815506360bdc1b5818b01fe1a2434785eb125d062e18a818b15cd065e023803708f60dd418882fd0a8a2fac07f86890d1a1bbc051892c81ff0f6c01b40a383420da41b580a2808f00dc23d83750bb206840238a290b420bfc18882b90c560da41b592ed124a028e1f781f0808f00dc1ba85d50dbe011c05186890622039e2f28129152618e2051c03706ea176436f86ab1346457c894807185464142023c5d9006e0dd436f86ab134611ec2cc831105fa1a242a2853d1162281c02388db01c63ebc5508f9e808f176436f86ab008205444df83151206210480f4037808204f40028047006e01c405182df1902065c073823f133a092c1d480ff13aa220c51489e7128e11c4379824f0b32054448188db152a126428f8b56849f0b7c640888313ce019c3798471033217542038a1f1092161c3f48c2c81ff26742ec86ab05be32041e28007049e26c44f989e1111a2544236852300ce03fc2588a5c81ff010409e8151122223942c780ff19421262127c99d0bb21aac16f8c81078a0104127868f020209440a8806514763b12128c68f0bb2001c2ea84b1080e13945ab88950351093e2c686f3000a0ea4020813d0baa265c43b8999126e148c236819900ce1264465824102a21fa420388488497028c01b82df049508fe01b80a305be08fc125c137032e00dc05182df190201c402385d9000e147c2a3835b0a821a242708a59020227544418a29144a281c4c08a1f08ea0664379852b0ada161c972423f81ce00dc05182df1902011c1e28041000a17544a6808502a22d54052840716c604da073c197006e028c16f8c8100e2011c2ec8005034208fc0738763010a299466d8137252a0bac33f85fd0a3e1a2436d8101144e28944c0857b102d08fe0948197006e028c16f8c8100e2011c2ec8007000a11e417e851f0a8e0d6c2a0868909c2491c52c8101143e19fc4ea8883145226fc5038cf708ea10ea073c0710bb2011c0cb86ab006e028c16f8c81078a001c00283a901ce08fc2598521095a092c2ba8251049e21ec43b846d16fd094627289b113c20aa41c89135054640aa127c52104a226544da8339049d09460cc852108e215d4379858d102a218c199824f0afe265a127c58d0de60e7c3e98471033215d41c8824f0d1215f2127c2e3005a0f4a125c0710bb2011c0cb8007096612b42908129006e028c16f8c810baa17244cc887d136e27cc23a868f033210ec08089eb05fa11942b1423f806e028c16f8071047e4a5450d423f832e00dc05182df047e090694a899e847f039c0238197006e028c3478101049d039e023803701460b7c6408c2d110627544f380050752010409e81a1072208fc4a3825d19b6487c10f83a1064e17f44c088db01ce289a11fc0671da5065e0518071008e17642ea82b710561a8c2f3863882e70d641c887e6814717cc175803680e300dc03880a3028b151c2f940a3808e00dc2d0807101460da400282fd1812483a051c5d90146064415c40a38a8e) (ReplayFast.packedGroup 6 0x41348f686e512f901fe020815103420a6401b80070baa166c1d189d3080a47b40568075196a1d3439b8b2e808f06842ec867b0532001c2568037008217540e082b702f6054c351816f0b360d242b182fb080a01fc03a80a724a61d3412080470e6e3c620ccc04119be176400381990307070415b81530d4605dc1a481828333010466f85d9062a1a9c07d817706ce066207dc5d90d4e068414c8041000e054c07d829d0d1106668288c030d11040e2cb88c481a300dc06892b1015903f61a2863e81770104003815280ab015405d80fd03320bf43778a4d006e0104003810302a60ca43cd86db03a6158c95f817683a717640038a7909ea0d6c26585488333166c0814173a06a44341519140829b00dc1e381a112e6126c7e191410502432a07ec0bb149a015402085d9000e054c19486db02e60bf40cc85bb0cfe03f416882b309fa0ac207ec007008229340a983290db6176433f81990a7614dc28f865f0f3600dc0e981e1042e086407e8a010d16281207ec0370baa03f40468099029a1e5c11e4219921a1a2c48840fd865a010409e8d1f043a03f210bc9c90d16273207ec041027a085c45d80fd005a326210bc2c30d6507860038041149a054c19486db0cbe00dc09e899b114226b44ca89b111e6164466881e10f0a4a4c3b541e191e600dc4cd808d01262bcc6a1887683a7001c08885d90d4a0104526815306521b6c01b865f2252074c4cd88a1135a26544d88219066620ec42d920283a700dc1e18a99054629aa0ccc5d9000e1a8c08481190d12019c0e94173800e010405d8a4d02a60ca436d879b020601542ec80050baa16f42cb855d0d4604bc084811904ce19fc1e08c31252a134c37e8051017a494c6bc41038082001c0aa815b06520bda05dc055006e0104003836706d20dac36e80bb02060bf40c58173025f01042ec8cdf0d460adc097418b8082001c2cd834502b505ce2cb815b117a18920a6c97112da1a2c4aa413b854e0a044b9412f8bb21a4c45280c3062a085a081c3670db61b741b58369006e010400385bd0206132c09792bf0ac6056c45e8345152104be05d8041020614d466f836706d60da402a80370bb2001c0bb8153117a0d041a280ad09be0c5434480d30e9a3c0a081c3670db60da402a85d90342040a094c23b015902ee1b386db0dba0da402a80370082001c03382fd02524a5405d815b0b2e166c08c83470c4902ee1b483670dba0dac01b88bd017504a61b386db0bb213aa05dc3450c49019e2ec854109d5018e2de813a80ab018c33980550dba019c2a182fd0186298c2f280370082001c05d82f70746368a05dc0550dba00dc18240a9806e02ea033c0550dba019c05481c481ff010400380f8815300e401b80a881f30d141d140c3806e01042ea8ab080cf1eb402a86dd00ce05dc061807500e617d2073c0370786023c24d8e32818700dc36e80050baa068402c8c97017a31d42f840bd806e029a033c005006e015436e803900ce0174054c1ed060a0bea033c041006e068433a80630ce6038435e82fd14a200e40038005248e015436e85d500ce491413185e714a60dac040862105ee10c42af815880cf00142f887ab11ee1854041806502510156020800700a9018e02080070db60156194824a806f010401b805500c6019c05480f901ce02f40318067000a02a402a81a1018619d401c85d508fa11e423f80ff0c42016403286d70dba19cc1b980e103e204a60ef8df8817b018c03380050152030c07c88f702520bf423f8059017904a602a8037000e14e45f640c3815203e4031806700aa00dc02080c3025210640734129815203e4031806700aa00dc02081a10446039c07fc0a9000a11e452d40c381fe106406140ff815203e4031806700aa00dc02080e785fa14e466f40c38152001423e847908fe02140c540a98186018c03380050152167402a853905fa11fc02c847d007206841b983be8187018c03380050152167402a853905fa11fc02c847908fa05dc04280bd91c217c2054c06300ce00dc66f804080c701541ba80630621019e02a85470082001c00285d50252167417e847d08f211fc033808302a602a420c8621063a039a054c1290082001c033815502a601542a3859d05fa11e423f825f19de0194002859d05fa11e423f808308fa015401b85d903c208fc097868102fa32ea033c0550a8e04a42ce82fd08fe11e423e80410bb2001c00285d501fe056c054816f064a0ca4190812503c218843408ee5148e019a054c0550a8e04a42ce82fd08fe11e401c8005034202a40bb80850ffe04ea054c0550a8e04a42ce82fd08f211f42ea81a10c4202a4649821e8153175402a85470252167417e847d08f218840fe80a90bfa001c02080ff02b6152c23f8463007210dc030813b005a02f443d8881111621f429480c302e608ac2d740bd833202f431a814d04a62e920a6ca0f146a277448589ef0de616543f440bd817a030c485809112d503fe02a85470252167417e847d0082175407f412980aa151c0a682fd00c704a4031831b01f1053601b814d00aa00e40038005034211f423c847f00b6093c126879b19b602146878177024a0d9c7728067148e06cc128c2b30231019e43a893500ce25e2126c24f000a053423f805b08f20ea423e8463006e00b402a854701e2010409e85d9000e17540d085fd0832))))) (q (q (q (ReplayFast.packedGroup 6 0x11c29d82fd0b2e035c05640478076001c0238545017a014405c8134808f00ec02a80370082001c023807f0072151c17e8581017602f40ad80ad1902166c0298a7505d5014e01b80ad00a602342ec86850d560d1c0a782b106020c8407880950dea02d4069808f11f22f6c4f0407f808e00ec01b80410bb2001c03f86a70d460b541a482b114fe02b4053859b02a6053c17e816f025a034203fc037015a030c1a3834b00fd030e02380a9021201fe344807e8153010400386ef0b36056a03fc055008227d4054803b0bb2030c512807f177a19ec5038661235901fe51285d90cfa01fa061c04113ea011c01b83c70076001c0d0810105fa030c05d80bd0352014c133815b1a561574573819718e648c2054c037078e280c51389df135e28e41d8868d02e5011e01b8047048e00ec0538c810be5011e0a08247011a00ec02a8037008204f42a382fd0b0204ec2f380ad068618b428e82f706020c6402381c1180203c434280950dea02d4069808f12ee23e44f0891d015224f2069c037008204f450288fd12f624840548940816b010409e8903145226044a389250153064c0c4833f058a09246764095806e280c4ef8a27011f148c0ba40478076001c5ae403b80aa00dc02080050baa0684023803901a603f401d85e7028207c42f58227011e0d7409d89cf05fa187c29c853f0d7a0f9c35c8cdf02e228f421a8c01024a291c49f91a6811f011c01d80fd006e179c2ea8a7d0c7500ee07e80d3008e015401b8129011e0bf429c853f012a02b435c803a812b001402e804106862a4c3bf815101c100ee0038047011e0bf429c80fd0072300408a853f02e20014094805d006e0f0c18a80e703be00ec0b080d509ca09640ee80b51295023e002812900ba00dc1e180fd008e00e42ea80a9180222942f881670c661eac0ef808f133621dc4aa80951c1e2a6c24d416781fa011c01c80a91802229406180050252017401b83c3008202b4549812f0aba0c5407381a9007621a40b040a981fa011c01b80410bb202a4056813b152618b40978cdf02cd02a602380050252017407e80d3006e02a431987ab03be1d3435a8e14825303f4023854305fa1794094813b806e175405380ad1526166c51f4129808e03f42f280370baa04a46a582f6825303f401b834506862a4207ec041000e03f40ad40e18bb2068434080e1025205a47ce81d71f1504a62ec868101c2389207ec047025e00e401b8041000e00142ea815319be04a4158813b0b3618fc31b85e704b6179402e82fb01fa05bc63b413b808e04bc0208cdf007204a4158831501a60bf42a1853f02e205ec3778202825300dc094836b0082011c0978cdf006e00142ea813b0b360d241a582fd062a150c31d85e71a7601743a683b282f71adc827413b86d60104023812f19be00dc2ea80f7068e03f431b412f8b2e2ec207ec0470bce176400286ab062a179469d805d03be039a07bc0371521034e02380f70cbe034a07bc0f7008e05c407e8fd70342197c14c812f12fa12e40d08299000a3eec7d092470bd6245c67881d71c5104be0d08f8e81fb03dc32f812f05063e440d085e10bc603f47d7412f8cbe06847bf85e11f1a178c07ec4a7051903de32f804703420a6406980f712fa0a1414490b681ef011c32f80d302e201540d0829901ee03f425f84bd1676011c0b88039025e04ec36141718082176400384af0aba2ec4256413b913e011c2ec812f05fa04ec2cb859b0d5504ee342803712f600e40208007027611dc0ad88f113262a4c07a8a8e8277176437386aa825f00dc00285430a720f0c92387c922c103de32f804700820bb466f80f681fb25cc4d78667133d034e01c80070a7e034c17e84d50ae61b0a07bc047007200dc2ea82b705621a5c51940d3808214fc17e855d09a901fe4c086632359014e0d0832500e6155a023c0370082001c2ea804702aa056c549831b01fa0bda023c055006e01042ec85d50342011c2cb85a902060bf433d8299014601fc09780e102a2034c27e84f70ac610141788053068e06142f9405383420a6402940d38342176402a80470b5219ec14c80050206165c17e80a300fe04bc07080370baa0adc0bd85f309ea20ac07b8563015a0164202807501a504be01b83c311fd01fe02385a900aa06842ec867b0532028c01b8103078623fc02a80470b52040c2cb82fd025e001c08885d90cf6068400283d50532028c01b80410baa03840a8807f0be613d42b1840505e2014c12b834b0c5a08f430f8cd5014d01fe0d0829900fe46b2097c1a10bb219ec14c80a30d4a449c2f091ac80ff06848ae904f02764392023c04119be011c097817100fd060e140885882e317643538041000e0a742cd815305720d9c0bb412f808217640038182808f0154023804119be1764003812f03820adc0bd81530d4605bc1a485b304ee0bea0b4c1a1053200dc1e38917155e0a32097c055008e010466f8037078e176400381a1062a1a9c0b48153048e0a74097868905fa40d47b4901f200214f41408ba30f9105a62ec86a7062a0154023804119be00dc1e381a102de01fc2cd85b305720da4149867d206e00dc0d0849b0f922cbc6138b8d02d103ee01b83c70342263a03fc5d90d4e0c540208cdf02e1011e0208cdf0bb2001c0d0867b095a0a640cc8047062a1a9c07d807f025e1a242b1904515ae) (ReplayFast.packedGroup 6 0x7c2129c34305ed066e211819a849f0dcc57c424d8ba22fc20b0c38d02c1092e2de8516849312f41be4241818a029a11fd2610105088e2598b2a843f4764136421d818a2bdc1b880a517ae2b4210cd1f7187a214210bc79f0f61084e1018cd71f79080e7de80971f6d063e1e4818e83e32e1c65484bb22a1078600e8b2c83bf074c71141dd85ce338a0e9c1a10301065e0cb81998e1e1de40cc40bd8e261f348da80bd2371074638987e3081e37245ff41cf8e1e32f43d38272839319e414180e6838b102c1848bd70be9070600e80271c6906ae0f68b9e8353178c34d41a183a207243a8419994c2070c8f54197839e07243c68a42832700747094191881a2ce2060c3870181063e259817e830b1c740c28cf0831b1554634418b961612cc1d6840b0d39028e0518b8483130f5c60a4185896628da0c0c28101c105ee68c82f30f2905de2128b131a1905d6141816682e700747074171802a109496f840706da0ea20b4c0db01fd0306008800a8173193c230407f89664302032c06520e500de32e803680cb01fc05c85e3018201948454167803a1fea032c77d034e032c83e8ff31c92019484b40c1a0aa41643be80cb1fc6009c15180c11ed903ee10281f480cf0fac03340cb834e0f5c031407fa106032c05c906101f605a483e9097050630a47f985110d8e129403f40fba0c2059c0b4909100aa03ec6c1907b0c863fba02ac65900aa1cbc28886310f1d059e32c85e3211603561c48128819702e406a908120ae41d40b380ca82d70a0413741678cba141c2828fe90d8e0a8c72081d70ea23dc206ad09302ce02e40b4865d01aa42520b4c5e32115059e05c815121250016002850a82c300149414151800a2e2a0a6c0050db105160028b22828300142d5407d800a01f209ec005242904ee0028bb2827300145c14135800a2c5a094c00525ad0496002926a82470014644411f800a2d02084c00515010406002870481ff001459e400b800a002a07ec0050bb903ee10380d281ef0384073c1c903a21d4a070d1b9038e30ea06bc01d24bd0356282811f16b22a8a069c40d103a12cc5da92890d8a09d40d940d1840e07d2065c5e320fd032614087fa818700141c392d68183263461d40b98172426205ec1d503fa02ee0e28a6f0be902a600280a88173178483940b58c12161409140a99c862c5c75440a38816023a04ac5f70ec9023e0fe85f480ff12e41418ab30355019e008805d025a355a032c2830071018e00283870cb21ad45408b730be60b4c5f8405f99e62f3202ac005093d014e60e8cf1177a07ac38e83eb033e2f0c37882d7090a017a023c4a903021b343c7859b06f5010667282931dd500ee00b84aa8073075c1518752806f16f42b48d0a806b132c590400795f60162002c007007600d42408005090a016402085c515f500d601a803700a6175431d86370696001c064803a806b00dc029800700760fb424640078076193c01d80370baa068431d8007161a095c9228039160e17b2003c03b031a011c01a80550076077c240800680ab00dc2ea86370c760d2c01a816d168a00ec00285f10902021431086dd00c500d601d80370baa00d46618404806b015401b803b019616fc2ea863b0c6e274c1a580050342019c0ef8481051617bc681803905f61d8c10982230dae00d40928c8500ca1e2c1908a4712f1019e01d85f1090200ec06585bf006e175431d863713a60d2c00281a1051617bc01c82fb0ec6084c11186d700c7049474940558076032c04680370baa18ec495886f018221bc495803b0baa06840ef8481123e180c01a80550bfa253c47d4055800a06845e84047808200ec2e2920f05c631f2020c03b0c9e00dc2ea80410c6d00d644b8871006a244a020c0470b71001e01b8041000e00142ea86370c762d141a582f702da054c0428176808f011c029c64f0075011e023803b0b7e00dc02080070baa18dc31d834b0dde142402980a7090a10142b180d680a700dc2ea86370c760d2c01d85bf0dde1a549298b52808f001c08c8047006e00ec329848b014e03cc01d8037145d011e003811905aa00ec01b85bf0baa18dc5e38b528077001c02980630232018c01b8053078e011c01d80410bb2001c00285d503420bac353808f012a01fc17e86ef06b615042a2806700aa0d9c1a280ff14b2491c49f8153080a0a340bb82f100ea126c3ae874d054a303203fc5bd211a01fa04ac08f01ed015602985d900c600ec17586a700aa15042a2806714b2028c07d814d224a0a8c8ad408f80a61764031803b05d61a9c0238055000e0014929816b026e4a541b1867d0b7a151405189d3028a491c3448a7d22520534652915a80ff0104003818b0b3649da031c047006e1754277803b05aa018c020800706920ac409682fd0b36056c0aa81410709018e029803b0bb201fc03182e30d461a9c1a4819080c700dc02980470082001c2ea8063011e0bf408c815b0b3613ba047c03b0a8e151452a4063807606840a0843f00c60bf42a3818e80c7014c03f8aef00c600ea03fc0530076001c03f854101720f0203fc03b00fe023c907813918dd023e2ec8055007601fc171867b056e014c1b4824705b602a40518689235901fe0298037000e175453a81190c7e0d240844053807600dc02080070baa14ec17e85970b3e056c549863e808f00ec01b8041000e)) (q (ReplayFast.packedGroup 6 0xb0219ec01d1d090ce63258b5e8667008c00e8e1082e7008c0b941cb8bc6072a09ac1351dad0b060f583eb05810cc62f1918882e700ac0b9406783d6019a196c5e10647178c8c742f18bc2463a164c01505e105de26882c882e305dc0b84031834600c214ac4d1184901261f98048812f134404b40b381b634e2051cf1d06360c6405190c5089e02ca051d0ab0632433414a838901460c8c011832d0bc204e4873432da186438c92f8f8e864b008c77a432380460342051c3190146433218ed2910ff232aa051c31d06360c8c52090c300460c9487180a31b810c966ea90c28647008c3898cdd21ca3e3c3fc8cfe863b0c6486b844f21990c6e18c84d121990c662f190aa862f3ff42688ff8810f07f4043431582c2055a07ec65d01f90c4621c8b34861f3f3409c8fca833710b463341578c96066a07ec38b013f17ec07e406d8a96006400087290162027c1fa806d02ba055a186c5150d4d0c2e26691ec8613462407691648407080c0768fb282c317ec0b040ad99ba341c26d84370159017e13a805e8607113c08342ff9a8a215217cc1391fb50bc61a882fc85db183c6d042c9a2ce00cc89740fb800609c48f387a709661f8407d40b3859242c200dc01b023a02ca171c08106422b42123c24702b50b5e062800d15ed0b36062800d00ad0a4614886808597056c1c28154859300cc86742c78e36339436e409f8032027a162c70d0002478c8de849509b60f141e48b148573197400a80dd005e132402683e10aba0bf4154c4290c91013628081f9009909ce09684fd19bd08d638982278f9e1f8c3e683bc83f30f942dd41f5870e0044080842d018a2aaa0efcd270d25073e2128a82839303742b08b70835b47c41bb418980060dbc17c413b884604ea01ac5fb08d616dc01a8d6a827731243f9410d802a04ea068c71301a103ee90583f8806300c40198cdd09b6341c21b84ab002a335c1f9818917fa01942a58b1e815b1c4c68d87e3015903463fc87e307ae337468384db086e2ab2056c3f709664b62018c0310bc202b40e980d10bc200740fa8bd503fa102c20685f5235503461138e26815b0b2c018d1030066089c73480311f41027625c87be80630a0425d8d4123a61d1401887128067134486e809d0066089c26880d1015a04340ba80fb1dbe032c6a740ad89a23b0410282271cc2072400c801b1e4e40347cc8281035a1dd48d88a4303f208ac17380ad014a49f42248754839335847cc40d1813a2bfc113810d03920074000877303ae13445c880d08393027457f8227013a00cc00a811f021a13448068bf50ef244645b680d081a713441c48edf02723b8204ec0d3013a13441c482c902ce1784140880102f704e47ea40d3813a1344068828102ce43ec305911881a33e640688fd0813b089c26881df1cc100ce1f984d100ca00cc85184d1044e394c00e817b10321eec78a8ffd244e436a019c3f300ca00cc0e7809d05e6072426883d70dfa3b0410280d30c51073e26881cf1ac605ec11a85cc839f0bcc88c867701a70a047cc409d844e0432019c3f300ca027406982f30066072600e81ce806713441f9806505e6027406982b903923e6414082710f4e2fd4019900d00aa328a0e4c4d1071243ec0ba813922e1034e11384d1071239840e485e11d1a04e4747409d87e60194268809d01a644640bd823481a72d6c1038d632236034c87d423589a244647a68819244e410204ec4d10b9a2d0c6b1879320b643ea043c40b0e121d5c90381790296051c1fa815d010e0272086c4d11d21041e08684d1020e01248a282a9046a041c02490af071204d41398eca855303b40d3912c84e7041c0248205222a2e147984235820e43b4024c1a7021a041c11a804901da44da024c107046a0124268912f184a1b1c1f185e122a60aa406a4235820e01241c48135046a44dc76886c709b64b347d84235871204d4268912f21623b3420782051b1e1e4c62791151e6501260d3810d04e6041c024822f81da43a2024c389045e002c5f0845d0092029a117c389026a041c01690e91ae635c478f909b1d72081455f840f1b1e1de43c981ad148607e4162822f046a0c0c3dc4273820e13448774107821a069c11390d7044e09cc16384d107120b3404b8135020e178416b86c70a223f3c611903e85af44547a44107820e3b72166c22704e60b1c166916b1f6a1b1c1f184db0a224094151875117ba07545889168859b178413942c789a2433c7e385e123261b1c2888121207109ce163822709a20e2487c90a1012e04d475f82051f2e09cc25d8ab4858f089c2689110844f069c08682d7059a0b1c171840f032e089a171c2c7059a0b8c75081d31d6d0ba625d87be85c7134404b82ce85af043426882cd012e0b1c16782d721ba103c6c98a4303862afa16bc4d11dc50b3e1c48134844f3e3c25d86c7044e136c21b8cf4859b043416382cd21861b1c2888fbb024240b2166c2c7059717848bd42c7a2060b242688389012e04d41638ec68593134488f42c7881e48a47d042c389763e3a15cc4d1223e17848d242a98d222c02150c15f01d10a7680a8c471f4109ce13b90a084db09b4140827283c7078c6aa4295889e435a13fc65d01f909de1408f9684e70a14853426d993a3dfa133c5e11d2d098e13a90c084bf26cc796410d821a0e24007800a84b3196457e41f1871e) (q (ReplayFast.packedGroup 6 0x134407e832c800b006c03385e10bc6026c06b81f1027a0a54002413d8bc2178c04d913b0bf6183460b845723ae3cba06bc5e3089e02fc8954067803617842f180670137134407e914080cf113c7d2801b0bc6113c0da8ec9227644fc89e8e6b04160c745c2854b14963cba021c16922c9008e1c6809a8037006c0118043011e45b42688f4b232a0c948cc40438046006c0218067027a012406b816507863f5c7dd8fdf09724a6c1af8fda82cb0d7c0248165032245e48d484bb07064a6a0c8c04900260a1425e8c290e6605a41c1925f064a3d4a0b4d083023e40b20b2c19322e6468c63591a081af3ec41af804902ca035c89b83251e71035e8ab8e7101ae44ca0b2d12f03264544635914e827b178c7e2916507664622033c4d10bc6019c04ec4c703fa2e147a240678bc617841c281688047006c021802300cd01b600984aa80cf00ec2f18fc50bc602548a180670bc617840b98f4504660cc48c684bd050a3a148c59291170a00048f988370412080439f82ef0cd5008e00d80430bc2178c01184d100260aa41648f45065a134432e82b90a021b9c39886ab053e2e72011c4d11e5e4504011823305721cc48f9401b8086004c00d806d013a023c083813d02ca01f48b48fb522ce0d4c73c8285097a489c3e8902482cb44b40769144813b178c268918080db006c02181c100260274036807d009208c473e409d86be027400981eb183a316c0b282cc813b178c04e83bf1f823efc7de81911f6507061af85e3002601b42688169024a0aea0b4c4d10bc63f14268809d8bc645948c5918d067a31aa036c35f002601b409e8295226d01b603685e31f4a44ec1d9912a80db178c2f084d1227e3e948a0912b06be44f420680b307022bd200dc0430026006c255808e8037010c009806d003603141d583eb1aad006e00984ab0bc63f1404e85e30026006c626918d050a05a407887a101fd05a68c68e8519f640da00dc5e31d020ed48c2801b050a03fc5c9903080db05a403684d10bc63f1424784d10bc63a1400d9036813b004c2f184ab2285026e06d86c880fb025c09e406780ce2f0a036c38d1786131c38e80db00f9010e0fc8043036a072c2f085e300da3b747e785e1011e03bc04d809c81df00740e08333244e3a2204ed16d233201a6000873f0e1e1e9c3c98285097e2bd461980ef039a01a40fb409b8076023e2f1918080db3b2c7d39149229644e48a28e6d01aa00ec25e801d17be44b40478f308087010c02484d1075e026c01d836506c601b47ef809d1f7501b6174804909a245e473e8231050a0c7400e8f3b10b2334c119806c86c73a847698ee71c0212f400e8362813700ec7d884d100923b441ea8e6f22a2026c8974225844a0f3a021c1f90bc6450c0da85e30bc23b64021838522ca0cf48c48ae90f5d010e0218385066106b60d681cd187502d62f1801d25221f8c40f80010e52104c10581ad0ec24a8405a83f883f307e40838225065907e60fc83d30762465476e91991d1645b48cb84b9003a2eb21d8c5e307620d941ed83dd0f7e12ec25c8fde87bb45dc73e820b04622e1479d43db9d42380477280d71da50d962f18ee306ca45ca1eaced122ba44dc65487be87a707e426885e307633b647e2918d23160cf41d8916483f304cc0fc85e30076450c8c08043a31a3f141428043049b30a481b41f98266178c0fc803b231107e6268833d09a20cb42f181f90e62005c1ba92a71db2082c89e41f981ba005c32e802f09a23f14268870f0f4e20d48c684b309a2093435681f9053e30cc8a1424d8cd20a148a141f98cba048c12686a70d2607e21aac02b00463cfa16bc01306a9003e0f582d7001d0f465bc8d130b850f3e2f085e322c50f1e01580231de10f160158027206d0f0e011801d1c050f061c585f925950efe015801d1c410cf6015833c877b00ac95643b580564aba1d9c4bb06be462c92f91bf0046007421b8f4504823a1204dc40f003a2bd2021c017070e3a148c6831d0202026a01ec01d004e38f200dc01d0bc20e3c08e8bf51a521c1c3c987410e4a23ac0fe81f703860734021803d188e006c29184750b1e13b41e743b1897e2eb21d4c343033d0e5e11d845f0dda18f20f1d04b21823a4a0cfc2fb0422078a099c19f0751003e00781eb098e307462d83970e7a0b6c09941bf924626840df89608753003c0f584c707d6316c39e805a874f03b48184225874606d600781eb098e307462d8225052e0b740da43a3801e07ac26386b518b61944369437782c213346d092470902030c219423189a200748b987130ff23eec8bc8bd31a4501be1bb8413166a08ac5f9806e845b17e4211837e841f47cc42c92a7045a08c413c827d041d0e8620b8b36873f3b6466283c90d6a2ca4580918a87334acc24280a685771cc426382bb18390e5e0dc8c5b0e7a015a13fc38d04fd0e162688384839713440a881ca870b05448c741d18cba07421c1c023003a385a1a6c34d02b61bac2b143818056009c80b437da3ae46342fd881086eb216413a86a103790dbe015801d1cfd0db636d861e86bf086c1af927e811f37045d68b850816023c4294365881e46240838bd5003a3a421b1cd8d1db10d860118333020e3cf21afc5f706710d6e0838e6c8327008c0c94359889e459a036c2e700d90d5610881b886a71784227916a86a308ec052433f80ce) (ReplayFast.packedGroup 6 0x158a03ac19d001201d40a1838d0bae0e2c0da41bf871a00242eb838b02de05540dac5631172165c3554075871a175c1c4819d021600241c385d3071600341b3834d068a1a94355853916f236440aa82eb09a606c403a87d9036a01740df86b50bca2ccc310809d10ae0a8c1038938836b0a4c1c683870ba6179c35a86210db606d442b8b33040e02741518938836b25fc4f28a19142217fc46041b1800e17ac57b419d87160e342b5829b018f031c0ce89c4818f0e24063419d871a0e241c58820821708ac1c5819d168a094c08581ad801a06b411e80cd04ae2bda0d6c38d0012175c1c483470dd2023c355815b0a7236420cec22b033a0e34004838b001a08e411d806f05f605bc44e8b46833b0e2c085c065013a0bcc0fd879307160e341c4856b0536271462a810a8327261c49481a5129106461908b4682f70d1c05240218042009c79640d19a0203420bac139225105ce25d8b3082d303643f9842306ae110c6828799074a16a46ad416785b60b7c0dd41658cb21ad477584030d261a9c1f685ba805700ac1b04157934a22cc07a8904828b146465184e5141104d606288c8823f1b6c0d840ad800a02b4065c01b218502b600280a309a2437454684db007a1c4c3fc82c3092900f6002844f003a00f40838e56807b00f42278107070500f600e844f020e3a2c01e8e75244e00c200dc5e1000a006c06580ad089e466a056c3d7023e001400d80cb0062457a00dc3d7023e006c7ef81a71c5205d47d8401b826a007400d844f23320f5c26880ad2345006e00d813587ae047c0d38e95051204d40be8266826b069c71e8c291ce9006e1eb811f03ae006c0ce8be8803713440d383d7023e3f5c8d1801b1d21047e0028be10145042626890090bbe0544809410399b6021206ad103070e034e0849126816b177c894409d8bc2457c25384508137028c268882f217901f609a8e8280f70fac588406f82ae158a031cb71186a001403183e50205017e38787130e121e4c3f1872b00dd010e42e850900f5006e14481668027004c06b8211251e067a002c01b089e0cb400d81410009006e021838900fa017c00d80050cbe1784187407d80be001403e927f0436026c06a85f70cde06c204dc07d0036017c10d84c7000a027493f8095098617d4182848107e22d8c11d8abb0dd20e5203ec09b0712001402f810709a2006c2f0807d02f6034405a8b2d1d41017e00d805f1f9d01b635a8659013a004c3748259058e1e3c352827509661eda02fc01b1fb6017c036801b0086004c0a28fba80db006c7ed804300be041c00d8ea100da01f62f0801d004e0f0c70c92271c4d01b62098bd51f75017e01d80438036008e2f18fc48037178401180050712010c02f85e10086466c00280230086006c0b4806d020e03bc04e86590d6a004c12c86e904ea33e4352406d802613441ad9145229644b425d805504b2098c80c401b8046010c1c480050bc2006c02fc1392335006e0b48023020e010c2f080ef09a246548b684bb00362eb48cb401b8046134402185e100da46540b4916d09760ebc002801b1db60154751805f0fa101b601181070086178407784d11d96451c8a2803b074245b2021c02307120014021806d002602542f080d300fa02d2069c5e10086008c00283890272457a036c0230712001402181070bc205a403680b509761efc09c8ee8816b04e48bd406d8bc20014268865f01a63a440f091728087008c08380b500da05942f0800502e6004c0c8801d008612ec1ba929b1b0646ac08f825904ea078a021c3af002600141ba917b05e6010c1cd8258832301f473e41739cea007489b84bb253645620b2c5e109a2001474892910f9a207c8b98165165246920b4c03b004501b6011806d016b008c083803b09a205a40b98e7d1da602d48bb417389761efc1ed41699d223b8c05a91a082cb13448d0408f868e211a023c165008d008e011808e82cb1404164409d802607a410882d7037a07946ae402382ca178c04e85e30046026c00985c10bc6026c0b28451000a025400982a91d0a3d141788c410cb21ad416382590f4e077c20041658136004c00281e902ca05cc2f1802388a2026c03081a3004605a42fe927f04ea37446e6916523120cf425d8b931852083c2b8908b03ba40da0b4d1652316462419e925e8047004c002838d0cb6008c09483bd000a196c8b2918b06ea05a469e41738bc6114404d8005012a004c1c3817323120cb46268259211609d4080824c82e7004c15481e90cb6368426682c91492491c33d82910bca0e5c66c416981ba1cc20b2c4c7042203141a84157818a117c053409b8bc646042f1809b000a0bc41d1833d000a1c4c3e6881f073e0cb204dc09b027b178c8b2409b81360e1c00285e32316178409c918e81af079c92a409b8266178c76c91810bc602d4742406983d630741f58861067d019e19c8b4e80373b540838dfc800b006c22785e31f8a006c0028393036a026c2288067003600142fc80d700d20ed43fa817280d3178c03487131a7e461206bc5e3003600141c98ed88137178c00d800502ae4592033c01b000a0f0432e832c800b006c22785e31f8a006c03385e3000a17ec8c4858306fa1692002c01b089e178c7e285e30036001405f9164800b001404d81330449026e2f1918d0bc6462c14285e31db20cf40d640678036)))) (q (q (ReplayFast.packedGroup 6 0x2e246748681022f328c4bf89f7051a10e409a40a182de34c40a240838102033406785d3000e016c31d80450dce1ba4038838d070e0e2c006864b03de179c17d8563085e0214041816f1a621a0c0d5811481070e3400485d7071602241228082810b330460940818ba6001c02d863b001a020404280a08103174c003805b0c76011437483870716003463f808105f61d8c327864b085d020e1ce8082810b174c003805b0c76011437385451b01020e0ac816480b7011437386e901f20234006823d04ae095404180cd00b602142a2837a81f3001c03882411e5901160038241008901be1a480f9023204b43e1404580de01141c680090712045c096812b0f86047c1a48118823f0e341c487c30012094208bc009008a149c03740f986920442050c0590bd2015a041c00d069608f406681b680df0114038838d1e5a001c1c4851909ca27ec482809901262594442834b019a08f2022c071000e174c31f8637168a096c079823d06860da41c68f2d01460e241c58293008a146427289fb134a27044c1826b026a10e4875404586860e3400483890716224408c812d0a26165c0ad806524c21a0c0a1400780e20e340048389071601bc03280a101f2001c02280a31e5a475408b859902320acc1b3834124c20a4c4148683026a27146348730808b03e40038083025a21fa003c007174203e4050838b00de001c038838d00120e1c2eb83890ba600340168b63023e045c2d08827023218e43518045055e134c2a980cd009e0bec1808ce519460a644b0890112fe2874491833b0de6090c6d24143938a242409f88de822f0e241c5800d022d047e1c4838b001a143c08bc46108fe11e441940f9871601bc032800700e203e2081c683121102861c5806f00ca001c03880a101f32e841c6838b018f15ac1c6838b018d02861b4806f06e20bd40038071071a0e2c01680f10256020c34282ad0d7615ac3418a2d12d227144d488b70a660cbc05540838012020c8ea811280df001c03880090712174c1c5806f019e0334062846116c62a6c2cc85a1048e01d61c680090bae0e2416581190d56405409b84e502ad01be00380a5000e01c41c6800907160034037836706d20dac14980f907120e2c5b1838d00120e1c2eb85d30c7211f42308a9b0b32134c16581190d56047a037c38907162d8c003800d00de0de41b880750442020422a8aba8103016c16f805880eb0e2400480850ee2050a037c38907162d8c00385d3001a01bc10a80850102128c0b785a10c9a0bea037c00907120e2c03784610b32050a037c00d08f211ec081805a80830e341c58562800f01c400483890716001c06780cd018a08f423083430b3201d40ad8064800f0024050800708be16645a2825302b5001e317838d00120e1c1c485d3071600340378b631be62d14230805b00b2001c23c82df022e0464269810323aa187402086da80df02841c6838b047601bc0048142814300341c58389071a01c41c38065049e01d4050823b0c5e174c4648565158a33345ca819301021bfc30f4193871a175c1c5861b042a2f140b2c683022902865a2846108f208fa03ac62f045610dc00485d308be23d479680f3014201d208fc1b1023d05161c6838b0ad61a0c0c940c78d06031a09ac27721d9047e1c683870bae0e2433f8144822b0e341c38ca309ae2832063cf2d1776405203ac119202901c604e80c700ea01c41c68389071601bc08a806505360bcc41089c4822b09cc09a40c780ea03140388083025604b408f80a7871a00241c480a7023216742894083818a0024166835d010637dc08a80c7023f05ec1594083904e029a03ac08300e9042e1c6838709a5031e004812b05a60452041c08306ce0da4149807101060abc1b385d7018e1ad40d98eeb02ca1a9c34985bb0caa1b72063c5d30106031c1b380a3071a0e1c1c484d70216081c2f1828d023e215c4bf40c780e2020c15781fd018e042e051838902160272063c5d70d6a06cc122861702c9020e04180c7033a0c7c5368d5f05f5067606381fd013a020c05180710712067417d83270366042e08585e3051a46d20cec2ad02560692063c0c7033906ae1c68387071606cc5e686d5065220f20d2c6bb05c9067604e80a30712042c2f1819d23720a047e2419d813a071c0e18933034a30ea085c38903420f1a041c08303560334063800d03da042c02d4083819a0dcc06383870ba60e2c006808304ba099404286db0c3e32442174083819a031c2e9800d00b6042c130808308f618ea041c373001a031c066805b02160e1c1bc821504c20e2c0ce842f0105067606380090ba649840a188b90c71042e1c3838b04d202142438657085d031e1c385d30716003411e8373019a095412b825b00b60214240828b06da10ba038c5d700e20da41b8810b0d76067435188b90012050c17b80c6833b01c4006810b036a0b54169805d0d760b441b885370bc606720dac6bb0bae1a9c3498d250262327a0cec38d070e0e245698bcd0db60a344c888232319042e2f0838914d60e3415b83890a32178c8a082a30216269203ac5e107120c8a038c38d00ea0adc1c4851900e226942f0810b87120e340858a970712138c8c7410b871229aa038c10b054a01c2085c389035101d608580751742028a03ac10b17420674085838d0012174c1c5807505620d241a0815b171e) (ReplayFast.packedGroup 6 0xac1b7917d03ea3b52047c059009e03b43d082f30006441487b8f950aaa313407d8281213d016602c8005221d016602780ed0f420bcc03c80db011e427c87b8059031219dc884408f8f42013c03c80db011e080c7c181891ac63efa047c0ed22ca036c0c490cd05e60a046b1818303b218a41aa801d1dae07f40e78e828107450c001818b03423f12040c0031dfd01e604780910132020c0408079204a025c817407981020264041809b00f2408c0bb81070aaa38c4630901480f3026c040809101da025c18b9085050201e480a409b8102024404d8097074d026e04c902c810302645ba85e301da02448068ff501023144140884d0212403a04cc08919ae40da049c5e3222d024604e9004811f001480a40898bc64052042c037224d020e80a85e3089e40da040cfe501ba403203cc0e7172501de2fd817080eb335c87d4073a1d2081c64786288097113c0254071a23e12ec881406f845e43ba031c09b2189016e09182d905ba0b442f786270d49015e0c181871151011e1de8b2521d500de02b84cd09a2443c01b885d016900de02b84d1221e405401b911702760724185912320e63b1c10583bb21e900de02b901509a2443c014865b070e00dc001801516e23b1c2a591c9087204a4796805f224500de1f9805709a2443c32d84cd0b9e368492380dd0902177c8948377006e011a02ccf95050243aa02bc4d10bc6133467882f1099a1c6c031827f19ca000c1764051823a1e8c694404f813a43aa025cc21222d01162058dd88083081c44c402185061c42009c2a709c600a42d38c3b01ca3112006c4bb0b8d001e006800b001a00b41c3838d000e068c002801306d20af40f38167192a035c63c82cd00ae07f403984d719460b4416e816d11b225844d088af124628540ca833504861bdc29981db0f121e1c6db8703024e0c1c01092a68027001c002838d01023cb41c480410096139428c8013202a00241c3800d120a05e402889fb0132024c4b28885008a0d1c4d280f511662a7402789d7037606e45de807300ee28240a989e907224192028c00701020e241c5800d00a211846f980cf062501461c4838b01022d8c1c6804100961464003800509ca241400990150012166451080890682269407a81371165012e02580c5014a012c11d80128097004c1c68007000a010480a80090bae0e241c58f2d009601141a5808f068e06b43558b790a7204bc69280890b3a271448489ff0e6205e421c909080970e241c685d30082004c2eb804b06820d1435286ab0a722a6c28a404b800e0014020901500260d9c028804b00b216f43758137000a0e2c1c6800900b64984037854b011101be0028f2d071a0e2c2b5890911be22dc0bc80e31edd016e00485d3171e056a02cc007000a01041c68387002601440258ca3001a1ad402c807903d60f62028c38d070e135c02886b500b3175c3ac86a680a30e341c38ad280970e2c1c3838d000e001402090150042004c263821b009643ec888929b2231012e1c58389070e0e342e98051009643da028c02107120e2c028910524f64422028c38d0712174c1c5804b89c628245bc86e90c7e2a6c2304013800e00141c68387002608440cf804b00b62d1426b8ca312c226f40f989448083001c0388041071a00241c4806f00ea01640038005071a010404185d300120e1c2eb8389001a021408c8d210222092c0dc80510a2601dc039859702aa134c04880450c7d02461c68009070e0e2c04489c5141a27b44ed839116ed02161b385d3029e18fa03ac059019e0104041836b000e00141c68009070e0e241c58b6323aa118408c81130b3216841a0804f00a2134c03a808902c6276c4e28a0d085e2ddc1c889ec80b3001c002838d0082020c79680090712174c1c5805902320d1c1a48341010a18e423e84610b3202244b4890901222222042c5d30c7d0166020800d010a04b429b8058810b47540038005071a3cb400483890ba60e2c2898597010a02240228a9a8113056c341408593fe2424049888881070024062817b0232029c29d811080830104040c0c506a2016e003800d0422067c0c881bc8083001c020805b00e307ac16b405b8bae0e242e9838b055e1ba4355863f0c722a6c05c404b800e00341088c3f033d01060038005071a00242eb838b168a01140cf834b011e0abc355850f0082056c34186b5022901160038b450751001e1c680090bae174c0388007008a03e4046804b0c7e18dc5a2825b047a03cc1b483430d56092c02d850f05260e341c5856307160e34004838702b61a0c5e6811480b7001c2eb804b008a0e3407c808d0ba618fc31b825b01e61aac004823d04960d0c1b4807107120e2c80a81ad1b2201940bc8102809703e4046804500e21ba43738081019a012c02d82fb010a0ac40414085808a0204373804b019e04b417e4083837e021202dc38d0bae0e2409581310d760b54186404b808a1b9c37480f9011a01c41c680090716016c1b882f701060ab40258085871a0e2c06380648107011402d800d0d76020c02e80810dce175c65886a680b701143748081019a0bec006808300ba1b9c02d8299010a33a4672405b808a1ba404080cd05f60034041805d0ba6001c02d863b0dce03e404680a300e20e341c383890716028408f8089064e0fbc0d9810b022d047e04680a3071a0e1c2eb83890716)) (q (ReplayFast.packedGroup 6 0x12ac011910f003a00a4011804b00120a047d040098012008c534912280130144011804b001e03b400e800900a600a42ef91290bee04e406a819b05062f6476340538046014400184ab221d014600780ed2206008e0118051001e03b47dd40518bc60014025801d0546008c0288053001e03b48b28023089e003c07681071cf9014e025828100720072028c00f01da007405190b906062a3472784db188d008e028804b003a008c2f1800309560a8c0b582810ea21e9c01c81d50e8601747424051800a000c25585e32199008e00184ab0045012e04e90f480830a7c037400f801e0274007801d00820374268804b00a220647b940518096010406e84d1001e014400e82a3004e0014140821f0bc2019407e908880a3012c00e800f000a010406e84d110324162025c5e3001f3e8487a8041009601448558059001e007401480031e01003e06e8e3f00ea445c00780dd00a6419400e8029089a41b4206929b1a5a2f3c57a870909660f24893881307d1003e06e805320ca007401480f10012000c7538075222e1d9c2078709224e1f7432d80d7056a3cb4094800e80a7037402b801d01e2014a028d0f5003a01040258059005203740288037224e0a1403b807b00fe2f3c860818f00b501fe01b9127050a007408e8029000634a4384885901d243043a387dd027e12cc08291ed075a0ee4908911680f72e4c8294077806e449c142805901ba007403b905305423ab203bc037224e0a1400e8029172600dc8938285003a01dc1e4807f02fd01de06e85df20e2016e32e8037003a000c93881d50376316c02d829680a343d4020804b00b20374028807720e60f2c00e80030776312c938407780b20f2c00e802901ba414c0518cbd16d608ac087407581ba015a028d0f5003a0104025805900520374001909d20ca35ec6bb80511d7601d40de8077037202bc0ea822880ef037400182e280eb07f41dd4051a1ea0074020804b00b200a400182a102be1c2413a828504f209f4028872b037a06ec89384b303fa075432d81af254a01ac938867f064e15d405b83cd05c2130419587c10ff9016626890eb09a2427c06e84d120ce0bcc00e8003249a4aac5fa81eb1cb9012e87a81a300820374268804b00ca419c02bc0fd179d013e32d809e80970104179804b009e015c02582f3003a016488b80771e5a0eec38782070f4e46bc56e807480ef016488b82f3003a0eec354814b040e152c405807581fa448202cc04b00b23cb4179801d0776021c93c4059809619e489380371f42440c1408fa10e1e1e4c06e801d01e2000c8dc81d5043a0bfc734404f8082012c17984d103063e52025c4d1003a00a488740418082012c87780052161012e436804b008321b40208f9921de013c8834041813a0074151886d00ea0104140809704de2f243a987a703fa07543e580bb00b101d64368212809f025c020404b809e012c04b90c5000a441a025c04b00ea441a025c0050095013e00e80f101be3e640028c18809742f4025804f000a178c031404b800a134401b804b0bc6306a027c01d0082013c140807300ee0a8c2f1826f0f4e1d0c01c875103aa017406e84d1003a20647214077850203740d1801d00ee01e401483151726019203cc4d1221d01de03b807905021344426910880f30374268906680ef03740d185df00ee019407e907080ef00dc893801d005219e2039d10309a204f2027c04109a2013c89585e321d1013e027807300ee43c40a88aa880ef178c039c4d1227a05440d490ea809f01cc268804e80e700dc00e80290bc618448934041808244bc87780030bc612ac89d40418082447a037ccd7003a03c400186590d6a1a4c1e886a680bb000c1f58cf10446017202cc01d054620fc8c1404b98520072020c121003b01e406d801d0082012c002805900de0274025406f812e01ba02cc05922c2113c0bb406f808201e406d830900b3178c02540418082012e00e807901b6447a020ccd7003a01e406d8330805745141408fc6803b00ac00184ab005601e4020804b01b203b406d8cd30039012e227802a803b041c076916d0d96007473e404181da010484e807901b601bc06c906500560204025404180f2036c03780ed1f260364832802b05020bcc13887a9009500ae01585e30f8e016401585e30082445c039884b0f262cfc0ff82f303f6178c0c6884b1e5a1e9c10c82710bbe0afc19a8237042e0aaa039c02b0bc6010488b807901b601bc001818b003e061472c4041808203b401585e300b201dc8748f9300e60bcc0c1828121fa007c5c08629084e2b7c72d404180b200ac2f180ed008243a47c98be31d7501062f1807901b60624020807b21e20d3c7cd407b8bc601e406d8189008243d40d185e305e6307c426870b003e0a0413685df03aa387403d8f9e80b300ac2f180ed00b2023c5a4909b1efe028c84e82f316962bc45258ead214a152c5f292130291023e01585e300f2036483985e31f42000c047924d0e5a48f42f180ed00f2036c88181892246024425984951516137404c80bf1d8d02663ad874305e6082c0af8ac7172e03ac0a383370155024600183ad23da102c5f38ec6811f178c87a405980560c6401585e321ea00ac2f191170bc61f1c001884b249900ae0769165011e01643d0804f00f23f140158083800a4332015c2f301060a040c1867703b2) (q (ReplayFast.packedGroup 6 0x3704461840d05f1002607b82830012000c01880551fbd0026001803102fa0f240028033050212ec6be808b0f4e0022001c0030bc2113c083806703023f3a001c003089e041c2f080051ca2028c7c290d5151a489c8e984db1ff61d2415187de8013071c0b54003889e000c1c785e1000a433c8c981071f8e00ac74381d700721d4c81c829f00aa05f400584d7053205cc1438bb8800f000c00085e1000a004c003803300c601142279193020e00ac3be8e87007240e2003c001000e0024227803f000a3ed40838e7921760a040eb80390ea6409414f8055001645a408d8abc8013006c0004007800201240048031001a20bc003400d800200240248e7d1f7600f40644009800a032a003c77d01a1000e00184d1000e004c76c4007800e065c00040078002001418d40038002000c268832c80070e34004800700861344001800d008e1c3c3bc800f013a005c8788f910e76449a007c15109a2004c178910e801b00440074003802a00640008013003a009c268802500ca000c0cc8ea916de3a6a001c025000a1344030800d0ac2202c00181610519000e15184d1071a00e45e482070005003603084d1071a003401c828302c2421a00ec00509a2028c5258561004a416200cc001002a009c15180050026134438787a7003230cc3438f8280331344007918c802b02242689036801f005400c80130cb6134403c83c5001e17841c2918a803300dc0394017813a426a00ac4d101264602009c5e30001000e001807c8023000c01a400f800634f2006c0030151002e0018c528013000c36440078006001a000c00922060004268910f0016445c006804f1d8d0036001800109a2443c006901500520024881800b222e177c0e89128801b0004268910f001a197405a400d80060024881800109a2443c0059117001a3b1c011871319c20062006c00922060004268910f0016445c20780b3016900260018009000200dc0089127024a001c8398ec7001e0034855400f80420022006cba721e9002600084d1221e002c88b8e69001a007c8818037224e003c8398009215619e487a40098002134488780b500060004005911709a2443c734800d2206005c0049015006e449c32e8fa1005e047469484b30e822c7487a400f8002002c88b84d1221e39a40069103009a3cb400f802d2246003c89482b900be3b1a007c0590001002600084d1221e010c05a4001801e000485580090076443a004c0012156003c0059117004239a488f8017070e002400f90150202062c8394001801e01747d0800f0002443c00e8ec71cd2007c00a40019f42003c0098f2d0002069c7344013905e003e88f8fa12206003c5d5910e801f440c88f8fa10976002c88b800f0081002e02980691f42014c0358ec70716002c009840b0846448c02e8e6900a242ac1068ce7254a3cb48398057006e447c004901507320ff40a640579f4201ac763800b0026108c891805100de42aa028c0030716015a005c00300a60e2c00f805b0015004e028912300da42ac7d0806b1d8e004c88f803700df2efc893406d8bf60dfa009c06d22521b842a58fa1160a004a036c5df00a501467d0805307160c542fc8357045a447c2a590ab04920142035c06b221e003c00e910280d70074034d1030bf60e2c2ef912904fe034c1db911e809f000c003800d1cd1004e0a09126801f000c1678013009e1344007911e80cf03bc1b7406584f60272027c38304bd01162688358807f0d4c1e7402590320272010c003000e04ca00cc021224500566b090f4801b0f2c00f870f0e261e4c3e68c2f2246003421b81c510a90036001801f0e260f2c11386fb223d00060468001221e003400a801d1d8e0114412400d8032134488f910300e20b12000c0030002445c00c80250872440c0068235223d000600090f4801b0f2c00640018502000400c8b93188230ec8398779053e2db489180bd02d2440a000c44f000600047639015221e04348818719223e0e2c58d804f224d000680a811d003202c462080010ef21c8c01f844f221e0f2c8818009223e2ebc04240159e5a005400880171d8e39a412f90ab1f42000c0008729016208140c3806b05ce05740af815320e5017600180c0804b10e40128c3908161c74734805d22462edc00e8ec680b70044734404d800610e42ef91290cba05448918a4507f60c442a58ec707c20134257402d89a2443c010c5df02a244a2004c029005a008485585df225219640618fa12246081c004402180423b1c01690f5012a177c0369128805b449c56d8fa08043008473484e3005233f46784021805a42ac39c80291b2e12cc5ec8b970bbe09d43bc91291dd643d40109126805b00b41d7838700ca448c2ef817500b5019639c8d9709662e6c2fe8a490bbe44a438d912717323e8202dc22d222e39a4887805b03fa2e5c02e8793086e303c0fb405d803e017461c840b18cd01761c381390169016e2fb806680b313442ef910e80af005c0054053889e443a028c0d3016901063df8ec68047000c00f80071cd1004e00e80132205007600180fe80273e842688ded223d003e6f78fa0801346d414090f4800700240288023001e123c00e80f12156000c7348c1d05820a3c03440038046014c00e800f00060144255910f09c61ce469191270096123c0788013053a0104894405380463e82004c00300a2) (ReplayFast.packedGroup 2 0x12c00280010006004c0e98fc4800b004c00180830001000e00080ad0002074c00080070012000c0188049000a00cc00584b3097238a47b58fdf119e00e2005c001000e00240028003006601246998d0101c200040038009000600c402483891a02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36789 : (runProg 6 (evenMask 217) (s36789,get4 s36789 0) p36789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h61 h67 h69 h74 h79 h83 h85 h89 h110 h114 h116 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s36789 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3719,Z7318,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u21 Z1099 21),Z4638,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1905,Z5659,Z1905,Z1905⟩,⟨Z2749,(R (R Z6730 u61 61) u125 125),Z2749,Z2749⟩⟩,⟨⟨(R Z294 u69 69),Z4022,Z7446,(R Z294 u69 69)⟩,⟨Z1315,Z4900,Z1315,Z1315⟩,⟨(R u112 Z2067 112),Z5994,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2997 u114 114),Z6849,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z532,(R Z4228 u79 79),(R Z7595 u83 83),Z532⟩,⟨Z1519,Z5104,Z1519,Z1519⟩,⟨Z2227,(R Z6206 u74 74),Z2227,Z2227⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7061,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z739,Z4446,(R (R Z7775 u61 61) u125 125),Z739⟩,⟨(R u96 Z1656 96),(R Z5242 u79 79),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,(R Z6414 u83 83),Z2401,Z2401⟩,⟨Z3503,(R Z7205 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R (R (R Z7352 u61 61) u89 89) u125 125),(R u1 Z99 1)⟩,⟨(R Z1143 u85 85),Z4676,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1954,Z5724,Z1954,Z1954⟩,⟨(R Z2783 u114 114),(R Z6755 u74 74),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z326 u5 5),Z4074,(R Z7493 u83 83),(R Z326 u5 5)⟩,⟨Z1362,(R Z4931 u79 79),Z1362,Z1362⟩,⟨Z2119,Z6039,Z2119,Z2119⟩,⟨Z3044,(R (R (R Z6916 u61 61) u74 74) u125 125),Z3044,Z3044⟩⟩,⟨⟨Z569,Z4282,(R Z7625 u83 83),Z569⟩,⟨(R u96 Z1557 96),Z5143,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z6254,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3341,(R Z7097 u83 83),Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4488,(R (R Z7826 u61 61) u125 125),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R Z5281 u79 79),Z1753,Z1753⟩,⟨(R u112 Z2435 112),(R Z6516 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3553,(R (R (R (R Z7226 u61 61) u74 74) u83 83) u125 125),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3861,Z7378,(R Z164 u2 2)⟩,⟨(R u32 Z1203 32),(R Z4734 u79 79),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2004,Z5816,Z2004,Z2004⟩,⟨Z2840,Z6783,Z2840,Z2840⟩⟩,⟨⟨Z378,(R Z4122 u79 79),Z7528,Z378⟩,⟨(R u32 Z1419 32),Z5014,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2157,Z6094,Z2157,Z2157⟩,⟨(R u116 Z3098 116),(R Z6964 u83 83),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z622,Z4338,(R Z7703 u89 89),Z622⟩,⟨(R u96 Z1599 96),Z5182,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),Z6314,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3417,Z7142,Z3417,Z3417⟩⟩,⟨⟨Z942,Z4532,Z942,Z942⟩,⟨(R Z1812 u115 115),Z5375,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2475 112),Z6576,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3620,(R Z7262 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3884,(R (R Z7410 u61 61) u125 125),Z247⟩,⟨(R u96 Z1242 96),(R Z4778 u79 79),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,Z5883,Z2025,Z2025⟩,⟨Z2958,(R Z6811 u83 83),Z2958,Z2958⟩⟩,⟨⟨Z471,Z4178,Z7559,Z471⟩,⟨(R u96 Z1457 96),(R Z5064 u79 79),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2203,(R Z6170 u74 74),Z2203,Z2203⟩,⟨(R (R Z3233 u55 55) u61 61),Z7020,(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨Z678,Z4396,Z7734,Z678⟩,⟨(R u32 Z1638 32),(R Z5212 u79 79),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2339,Z6373,Z2339,Z2339⟩,⟨Z3454,(R Z7180 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R Z1015 u52 52),Z4586,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1853,Z5508,Z1853,Z1853⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z6649 u61 61) u125 125),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3668,(R (R (R Z7292 u61 61) u74 74) u125 125),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3741,(R Z7323 u83 83),(R u65 Z32 65)⟩,⟨(R u21 Z1104 21),Z4652,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z1923 u69 69),Z5679,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6734,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z298 u69 69),Z4032,Z7459,(R Z298 u69 69)⟩,⟨Z1327,Z4911,Z1327,Z1327⟩,⟨(R u112 Z2074 112),Z6004,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3005,Z6861,Z3005,Z3005⟩⟩,⟨⟨(R Z538 u9 9),(R Z4236 u79 79),(R Z7600 u83 83),(R Z538 u9 9)⟩,⟨(R u32 Z1523 32),Z5117,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2231,(R Z6221 u74 74),Z2231,Z2231⟩,⟨Z3321,Z7074,Z3321,Z3321⟩⟩,⟨⟨Z746,Z4454,(R (R Z7781 u61 61) u125 125),Z746⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5258 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),(R Z6422 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3514,(R Z7210 u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,Z7359,(R u1 Z103 1)⟩,⟨Z1147,Z4690,Z1147,Z1147⟩,⟨Z1963,Z5744,Z1963,Z1963⟩,⟨(R u119 Z2816 119),(R (R (R Z6763 u61 61) u74 74) u125 125),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4086,(R Z7499 u83 83),(R (R Z349 u67 67) u69 69)⟩,⟨Z1380,Z4957,Z1380,Z1380⟩,⟨Z2130,Z6046,Z2130,Z2130⟩,⟨(R Z3050 u115 115),Z6937,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z591,Z4296,(R (R (R Z7632 u61 61) u83 83) u125 125),Z591⟩,⟨(R u96 Z1561 96),Z5147,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),Z6264,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3372,(R Z7102 u83 83),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4496,(R (R Z7847 u61 61) u125 125),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1761 u114 114),(R Z5298 u79 79),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2460 48),(R (R (R Z6532 u61 61) u89 89) u125 125),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3561,(R (R Z7241 u74 74) u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z180,Z3866,Z7390,Z180⟩,⟨(R u32 Z1212 32),Z4757,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2010,Z5851,Z2010,Z2010⟩,⟨(R Z2866 u52 52),(R (R Z6792 u61 61) u125 125),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z386,Z4138,Z7536,Z386⟩,⟨(R u32 Z1426 32),Z5046,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2164,(R Z6104 u74 74),Z2164,Z2164⟩,⟨Z3176,(R Z6983 u89 89),Z3176,Z3176⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4352,(R Z7709 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z5186,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2292,(R (R Z6345 u61 61) u125 125),Z2292,Z2292⟩,⟨Z3430,Z7150,Z3430,Z3430⟩⟩,⟨⟨(R u51 Z946 51),Z4542,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1818,Z5453,Z1818,Z1818⟩,⟨(R u112 Z2483 112),Z6592,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3637,(R Z7267 u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z267,Z3978,(R Z7415 u83 83),Z267⟩,⟨Z1250,Z4812,Z1250,Z1250⟩,⟨(R u48 Z2038 48),(R (R Z5951 u61 61) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6817 u61 61) u83 83) u125 125),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z4194 u79 79),(R (R Z7578 u83 83) u89 89),(R (R Z480 u2 2) u9 9)⟩,⟨(R u21 Z1471 21),(R Z5068 u79 79),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2208,(R Z6177 u74 74),Z2208,Z2208⟩,⟨(R u119 Z3255 119),(R (R Z7036 u61 61) u125 125),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z694,Z4404,Z7745,Z694⟩,⟨(R u96 Z1644 96),(R Z5217 u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6390,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3462,(R Z7186 u74 74),Z3462,Z3462⟩⟩,⟨⟨(R u116 Z1030 116),Z4600,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1859,Z5597,Z1859,Z1859⟩,⟨(R u116 Z2673 116),Z6682,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3675,Z7297,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3760,(R Z7329 u83 83),(R u65 Z65 65)⟩,⟨Z1133,Z4660,Z1133,Z1133⟩,⟨Z1933,Z5692,Z1933,Z1933⟩,⟨Z2769,Z6740,Z2769,Z2769⟩⟩,⟨⟨Z308,(R Z4054 u79 79),(R (R Z7467 u61 61) u125 125),Z308⟩,⟨Z1351,(R Z4922 u79 79),Z1351,Z1351⟩,⟨Z2084,Z6022,Z2084,Z2084⟩,⟨Z3028,(R (R Z6868 u61 61) u125 125),Z3028,Z3028⟩⟩,⟨⟨(R (R Z559 u67 67) u79 79),(R Z4250 u79 79),(R Z7605 u83 83),(R (R Z559 u67 67) u79 79)⟩,⟨(R u32 Z1533 32),Z5128,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2235,(R Z6228 u74 74),Z2235,Z2235⟩,⟨Z3326,(R Z7082 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z777,Z4464,Z7800,Z777⟩,⟨Z1723,(R Z5262 u79 79),Z1723,Z1723⟩,⟨(R u48 Z2409 48),(R Z6442 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3522,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z149,Z3842,Z7363,Z149⟩,⟨(R u21 Z1159 21),Z4706,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z1972 u110 110),Z5752,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u119 Z2827 119),Z6769,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z354,Z4098,(R Z7515 u89 89),Z354⟩,⟨(R (R Z1407 u83 83) u89 89),Z4980,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2135,Z6061,Z2135,Z2135⟩,⟨(R Z3077 u52 52),Z6950,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z611,Z4314,(R Z7692 u89 89),Z611⟩,⟨(R u32 Z1575 32),Z5160,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2260 48),Z6284,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3386,(R Z7120 u89 89),Z3386,Z3386⟩⟩,⟨⟨Z921,Z4510,Z921,Z921⟩,⟨Z1770,(R Z5306 u79 79),Z1770,Z1770⟩,⟨(R u48 Z2465 48),Z6552,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3577,(R (R (R (R Z7247 u61 61) u74 74) u89 89) u125 125),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z185,Z3875,(R (R Z7397 u61 61) u125 125),Z185⟩,⟨(R u32 Z1219 32),(R Z4768 u79 79),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z5862,Z2016,Z2016⟩,⟨(R u119 (R u116 Z2873 116) 119),Z6798,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z401,Z4150,Z7541,Z401⟩,⟨(R u96 Z1440 96),Z5055,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u110 110),Z6114,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3182 u61 61),(R (R (R Z6991 u61 61) u89 89) u125 125),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z654,Z4366,(R Z7715 u89 89),Z654⟩,⟨(R u32 Z1628 32),(R Z5194 u79 79),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2306,(R Z6350 u83 83),Z2306,Z2306⟩,⟨Z3436,(R (R Z7157 u61 61) u125 125),Z3436,Z3436⟩⟩,⟨⟨(R u51 Z956 51),Z4556,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1843 u52 52),Z5476,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2515 113),(R (R Z6599 u61 61) u125 125),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3652,(R Z7273 u74 74),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3990,(R Z7421 u83 83),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4854,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),(R Z5962 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2982,(R Z6836 u89 89),Z2982,Z2982⟩⟩,⟨⟨Z512,(R Z4202 u79 79),(R (R Z7583 u83 83) u89 89),Z512⟩,⟨(R u21 Z1480 21),(R Z5072 u79 79),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2214,(R (R Z6184 u74 74) u83 83),Z2214,Z2214⟩,⟨Z3264,(R Z7044 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4418,Z7751,(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1648 96),(R Z5226 u79 79),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),(R (R Z6405 u83 83) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3467,(R Z7192 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R Z1036 u83 83),Z4614,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1866,Z5610,Z1866,Z1866⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z6706 u61 61) u125 125),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3697,Z7305,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3764,(R Z7345 u89 89),(R u1 Z89 1)⟩,⟨Z1139,Z4668,Z1139,Z1139⟩,⟨Z1945,Z5706,Z1945,Z1945⟩,⟨Z2776,(R Z6748 u74 74),Z2776,Z2776⟩⟩,⟨⟨Z320,Z4064,(R (R Z7488 u61 61) u125 125),Z320⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z4927 u79 79),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6030,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z6887,Z3035,Z3035⟩⟩,⟨⟨(R (R Z564 u67 67) u79 79),Z4266,(R Z7613 u83 83),(R (R Z564 u67 67) u79 79)⟩,⟨(R u96 Z1547 96),Z5138,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2239,Z6238,Z2239,Z2239⟩,⟨Z3333,Z7092,Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4478,(R (R Z7816 u61 61) u125 125),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5266 u79 79),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z6494 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3528,(R (R Z7220 u74 74) u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3854,Z7370,Z160⟩,⟨(R u119 Z1184 119),Z4722,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1990,Z5807,Z1990,Z1990⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6776,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z366,Z4106,Z7522,Z366⟩,⟨(R Z1411 u83 83),Z4996,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2144,Z6074,Z2144,Z2144⟩,⟨(R u116 Z3086 116),(R (R Z6960 u83 83) u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z616,Z4324,(R Z7697 u89 89),Z616⟩,⟨(R u32 Z1579 32),Z5173,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),Z6294,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3395,(R (R (R Z7127 u61 61) u89 89) u125 125),Z3395,Z3395⟩⟩,⟨⟨(R Z932 u114 114),Z4522,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u51 Z1782 51),Z5345,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2469 48),Z6561,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3616,(R Z7252 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3879,Z7402,(R Z189 u67 67)⟩,⟨(R u96 Z1235 96),(R Z4773 u79 79),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2020 119),Z5870,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2921 113),(R (R Z6807 u83 83) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4164,Z7549,(R u65 Z443 65)⟩,⟨(R u96 Z1450 96),(R Z5059 u79 79),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6142,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R Z3206 u125 125),(R (R Z7008 u61 61) u125 125),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R Z669 u69 69),Z4382,(R (R (R Z7726 u61 61) u89 89) u125 125),(R Z669 u69 69)⟩,⟨(R u32 Z1633 32),(R Z5202 u79 79),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2319 u61 61),Z6365,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3446,(R (R Z7175 u74 74) u83 83),Z3446,Z3446⟩⟩,⟨⟨Z1001,Z4570,Z1001,Z1001⟩,⟨Z1848,Z5499,Z1848,Z1848⟩,⟨(R u113 Z2519 113),Z6636,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3660,(R Z7284 u74 74),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z290,Z4006,(R Z7437 u89 89),Z290⟩,⟨Z1310,Z4865,Z1310,Z1310⟩,⟨(R u112 Z2058 112),(R Z5980 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2991,Z6840,Z2991,Z2991⟩⟩,⟨⟨Z520,(R Z4214 u79 79),(R Z7589 u83 83),Z520⟩,⟨(R (R Z1515 u89 89) u125 125),Z5091,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2223,(R Z6194 u74 74),Z2223,Z2223⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7053,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z735,Z4434,(R (R Z7767 u61 61) u125 125),Z735⟩,⟨(R u96 Z1652 96),(R Z5236 u79 79),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),(R Z6410 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3495,(R Z7197 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4626,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5636,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R Z6714 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3706,Z7311,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R (R Z7319 u61 61) u125 125),(R u65 Z21 65)⟩,⟨(R u21 Z1100 21),Z4642,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1911,Z5661,Z1911,Z1911⟩,⟨Z2750,(R Z6731 u74 74),Z2750,Z2750⟩⟩,⟨⟨(R Z295 u69 69),Z4026,(R (R Z7452 u61 61) u125 125),(R Z295 u69 69)⟩,⟨Z1316,Z4903,Z1316,Z1316⟩,⟨(R u112 Z2070 112),Z5996,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2998 u114 114),Z6851,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z533 u9 9),(R Z4230 u79 79),(R (R (R Z7596 u61 61) u83 83) u125 125),(R Z533 u9 9)⟩,⟨(R u32 Z1520 32),Z5105,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2228,(R Z6208 u74 74),Z2228,Z2228⟩,⟨Z3317,Z7066,Z3317,Z3317⟩⟩,⟨⟨Z740,Z4448,Z7777,Z740⟩,⟨(R u96 Z1657 96),(R Z5247 u79 79),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),(R Z6415 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3505,(R Z7206 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,Z7353,(R u1 Z100 1)⟩,⟨(R Z1144 u85 85),Z4678,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1956,Z5727,Z1956,Z1956⟩,⟨(R Z2785 u114 114),(R Z6757 u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z336,Z4078,(R Z7494 u83 83),Z336⟩,⟨Z1374,(R Z4932 u79 79),Z1374,Z1374⟩,⟨Z2122,Z6040,Z2122,Z2122⟩,⟨(R Z3046 u115 115),Z6924,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z586,Z4288,(R (R (R Z7626 u61 61) u83 83) u125 125),Z586⟩,⟨(R u96 Z1558 96),Z5144,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z6256,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3351,(R Z7098 u83 83),Z3351,Z3351⟩⟩,⟨⟨Z883,Z4490,(R (R Z7831 u61 61) u125 125),Z883⟩,⟨Z1756,(R Z5284 u79 79),Z1756,Z1756⟩,⟨(R u48 Z2456 48),(R Z6524 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3557,(R (R Z7238 u74 74) u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3862,Z7380,(R Z165 u2 2)⟩,⟨(R u32 Z1206 32),Z4741,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2006 119),Z5834,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2862 u52 52) u55 55),Z6784,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z379,(R Z4124 u79 79),(R (R Z7530 u61 61) u125 125),Z379⟩,⟨(R u32 Z1420 32),Z5016,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2158,(R (R Z6098 u61 61) u125 125),Z2158,Z2158⟩,⟨Z3101,(R Z6966 u83 83),Z3101,Z3101⟩⟩,⟨⟨Z628,Z4342,(R (R (R Z7704 u61 61) u89 89) u125 125),Z628⟩,⟨(R u96 Z1600 96),Z5183,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),Z6324,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3418,Z7143,Z3418,Z3418⟩⟩,⟨⟨(R u51 Z943 51),Z4534,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5414,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2476 112),Z6582,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3632,(R Z7263 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z261,Z3885,(R (R Z7412 u83 83) u89 89),Z261⟩,⟨(R u96 Z1244 96),(R Z4779 u79 79),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,(R Z5887 u74 74),Z2030,Z2030⟩,⟨Z2959,(R Z6813 u83 83),Z2959,Z2959⟩⟩,⟨⟨Z472,Z4182,(R (R Z7560 u61 61) u125 125),Z472⟩,⟨(R u96 Z1458 96),(R Z5065 u79 79),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2204,(R Z6172 u74 74),Z2204,Z2204⟩,⟨(R (R Z3235 u55 55) u61 61),(R (R Z7021 u61 61) u125 125),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z679,Z4398,Z7739,Z679⟩,⟨(R u32 Z1639 32),(R Z5213 u79 79),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6374,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3455,(R Z7181 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z1027,Z4594,Z1027,Z1027⟩,⟨(R u116 Z1854 116),Z5537,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z6650 u61 61) u125 125),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3670,Z7293,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3756,(R Z7324 u83 83),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u21 Z1105 21),Z4654,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1924,Z5680,Z1924,Z1924⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6735 u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z299,Z4034,(R (R Z7460 u61 61) u125 125),Z299⟩,⟨Z1329,Z4916,Z1329,Z1329⟩,⟨(R u112 Z2076 112),Z6012,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3006,(R (R Z6862 u61 61) u125 125),Z3006,Z3006⟩⟩,⟨⟨Z541,(R Z4238 u79 79),(R Z7602 u83 83),Z541⟩,⟨(R u32 Z1530 32),Z5122,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2232,(R Z6222 u74 74),Z2232,Z2232⟩,⟨Z3322,Z7075,Z3322,Z3322⟩⟩,⟨⟨Z747,Z4458,(R (R Z7790 u61 61) u125 125),Z747⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5259 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2406 48),(R Z6430 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3515,(R Z7212 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,Z7360,(R u1 Z104 1)⟩,⟨Z1148,Z4694,Z1148,Z1148⟩,⟨Z1966,Z5745,Z1966,Z1966⟩,⟨(R u119 Z2821 119),Z6765,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z4090,(R (R (R Z7500 u61 61) u83 83) u125 125),(R (R Z351 u67 67) u79 79)⟩,⟨Z1385,Z4962,Z1385,Z1385⟩,⟨Z2131,Z6048,Z2131,Z2131⟩,⟨(R Z3051 u115 115),(R (R Z6945 u61 61) u125 125),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z599,Z4298,(R Z7688 u89 89),Z599⟩,⟨Z1572,Z5150,Z1572,Z1572⟩,⟨(R u48 Z2254 48),Z6266,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R Z7105 u83 83),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4498,(R (R Z7848 u61 61) u125 125),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1762 u114 114),(R Z5303 u79 79),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2461 48),Z6533,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3564,(R (R Z7243 u74 74) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z181,Z3868,(R (R Z7391 u61 61) u125 125),Z181⟩,⟨(R u32 Z1215 32),Z4758,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2013 119),Z5852,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z6793 u83 83),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z389,Z4142,Z7537,Z389⟩,⟨(R u32 Z1430 32),Z5051,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2165,Z6108,Z2165,Z2165⟩,⟨(R Z3179 u61 61),(R Z6984 u89 89),(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4354,(R Z7710 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),Z5189,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2295,(R (R Z6346 u61 61) u125 125),Z2295,Z2295⟩,⟨Z3432,(R (R Z7151 u61 61) u125 125),Z3432,Z3432⟩⟩,⟨⟨Z953,Z4546,Z953,Z953⟩,⟨Z1822,Z5455,Z1822,Z1822⟩,⟨(R u112 Z2484 112),Z6594,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3639,(R Z7269 u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z3982 u79 79),(R Z7416 u83 83),(R (R Z268 u2 2) u5 5)⟩,⟨Z1255,Z4828,Z1255,Z1255⟩,⟨(R u48 Z2039 48),Z5954,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6830 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z4196 u79 79),(R (R Z7579 u83 83) u89 89),(R (R Z481 u2 2) u9 9)⟩,⟨Z1472,(R Z5069 u79 79),Z1472,Z1472⟩,⟨Z2209,(R Z6178 u74 74),Z2209,Z2209⟩,⟨Z3256,(R Z7038 u74 74),Z3256,Z3256⟩⟩,⟨⟨Z695,Z4406,Z7746,Z695⟩,⟨(R u96 Z1645 96),(R Z5222 u79 79),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6397 u61 61) u125 125),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3463,(R (R (R Z7187 u61 61) u74 74) u125 125),Z3463,Z3463⟩⟩,⟨⟨(R u116 Z1031 116),Z4602,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1860 116),Z5601,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2674 116),Z6684,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3677,Z7298,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3761,(R Z7330 u83 83),(R u65 Z67 65)⟩,⟨Z1134,Z4662,Z1134,Z1134⟩,⟨Z1934,Z5696,Z1934,Z1934⟩,⟨Z2770,Z6741,Z2770,Z2770⟩⟩,⟨⟨Z309,(R Z4056 u79 79),(R (R Z7473 u61 61) u125 125),Z309⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z4923 u79 79),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6026 u61 61) u125 125),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3029,(R (R Z6877 u61 61) u125 125),Z3029,Z3029⟩⟩,⟨⟨(R (R Z560 u67 67) u79 79),Z4254,(R Z7609 u83 83),(R (R Z560 u67 67) u79 79)⟩,⟨(R u32 Z1534 32),Z5132,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,(R (R (R Z6230 u61 61) u74 74) u125 125),Z2236,Z2236⟩,⟨Z3327,Z7087,Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4466,Z7801,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5263 u79 79),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6444 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3524,(R (R Z7217 u74 74) u83 83),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z150,Z3847,Z7365,Z150⟩,⟨(R u21 Z1160 21),Z4714,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z1974 u110 110),Z5785,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u119 Z2828 119),Z6770,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z356,Z4100,(R Z7517 u89 89),Z356⟩,⟨(R (R Z1408 u83 83) u89 89),Z4981,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2136,Z6062,Z2136,Z2136⟩,⟨(R Z3078 u52 52),Z6951,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z612 u74 74),Z4316,(R Z7694 u89 89),(R Z612 u74 74)⟩,⟨(R u32 Z1576 32),Z5163,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),Z6288,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3392,(R Z7121 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z923,Z4512,Z923,Z923⟩,⟨(R u51 Z1771 51),(R Z5309 u79 79),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2466 48),Z6557,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3613,(R Z7248 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z186,Z3876,(R Z7398 u83 83),Z186⟩,⟨(R u32 Z1221 32),(R Z4769 u79 79),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2017 119),Z5864,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2876 119),Z6799,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z403,Z4154,Z7543,Z403⟩,⟨(R u96 Z1444 96),Z5056,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6118 u83 83),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3184,(R (R Z7000 u61 61) u125 125),Z3184,Z3184⟩⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4370,(R Z7716 u89 89),(R (R Z665 u69 69) u79 79)⟩,⟨(R u32 Z1629 32),(R Z5197 u79 79),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2310,(R Z6352 u83 83),Z2310,Z2310⟩,⟨Z3437,(R (R Z7166 u61 61) u125 125),Z3437,Z3437⟩⟩,⟨⟨(R Z957 u17 17),Z4562,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1844 u52 52),Z5480,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2516 113),(R (R Z6600 u61 61) u125 125),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3654,(R Z7275 u74 74),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z287,Z3994,(R (R (R Z7422 u61 61) u83 83) u125 125),Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4861,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),(R Z5964 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,(R Z6837 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z517,(R Z4206 u79 79),(R (R Z7586 u83 83) u89 89),Z517⟩,⟨(R u21 Z1483 21),Z5077,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2217,(R (R Z6190 u74 74) u89 89),Z2217,Z2217⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7045 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4422,(R (R Z7753 u61 61) u125 125),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1649 96),(R Z5228 u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),(R (R Z6407 u83 83) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3488,(R Z7193 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u21 Z1044 21),Z4618,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1871,Z5618,Z1871,Z1871⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z6708 u61 61) u125 125),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3701,(R (R Z7306 u61 61) u125 125),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3813,(R Z7346 u89 89),(R u1 Z90 1)⟩,⟨Z1140,Z4670,Z1140,Z1140⟩,⟨Z1946,Z5707,Z1946,Z1946⟩,⟨Z2780,(R Z6750 u74 74),Z2780,Z2780⟩⟩,⟨⟨(R Z321 u5 5),Z4066,(R (R Z7490 u83 83) u89 89),(R Z321 u5 5)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z4928 u79 79),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2110,(R Z6034 u74 74),Z2110,Z2110⟩,⟨Z3037,Z6892,Z3037,Z3037⟩⟩,⟨⟨Z565,Z4270,(R Z7615 u83 83),Z565⟩,⟨(R u96 Z1548 96),Z5139,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2240,(R Z6244 u83 83),Z2240,Z2240⟩,⟨Z3335,Z7093,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4482,(R (R Z7817 u61 61) u125 125),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5267 u79 79),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z6497 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3531,(R (R Z7222 u74 74) u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z161,Z3858,Z7374,Z161⟩,⟨(R u119 Z1194 119),Z4726,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1999,Z5809,Z1999,Z1999⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6777,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z374,Z4110,Z7523,Z374⟩,⟨(R (R Z1412 u83 83) u89 89),Z5001,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2145,Z6076,Z2145,Z2145⟩,⟨(R u116 Z3087 116),(R Z6961 u83 83),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z617 u74 74),Z4326,(R Z7698 u89 89),(R Z617 u74 74)⟩,⟨(R u32 Z1580 32),Z5176,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),(R Z6298 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3397,(R (R Z7136 u61 61) u125 125),Z3397,Z3397⟩⟩,⟨⟨(R Z933 u114 114),Z4526,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u51 Z1785 51),Z5353,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2471 48),(R (R Z6566 u61 61) u125 125),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3617,(R (R (R Z7256 u61 61) u74 74) u125 125),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3880,Z7403,(R Z190 u67 67)⟩,⟨(R u96 Z1236 96),(R Z4774 u79 79),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z5871,Z2021,Z2021⟩,⟨(R u113 Z2927 113),(R Z6808 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4166,Z7550,(R u65 Z447 65)⟩,⟨(R u96 Z1451 96),(R Z5060 u79 79),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨(R (R Z3207 u110 110) u125 125),Z7014,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4386,(R Z7730 u89 89),(R (R Z670 u69 69) u79 79)⟩,⟨(R u32 Z1634 32),(R Z5203 u79 79),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2332,Z6366,Z2332,Z2332⟩,⟨Z3447,(R (R Z7177 u74 74) u89 89),Z3447,Z3447⟩⟩,⟨⟨Z1010,Z4572,Z1010,Z1010⟩,⟨(R u116 Z1850 116),Z5501,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2520 113),Z6641,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3661,(R (R (R Z7286 u61 61) u74 74) u125 125),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z291,Z4010,(R Z7439 u89 89),Z291⟩,⟨Z1312,Z4866,Z1312,Z1312⟩,⟨(R u112 Z2061 112),(R Z5986 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2993 u114 114),Z6841,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z522,(R Z4216 u79 79),(R Z7590 u83 83),Z522⟩,⟨(R (R Z1516 u85 85) u125 125),Z5097,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2224,(R Z6198 u74 74),Z2224,Z2224⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7055 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z736,Z4438,(R (R Z7768 u61 61) u125 125),Z736⟩,⟨(R u96 Z1653 96),(R Z5237 u79 79),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),(R Z6411 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3496,(R Z7200 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4628,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5649,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6718 u83 83),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3708,Z7312,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7321 u83 83) u89 89),(R u65 Z22 65)⟩,⟨(R u21 Z1101 21),Z4646,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1920 u69 69),Z5671,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2754,Z6732,Z2754,Z2754⟩⟩,⟨⟨(R Z296 u69 69),Z4028,Z7454,(R Z296 u69 69)⟩,⟨Z1317,(R Z4904 u79 79),Z1317,Z1317⟩,⟨(R u112 Z2071 112),Z5998,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,(R (R Z6855 u61 61) u125 125),Z2999,Z2999⟩⟩,⟨⟨(R Z534 u9 9),(R Z4232 u79 79),(R Z7597 u83 83),(R Z534 u9 9)⟩,⟨(R u32 Z1521 32),Z5110,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2229,(R Z6214 u74 74),Z2229,Z2229⟩,⟨Z3318,(R (R Z7067 u61 61) u125 125),Z3318,Z3318⟩⟩,⟨⟨Z741,Z4450,Z7779,Z741⟩,⟨(R u96 Z1658 96),(R Z5253 u79 79),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z6416 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3510,(R Z7207 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,Z7354,(R u1 Z101 1)⟩,⟨(R Z1145 u85 85),Z4682,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1957,Z5733,Z1957,Z1957⟩,⟨(R Z2786 u114 114),(R Z6761 u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z4080,(R Z7496 u83 83),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨Z1375,(R Z4933 u79 79),Z1375,Z1375⟩,⟨Z2125,Z6042,Z2125,Z2125⟩,⟨(R Z3047 u115 115),Z6930,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z588,Z4290,(R Z7630 u83 83),Z588⟩,⟨(R u96 Z1559 96),Z5145,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z6257,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,(R Z7099 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z894,Z4492,(R (R Z7832 u61 61) u125 125),Z894⟩,⟨(R Z1759 u114 114),(R Z5287 u79 79),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2457 48),(R Z6528 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3559,(R (R Z7239 u74 74) u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z178,Z3863,Z7381,Z178⟩,⟨(R u32 Z1209 32),Z4750,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z5837,Z2007,Z2007⟩,⟨(R Z2864 u55 55),Z6786,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z380,Z4126,Z7532,Z380⟩,⟨(R u32 Z1424 32),Z5025,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2159,(R (R Z6100 u61 61) u125 125),Z2159,Z2159⟩,⟨Z3158,(R Z6969 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z634,Z4344,(R Z7705 u89 89),Z634⟩,⟨(R u96 Z1602 96),Z5184,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),Z6338,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3420,(R (R Z7144 u61 61) u125 125),Z3420,Z3420⟩⟩,⟨⟨Z944,Z4536,Z944,Z944⟩,⟨(R (R Z1815 u67 67) u115 115),Z5417,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2481 112),Z6584,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3633,(R (R (R Z7264 u61 61) u74 74) u125 125),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z262,Z3886,(R Z7413 u83 83),Z262⟩,⟨(R u96 Z1245 96),(R Z4782 u79 79),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),Z5934,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,(R Z6815 u83 83),Z2962,Z2962⟩⟩,⟨⟨Z475,Z4186,(R (R Z7565 u61 61) u125 125),Z475⟩,⟨Z1463,(R Z5066 u79 79),Z1463,Z1463⟩,⟨Z2205,(R Z6174 u74 74),Z2205,Z2205⟩,⟨(R Z3236 u55 55),(R (R Z7030 u61 61) u125 125),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z680,Z4400,(R (R Z7740 u61 61) u125 125),Z680⟩,⟨(R u32 Z1642 32),(R Z5215 u79 79),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2343 u110 110),Z6384,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3456,(R Z7183 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u116 Z1028 116),Z4596,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1856 116),Z5583,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2671 116),(R (R Z6652 u61 61) u125 125),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3672,(R Z7294 u83 83),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7325 u83 83),(R u65 Z62 65)⟩,⟨Z1114,Z4656,Z1114,Z1114⟩,⟨Z1930,Z5687,Z1930,Z1930⟩,⟨Z2763,(R Z6737 u89 89),Z2763,Z2763⟩⟩,⟨⟨Z300,Z4046,Z7461,Z300⟩,⟨Z1333,Z4920,Z1333,Z1333⟩,⟨Z2079,Z6018,Z2079,Z2079⟩,⟨Z3009,Z6866,Z3009,Z3009⟩⟩,⟨⟨Z542,(R Z4242 u79 79),(R Z7603 u83 83),Z542⟩,⟨(R u32 Z1531 32),Z5126,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2233,(R Z6224 u74 74),Z2233,Z2233⟩,⟨Z3323,Z7080,Z3323,Z3323⟩⟩,⟨⟨Z748,Z4460,(R (R Z7795 u61 61) u125 125),Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5260 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2407 48),(R Z6432 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3517,(R Z7213 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R (R Z7361 u61 61) u125 125),Z141⟩,⟨(R u21 Z1149 21),Z4700,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1969,Z5746,Z1969,Z1969⟩,⟨(R u119 Z2822 119),(R Z6766 u83 83),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z4094,(R Z7513 u89 89),(R (R (R Z352 u67 67) u69 69) u79 79)⟩,⟨Z1396,Z4965,Z1396,Z1396⟩,⟨Z2133,(R Z6050 u83 83),Z2133,Z2133⟩,⟨Z3052,(R Z6946 u83 83),Z3052,Z3052⟩⟩,⟨⟨Z600,Z4302,(R Z7689 u89 89),Z600⟩,⟨(R u32 Z1573 32),Z5152,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2255 48),Z6268,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3378,(R (R (R Z7106 u61 61) u83 83) u125 125),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4502,(R (R Z7852 u61 61) u125 125),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1763 u114 114),(R Z5304 u79 79),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2462 48),Z6536,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3566,(R (R Z7245 u74 74) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z182,Z3873,Z7395,Z182⟩,⟨(R u32 Z1216 32),Z4763,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2014,Z5859,Z2014,Z2014⟩,⟨(R u119 Z2870 119),(R Z6795 u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z391,Z4146,(R (R Z7538 u61 61) u125 125),Z391⟩,⟨(R u32 Z1431 32),Z5053,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,Z6110,Z2170,Z2170⟩,⟨(R Z3180 u61 61),(R Z6985 u89 89),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨Z650,Z4358,(R (R (R Z7711 u61 61) u89 89) u125 125),Z650⟩,⟨(R Z1624 u79 79),Z5191,(R Z1624 u79 79),(R Z1624 u79 79)⟩,⟨Z2300,(R (R Z6347 u61 61) u125 125),Z2300,Z2300⟩,⟨Z3433,Z7153,Z3433,Z3433⟩⟩,⟨⟨(R u51 Z954 51),Z4550,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1827,Z5459,Z1827,Z1827⟩,⟨(R u112 Z2485 112),(R (R Z6597 u61 61) u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3641,(R Z7270 u74 74),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z3984 u79 79),(R Z7418 u83 83),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4839,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2041 48),Z5956,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,(R Z6831 u89 89),Z2978,Z2978⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z4198 u79 79),(R (R Z7580 u83 83) u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1474 21),(R Z5070 u79 79),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2210,(R Z6180 u74 74),Z2210,Z2210⟩,⟨(R u119 Z3257 119),(R (R Z7040 u74 74) u83 83),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z697,Z4410,(R (R Z7747 u61 61) u125 125),Z697⟩,⟨(R u96 Z1646 96),(R Z5224 u79 79),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),(R (R Z6398 u61 61) u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3464,(R Z7188 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R u116 Z1034 116),Z4604,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1863 116),Z5602,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z6686 u61 61) u125 125),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3680,Z7299,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3762,(R (R (R Z7331 u61 61) u83 83) u125 125),(R u65 Z68 65)⟩,⟨Z1137,Z4664,Z1137,Z1137⟩,⟨Z1936,Z5697,Z1936,Z1936⟩,⟨Z2774,Z6745,Z2774,Z2774⟩⟩,⟨⟨Z310,Z4058,(R (R Z7482 u61 61) u125 125),Z310⟩,⟨(R Z1355 u89 89),(R Z4924 u79 79),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6028 u61 61) u125 125),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3031,(R (R Z6882 u61 61) u125 125),Z3031,Z3031⟩⟩,⟨⟨(R Z562 u67 67),Z4258,(R Z7610 u83 83),(R Z562 u67 67)⟩,⟨(R u32 Z1535 32),Z5133,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2237,(R (R (R Z6232 u61 61) u74 74) u125 125),Z2237,Z2237⟩,⟨Z3328,Z7088,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4470,(R (R Z7802 u61 61) u125 125),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5264 u79 79),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2411 48),(R (R (R Z6446 u61 61) u83 83) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3525,(R (R Z7218 u74 74) u83 83),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z158,Z3848,Z7368,Z158⟩,⟨(R u21 Z1162 21),Z4718,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z1976 u110 110),Z5788,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u119 Z2833 119),Z6771,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z359,Z4102,(R Z7520 u89 89),Z359⟩,⟨(R Z1409 u89 89),Z4985,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2138,Z6065,Z2138,Z2138⟩,⟨(R u116 Z3080 116),Z6954,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z613 u74 74),Z4318,(R Z7695 u89 89),(R Z613 u74 74)⟩,⟨(R u32 Z1577 32),Z5164,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2269 112),(R (R Z6290 u61 61) u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3393,(R Z7123 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z926,Z4514,Z926,Z926⟩,⟨(R u51 Z1773 51),(R Z5312 u79 79),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2467 48),Z6558,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3614,(R Z7249 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z187,Z3877,(R Z7400 u89 89),Z187⟩,⟨(R u96 Z1229 96),(R Z4770 u79 79),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z5865,Z2018,Z2018⟩,⟨(R u116 Z2878 116),Z6803,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z404,Z4158,Z7544,Z404⟩,⟨(R u96 Z1445 96),(R Z5057 u79 79),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6129,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3202,Z7001,Z3202,Z3202⟩⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4374,(R (R (R Z7717 u61 61) u89 89) u125 125),(R (R Z666 u69 69) u79 79)⟩,⟨(R u32 Z1630 32),(R Z5198 u79 79),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2313,Z6361,Z2313,Z2313⟩,⟨Z3439,(R Z7173 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z989,Z4566,Z989,Z989⟩,⟨Z1846,Z5493,Z1846,Z1846⟩,⟨(R u113 Z2517 113),(R (R Z6626 u61 61) u125 125),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3656,(R Z7276 u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z288,Z3998,(R Z7434 u89 89),Z288⟩,⟨Z1307,Z4862,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z5970,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2985,(R (R (R Z6838 u61 61) u89 89) u125 125),Z2985,Z2985⟩⟩,⟨⟨Z518,(R Z4210 u79 79),(R (R (R (R Z7587 u61 61) u83 83) u89 89) u125 125),Z518⟩,⟨(R (R Z1513 u85 85) u89 89),Z5078,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2218,(R (R Z6192 u74 74) u89 89),Z2218,Z2218⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7050 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z721 u110 110),Z4426,Z7760,(R Z721 u110 110)⟩,⟨(R u96 Z1650 96),(R Z5230 u79 79),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),(R (R Z6408 u83 83) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3491,(R Z7194 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4620,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1873,Z5624,Z1873,Z1873⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z6710 u61 61) u125 125),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3703,(R Z7307 u83 83),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3816,(R Z7350 u89 89),(R u1 Z91 1)⟩,⟨Z1141,Z4672,Z1141,Z1141⟩,⟨Z1950,Z5712,Z1950,Z1950⟩,⟨(R Z2781 u114 114),(R (R Z6751 u74 74) u83 83),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z322 u5 5),Z4068,(R Z7491 u83 83),(R Z322 u5 5)⟩,⟨(R Z1359 u74 74),(R Z4929 u79 79),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2113,(R Z6036 u74 74),Z2113,Z2113⟩,⟨Z3038,Z6896,Z3038,Z3038⟩⟩,⟨⟨Z567,Z4274,(R Z7616 u83 83),Z567⟩,⟨(R u96 Z1549 96),Z5140,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2241,(R Z6252 u89 89),Z2241,Z2241⟩,⟨Z3337,(R (R Z7094 u61 61) u125 125),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4484,Z7824,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,(R Z5272 u79 79),Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R Z6498 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3533,(R (R Z7224 u74 74) u83 83),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3859,Z7375,(R Z162 u2 2)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4730,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2001 u55 55),Z5813,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z6778 u61 61) u125 125),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z375,Z4114,Z7524,Z375⟩,⟨Z1413,Z5002,Z1413,Z1413⟩,⟨Z2146,Z6084,Z2146,Z2146⟩,⟨(R u116 Z3092 116),(R Z6962 u83 83),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z618,Z4330,(R Z7700 u89 89),Z618⟩,⟨(R u32 Z1581 32),Z5177,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),Z6310,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3399,Z7137,Z3399,Z3399⟩⟩,⟨⟨(R Z934 u114 114),Z4528,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R Z1787 u33 33),Z5362,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2473 112),(R (R Z6568 u61 61) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3618,(R Z7258 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3881,Z7408,(R Z191 u67 67)⟩,⟨(R u96 Z1238 96),(R Z4775 u79 79),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2022 119),Z5872,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2933 113),(R Z6809 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4170,(R (R Z7551 u61 61) u125 125),(R u65 Z450 65)⟩,⟨(R u96 Z1452 96),(R Z5062 u79 79),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2191,Z6152,Z2191,Z2191⟩,⟨(R (R Z3208 u110 110) u125 125),(R (R Z7015 u61 61) u125 125),(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨Z671,Z4390,(R (R (R Z7731 u61 61) u89 89) u125 125),Z671⟩,⟨(R u32 Z1636 32),(R Z5208 u79 79),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2334,Z6368,Z2334,Z2334⟩,⟨Z3451,(R Z7178 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R Z1011 u52 52),Z4574,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1851,Z5505,Z1851,Z1851⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6642,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3665,(R Z7290 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z292,Z4014,(R (R (R Z7443 u61 61) u89 89) u125 125),Z292⟩,⟨Z1313,Z4867,Z1313,Z1313⟩,⟨(R u112 Z2064 112),(R Z5988 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2994 u114 114),(R (R Z6847 u61 61) u125 125),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z529,(R Z4222 u79 79),(R Z7592 u83 83),Z529⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5100,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2225,(R Z6200 u74 74),Z2225,Z2225⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7057 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z737,Z4442,Z7771,Z737⟩,⟨(R u96 Z1654 96),(R Z5239 u79 79),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),(R Z6412 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3498,(R (R (R Z7201 u61 61) u74 74) u125 125),Z3498,Z3498⟩⟩,⟨⟨Z1095,Z4630,Z1095,Z1095⟩,⟨Z1899,Z5652,Z1899,Z1899⟩,⟨Z2734,Z6723,Z2734,Z2734⟩,⟨Z3715,Z7313,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R Z7322 u83 83),(R u65 Z31 65)⟩,⟨(R u21 Z1102 21),Z4650,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1922 u69 69),Z5674,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6733,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z297 u69 69),Z4030,Z7458,(R Z297 u69 69)⟩,⟨Z1324,Z4910,Z1324,Z1324⟩,⟨(R u112 Z2073 112),Z6002,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u51 Z3004 51),Z6856,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z536 u9 9),(R Z4234 u79 79),(R Z7598 u83 83),(R Z536 u9 9)⟩,⟨(R u32 Z1522 32),Z5116,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2230,(R Z6216 u74 74),Z2230,Z2230⟩,⟨Z3319,(R Z7069 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z745,Z4452,Z7780,Z745⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5257 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),(R Z6418 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3512,(R Z7208 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3828,Z7355,(R u1 Z102 1)⟩,⟨(R Z1146 u85 85),Z4686,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1960,Z5743,Z1960,Z1960⟩,⟨(R u119 Z2815 119),(R Z6762 u74 74),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z4082,(R Z7498 u83 83),(R (R (R Z348 u67 67) u69 69) u79 79)⟩,⟨Z1376,Z4942,Z1376,Z1376⟩,⟨Z2128,Z6045,Z2128,Z2128⟩,⟨(R Z3049 u115 115),(R Z6933 u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z590,Z4294,(R (R (R Z7631 u61 61) u83 83) u125 125),Z590⟩,⟨(R u96 Z1560 96),Z5146,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z6260,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3357,(R Z7100 u83 83),Z3357,Z3357⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4494,Z7846,(R (R Z905 u17 17) u50 50)⟩,⟨Z1760,(R Z5293 u79 79),Z1760,Z1760⟩,⟨(R u48 Z2458 48),(R (R (R Z6530 u61 61) u89 89) u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3560,(R (R Z7240 u74 74) u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z179,Z3864,(R (R Z7382 u61 61) u125 125),Z179⟩,⟨(R u32 Z1210 32),(R Z4751 u79 79),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2009 119),Z5849,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z6791,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z383,Z4130,Z7534,Z383⟩,⟨(R u32 Z1425 32),Z5028,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2162,(R Z6102 u74 74),Z2162,Z2162⟩,⟨Z3175,(R (R (R Z6970 u61 61) u83 83) u125 125),Z3175,Z3175⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4346,(R Z7707 u89 89),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z5185,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z6344,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3427,Z7145,Z3427,Z3427⟩⟩,⟨⟨(R u51 Z945 51),Z4538,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5432,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2482 112),Z6590,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3635,(R Z7265 u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z263,Z3974,(R Z7414 u83 83),Z263⟩,⟨(R u96 Z1247 96),Z4802,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z5943,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,(R Z6816 u83 83),Z2965,Z2965⟩⟩,⟨⟨Z478,(R Z4190 u79 79),(R (R Z7566 u61 61) u125 125),Z478⟩,⟨Z1466,(R Z5067 u79 79),Z1466,Z1466⟩,⟨Z2206,(R Z6176 u74 74),Z2206,Z2206⟩,⟨(R u119 Z3254 119),(R (R Z7035 u61 61) u125 125),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z693,Z4402,Z7741,Z693⟩,⟨(R u96 Z1643 96),(R Z5216 u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6389,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3460,(R Z7185 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z1029,Z4598,Z1029,Z1029⟩,⟨(R u116 Z1858 116),Z5592,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2672 116),Z6680,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3674,(R Z7296 u89 89),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3759,(R Z7327 u83 83),(R u65 Z64 65)⟩,⟨Z1121,Z4658,Z1121,Z1121⟩,⟨Z1931,Z5688,Z1931,Z1931⟩,⟨Z2768,Z6739,Z2768,Z2768⟩⟩,⟨⟨Z305,Z4050,Z7466,Z305⟩,⟨Z1348,(R Z4921 u79 79),Z1348,Z1348⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨Z3018,Z6867,Z3018,Z3018⟩⟩,⟨⟨Z548,(R Z4246 u79 79),(R (R (R Z7604 u61 61) u83 83) u125 125),Z548⟩,⟨(R u32 Z1532 32),Z5127,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2234,(R Z6226 u74 74),Z2234,Z2234⟩,⟨Z3325,(R (R Z7081 u61 61) u125 125),Z3325,Z3325⟩⟩,⟨⟨Z749,Z4462,(R (R Z7796 u61 61) u125 125),Z749⟩,⟨Z1712,(R Z5261 u79 79),Z1712,Z1712⟩,⟨(R u48 Z2408 48),(R Z6440 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3521,(R (R (R Z7214 u61 61) u74 74) u125 125),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z146,Z3832,Z7362,Z146⟩,⟨(R u21 Z1151 21),Z4702,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1971 u110 110),Z5749,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u119 Z2823 119),(R Z6768 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z353,Z4096,(R Z7514 u89 89),Z353⟩,⟨Z1405,Z4979,Z1405,Z1405⟩,⟨Z2134,(R Z6058 u89 89),Z2134,Z2134⟩,⟨Z3075,Z6949,Z3075,Z3075⟩⟩,⟨⟨Z601,Z4310,(R Z7690 u89 89),Z601⟩,⟨(R u32 Z1574 32),Z5158,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2259 48),Z6276,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3385,(R Z7119 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z920,Z4506,Z920,Z920⟩,⟨Z1765,(R Z5305 u79 79),Z1765,Z1765⟩,⟨(R u48 Z2464 48),Z6541,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3572,(R (R Z7246 u74 74) u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z184,Z3874,(R (R Z7396 u61 61) u125 125),Z184⟩,⟨(R u32 Z1218 32),Z4767,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2015 119),Z5861,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6796,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z392,Z4148,Z7539,Z392⟩,⟨(R u32 Z1432 32),Z5054,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2176,Z6113,Z2176,Z2176⟩,⟨(R Z3181 u61 61),(R Z6990 u89 89),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z651,Z4362,(R Z7713 u89 89),Z651⟩,⟨(R u32 Z1627 32),Z5192,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2304,(R (R Z6348 u61 61) u125 125),Z2304,Z2304⟩,⟨Z3434,Z7156,Z3434,Z3434⟩⟩,⟨⟨(R u51 Z955 51),Z4554,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R Z1839 u52 52),Z5463,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6598 u61 61) u125 125),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3651,(R (R (R Z7271 u61 61) u74 74) u125 125),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3986,(R Z7420 u83 83),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4848,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z5958,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2979,(R Z6832 u89 89),Z2979,Z2979⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z4200 u79 79),(R (R Z7581 u83 83) u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨(R u21 Z1477 21),(R Z5071 u79 79),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2212,(R (R Z6182 u74 74) u83 83),Z2212,Z2212⟩,⟨(R Z3260 u125 125),(R (R Z7042 u74 74) u89 89),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z705,Z4414,Z7749,Z705⟩,⟨(R u96 Z1647 96),(R Z5225 u79 79),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2350 48),(R (R Z6400 u61 61) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3465,(R (R Z7189 u74 74) u83 83),Z3465,Z3465⟩⟩,⟨⟨(R u116 Z1035 116),Z4606,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1864 116),Z5603,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z6688 u61 61) u125 125),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3684,Z7302,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3763,(R Z7344 u89 89),(R u65 Z71 65)⟩,⟨Z1138,Z4666,Z1138,Z1138⟩,⟨Z1943,Z5704,Z1943,Z1943⟩,⟨Z2775,(R (R Z6747 u61 61) u125 125),Z2775,Z2775⟩⟩,⟨⟨Z318,Z4062,(R (R Z7487 u61 61) u125 125),Z318⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z4926 u79 79),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6029,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R (R Z6883 u61 61) u125 125),Z3032,Z3032⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),Z4262,(R (R (R Z7611 u61 61) u83 83) u125 125),(R (R Z563 u67 67) u79 79)⟩,⟨(R u96 Z1546 96),Z5137,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2238,Z6237,Z2238,Z2238⟩,⟨Z3331,Z7090,Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4474,(R (R Z7811 u61 61) u125 125),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5265 u79 79),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R (R (R Z6448 u61 61) u83 83) u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3527,(R (R Z7219 u74 74) u83 83),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z159,Z3849,(R (R Z7369 u61 61) u125 125),Z159⟩,⟨(R Z1173 u55 55),Z4720,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1977,Z5800,Z1977,Z1977⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6772,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z365,Z4104,(R (R (R Z7521 u61 61) u89 89) u125 125),Z365⟩,⟨(R (R Z1410 u83 83) u89 89),Z4992,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2141,Z6066,Z2141,Z2141⟩,⟨Z3081,(R (R Z6958 u61 61) u125 125),Z3081,Z3081⟩⟩,⟨⟨(R Z614 u74 74),Z4322,(R (R (R Z7696 u61 61) u89 89) u125 125),(R Z614 u74 74)⟩,⟨(R u32 Z1578 32),Z5167,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),(R (R Z6292 u61 61) u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3394,(R Z7125 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z930,Z4518,Z930,Z930⟩,⟨(R u51 Z1775 51),Z5342,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2468 48),Z6560,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3615,(R Z7250 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3878,Z7401,(R Z188 u67 67)⟩,⟨(R u96 Z1232 96),(R Z4771 u79 79),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2019 119),Z5868,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u116 Z2879 116),(R (R Z6805 u61 61) u125 125),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z405,Z4162,(R (R Z7545 u61 61) u125 125),Z405⟩,⟨(R u96 Z1446 96),(R Z5058 u79 79),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6133,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R (R Z3205 u110 110) u125 125),Z7004,(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4378,(R Z7724 u89 89),(R (R Z668 u69 69) u79 79)⟩,⟨(R u32 Z1632 32),(R Z5200 u79 79),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2318 u61 61),Z6362,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3445,(R Z7174 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z992,Z4568,Z992,Z992⟩,⟨(R u116 Z1847 116),Z5498,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2518 113),(R (R Z6628 u61 61) u125 125),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3658,(R (R (R Z7277 u61 61) u74 74) u125 125),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z289,Z4002,(R Z7436 u89 89),Z289⟩,⟨Z1309,Z4863,Z1309,Z1309⟩,⟨(R u48 Z2050 48),Z5974,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,Z6839,Z2988,Z2988⟩⟩,⟨⟨Z519,(R Z4212 u79 79),(R Z7588 u83 83),Z519⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5083,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2219,(R Z6193 u74 74),Z2219,Z2219⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7052 u61 61) u74 74) u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4430,(R (R Z7762 u61 61) u125 125),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1651 96),(R Z5235 u79 79),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),(R Z6409 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3493,(R Z7195 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4624,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5633,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z6712 u61 61) u125 125),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3704,(R Z7309 u89 89),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3817,(R Z7351 u89 89),(R u1 Z92 1)⟩,⟨(R Z1142 u85 85),Z4674,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1953,Z5720,Z1953,Z1953⟩,⟨(R Z2782 u114 114),(R (R Z6753 u74 74) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z323 u5 5),Z4070,(R Z7492 u83 83),(R Z323 u5 5)⟩,⟨Z1360,(R Z4930 u79 79),Z1360,Z1360⟩,⟨Z2116,Z6038,Z2116,Z2116⟩,⟨Z3041,(R (R Z6904 u74 74) u83 83),Z3041,Z3041⟩⟩,⟨⟨Z568,Z4278,(R (R (R Z7617 u61 61) u83 83) u125 125),Z568⟩,⟨(R u96 Z1556 96),Z5141,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2242,Z6253,Z2242,Z2242⟩,⟨Z3339,(R (R Z7096 u83 83) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4486,Z7825,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1751,(R Z5280 u79 79),Z1751,Z1751⟩,⟨(R u112 Z2433 112),(R Z6506 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3540,(R (R Z7225 u74 74) u83 83),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3860,(R (R Z7376 u61 61) u125 125),(R Z163 u2 2)⟩,⟨Z1201,Z4732,Z1201,Z1201⟩,⟨(R Z2002 u55 55),Z5815,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6780 u83 83),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z377,Z4118,Z7526,Z377⟩,⟨(R u32 Z1414 32),Z5007,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2156,Z6090,Z2156,Z2156⟩,⟨(R u116 Z3093 116),(R Z6963 u83 83),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z621,Z4334,(R Z7702 u89 89),Z621⟩,⟨(R u32 Z1582 32),Z5178,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),Z6313,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3412,Z7140,Z3412,Z3412⟩⟩,⟨⟨Z941,Z4530,Z941,Z941⟩,⟨Z1796,Z5368,Z1796,Z1796⟩,⟨(R u112 Z2474 112),Z6574,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3619,(R Z7260 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3883,Z7409,(R Z192 u67 67)⟩,⟨(R u96 Z1241 96),(R Z4777 u79 79),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2023 119),Z5875,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2946,(R Z6810 u83 83),Z2946,Z2946⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4172,Z7558,(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1456 96),(R Z5063 u79 79),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2202,(R (R Z6166 u61 61) u125 125),Z2202,Z2202⟩,⟨Z3211,Z7019,Z3211,Z3211⟩⟩,⟨⟨Z676,Z4394,(R (R (R Z7732 u61 61) u89 89) u125 125),Z676⟩,⟨(R u32 Z1637 32),(R Z5211 u79 79),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2336,Z6370,Z2336,Z2336⟩,⟨Z3452,(R Z7179 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R Z1014 u52 52),Z4582,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1852 116),Z5507,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6646,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3666,(R (R (R Z7291 u61 61) u74 74) u125 125),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z293,Z4018,Z7444,Z293⟩,⟨Z1314,Z4875,Z1314,Z1314⟩,⟨(R u112 Z2065 112),Z5990,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2996 u114 114),Z6848,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z531,(R Z4226 u79 79),(R Z7594 u83 83),Z531⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5101,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2226,(R Z6205 u74 74),Z2226,Z2226⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7060,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z738,Z4444,Z7774,Z738⟩,⟨(R u96 Z1655 96),(R Z5241 u79 79),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),(R Z6413 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3500,(R (R Z7202 u74 74) u83 83),Z3500,Z3500⟩⟩,⟨⟨(R u21 Z1096 21),Z4632,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1900,Z5658,Z1900,Z1900⟩,⟨Z2748,Z6726,Z2748,Z2748⟩,⟨Z3716,Z7317,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36789 ok36789)
