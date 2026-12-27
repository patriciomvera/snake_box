import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32282 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 89620801896478) (lf 1108013059601661988) (lf 1138821)) (node (lf 16174686383) (lf 8043600158137004769310) (lf 16174686383) (lf 16174686383)) (node (lf 1071978770998050958) (lf 1157560353560641548) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136356019486902) (lf 639588116256112652) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 96217938927759) (lf 927840490224205876) (lf 1108019656671526962) (lf 96217938927759)) (node (lf 16711622825) (lf 9150368781461153497132) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 882794047985975322) (lf 135804653068487) (lf 135804653068487)) (node (lf 1056889) (lf 1071934784022036494) (lf 1056889) (lf 1056889))) (node (node (lf 102814874558611) (lf 1135020366734786638) (lf 102814874558611) (lf 102814874558611)) (node (lf 466993) (lf 819754096684089396) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 909835985037639750) (lf 6241755165) (lf 6241755165)) (node (lf 3359063) (lf 9224254823753788719124) (lf 3359063) (lf 3359063))) (node (node (lf 57727112241189) (lf 6198817663272125448220) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296258756) (lf 1135019264740130892) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8389533773) (lf 1098959680723648520) (lf 8389533773) (lf 8389533773)) (node (lf 734173610880778264) (lf 130857453863016) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 319503) (lf 954870334661230632) (lf 1044942872669356070) (lf 319503)) (node (lf 64325524299827) (lf 8855364983772758523934) (lf 64325524299827) (lf 64325524299827)) (node (lf 6040502355) (lf 1071934785297694734) (lf 6040502355) (lf 6040502355)) (node (lf 136905641238713) (lf 76968364376076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 97316511015053) (lf 954863187500105782) (lf 9224480056511715786868) (lf 97316511015053)) (node (lf 137451705696443) (lf 7896125292435443646508) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 107760797122596) (lf 5973286937) (lf 5973286937)) (node (lf 3375385) (lf 9003056021156922195982) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736280084) (lf 1135039058432458864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105505) (lf 9150512902146787754038) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 1157559258746617938) (lf 14966972575) (lf 14966972575)) (node (lf 3457393) (lf 127553684439066) (lf 3457393) (lf 3457393))) (node (node (lf 475180) (lf 6862963500321660567580) (lf 475180) (lf 475180)) (node (lf 120410416439435) (lf 9298239996915272777818) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192090799) (lf 84665750994952) (lf 132507192090799) (lf 132507192090799)) (node (lf 927831143637172248) (lf 945840589646381082) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 24740957921293) (lf 918828892922937388) (lf 1099005860212703270) (lf 24740957921293)) (node (lf 1098981675520925844) (lf 9150368779262130241576) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 102762974726248130400632852) (lf 1098959681596850196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 138004481663163) (lf 8781316789903305113614) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 99516339626131) (lf 981891933633462330) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685107381) (lf 8855419034664868462636) (lf 12685107381) (lf 12685107381)) (node (lf 51133398212635) (lf 108860308766758) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490079) (lf 81366410887188) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550798350) (lf 8043492064049366286352) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125907571875973) (lf 8043744288718243676218) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 639588113840177160) (lf 1876131) (lf 1876131)) (node (lf 3359103) (lf 409638) (lf 3359103) (lf 3359103))) (node (node (lf 12617883788) (lf 9150422815860589019164) (lf 12617883788) (lf 12617883788)) (node (lf 100344237589254090412032012) (lf 141296773742600) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753663492272) (lf 115454224154632) (lf 140753663492272) (lf 140753663492272)) (node (lf 819744752848519196) (lf 9076843004048964386842) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 112710479093893) (lf 900827139535339566) (lf 1098987168514752562) (lf 112710479093893)) (node (lf 3825655833) (lf 8855364989270316662824) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070629994644) (lf 17248632906) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1153060609606975676) (lf 7748326143371455447054) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 48932092846101) (lf 109962102554696) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228309023) (lf 837765196658720814) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 141303619682354) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440961) (lf 1071938082556919828) (lf 3440961) (lf 3440961))) (node (node (lf 1319069) (lf 1134986279391297552) (lf 1319069) (lf 1319069)) (node (lf 113263121064130) (lf 1080973870188331080) (lf 113263121064130) (lf 113263121064130)) (node (lf 61579698176040) (lf 909805195020582920) (lf 61579698176040) (lf 61579698176040)) (node (lf 810737552788455440) (lf 16509747250) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 1071961176731410574) (lf 8043537107742221467678) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 100948774286038799349235726) (lf 141304022384648) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135043461982748852) (lf 1126007667169984520) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 783715955963707422) (lf 891820483057057828) (lf 783715955963707422) (lf 783715955963707422))))) (node (node (node (node (lf 1204363) (lf 810740302842593320) (lf 1108019656671526948) (lf 1204363)) (node (lf 11879653521) (lf 7600896314765679738910) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 17248141326) (lf 7583965263) (lf 7583965263)) (node (lf 66528440393785) (lf 5682263784414951669772) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 113811198828687) (lf 981883685752750132) (lf 7748542345840383574084) (lf 113811198828687)) (node (lf 4094124083) (lf 819749698637578284) (lf 4094124083) (lf 4094124083)) (node (lf 1108004270019068102) (lf 1044923634571608090) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105585) (lf 909805195020877838) (lf 2105585) (lf 2105585))) (node (node (lf 120409073901723) (lf 1080980469741125716) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 8855355988668131672116) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 1157555959406379078) (lf 6376087583) (lf 6376087583)) (node (lf 3391835) (lf 9224317874148572020756) (lf 3391835) (lf 3391835))) (node (node (lf 57727649128457) (lf 6862900449926877265948) (lf 57727649128457) (lf 57727649128457)) (node (lf 127557845983428) (lf 8855419053356566134862) (lf 127557845983428) (lf 127557845983428)) (node (lf 8322416716) (lf 294920) (lf 8322416716) (lf 8322416716)) (node (lf 878296495538143256) (lf 137454926381166) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 4899151881) (lf 1116985077504344104) (lf 945864778902454310) (lf 4899151881)) (node (lf 31339638464533) (lf 9150566932148176764958) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410953375891) (lf 1157562552718147598) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445854497302812360888) (lf 1071933684510392332) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 96767761850508) (lf 1080963977066709046) (lf 96767761850508) (lf 96767761850508)) (node (lf 137451705688218) (lf 9298077842039919706156) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885015) (lf 141301337702436) (lf 16711885015) (lf 16711885015)) (node (lf 3490073) (lf 9932406804) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 136350381621368) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 1135007170112225334) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 1157559260223012968) (lf 761945) (lf 761945)) (node (lf 3375481) (lf 137449289236506) (lf 3375481) (lf 3375481))) (node (node (lf 401453) (lf 774704906270769180) (lf 401453) (lf 401453)) (node (lf 8634058124478159274122) (lf 9298276037806919712880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080995317913600174) (lf 3355738120) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 981874339165716504) (lf 891797393312727066) (lf 981874339165716504) (lf 981874339165716504)))) (node (node (node (lf 41784394776589) (lf 954870334929666092) (lf 1126034055449444390) (lf 41784394776589)) (node (lf 34638307680295) (lf 8043618178033072422952) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530389) (lf 17248239642) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135045110511911098) (lf 9529769998) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 117108525703317) (lf 102265521160250) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685058221) (lf 9150666019036560490540) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 141302814277670) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522857) (lf 909808493555646484) (lf 3522857) (lf 3522857))) (node (node (lf 122608365592731) (lf 6641602564839673528336) (lf 122608365592731) (lf 122608365592731)) (node (lf 8412670172896167502018) (lf 981886981804605498) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128658162860194) (lf 76969169485832) (lf 128658162860194) (lf 128658162860194)) (node (lf 3473791) (lf 14093533222) (lf 3473791) (lf 3473791))) (node (node (lf 7449485359) (lf 8043681221830785957916) (lf 7449485359) (lf 7449485359)) (node (lf 13758972044) (lf 2416189448) (lf 13758972044) (lf 13758972044)) (node (lf 66528305913909) (lf 135247849373704) (lf 66528305913909) (lf 66528305913909)) (node (lf 918823944650850332) (lf 111055640772644) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 7526974222789667537028) (lf 963865988708352046) (lf 1044946171204288562) (lf 7526974222789667537028)) (node (lf 8120639541) (lf 9150566937645734903848) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 15973228654) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243729007) (lf 78068681310222) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 118757994471572) (lf 954875284275494988) (lf 118757994471572) (lf 118757994471572)) (node (lf 8523341855) (lf 9298077843139431333934) (lf 8523341855) (lf 8523341855)) (node (lf 999919527894007962) (lf 891820483057057825) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3547567) (lf 882786895388885012) (lf 3547567) (lf 3547567))) (node (node (lf 2953117733) (lf 8043483061248158040088) (lf 2953117733) (lf 2953117733)) (node (lf 57729259987013) (lf 8855365009061525962828) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803241) (lf 1098956382188716040) (lf 136905372803241) (lf 136905372803241)) (node (lf 900827137522073616) (lf 127556503011396) (lf 900827137522073616) (lf 900827137522073616))) (node (node (lf 3288719401) (lf 7527046288075924013086) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717255) (lf 725164211797442572) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298276040562678857908) (lf 1044950569250865160) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 837759151492251678) (lf 909835981346619428) (lf 837759151492251678) (lf 837759151492251678))))) (node (node (node (node (lf 1597587) (lf 837761900606865448) (lf 111055640870950) (lf 1597587)) (node (lf 31889461510195) (lf 8855274911780210950174) (lf 31889461510195) (lf 31889461510195)) (node (lf 7583965257) (lf 78073982910478) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955257345633878072) (lf 8781316788803793485836) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 927837191354318991) (lf 1135006073083625524) (lf 7748542346939895201862) (lf 927837191354318991)) (node (lf 3959840795) (lf 8855274919476792344620) (lf 3959840795) (lf 3959840795)) (node (lf 5973401685) (lf 1157559254988521498) (lf 5973401685) (lf 5973401685)) (node (lf 3514795) (lf 7453367389375915655182) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263826) (lf 981902377450422358) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1548465) (lf 9298239976024551850036) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 1157552661139882058) (lf 8523604047) (lf 8523604047)) (node (lf 3408225) (lf 9076897043945958047764) (lf 3408225) (lf 3408225))) (node (node (lf 127555698294953) (lf 7822131141761518780444) (lf 127555698294953) (lf 127555698294953)) (node (lf 5235114059) (lf 1117005965742243918) (lf 5235114059) (lf 5235114059)) (node (lf 1957999) (lf 13288128520) (lf 1957999) (lf 1957999)) (node (lf 878300893584719896) (lf 909811792090529818) (lf 878300893584719896) (lf 878300893584719896)))) (node (node (node (lf 40134926082057) (lf 783720904101576748) (lf 945866977925742630) (lf 40134926082057)) (node (lf 93091568025198314593222676) (lf 1080950780444147742) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 981902380672499858) (lf 81366276644884) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056315) (lf 891789696731234316) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 107214598553654) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 927836089694666796) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 135247849357345) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 108861583835156) (lf 3440925) (lf 3440925))) (node (node (lf 846764701413228692) (lf 6420151563962208682000) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 46184589230149) (lf 900822188511789114) (lf 46184589230149) (lf 46184589230149)) (node (lf 1827033) (lf 1157559260625666158) (lf 1827033) (lf 1827033)) (node (lf 3473785) (lf 13288128548) (lf 3473785) (lf 3473785))) (node (node (lf 499757) (lf 8043591149838238384156) (lf 499757) (lf 499757)) (node (lf 51132458688581) (lf 88520619204628) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211049) (lf 127550328438792) (lf 7584211049) (lf 7584211049)) (node (lf 89620399243288) (lf 1098962979258777626) (lf 89620399243288) (lf 89620399243288)))) (node (node (node (lf 95118293049483) (lf 1116987276527599660) (lf 1044942872669356082) (lf 95118293049483)) (node (lf 12752191671) (lf 837761898123837480) (lf 12752191671) (lf 12752191671)) (node (lf 134704738771141) (lf 2105382) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615733) (lf 130851414065166) (lf 8389615733) (lf 8389615733))) (node (node (lf 117110136283269) (lf 954873083104755784) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091053) (lf 1116987274044571692) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 141304022384678) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424565) (lf 1098959680723779604) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843104910) (lf 8043555114444149587984) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172895966150788) (lf 1116994970625966138) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134155989721284) (lf 1098955282677071880) (lf 134155989721284) (lf 134155989721284)) (node (lf 878285499884830736) (lf 16509747238) (lf 878285499884830736) (lf 878285499884830736))) (node (node (lf 7449600047) (lf 8043735265026314502172) (lf 7449600047) (lf 7449600047)) (node (lf 61028331806795) (lf 141300532297736) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028053) (lf 111055640870920) (lf 139104933028053) (lf 139104933028053)) (node (lf 963859940924637212) (lf 134148203528228) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 7527046286980976582788) (lf 1135002774548742190) (lf 1044950569250865202) (lf 7527046286980976582788)) (node (lf 12416639157) (lf 9298239969427482083368) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856315822162) (lf 16509837430) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 115457138711704186634747998) (lf 945833992576598030) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1269787) (lf 1117004868713644108) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 9150548926545760272430) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 945863679390810145) (lf 6241869909) (lf 6241869909)) (node (lf 3539273) (lf 1044916484390141972) (lf 3539273) (lf 3539273))) (node (node (lf 3154452519) (lf 6420223625954293252120) (lf 3154452519) (lf 3154452519)) (node (lf 57729796874249) (lf 9298113888429124780108) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621449384) (lf 81366276538376) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 954852740864573456) (lf 137452242026566) (lf 954852740864573456) (lf 954852740864573456))) (node (node (lf 3288702993) (lf 774706005782396958) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717199) (lf 141296639705100) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528440148023) (lf 1126027458379579400) (lf 66528440148023) (lf 66528440148023)) (node (lf 918823944785068062) (lf 945866977925742628) (lf 918823944785068062) (lf 918823944785068062))))) (node (node (node (node (lf 13221666949) (lf 918826693899681832) (lf 134148203626534) (lf 13221666949)) (node (lf 1482805) (lf 8043681222930297585694) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 1157536164438687758) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775456473) (lf 9395552268) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 82209907356971112272592904) (lf 900819991971561526) (lf 9076843028238220197958) (lf 82209907356971112272592904)) (node (lf 94905178124558541550665754) (lf 7896107278036934131756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 10804838436) (lf 5973385289) (lf 5973385289)) (node (lf 3440913) (lf 9224281842053018107918) (lf 3440913) (lf 3440913))) (node (node (lf 1286173) (lf 117658683949142) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 900819989488533558) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 1157562556744679498) (lf 14967070927) (lf 14967070927)) (node (lf 3514795) (lf 10335174682) (lf 3514795) (lf 3514795))) (node (node (lf 127555698294953) (lf 9297870667660967264284) (lf 127555698294953) (lf 127555698294953)) (node (lf 129206509478091) (lf 8855419057754612645974) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438094895) (lf 15972810760) (lf 69826438094895) (lf 69826438094895)) (node (lf 878304192119652376) (lf 84665751093274) (lf 878304192119652376) (lf 878304192119652376)))) (node (node (node (lf 10403045515) (lf 878301994438541356) (lf 1071972167417741350) (lf 10403045515)) (node (lf 134153036562613) (lf 7822194198753371848744) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158341) (lf 1157536164841340948) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243499579) (lf 1098955282677284876) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 46732801187861) (lf 927843788759089210) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 954857687458938924) (lf 8389107765) (lf 8389107765)) (node (lf 9150562459341049888920) (lf 3355754529) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3359007) (lf 130851816718356) (lf 3359007) (lf 3359007))) (node (node (lf 52228882915343) (lf 6862891436130552741904) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 8043708259921224646714) (lf 117111747322053) (lf 117111747322053)) (node (lf 1777825) (lf 1157560360539963508) (lf 1777825) (lf 1777825)) (node (lf 3416479) (lf 15972810788) (lf 3416479) (lf 3416479))) (node (node (lf 103365905588364) (lf 7600896313666168111132) (lf 103365905588364) (lf 103365905588364)) (node (lf 5167996941) (lf 141302814277665) (lf 5167996941) (lf 5167996941)) (node (lf 132507192074417) (lf 137447141048328) (lf 132507192074417) (lf 132507192074417)) (node (lf 878294296783290396) (lf 9224254827052323602458) (lf 878294296783290396) (lf 878294296783290396)))) (node (node (node (lf 95118293082253) (lf 810743601377476654) (lf 909835981346619442) (lf 95118293082253)) (node (lf 16510337207) (lf 8855337967672552390696) (lf 16510337207) (lf 16510337207)) (node (lf 1098997070630109380) (lf 17248583748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389566525) (lf 693632410490978318) (lf 8389566525) (lf 8389566525))) (node (node (lf 7822230218758660702340) (lf 981894680869027912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341807) (lf 7600896323561772761134) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 141300800766002) (lf 138003676356811) (lf 138003676356811)) (node (lf 3391803) (lf 891794094777745428) (lf 3391803) (lf 3391803))) (node (node (lf 270365) (lf 8043618164838932889616) (lf 270365) (lf 270365)) (node (lf 5839118407) (lf 9150512912042392404040) (lf 5839118407) (lf 5839118407)) (node (lf 62129453998121) (lf 78067741605896) (lf 62129453998121) (lf 62129453998121)) (node (lf 756694357259911184) (lf 14093533234) (lf 756694357259911184) (lf 756694357259911184))) (node (node (lf 131404458745999) (lf 9298140883638609985564) (lf 131404458745999) (lf 131404458745999)) (node (lf 61029271330891) (lf 141303216979976) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104664461493) (lf 134148203626504) (lf 139104664461493) (lf 139104664461493)) (node (lf 1116982328255512604) (lf 115454224252964) (lf 1116982328255512604) (lf 1116982328255512604)))) (node (node (node (lf 43432789811215) (lf 900818892459933748) (lf 1099005860212703282) (lf 43432789811215)) (node (lf 12416622761) (lf 1134999473530830888) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 88521021095962) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711701987074490430) (lf 891790796242862094) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50031738740763) (lf 963883580894396494) (lf 50031738740763) (lf 50031738740763)) (node (lf 516157) (lf 9298239972726016966702) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 1098986069003108385) (lf 6241820749) (lf 6241820749)) (node (lf 3457359) (lf 1125981278890770452) (lf 3457359) (lf 3457359))) (node (node (lf 1384489) (lf 8043618169236979400728) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 9150666036628746534988) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846282987) (lf 891794094777597960) (lf 16846282987) (lf 16846282987)) (node (lf 1116982327450206224) (lf 127557442535506) (lf 1116982327450206224) (lf 1116982327450206224))) (node (node (lf 7583703057) (lf 783713205037154334) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491791) (lf 1157540562351046668) (lf 131406606491791) (lf 131406606491791)) (node (lf 136905775308983) (lf 1126035154961088520) (lf 136905775308983) (lf 136905775308983)) (node (lf 981874339568369694) (lf 1098993765584617508) (lf 981874339568369694) (lf 981874339568369694)))))) (node (node (node (node (node (lf 1204357) (lf 774711505823563816) (lf 1099009158747635748) (lf 1204357)) (node (lf 11879686313) (lf 819742002056183838) (lf 11879686313) (lf 11879686313)) (node (lf 1071978770998018190) (lf 1157562552583929868) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577642678) (lf 8781289767206029213708) (lf 16577642678) (lf 16577642678))) (node (node (lf 113810124972175) (lf 954862087988478004) (lf 7748524331441874059332) (lf 113810124972175)) (node (lf 16711622809) (lf 9297942734051098345516) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 1157532866709061658) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056881) (lf 1098956382188912654) (lf 1056881) (lf 1056881))) (node (node (lf 120407060603027) (lf 113260637438030) (lf 120407060603027) (lf 120407060603027)) (node (lf 96718788214909369626001440) (lf 8043618184630142189620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1157536168196784198) (lf 8389369885) (lf 8389369885)) (node (lf 3424599) (lf 9002902902068126203924) (lf 3424599) (lf 3424599))) (node (node (lf 57727112241161) (lf 6346391615862070296604) (lf 57727112241161) (lf 57727112241161)) (node (lf 118760746303684) (lf 8855392031758801862734) (lf 118760746303684) (lf 118760746303684)) (node (lf 8389533741) (lf 1107966880112607240) (lf 8389533741) (lf 8389533741)) (node (lf 756694357796782104) (lf 135255500439656) (lf 756694357796782104) (lf 756694357796782104)))) (node (node (node (lf 581647) (lf 963862690173468712) (lf 1071964470836232230) (lf 581647)) (node (lf 29140480991253) (lf 8043735266125826129950) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953392339) (lf 1157555955648282638) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641107641) (lf 891789696731217932) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 87970662170764) (lf 963870386754863158) (lf 87970662170764) (lf 87970662170764)) (node (lf 1126004373065261210) (lf 8043699245025388494892) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 141300398063652) (lf 8120901657) (lf 8120901657)) (node (lf 3408153) (lf 9003083042754686468110) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280076) (lf 131952335110256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9445588753034933305504) (lf 954863185017077814) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1004422578034032798) (lf 1157560358258262098) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3482023) (lf 130852219371546) (lf 3482023) (lf 3482023))) (node (node (lf 475182) (lf 7527046286976412385308) (lf 475182) (lf 475182)) (node (lf 8043708269824413548682) (lf 9298276025712291807322) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507191861423) (lf 882790193923571720) (lf 132507191861423) (lf 132507191861423)) (node (lf 954852741401444376) (lf 1071941381091803162) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 42333143965709) (lf 918841537910636588) (lf 1108013059601661990) (lf 42333143965709)) (node (lf 1499191) (lf 8855256902879259574312) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 1157559254585868308) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138555311341786) (lf 9002677718788222386190) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 117108525670547) (lf 1080966176089964602) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107373) (lf 9150566939844758159404) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905995) (lf 141300800765990) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522847) (lf 81367216193556) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613844549646) (lf 711647914417700880) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 125908377247941) (lf 8855419042361449857082) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 666609712007053320) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 13153894438) (lf 3383707) (lf 3383707))) (node (node (lf 103365905588364) (lf 9297996768450533867548) (lf 103365905588364) (lf 103365905588364)) (node (lf 112713566560397) (lf 141297176444936) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 127550328455176) (lf 2007157) (lf 2007157)) (node (lf 837759151358033948) (lf 3355754532) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 112711552835717) (lf 918829992434565166) (lf 1107994367903711282) (lf 112711552835717)) (node (lf 8120639543) (lf 9150512894450206359592) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 14094180434) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975676) (lf 8781343811501069385742) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10330573028833030774804) (lf 109964250038344) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341879) (lf 8855337970971087274030) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 135247849472033) (lf 138003407855771) (lf 138003407855771)) (node (lf 3473729) (lf 1098959680723795988) (lf 3473729) (lf 3473729))) (node (node (lf 1319065) (lf 5829873772398985314328) (lf 1319065) (lf 1319065)) (node (lf 117661167575234) (lf 9298276015816687157320) (lf 117661167575234) (lf 117661167575234)) (node (lf 136905372803301) (lf 945833992576417800) (lf 136905372803301) (lf 136905372803301)) (node (lf 819744752043212816) (lf 16778215474) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 130854635823246) (lf 6420241643651337650206) (lf 130854635823246) (lf 130854635823246)) (node (lf 100949364644900102929465358) (lf 1157506477490077708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982617780) (lf 1044943972181000200) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 810737553727979550) (lf 945863679390810148) (lf 810737553727979550) (lf 810737553727979550))))) (node (node (node (node (lf 1335435) (lf 878300894658461736) (lf 1126035154961088548) (lf 1335435)) (node (lf 16174686377) (lf 7822257243650597011486) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 725164211931660302) (lf 5436465169) (lf 5436465169)) (node (lf 66528440295481) (lf 666609713080860684) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 783713206245908618) (lf 981891933230809140) (lf 9224281871739832057924) (lf 783713206245908618)) (node (lf 4094124059) (lf 7527109346167288709164) (lf 4094124059) (lf 4094124059)) (node (lf 1108007568621101254) (lf 1157552657918656538) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3416479) (lf 1044913185855258638) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868947) (lf 1117009266760155220) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564833) (lf 9298077846437966217268) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 1157562556476244038) (lf 6376054863) (lf 6376054863)) (node (lf 3490139) (lf 9003056024455457079316) (lf 3490139) (lf 3490139))) (node (node (lf 57728185999369) (lf 7379409283991684235292) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 9150666037728258162766) (lf 1663051) (lf 1663051)) (node (lf 8322416684) (lf 311304) (lf 8322416684) (lf 8322416684)) (node (lf 783715955561054232) (lf 135256305746036) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 22541666230281) (lf 1134999476013858856) (lf 1044943972181000230) (lf 22541666230281)) (node (lf 64324987297813) (lf 9298140884738121613342) (lf 64324987297813) (lf 64324987297813)) (node (lf 981902380739748034) (lf 10805739540) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9445854497302812229816) (lf 1098955282677268492) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403094675) (lf 1116992774085738550) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 918828890439909420) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 141302814277668) (lf 14564384921) (lf 14564384921)) (node (lf 3522841) (lf 9932423188) (lf 3522841) (lf 3522841))) (node (node (lf 103914386186381) (lf 138549404876924) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 7600959380553625829434) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 1157560359734657128) (lf 1056857) (lf 1056857)) (node (lf 3408249) (lf 311332) (lf 3408249) (lf 3408249))) (node (node (lf 4094009381) (lf 6862972507520915324956) (lf 4094009381) (lf 4094009381)) (node (lf 1679437) (lf 1117024657439916144) (lf 1679437) (lf 1679437)) (node (lf 131957436039342) (lf 107756703219720) (lf 131957436039342) (lf 131957436039342)) (node (lf 1080953530968047640) (lf 909811792090644506) (lf 1080953530968047640) (lf 1080953530968047640)))) (node (node (node (lf 41784394874893) (lf 963864889196724268) (lf 1126035154961088550) (lf 41784394874893)) (node (lf 65424633258023) (lf 8855274917277769089064) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 1318948) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135045110511911098) (lf 9529868302) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 117108257235077) (lf 918844286085726280) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685058205) (lf 9298239971626505338924) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 130849265991713) (lf 67626072629275) (lf 67626072629275)) (node (lf 3359023) (lf 945837291111481364) (lf 3359023) (lf 3359023))) (node (node (lf 855771900802187406) (lf 6862963493724590800912) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7822338331541218279556) (lf 9150666026733141884986) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 945832893064773640) (lf 16443580645) (lf 16443580645)) (node (lf 3506559) (lf 15570108454) (lf 3506559) (lf 3506559))) (node (node (lf 4228243495) (lf 8855355975473992138780) (lf 4228243495) (lf 4228243495)) (node (lf 13758922892) (lf 10804838408) (lf 13758922892) (lf 13758922892)) (node (lf 68727329169461) (lf 137447141064712) (lf 68727329169461) (lf 68727329169461)) (node (lf 927831143905607708) (lf 115454224154660) (lf 927831143905607708) (lf 927831143905607708)))) (node (node (node (lf 7527046280383705464964) (lf 981880387217866798) (lf 1071967769371164722) (lf 7527046280383705464964)) (node (lf 3825541145) (lf 9298140890235679752232) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907527) (lf 17248927854) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243663455) (lf 882783596853886990) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 972878685320454292) (lf 963882481382768716) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325111) (lf 8855364992568851546158) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967331868826) (lf 891820487016497220) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375433) (lf 891794094777843732) (lf 3375433) (lf 3375433))) (node (node (lf 3489988645) (lf 6862900447727854010392) (lf 3489988645) (lf 3489988645)) (node (lf 40136939708425) (lf 9298086866831360507980) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 1125977980355592200) (lf 132506789159081) (lf 132506789159081)) (node (lf 918823943845543952) (lf 134153572876356) (lf 918823943845543952) (lf 918823943845543952))) (node (node (lf 3288719377) (lf 8043555122140730982430) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 1157509776025010188) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 1071984262045827080) (lf 2023543) (lf 2023543)) (node (lf 878304192522305566) (lf 1044943972181000228) (lf 878304192522305566) (lf 878304192522305566))))) (node (node (node (node (lf 873787397950750852) (lf 878304193193394216) (lf 115454224252966) (lf 873787397950750852)) (node (lf 3624304691) (lf 9150422816960100646942) (lf 3624304691) (lf 3624304691)) (node (lf 5436416017) (lf 141296773922830) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554793) (lf 9002677717688710758412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 927837191354310794) (lf 98966986276916) (lf 9224281872839343685702) (lf 927837191354310794)) (node (lf 8254873651) (lf 9150422824656682041388) (lf 8254873651) (lf 8254873651)) (node (lf 5973401673) (lf 1157560354500165658) (lf 5973401673) (lf 5973401673)) (node (lf 3547567) (lf 8781541969884674048014) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263818) (lf 1080981569252753494) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548449) (lf 1135006070600597556) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 1157555959674814538) (lf 6375989279) (lf 6375989279)) (node (lf 3440993) (lf 9224470996535902896148) (lf 3440993) (lf 3440993))) (node (node (lf 15570698409) (lf 8043492070646436053020) (lf 15570698409) (lf 15570698409)) (node (lf 6040420427) (lf 1135020364251758670) (lf 6040420427) (lf 6040420427)) (node (lf 69826572574799) (lf 13556596744) (lf 69826572574799) (lf 69826572574799)) (node (lf 819744752580083736) (lf 945840589646364698) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 9597722763) (lf 878297596391964716) (lf 1071967769371164710) (lf 9597722763)) (node (lf 134702591025301) (lf 1134993975972691998) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 882786895388745748) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 945832893064986636) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29139004497941) (lf 900822190994817082) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107771) (lf 8855392013067104190508) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 141303753916452) (lf 16711885001) (lf 16711885001)) (node (lf 3473693) (lf 111060607123476) (lf 3473693) (lf 3473693))) (node (node (lf 846764701413228684) (lf 6862873421732043227152) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5100863557) (lf 8855355991966666555450) (lf 5100863557) (lf 5100863557)) (node (lf 2105567) (lf 1157560360137310318) (lf 2105567) (lf 2105567)) (node (lf 3506553) (lf 13556596772) (lf 3506553) (lf 3506553))) (node (node (lf 368653) (lf 819740902544556060) (lf 368653) (lf 368653)) (node (lf 5167996997) (lf 88521021857818) (lf 5167996997) (lf 5167996997)) (node (lf 7584211025) (lf 130849265975304) (lf 7584211025) (lf 7584211025)) (node (lf 734173611149213724) (lf 1107970178647736346) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 112710479093899) (lf 1135001675037114412) (lf 1071964470836232242) (lf 112710479093899)) (node (lf 135252682408119) (lf 7600959370658021179432) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311307415701) (lf 1318962) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615709) (lf 135249460641806) (lf 8389615709) (lf 8389615709))) (node (node (lf 6641530511650192507012) (lf 954873085252239432) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16980091037) (lf 1135001672554086444) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066955) (lf 141300398063666) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506485) (lf 1125981278890655764) (lf 3506485) (lf 3506485))) (node (node (lf 999903581619609742) (lf 9297933711458680799248) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 1135009369135480890) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1107962482066030600) (lf 1908841) (lf 1908841)) (node (lf 734172510832263184) (lf 16778215462) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 7449468943) (lf 8855401011470265925660) (lf 7449468943) (lf 7449468943)) (node (lf 52232104534087) (lf 141300800765960) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104933028021) (lf 115454224252936) (lf 139104933028021) (lf 139104933028021)) (node (lf 981874339434151964) (lf 135247849373732) (lf 981874339434151964) (lf 981874339434151964)))) (node (node (node (lf 1171471) (lf 95668451393582) (lf 1098993765584617522) (lf 1171471)) (node (lf 12416639145) (lf 1080956278002286632) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856315822150) (lf 17248993398) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 115457138711704186634747966) (lf 1044913185855143950) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 32437673631771) (lf 1135019267223158860) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 963865986225324078) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 1157540566109143108) (lf 6241869901) (lf 6241869901)) (node (lf 3391821) (lf 1071938082557018132) (lf 3391821) (lf 3391821))) (node (node (lf 3691323431) (lf 7822176175558769311768) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877828) (lf 8855401037858544992332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992018976014504) (lf 81366410756104) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 954870333050617872) (lf 115462277578826) (lf 954870333050617872) (lf 954870333050617872))) (node (node (lf 7583703085) (lf 6862972508620426952734) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491847) (lf 882794047046451212) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826975031351) (lf 1099009158747635720) (lf 69826975031351) (lf 69826975031351)) (node (lf 927831144039825438) (lf 1071967769371164708) (lf 927831144039825438) (lf 927831144039825438))))) (node (node (node (node (lf 122889) (lf 918841537642201128) (lf 135247849472038) (lf 122889)) (node (lf 31339638579237) (lf 8855355976573503766558) (lf 31339638579237) (lf 31339638579237)) (node (lf 49483795300435) (lf 1157540562485264398) (lf 49483795300435) (lf 49483795300435)) (node (lf 136905775456441) (lf 108861046964236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907429036952849072140) (lf 900827140072210486) (lf 9003083073541012045894) (lf 82209907429036952849072140)) (node (lf 138001394393243) (lf 9298059827641410191404) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 17247289380) (lf 8120901717) (lf 8120901717)) (node (lf 3457297) (lf 8781596013080202592270) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 1135026963804553306) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105529) (lf 918834387998048310) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 1157552661676752978) (lf 14967070879) (lf 14967070879)) (node (lf 3539297) (lf 108861986488346) (lf 3539297) (lf 3539297))) (node (node (lf 3959808045) (lf 711654511487467548) (lf 3959808045) (lf 3959808045)) (node (lf 113813212455051) (lf 9298239994716249522262) (lf 113813212455051) (lf 113813212455051)) (node (lf 69276749652014) (lf 16375513096) (lf 69276749652014) (lf 69276749652014)) (node (lf 900809545872900120) (lf 882790193923670042) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 13624270987) (lf 837764099630121004) (lf 1098993765584617510) (lf 13624270987)) (node (lf 1098981675520925844) (lf 8855211866882985787432) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 46734814781461) (lf 945837291111456788) (lf 46734814781461) (lf 46734814781461)) (node (lf 68177976049722) (lf 1098955282677383180) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 46182978224149) (lf 954865386523361338) (lf 46182978224149) (lf 46182978224149)) (node (lf 4094009373) (lf 8855401020266358947884) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 17247387686) (lf 1794139) (lf 1794139)) (node (lf 3408159) (lf 134150351650836) (lf 3408159) (lf 3408159))) (node (node (lf 52231030431771) (lf 8043483056850111528976) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840344261) (lf 8855364999165921312826) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752388292768) (lf 1157562559563251828) (lf 140752388292768) (lf 140752388292768)) (node (lf 3473789) (lf 16375513124) (lf 3473789) (lf 3473789))) (node (node (lf 12617908397) (lf 7822257242551085383708) (lf 12617908397) (lf 12617908397)) (node (lf 5436448837) (lf 141303619682337) (lf 5436448837) (lf 5436448837)) (node (lf 140753663541480) (lf 3355754504) (lf 140753663541480) (lf 140753663541480)) (node (lf 774708756574732316) (lf 7453376403172240179226) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 112710479126669) (lf 819750800632234030) (lf 945864778902454322) (lf 112710479126669)) (node (lf 1515577) (lf 900812292907139112) (lf 1515577) (lf 1515577)) (node (lf 972894631594852500) (lf 13288874054) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 114852675792889672658288700) (lf 7231817309306648477710) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7822230220957683957892) (lf 1080973872671359048) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341791) (lf 8043618181331607306286) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 141301337702450) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522875) (lf 909808493555662868) (lf 3522875) (lf 3522875))) (node (node (lf 270361) (lf 9298077826646756917264) (lf 270361) (lf 270361)) (node (lf 47284235075655) (lf 9298113886230101524552) (lf 47284235075655) (lf 47284235075655)) (node (lf 66527500509225) (lf 78067875823624) (lf 66527500509225) (lf 66527500509225)) (node (lf 878294295977984016) (lf 15570108466) (lf 878294295977984016) (lf 878294295977984016))) (node (node (lf 104465417232526) (lf 981870489130188828) (lf 104465417232526) (lf 104465417232526)) (node (lf 52232104534031) (lf 141303619682312) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104664330421) (lf 135247849472008) (lf 139104664330421) (lf 139104664330421)) (node (lf 1134996726765027356) (lf 127550328553508) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 43433863553039) (lf 900827139937992756) (lf 1108013059601662002) (lf 43433863553039)) (node (lf 12416622745) (lf 6862972516317008347180) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 141297579229210) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105473) (lf 909805195020779534) (lf 2105473) (lf 2105473))) (node (node (lf 49481915809819) (lf 981897979403911246) (lf 49481915809819) (lf 49481915809819)) (node (lf 516153) (lf 1080959576537169966) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 1157559257807093828) (lf 8389369941) (lf 8389369941)) (node (lf 3375445) (lf 7305793440084505690132) (lf 3375445) (lf 3375445))) (node (node (lf 26940786663461) (lf 7822320290746845429784) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 9298239989218691383372) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 945837291111350280) (lf 16040943819) (lf 16040943819)) (node (lf 1134996725959720976) (lf 134154512400466) (lf 1134996725959720976) (lf 1134996725959720976))) (node (node (lf 11879702701) (lf 6862999530218191224862) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770998051014) (lf 1157552656979132428) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16645021910) (lf 5682236762817187397644) (lf 16645021910) (lf 16645021910)) (node (lf 1080953531370700830) (lf 1108000964973576228) (lf 1080953531370700830) (lf 1080953531370700830)))))) (node (node (node (node (node (lf 1335429) (lf 783718705078321192) (lf 1108016358136594468) (lf 1335429)) (node (lf 11879686289) (lf 7379535385880762466334) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 1157506477624295438) (lf 5436465229) (lf 5436465229)) (node (lf 2039929) (lf 9002650696090946486284) (lf 2039929) (lf 2039929))) (node (node (lf 113811198713999) (lf 954870335466537012) (lf 8560181070686570725444) (lf 113811198713999)) (node (lf 9150418326558640242840) (lf 6862999537914772619308) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 999917878962176198) (lf 909815645750247450) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2105597) (lf 1125977980355788814) (lf 2105597) (lf 2105597))) (node (node (lf 102814874558603) (lf 963886879429279828) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564861) (lf 9298059832039456702516) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1157540566243360838) (lf 1826911) (lf 1826911)) (node (lf 3490135) (lf 8781559987581718446100) (lf 3490135) (lf 3490135))) (node (node (lf 57727649128485) (lf 6420178592157042720796) (lf 57727649128485) (lf 57727649128485)) (node (lf 127556839325892) (lf 9150548944137946316878) (lf 127556839325892) (lf 127556839325892)) (node (lf 7583932461) (lf 1125981278890524680) (lf 7583932461) (lf 7583932461)) (node (lf 878294296514854936) (lf 134156391448686) (lf 878294296514854936) (lf 878294296514854936)))) (node (node (node (lf 581671) (lf 981877088682983464) (lf 1098986069003108390) (lf 581671)) (node (lf 64324987412517) (lf 8043744273325080887326) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211795902611) (lf 1157559254183215118) (lf 118211795902611) (lf 118211795902611)) (node (lf 136904835801273) (lf 945832893064970252) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 792721505079378060) (lf 981884785264377910) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1126004373065261210) (lf 8855355984270085161004) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 141300532297764) (lf 14564384981) (lf 14564384981)) (node (lf 3424537) (lf 9076870019049658892302) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736230924) (lf 131954482593904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 1080963974583681078) (lf 1614019) (lf 1614019)) (node (lf 778329) (lf 1157562557281550418) (lf 778329) (lf 778329)) (node (lf 3506545) (lf 134150754304026) (lf 3506545) (lf 3506545))) (node (node (lf 1417261) (lf 8043555121041219354652) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 1117012562812010586) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957436268750) (lf 1044919782924828680) (lf 131957436268750) (lf 131957436268750)) (node (lf 954870333587488792) (lf 1125984577425555482) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 42334217707533) (lf 927836092177694764) (lf 1099009158747635750) (lf 42334217707533)) (node (lf 31339772796967) (lf 819747499614322728) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 1107966880112713748) (lf 119311307530437) (lf 119311307530437)) (node (lf 138555311341754) (lf 84671925010446) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 117110136283283) (lf 1116994973108994106) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107357) (lf 9298140892434703007788) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 141301337702438) (lf 67626072694859) (lf 67626072694859)) (node (lf 3424553) (lf 882786895388770324) (lf 3424553) (lf 3424553))) (node (node (lf 105014032031887) (lf 6420223621556246741008) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747289221) (lf 9150566947541339553850) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 76968229961736) (lf 1925283) (lf 1925283)) (node (lf 3408255) (lf 13288128550) (lf 3408255) (lf 3408255))) (node (node (lf 1433647) (lf 837755301054070812) (lf 1433647) (lf 1433647)) (node (lf 13758972100) (lf 1318920) (lf 13758972100) (lf 13758972100)) (node (lf 68727597867093) (lf 130849265991688) (lf 68727597867093) (lf 68727597867093)) (node (lf 878304192388087836) (lf 107756703236132) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 112711552966797) (lf 927837191689322542) (lf 1126008766681628722) (lf 112711552966797)) (node (lf 3825639465) (lf 8855392010868080934952) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254355) (lf 17248698450) (lf 65426915254355) (lf 65426915254355)) (node (lf 140754468946108) (lf 9224065669270903930894) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10330573028833030774792) (lf 927853684363739212) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 9150485876150976970798) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 141303753916466) (lf 138003407790235) (lf 138003407790235)) (node (lf 3506497) (lf 1107966880112754708) (lf 3506497) (lf 3506497))) (node (node (lf 1319057) (lf 6862891440528599253016) (lf 1319057) (lf 1319057)) (node (lf 117661570228418) (lf 1117002667207360584) (lf 117661570228418) (lf 117661570228418)) (node (lf 128108474212521) (lf 1044913185854963720) (lf 128108474212521) (lf 128108474212521)) (node (lf 837759150552727568) (lf 108864805060676) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 1450033) (lf 6641602572536254922782) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 10805673996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117027413064843444) (lf 1071965570347876360) (lf 1117027413064843444) (lf 1117027413064843444)) (node (lf 878300893987373086) (lf 1044942872669356068) (lf 878300893987373086) (lf 878300893987373086))))) (node (node (node (node (lf 1597579) (lf 819747502097350696) (lf 107756703334438) (lf 1597579)) (node (lf 16174686353) (lf 7896044219945569435678) (lf 16174686353) (lf 16174686353)) (node (lf 5436448841) (lf 693632416597884942) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950812216) (lf 666609713215078412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 927828394321764490) (lf 1080962877555081268) (lf 9224317900536851087428) (lf 927828394321764490)) (node (lf 4228341811) (lf 7600896322462261133356) (lf 4228341811) (lf 4228341811)) (node (lf 1108007568553951430) (lf 1071945232335880218) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3449251) (lf 1071934784022134798) (lf 3449251) (lf 3449251))) (node (node (lf 6862900449933387776138) (lf 1135023665269669972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2105535) (lf 8855392017465150701620) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 1157540566511796298) (lf 8523604055) (lf 8523604055)) (node (lf 3539291) (lf 9003083046053221351444) (lf 3539291) (lf 3539291))) (node (node (lf 89464347826477860678565896) (lf 7526983236581629083676) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50033081294923) (lf 9298239990318203011150) (lf 50033081294923) (lf 50033081294923)) (node (lf 7516815404) (lf 409608) (lf 7516815404) (lf 7516815404)) (node (lf 878297595049787416) (lf 137455463252086) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 40133852274697) (lf 92369916510248) (lf 1071965570347876390) (lf 40133852274697)) (node (lf 93089501971846011145191444) (lf 981871588641816606) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 963886882651390098) (lf 17248190484) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9445854497302006923448) (lf 1125976880844144652) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14161191059) (lf 1135007172595253302) (lf 14161191059) (lf 14161191059)) (node (lf 4094124085) (lf 8855364991469339918380) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 141303216980004) (lf 14564368585) (lf 14564368585)) (node (lf 3375389) (lf 9932521492) (lf 3375389) (lf 3375389))) (node (node (lf 103914386137229) (lf 138551552360572) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 8043681238323460374586) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 1126027460996972648) (lf 729121) (lf 729121)) (node (lf 3424633) (lf 409636) (lf 3424633) (lf 3424633))) (node (node (lf 3020201997) (lf 8043564128240474112028) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921925) (lf 1135039055949430896) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344681134) (lf 108856349065224) (lf 131407344681134) (lf 131407344681134)) (node (lf 1116982327987077144) (lf 945840589646479386) (lf 1116982327987077144) (lf 1116982327987077144)))) (node (node (node (lf 95117487743115) (lf 981879287706239020) (lf 891820483057057842) (lf 95117487743115)) (node (lf 65425170161703) (lf 9150422822457658785832) (lf 65425170161703) (lf 65425170161703)) (node (lf 117112149942421) (lf 1318950) (lf 117112149942421) (lf 117112149942421)) (node (lf 138004414546106) (lf 108861181181966) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 117110136316053) (lf 918844288233209928) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091061) (lf 1080958477025542188) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961290) (lf 141303216980006) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522863) (lf 1044916484390027284) (lf 3522863) (lf 3522863))) (node (node (lf 999887088878043278) (lf 7527046280379342618640) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8412634141899923931268) (lf 9298239979323086733370) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1044912086343319560) (lf 15638241477) (lf 15638241477)) (node (lf 3539327) (lf 15972810790) (lf 3539327) (lf 3539327))) (node (node (lf 3154436111) (lf 9298077833243826683932) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 17247289352) (lf 1695823) (lf 1695823)) (node (lf 68177774944308) (lf 107756703334408) (lf 68177774944308) (lf 68177774944308)) (node (lf 954852741669879836) (lf 127550328455204) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 7527046286980976582794) (lf 1080959579020197934) (lf 1098989367538040882) (lf 7527046286980976582794)) (node (lf 8120639529) (lf 981877086199955496) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151174) (lf 16375881844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975227999) (lf 891790796242845710) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 118759605141657) (lf 981896882039767116) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819325103) (lf 9150512897748741242926) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331803290) (lf 1157533969039278148) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3457353) (lf 909808493555761172) (lf 3457353) (lf 3457353))) (node (node (lf 3490021413) (lf 7822131139562495524888) (lf 3490021413) (lf 3490021413)) (node (lf 57729259986953) (lf 8855392030659290234956) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835670185) (lf 9932275720) (lf 136904835670185) (lf 136904835670185)) (node (lf 918841536031588368) (lf 127556637229126) (lf 918841536031588368) (lf 918841536031588368))) (node (node (lf 7583703087) (lf 8855211861385427648542) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491851) (lf 76968230133772) (lf 131406606491851) (lf 131406606491851)) (node (lf 69827109511255) (lf 1099005860212703240) (lf 69827109511255) (lf 69827109511255)) (node (lf 900809546275553310) (lf 1071965570347876388) (lf 900809546275553310) (lf 900809546275553310))))) (node (node (node (node (lf 10000375941) (lf 900812295390167080) (lf 127550328553510) (lf 10000375941)) (node (lf 3892740147) (lf 9297996769550045495326) (lf 3892740147) (lf 3892740147)) (node (lf 7583965201) (lf 78073982926862) (lf 7583965201) (lf 7583965201)) (node (lf 136905775554777) (lf 9076464693983683182604) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 26939175854093) (lf 107214464335924) (lf 9224317901636362715206) (lf 26939175854093)) (node (lf 67623924949019) (lf 9297996777246626889772) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 1125988427864424474) (lf 8120901719) (lf 8120901719)) (node (lf 3375377) (lf 7748542316153569624078) (lf 3375377) (lf 3375377))) (node (node (lf 8043618171440365453450) (lf 1117010366271782998) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2105533) (lf 8043618185729653817398) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 1157559258209747018) (lf 8523603999) (lf 8523603999)) (node (lf 3473761) (lf 10335059994) (lf 3473761) (lf 3473761))) (node (node (lf 15570763945) (lf 8855148809891132719132) (lf 15570763945) (lf 15570763945)) (node (lf 6040436811) (lf 9298239993616737894484) (lf 6040436811) (lf 6040436811)) (node (lf 69826572574767) (lf 14093533192) (lf 69826572574767) (lf 69826572574767)) (node (lf 878301993096364056) (lf 1107970178647621658) (lf 878301993096364056) (lf 878301993096364056)))) (node (node (node (lf 10403029131) (lf 810742501865848876) (lf 1126010965704917030) (lf 10403029131)) (node (lf 134702859460757) (lf 6420241649148895789096) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972369477) (lf 1157532866306408468) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827377979451) (lf 1044912086343532556) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46731190542357) (lf 900827140340645946) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 9150539918246993887276) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 137449758998564) (lf 14564270233) (lf 14564270233)) (node (lf 3490077) (lf 115458653700116) (lf 3490077) (lf 3490077))) (node (node (lf 846764701413179532) (lf 5829873768000938803216) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5637734469) (lf 9150503897146556252218) (lf 5637734469) (lf 5637734469)) (node (lf 1826977) (lf 1126030759531855982) (lf 1826977) (lf 1826977)) (node (lf 3539321) (lf 14093533220) (lf 3539321) (lf 3539321))) (node (node (lf 4094009381) (lf 7379535384781250838556) (lf 4094009381) (lf 4094009381)) (node (lf 42336231399437) (lf 141300398063649) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210993) (lf 134148203511816) (lf 7584210993) (lf 7584210993)) (node (lf 878288799225069596) (lf 7453367395972985421850) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 112711552835723) (lf 94568939765804) (lf 1098986069003108402) (lf 112711552835723)) (node (lf 135252682408119) (lf 7896107275837910876200) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771093) (lf 2105394) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389615677) (lf 137448483930126) (lf 8389615677) (lf 8389615677))) (node (node (lf 7822122132367603810436) (lf 963880282359513160) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564735) (lf 7896026214343152943150) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 108856349179937) (lf 138003676356819) (lf 138003676356819)) (node (lf 3359031) (lf 81367216209940) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 774698309201002512) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 9298077857433082495048) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 666610811518697480) (lf 66528037642313) (lf 66528037642313)) (node (lf 734173610343907344) (lf 13288128562) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 91277957943850287122137102) (lf 8855419025868775440412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 141301337702408) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641074869) (lf 127550328553480) (lf 136905641074869) (lf 136905641074869)) (node (lf 981891931620196380) (lf 108856349179940) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 2080514063) (lf 819754099167117364) (lf 1126015363751493682) (lf 2080514063)) (node (lf 12416639129) (lf 9298275998224501112872) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 17249026170) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634616894) (lf 1071934784022020110) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50029859676187) (lf 112161125810252) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 8855419035764380090414) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 1157552660737228868) (lf 8389369947) (lf 8389369947)) (node (lf 3359055) (lf 1098959680723894292) (lf 3359055) (lf 3359055))) (node (node (lf 3691372583) (lf 7527046284777389129752) (lf 3691372583) (lf 3691372583)) (node (lf 99135164195684672269221896) (lf 9298122895628379537484) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1117020815994978472) (lf 81367216062472) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 963859940119330832) (lf 135253487173706) (lf 963859940119330832) (lf 963859940119330832))) (node (node (lf 3288670225) (lf 8043564129339985739806) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 1157532865769537548) (lf 122609439662223) (lf 122609439662223)) (node (lf 65978684325942) (lf 1108019656671526920) (lf 65978684325942) (lf 65978684325942)) (node (lf 954852741804097566) (lf 1126010965704917028) (lf 954852741804097566) (lf 954852741804097566))))) (node (node (node (node (lf 319497) (lf 927833893154439208) (lf 891820483057057830) (lf 319497)) (node (lf 33538661834789) (lf 9298077834343338311710) (lf 33538661834789) (lf 33538661834789)) (node (lf 5772050515) (lf 1157552657113350158) (lf 5772050515) (lf 5772050515)) (node (lf 136905775325369) (lf 135249326424076) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 82209907429036952849072136) (lf 918834390481076278) (lf 9076870049835984470086) (lf 82209907429036952849072136)) (node (lf 138001528610971) (lf 900814491930394668) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 107756703219745) (lf 5973385241) (lf 5973385241)) (node (lf 3490065) (lf 9224317870850037137422) (lf 3490065) (lf 3490065))) (node (node (lf 51129237069845) (lf 119857707204698) (lf 51129237069845) (lf 51129237069845)) (node (lf 1450145) (lf 7896134305132256542774) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 1157555960211685458) (lf 14967038159) (lf 14967038159)) (node (lf 3375473) (lf 111061009776666) (lf 3375473) (lf 3375473))) (node (node (lf 3892690988) (lf 6862945485923151052828) (lf 3892690988) (lf 3892690988)) (node (lf 129207314784459) (lf 1135024762298269782) (lf 129207314784459) (lf 129207314784459)) (node (lf 61580100878382) (lf 16509747208) (lf 61580100878382) (lf 61580100878382)) (node (lf 900827138058944536) (lf 891797393312628762) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 13624369291) (lf 900814494413422636) (lf 1126015363751493670) (lf 13624369291)) (node (lf 134152768102548) (lf 7379481348182792060968) (lf 134152768102548) (lf 134152768102548)) (node (lf 64327135158293) (lf 1157540562887917588) (lf 64327135158293) (lf 64327135158293)) (node (lf 69277487677498) (lf 81373390077966) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 99516071190675) (lf 963872585778118714) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107757) (lf 9150548925446248644652) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278219) (lf 107756703236129) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440927) (lf 135249863294996) (lf 3440927) (lf 3440927))) (node (node (lf 10551816850933027127310) (lf 702640715162943504) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 125908377215173) (lf 927843786276061242) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 1126035157578367094) (lf 1925349) (lf 1925349)) (node (lf 3506557) (lf 16509747236) (lf 3506557) (lf 3506557))) (node (node (lf 11812577420) (lf 8043618171436002656284) (lf 11812577420) (lf 11812577420)) (node (lf 6241755205) (lf 76974471086088) (lf 6241755205) (lf 6241755205)) (node (lf 140753663541424) (lf 107756703236104) (lf 140753663541424) (lf 140753663541424)) (node (lf 783715955829489692) (lf 7748524308352129875994) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 112711552868493) (lf 837765199141748782) (lf 1044943972181000242) (lf 112711552868493)) (node (lf 3825655861) (lf 8855355982071061905448) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070630109332) (lf 17248600134) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139105067245757) (lf 7305604285601620901902) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7822230220957885309060) (lf 1117002669690388552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523341883) (lf 8855274920576303972398) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 141302814277682) (lf 138003676356763) (lf 138003676356763)) (node (lf 3375425) (lf 945837291111497748) (lf 3375425) (lf 3375425))) (node (node (lf 270353) (lf 8855364976076177129488) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 8855419050058031251528) (lf 118211393167559) (lf 118211393167559)) (node (lf 65978214719560) (lf 78068681129992) (lf 65978214719560) (lf 65978214719560)) (node (lf 774708755769425936) (lf 15972810802) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 130854635831471) (lf 1134992876461064220) (lf 130854635831471) (lf 130854635831471)) (node (lf 61028197556239) (lf 141303753916424) (lf 61028197556239) (lf 61028197556239)) (node (lf 134705544077493) (lf 1044942872669356040) (lf 134705544077493) (lf 134705544077493)) (node (lf 756694358199435294) (lf 130849266090020) (lf 756694358199435294) (lf 756694358199435294)))) (node (node (node (lf 5301985295) (lf 918833290969448500) (lf 1099009158747635762) (lf 5301985295)) (node (lf 16711622837) (lf 8043564137036567134252) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068499) (lf 88521021210650) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056895) (lf 945833992576614414) (lf 1056895) (lf 1056895))) (node (node (lf 102815008792731) (lf 1080977171206242382) (lf 102815008792731) (lf 102815008792731)) (node (lf 516145) (lf 9298276001523035996206) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1157560357318737988) (lf 6241820701) (lf 6241820701)) (node (lf 3391829) (lf 8560172037099036901396) (lf 3391829) (lf 3391829))) (node (node (lf 31338833174565) (lf 1080947481909264408) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906183) (lf 1080976069211586636) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846250187) (lf 1044916484389896200) (lf 16846250187) (lf 16846250187)) (node (lf 89619862372368) (lf 135254024044626) (lf 89619862372368) (lf 89619862372368))) (node (node (lf 11879702697) (lf 8043591150937750011934) (lf 11879702697) (lf 11879702697)) (node (lf 999912930287337614) (lf 1157555955514064908) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16645021878) (lf 639588115316588556) (lf 16645021878) (lf 16645021878)) (node (lf 1116982328389730334) (lf 1126015363751493668) (lf 1116982328389730334) (lf 1116982328389730334)))))) (node (node (node (node (node (lf 1597573) (lf 878297596123529256) (lf 1126030756914511908) (lf 1597573)) (node (lf 16174686381) (lf 7527109338470707314718) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 10805690382) (lf 5436465225) (lf 5436465225)) (node (lf 66528440393833) (lf 81373255860236) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 113811198697611) (lf 963869287243235380) (lf 8781541999571487998020) (lf 113811198697611)) (node (lf 1531963) (lf 9297969755648862617644) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101266) (lf 1157536165243994138) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105593) (lf 891790796242960398) (lf 2105593) (lf 2105593))) (node (node (lf 120409073885339) (lf 981901277938794580) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 7822338320538517733428) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 1157552660871446598) (lf 8523604059) (lf 8523604059)) (node (lf 3359067) (lf 9002956945263654748180) (lf 3359067) (lf 3359067))) (node (node (lf 57727112224777) (lf 6641539521041959993372) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557845983430) (lf 963883578411368526) (lf 127557845983430) (lf 127557845983430)) (node (lf 8389238829) (lf 10334978056) (lf 8389238829) (lf 8389238829)) (node (lf 774708756306296856) (lf 135255903092846) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 1677860873) (lf 1080956280485314600) (lf 909835981346619430) (lf 1677860873)) (node (lf 64324987412501) (lf 8855419026968287068190) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410819158163) (lf 1157560353694859278) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445854497302812360920) (lf 1044912086343516172) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 96767761850510) (lf 981891933365026870) (lf 96767761850510) (lf 96767761850510)) (node (lf 137451571470490) (lf 9150503889449974857772) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384969) (lf 141300800765988) (lf 14564384969) (lf 14564384969)) (node (lf 3473689) (lf 9224443971639603740686) (lf 3473689) (lf 3473689))) (node (node (lf 86322065875085) (lf 1135043456478969976) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 1116992771602710582) (lf 1630403) (lf 1630403)) (node (lf 778321) (lf 1157555961688080488) (lf 778321) (lf 778321)) (node (lf 3539313) (lf 135250265948186) (lf 3539313) (lf 3539313))) (node (node (lf 3288703013) (lf 9297933718055750565916) (lf 3288703013) (lf 3288703013)) (node (lf 8634058123378647646346) (lf 1135026961321525338) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957436268718) (lf 2550431752) (lf 131957436268718) (lf 131957436268718)) (node (lf 963859940656201752) (lf 882790193923768346) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 42334217805837) (lf 954857689941966892) (lf 1108019656671526950) (lf 42334217805837)) (node (lf 65424767508519) (lf 7379535391378320605224) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771155) (lf 10805788698) (lf 134704738771155) (lf 134704738771155)) (node (lf 138555311210682) (lf 9529753614) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 99516339658901) (lf 1135009371618508858) (lf 99516339658901) (lf 99516339658901)) (node (lf 16980091067) (lf 981879285223211052) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 127554154201126) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457321) (lf 891794094777729044) (lf 3457321) (lf 3457321))) (node (node (lf 122606218076303) (lf 6420241635954756255760) (lf 122606218076303) (lf 122606218076303)) (node (lf 125907840311429) (lf 9298140900131284402234) (lf 125907840311429) (lf 125907840311429)) (node (lf 1597603) (lf 76968364179464) (lf 1597603) (lf 1597603)) (node (lf 3441023) (lf 13556596774) (lf 3441023) (lf 3441023))) (node (node (lf 3288719399) (lf 7822320292945868685340) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 2105352) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727597867061) (lf 134148203528200) (lf 68727597867061) (lf 68727597867061)) (node (lf 900809546141335580) (lf 108856349081636) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 6346382602072256233604) (lf 954858789453594670) (lf 945866977925742642) (lf 6346382602072256233604)) (node (lf 3825639449) (lf 8855419032465845207080) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907539) (lf 17248878696) (lf 65427317907539) (lf 65427317907539)) (node (lf 140754468896956) (lf 78067876003854) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 84628054252200188107194376) (lf 954875282128011340) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 7600977388355065577518) (lf 8523341871) (lf 8523341871)) (node (lf 1126021967331868874) (lf 141304022384690) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522881) (lf 1125981278890672148) (lf 3522881) (lf 3522881))) (node (node (lf 29140078370853) (lf 7379400274593406222360) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 1135017065716875336) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 1071934784021839880) (lf 136905372803273) (lf 136905372803273)) (node (lf 900809545336029200) (lf 115461874925636) (lf 900809545336029200) (lf 900809545336029200))) (node (node (lf 3288719405) (lf 6862963501421172195358) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 17248124940) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135041811574325428) (lf 1126008766681628680) (lf 1135041811574325428) (lf 1135041811574325428)) (node (lf 819744752982736926) (lf 1098986069003108388) (lf 819744752982736926) (lf 819744752982736926))))) (node (node (node (node (lf 1335443) (lf 878301994170105896) (lf 108856349179942) (lf 1335443)) (node (lf 32439284441139) (lf 8043618172535514284062) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 88520215789582) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445145505848) (lf 666609714020384780) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 927837190414786698) (lf 1116991674574110772) (lf 8781695121958818873412) (lf 927837190414786698)) (node (lf 4228341787) (lf 8043618180232095678508) (lf 4228341787) (lf 4228341787)) (node (lf 1777753) (lf 1157555956453589018) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 1098956382189010958) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 116559172321364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548473) (lf 9298113875234985246772) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 1044946175029739594) (lf 6376054815) (lf 6376054815)) (node (lf 3375457) (lf 9076870022348193775636) (lf 3375457) (lf 3375457))) (node (node (lf 12349472937) (lf 7600770212876601507868) (lf 12349472937) (lf 12349472937)) (node (lf 49483258363979) (lf 9298276019115222040654) (lf 49483258363979) (lf 49483258363979)) (node (lf 8322121772) (lf 13153894408) (lf 8322121772) (lf 8322121772)) (node (lf 810737553325326360) (lf 84665751076890) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 40134926016521) (lf 107213659029544) (lf 1098987168514752550) (lf 40134926016521)) (node (lf 93091568025198314593337364) (lf 9298239963929923944478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 981901281160872082) (lf 725164212334313492) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 9445854496202495295672) (lf 882782497342275596) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161240211) (lf 100066497904694) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 9298086849239174463532) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 141303619682340) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 107762072190996) (lf 3391773) (lf 3391773))) (node (node (lf 720662262378037388) (lf 6346364587667236257808) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 46734412161093) (lf 8855337977568157040698) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 1157562558757945448) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3449251) (lf 13153894436) (lf 3449251) (lf 3449251))) (node (node (lf 368677) (lf 6862999529118679597084) (lf 368677) (lf 368677)) (node (lf 5436448843) (lf 1135043453995942008) (lf 5436448843) (lf 5436448843)) (node (lf 1974385) (lf 115454224138248) (lf 1974385) (lf 1974385)) (node (lf 1134996726496591896) (lf 1044919782925025306) (lf 1134996726496591896) (lf 1134996726496591896)))) (node (node (node (lf 112709673787531) (lf 1080958479508570156) (lf 909834881834975282) (lf 112709673787531)) (node (lf 11437512784544570728486) (lf 9297996775047603634216) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134704470319253) (lf 1056806) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072701) (lf 111060204470286) (lf 2072701) (lf 2072701))) (node (node (lf 117110136348821) (lf 927851485340483656) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 9298276000423524368428) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 141303753916454) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391797) (lf 1071938082556903444) (lf 3391797) (lf 3391797))) (node (node (lf 999903581619609754) (lf 7822194185559232315408) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 8412670170696942895236) (lf 9298276008120105762874) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1071933684510195720) (lf 16443547845) (lf 16443547845)) (node (lf 734170311808974864) (lf 16375513126) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 7449468967) (lf 8043708243428550230044) (lf 7449468967) (lf 7449468967)) (node (lf 44535523139655) (lf 141300398063624) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028069) (lf 108856349179912) (lf 139104933028069) (lf 139104933028069)) (node (lf 954870333855924252) (lf 130849265991716) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 7527046286980775231620) (lf 1116988376039227438) (lf 1126010965704917042) (lf 7527046286980775231620)) (node (lf 8120639513) (lf 9150666016837537234984) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656897094) (lf 17248977012) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69826975227967) (lf 909805195020763150) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 972878685320454292) (lf 1080976071694614604) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325087) (lf 9298086850338686091310) (lf 12819325087) (lf 12819325087)) (node (lf 1126020317460381850) (lf 1157536168062566468) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490121) (lf 945837291111596052) (lf 3490121) (lf 3490121))) (node (node (lf 30239724216359) (lf 8043492068447412797464) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 9150539935839179931724) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621449416) (lf 693635708220506120) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 927831143100301328) (lf 135253218738246) (lf 927831143100301328) (lf 927831143100301328))) (node (node (lf 3288703017) (lf 9297933719155262193694) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 88520081571852) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827109511223) (lf 1108013059601661960) (lf 69827109511223) (lf 69827109511223)) (node (lf 900827138461597726) (lf 1098987168514752548) (lf 900827138461597726) (lf 900827138461597726))))) (node (node (node (node (lf 13221601413) (lf 900827139132686376) (lf 130849266090022) (lf 13221601413)) (node (lf 3892756531) (lf 837756400565698590) (lf 3892756531) (lf 3892756531)) (node (lf 1728595) (lf 1157533965415399438) (lf 1728595) (lf 1728595)) (node (lf 136905775554745) (lf 9395535884) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 44531361898509) (lf 837769597188259894) (lf 8781695123058330501190) (lf 44531361898509)) (node (lf 8254873627) (lf 837764097147093036) (lf 8254873627) (lf 8254873627)) (node (lf 5973401625) (lf 1157562553523453978) (lf 5973401625) (lf 5973401625)) (node (lf 3408145) (lf 8781559984283183562766) (lf 3408145) (lf 3408145))) (node (node (lf 8043618172539877081226) (lf 1135024764781297750) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515697) (lf 837769594705231926) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 1157560357721391178) (lf 14967070935) (lf 14967070935)) (node (lf 3490145) (lf 10335076378) (lf 3490145) (lf 3490145))) (node (node (lf 127555698294953) (lf 9150296715071022415900) (lf 127555698294953) (lf 127555698294953)) (node (lf 120410416455883) (lf 1135023662786642004) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856700463) (lf 15570108424) (lf 62129856700463) (lf 62129856700463)) (node (lf 837759151089598488) (lf 1125984577425539098) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 13624254603) (lf 819749701120606252) (lf 1044950569250865190) (lf 13624254603)) (node (lf 103366442524820) (lf 7379472340983537303592) (lf 103366442524820) (lf 103366442524820)) (node (lf 48933972369429) (lf 909815645347594260) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727731871803) (lf 1071933684510408716) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 46732801155093) (lf 918836589504331834) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 9298113870836938735660) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 141304022384676) (lf 16711884953) (lf 16711884953)) (node (lf 3522845) (lf 127553281785876) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 6346382602065745772560) (lf 1302559) (lf 1302559)) (node (lf 5637767237) (lf 9298077849736501100602) (lf 5637767237) (lf 5637767237)) (node (lf 2105561) (lf 1157562559160598638) (lf 2105561) (lf 2105561)) (node (lf 3391869) (lf 15570108452) (lf 3391869) (lf 3391869))) (node (node (lf 3020201997) (lf 7527109337371195686940) (lf 3020201997) (lf 3020201997)) (node (lf 6241755211) (lf 141300800765985) (lf 6241755211) (lf 6241755211)) (node (lf 111225898279995991730552880) (lf 135247849357320) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 756694358065217564) (lf 7748515301152875118618) (lf 756694358065217564) (lf 756694358065217564)))) (node (node (node (lf 112709673787525) (lf 107213927465004) (lf 1107993268392067122) (lf 112709673787525)) (node (lf 16510288055) (lf 8043681228427855724584) (lf 16510288055) (lf 16510288055)) (node (lf 134704470204565) (lf 13154656324) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566557) (lf 693632410356760590) (lf 8389566557) (lf 8389566557))) (node (node (lf 7822230220957885309074) (lf 963880284506996808) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228341815) (lf 9150404811357684154414) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 108860308766770) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 882786895388786708) (lf 3359035) (lf 3359035))) (node (node (lf 270367) (lf 819734305474789392) (lf 270367) (lf 270367)) (node (lf 5839069255) (lf 8855365006862502707272) (lf 5839069255) (lf 5839069255)) (node (lf 66528037642281) (lf 9529573384) (lf 66528037642281) (lf 66528037642281)) (node (lf 878288798419763216) (lf 13556596786) (lf 878288798419763216) (lf 878288798419763216))) (node (node (lf 131403519221903) (lf 9150566931048665137180) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 141302814277640) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664461525) (lf 130849266089992) (lf 139104664461525) (lf 139104664461525)) (node (lf 1080953531236483100) (lf 111055640870948) (lf 1080953531236483100) (lf 1080953531236483100)))) (node (node (node (lf 25840603766799) (lf 837768497676632116) (lf 1071984262045827122) (lf 25840603766799)) (node (lf 16711622839) (lf 1116985075021316136) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415315) (lf 84664811528218) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711704186097745982) (lf 78068681326606) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50031738724379) (lf 954876381639639118) (lf 50031738724379) (lf 50031738724379)) (node (lf 860289795624386718) (lf 9150666020136072118318) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869853) (lf 1157555959272161348) (lf 6241869853) (lf 6241869853)) (node (lf 3408207) (lf 1107966880112853012) (lf 3408207) (lf 3408207))) (node (node (lf 29689901285415) (lf 819738703521300504) (lf 29689901285415) (lf 29689901285415)) (node (lf 99135754527527676485877768) (lf 8855419052257054507084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117024664621220008) (lf 882786895388639240) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 1080953530431176720) (lf 137452510462026) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 7583703081) (lf 8855220868584682405918) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 945844441829752844) (lf 131405532684431) (lf 131405532684431)) (node (lf 69277219209270) (lf 1126034055449444360) (lf 69277219209270) (lf 69277219209270)) (node (lf 963859941058854942) (lf 1071972167417741348) (lf 963859941058854942) (lf 963859941058854942))))) (node (node (node (node (lf 581641) (lf 954855490918711336) (lf 945863679390810150) (lf 581641)) (node (lf 33538661834773) (lf 8043708244528061857822) (lf 33538661834773) (lf 33538661834773)) (node (lf 6040485971) (lf 1071934784021995534) (lf 6040485971) (lf 6040485971)) (node (lf 136905641238745) (lf 137448349712396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 82209907429036952849055752) (lf 927841589735833654) (lf 9003056058540317540434) (lf 82209907429036952849055752)) (node (lf 104466222637210) (lf 7600977387255553949740) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901705) (lf 107762944606244) (lf 8120901705) (lf 8120901705)) (node (lf 3522833) (lf 8781695092272004923406) (lf 3522833) (lf 3522833))) (node (node (lf 85835946946058649289785356) (lf 1117024659922944112) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105521) (lf 8855364996966898057270) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 1098993765584617505) (lf 14967038111) (lf 14967038111)) (node (lf 3408241) (lf 115459056353306) (lf 3408241) (lf 3408241))) (node (node (lf 376876) (lf 8043537106642709839900) (lf 376876) (lf 376876)) (node (lf 129207314800843) (lf 9150666044325327929434) (lf 129207314800843) (lf 129207314800843)) (node (lf 69276682272814) (lf 16778215432) (lf 69276682272814) (lf 69276682272814)) (node (lf 918823944382414872) (lf 909811792090546202) (lf 918823944382414872) (lf 918823944382414872)))) (node (node (node (lf 1155085) (lf 900827139401121836) (lf 1071984262045827110) (lf 1155085)) (node (lf 134153036538004) (lf 8855220874082240544808) (lf 134153036538004) (lf 134153036538004)) (node (lf 64327135043605) (lf 1098959680723755028) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067032763) (lf 666610813532012558) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117108257235091) (lf 981886984287633466) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107741) (lf 963864886713696300) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978123) (lf 141300398063654) (lf 67626206978123) (lf 67626206978123)) (node (lf 3473695) (lf 693635709831168020) (lf 3473695) (lf 3473695))) (node (node (lf 10551960982613844549658) (lf 6862900443329807499280) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 117111478853765) (lf 8043735281518988918842) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 1157562559697469558) (lf 1876163) (lf 1876163)) (node (lf 3539325) (lf 16778215460) (lf 3539325) (lf 3539325))) (node (node (lf 103365905588364) (lf 8855274910680699322396) (lf 103365905588364) (lf 103365905588364)) (node (lf 5167947789) (lf 141296639508488) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011731804336) (lf 108856349081608) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 810737553593761820) (lf 9224263834251578359834) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 95118293049477) (lf 900815593925050414) (lf 1071965570347876402) (lf 95118293049477)) (node (lf 3825655849) (lf 9298077839840896450600) (lf 3825655849) (lf 3825655849)) (node (lf 1098995421161226388) (lf 13557309514) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140754468946164) (lf 7453178238191565750286) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1253401) (lf 1135017068199903304) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 9297996778346138517550) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 141303216980018) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408193) (lf 1044916484390043668) (lf 3408193) (lf 3408193))) (node (node (lf 1319071) (lf 9298275985030361579536) (lf 1319071) (lf 1319071)) (node (lf 963883583378350274) (lf 9298239987019668127816) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 65978214719528) (lf 891790796242665480) (lf 65978214719528) (lf 65978214719528)) (node (lf 783715955024183312) (lf 16375513138) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 130853696299150) (lf 6862945487022662680606) (lf 130853696299150) (lf 130853696299150)) (node (lf 61028197523471) (lf 137449758998536) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982748884) (lf 1071964470836232200) (lf 1135043461982748884) (lf 1135043461982748884)) (node (lf 774708756708950046) (lf 137447141163044) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 43433863667727) (lf 918841538447507508) (lf 1108016358136594482) (lf 43433863667727)) (node (lf 12416524441) (lf 8855220876281263800364) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164807) (lf 141297579343898) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056893) (lf 1044913185855160334) (lf 1056893) (lf 1056893))) (node (node (lf 120407194837147) (lf 1117005968225271886) (lf 120407194837147) (lf 120407194837147)) (node (lf 1056831) (lf 1116988373556199470) (lf 1056831) (lf 1056831)) (node (lf 8389369933) (lf 1157562556342026308) (lf 8389369933) (lf 8389369933)) (node (lf 3424597) (lf 8781532965983954173972) (lf 3424597) (lf 3424597))) (node (node (lf 22542605918217) (lf 1134990677437808664) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 9298276018015710412876) (lf 128107668906181) (lf 128107668906181)) (node (lf 137454927306954) (lf 1071938082556772360) (lf 137454927306954) (lf 137454927306954)) (node (lf 734172511369134104) (lf 137453047332946) (lf 734172511369134104) (lf 734172511369134104))) (node (node (lf 11879702673) (lf 6863008537417445982238) (lf 11879702673) (lf 11879702673)) (node (lf 1071970524325265550) (lf 1157559254048997388) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136356019486902) (lf 639588115450806284) (lf 136356019486902) (lf 136356019486902)) (node (lf 1134996726899245086) (lf 1071984262045827108) (lf 1134996726899245086) (lf 1134996726899245086)))))))
set_option maxRecDepth 524288 in
private def p32282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a245be86851702160c55546af8d5e1ce435147218d1e1c8237ec31f062a06ea2f4cbd1179e0da45eb40cb8e62019639186ec80ab1a243428b29164a43743448b250d0a2ca48b08687164e01944bb826f02b6015458c849f0d122c942f486c900ba255c0fc80cb0d321a3435280e48d930c7c18a81c28d171a4c36445e980ca25dc02a8b19005a455c4ab406580ca1a1c593831f062a1bf439685e9019a032458089b304d21a2c0e1472d80ca1a1c59386851652171c58080cd0bd11bf63448b250d0a4374594468b807e1a245928687164e015458c8555093e1a14594868b0b02255c02e8b1a8bd314dc190831b01d501963448b250d0e2c9c02a8b190aaa1a1459488b11646171403280bd1496437205ec34f2212153c694406596461a145948689164a015458c858116360f2c01f83c5006e1a1c5938555115e22c429b83210636160c544805d00c601944ab89b30e5a09bc13489771602004c05e80ea818b1a24343854b0add01563448b250d0a2ca402a9160817f1a1c342831b062a153c2f48351003208da02ac689164a02fc52280550d0a2ca429b831b0b062a248ab89570056459205fc687164e1a245928685165222bc45885370b06459c544915712ae1bf41e283cb071200dc01f806300ca154c4d9872d164602fc34585c30b8e11840628b00817f1a1c59388af116214dc190831b094625dc07780bf00251a2e3428b29057e140c3448b25082a07e40ae8687164e19ec190868a8e5b1a1459482bf0a061a24592841503f205743438b270cf60c842e2849b0d171844395872d0d161a3435786990e26048c04d852f01e204e4039810514051bf63448b250d0a2ca42c18a8922ce1a1c593867b0a6e0c8418d8315065a0ce459185c5093613ec8ae85530c221cac34586fd088602c40778977016a456a8aec31f0636066202ac687164e1a24592831f063601542a985570332291202ac687164e1a2459286851652160c2c08a891636459c8ae9163079600fc02e806512ae26cc0ae81f90a060afc06586970d161abc091812522be128c02a8976a2cf1a1c5938537063609bc8b2d0fb12ed45763438b271646126c3428b290b8a1a2459285811636160c544867b063e0c54308872d0d1a1a648ab895703f2070c065c03f00ba255c0ae915c80ab1a245928685165222bc458853706420c6c07780cb017e160c2c0801315122c6c02a83caa2c71a24592868516520ce48b0c5811635457e0788687164e1a245928685165219ec29b8321062a02c423081310b8626cc308811b0e5a160c2c0868d15122c6c34c83cb00ba255c0fc915d882a027a8adc9b300ca04d28acc72b0e6f1ce439b515786420c7c02e80a8a2ab1a4c35551538c6e325a8a8cd3b052633828a7c0af0025453601c8116a2970ed41c951498a6e005c1c44a838d0a190c2718a82a28f02bc8a2c0390025450e115816ca2831254340826305be17c489fc3030c1e44f688c86e0a2770c9c1b25139a22e0492082c30d0a660542080c1050202004a89bc54d06a144d601a806aa22b14bc88a8442a26714bc33a87410e1d44c621684e8a25f0c5c5fac30703b5044e256845c8223044c004811097e72fcc5fa8322a25b14cc29a8322a2570ce41e345c18d121702894c0ab01a51b7e36f8302a24f0fcc29d51258b621672891c39707914486192834ea21b4434181511f864e004a88ec6930e35446e33e868114ed4466346872ca22f14bc35787390e2108b616b822ca22b1c44889c7390df91c5e34887170a5d444629883fca21f09742f9830321e6443636e87418e861d027fec39709d13fd67fe84c71fe908b6156825d041e0c0c886822c8d9f1ce4367510d8d9e1ce436f510b896618b264fcca3193e0c8a884c54d069d441e24d8442a20b15b43174cb5996a32dc191510382c643ec29b83228da31cbc368414b82be052a880c4ad21ff0ce41c450fd8522403287dc16301d943e615f90f08cf319f428686788daf1d0c36b50f78af215221afc32706bd43d633e85110cf143ce33e8678a1e319fc2818303024a1b7c877c7390d5d43b634185b706061c8439186e2a1d719fc341858a8e031d0c38050e98e861bd2873c6890d0a2e4c2ca8b8c94ff1a1453f8ae8949b0c7c186857b03b9292e18f8315002e070a523c6890d0e29345238555149543961e68394a1c70f5c1ca4a83861a2a0c2bc8685062a4332870c6890b49437e112816ca1bb160c54450db87560cda86cc329002e0f0c1a850d7863e0c5401b8017078606ec03740d181a203160628012963f16642ca8b1ea1ab118c21050d38b96107a868c2912189433e21c8336a19b0a7c3224a8395061a1485a8644a197009468150c984a217f2863c0ad002543161258216a187089410a50bd87560e4a85dc5f315fd42de2f88b90a15f0f541ca4a7f8d121a1485b8a7ea15b005c8574a838d0a15f485a8647150612ec186831f03ba0e4c86181cf217642f485650c3a16e067a860c3b3072542fe343847f0bf542f666f8291042d42ee34382430bfa34cc1258cdea1730ce41e250b78d121a142c2858715f12a0e6438d13039e068c1488cd894ff2a0c2c08a7ea16b0c54186829ea1670684858c1af195942be0198012a15b073c64750ab890a17ea62ec02518b942a60e78c6aa14f0c7c18681daa14b10440fb85590b6d428e29b835d0701) (ReplayFast.packedGroup 6 0x29c0608685125624b429b831b00a600541518037090a004c05680ed08b229cc06e42a380a602c4342805113ba00fc492831f0642029c4b0841503f21a2429983fd172601e41518c1901e203d40798ba716a613b460b83d50c8216946114485878600dc03440538d0a01444ee831f0642029c4b085370a660c6c077897f00a62ca460280791726435c1fe41038d3e017e37486f080a71a14190831b0a6e03bc4bf80c1070611845b38b97005a02d45e140518d0a24ac496805300a2004c030805f0d19014e342805316ce0c7c19080a712c218040608685064214dc299831b062a03bc098897f015e040c016845d090a2e9c5ea8b9708322e72029c685125624b429b8383002e01445d6801280a31a14492805100a61a445694bad8c0214dc1c18017185a044e0608685125624b4190853706360c5405880ef026225fc01a8013015e044c11d8b97016e2c4a594c0b101821a1418d831513ba02cc58cc24116252b4605a84fd17592ae606086850d0e2ebc29b831b062a09042308b130b922e5a4d4cc130d0a1bf40d78ad28c031a1c18d830d015a440c128860122fd25f6392869d8e321a7234dc1f9082a026a062c6870d35030606280c115f622c237fc6870bf51ad634385fb0d0a0c6c18685dc8d371a242b7468d8d362b4a062c685018a1bf456945dd84aa1a32062c685018a1774589854b0a9e1ad235cc035229d1ad63428687175e14dc18f831b03320e2453c8a0302ce32aa34dc685124a1a462c28b80818b0c54060831b0d0a1a1c36440c18d0a1a1c5d789250a6e1bf406080c50a9e152c1c08b670aaa319a062c6fd01821a144968537018a0e1c5b385e9069f115c00c834e818b1bf406086850d0e45b4062468d96322ca217cc54b0a910a8e0ae80790a26026c34a869b0e861c8c35c86b302820be408f40c3924a1a1429b831f063606641c38a7916362d9a060c97d018600fc34280c1006e014c1518ad30d221a34358c1af19551a464be86890d0e152c2b7837b07891a363428687175e249418f831b0aae066453c42a3924a45ec4be80b10b86249434381590a060afc09286b10b061a341e28ad10dfe0cb422b9107157103068c183270b86030c8c28015016200fc342867b0a660c8418a830d00260304056814f230e2b4c4d482bf02b2140c09286b50d221cf432d8631054613ac8a95187924a1a142c189dd230e45fe3428687175e14dc299831b061a121c12a8b9d22fe01528c3c685061a14cc190814f124a160c51986870bf6118c8c39189835e32a28c3d187035e31ea8c3c0f50841460e4928685230546164928685006a42a48c1c92b2303160c42a516d88ae177a364c2370bc5030e06189b300a9030e364916d22d60f2c061516b8a9e45aa8b6c24322da14dc36489250a66121c58c85830d0e2b4455f917f8be231ca58ccb1918e52eae5d584330bbd45f60ad826f0946038c8af8610a2f31cf45a4c7190d690d161a283ca93b7153c2a449c59692276c4e280f913352d268bc8a1701ea2d22645cc8f0b62322a673c339079531fe63f82970522339a361c0f9192d1a4e34986c298ff325c1498c7ea2a71a1456989f1158e454c54b517b8b0626a2528c9250d0e2d442ab8a50a2f303dc0798a2c92ab16c4492493da2f224f40238954a2f3010c02289a897d7321c1dc8bea8d5f126c0ac826f016a039c3578120a2ef0c5418682a0a2b30afc281865b22b218328bac1b9018545ce0df83c90187030c396517182b6140c0598b60a2a703d48a9516f837601c2363c7230d8d2eb60ad8baca2db1a1c2fe516b8d0e1a1422585de8d4b1cbc352516986420c7c04280a6a2cf32bc621822319c142a600a80ab00252f1e3708302820b0c84019810495f70c6c18a823694e70c6c18a8238949b15342b7492598ba314434491671812249457d90a907ee16aa492cc5122ce30243448925063e0c6c18681dd07ee0d842d28a4d22d20dec6338197178e060c539516998c231641e283b30e59459e344831f061a01cc0e681db15f5317662e8c50a27b44f4181516582b6039c04f91638d4a1cbc34c4ccd83a6333236ac7430da9445e88b8122a2c309bc30680e722bf1ccc354c7190d51451667b81cf197d2c6e2ac8b1a9a0f341c68883d51a4d33b6055914496c30afc0924a5b815a10b2522c2690c2117a652285e919da0db467a4a038d12296c2aa8a0294b71a2452d8b60a2b744dc387468f8d1e1a6a8abc71d226f1d0c35c51038a6e14cc0568484a1bb00641a84bd1803244da5d6c0e70d5e04925d5c6870bf62df6231841c820b00d408249b386360c34128497d92fa0c944d94a458bd20dbc52240c58a6e0e0c062497d92fa152c344868715132df42b840c38d121a140618a8917592df618d831f031d2c9e2198334964b1314210497d8e5a0c7c18d8315061a440c4be4a038ab629ca4bec31f0636066429b83890d0e1a144be8581175e2d9c4bf8a790aaa280a591ccfd0766345a52dc55714b52c6e0178bd696331a1c3428baf0be22e72580c0cf0bbd2b36297861122321c4a555c6850d122eb418f831503862a262c28ad281871a240614a4586d6341a4bec6890d0e15dc5d5897d14e62d842ad8a0380622f5a061c5810b0e2b32060c6870d0a030c06085e29367115c05f49778d261a7a396c6fd0e59255e14381a091631a1c34285e08e5b)) (q (ReplayFast.packedGroup 6 0x1f45ce46f5884212ec32646eb82261bac8348b0b1fad1bae1258ba717aa3fcc7f890c5050e00843758e6f0dea10825d3cba7039a07147f98ff11cde4314143819b0dea30165ed84208deb118c23483651fd1044e37a811320e22c2c7ec4113980a044c60bc1af033d044e7ed8fdd03460a1c0cf8025004200743758112980b3cb45d3c1af174d1b7636e830297ab05dc0cf816704252f0e18186e90dcd1bd65d78bc31e6a2ebc862828717aa0094010801d02263ce4375c4bb07cb15e432641138842107c1c9839508ce11941d783b7076616141f286f90dea1c8c3a187150dd60dd42ae8bc902252f568628287175e3ce40cf81c50af22f545edc4bb0c9315e4324864f0b1616bc2d34365864e0d925eac1cd08420e4c1ca846708d2119420283b3079a0f9437a87430dd6071400e817106ea15842d785a886cb0fdc1b24bc39e6e2ebe0d78bad833e2e9e0b88168973b0e4c2108395173a1014233846907ca43a437d4b9d8726108420f83b7076611942214b0b83022aae0d781688e3b085c555842083c713141ca41df83be0c240f14691878a0c5418d82390d0a34dc66f8d13195a33dc698822507661944585405580aa1bbc34846cb8e3a1d0c3654b9797c2006c6144b93852a085a5c8c6870bfa090c5c84ae58c8612ec1ca405580aa1a1c57249558cd225525c8c21714f210825c3c6850c892d663288d2894d31a1453440d181a20902590c53706760e0202ac687164242dc02a4b218bda17cc5904b5786420c7c0534a538d12294c5ac855b0aae2d5a5acc6890d0e2e2c2ac8b58970b13841d44b818d0a137c3214b5d8b8e459a572cae5170d2b5e5ae8d32947f1a1c51f4a538d121a1c5294a6989ca190a52bc68714ad29063198d3a947f28fc56b8a410aaa28f252bca6714d2155452b4b67839a33325b2c1af03412d7668484691a3929b63438925174a155c5364b538a6613b405784e6967b1a243428925174218d45a14b3b8976108259bc5c514c92ca626686750e161c643a54b1f8ca218ea58ec6690c792c662c0872c96270d9c0bc857695e7132c1ca4af189921082533c6890d0e2d745cf855b14cd28fe3448687147d2bb65c88aed0b2a2e2a575cb1f00a92b9658e85ef17092b8e0e281a2958b344468383948b570f340e285aa953f2b146284a778d121a1c3428a9e94071a1c4928a0314ee15645b249dd93ba342a56bc5570ab22b9251fcaf7147e156c5714ad58b2a068a569c6ef0d122cec2ca8b3c958b31cc1258c5494c72b7431a8af894c318cc1ca4a5394c2298c2aa8a5294ef1a1c5018a768b3f19a42cf46918d0e1a4456285ef0bda2b52562c6870d2201542f88af2957334e4691916b19f92aae2f9863c953f2ea4538855b16bd29e631c863700a1293614b81a2948b0ecc64149dd804a33424d0ca8b1342010c4a549a98c662a524bfcb330b062cda4b0c3ab072125768658cc2925b0ee45fe492b951e18d456246f18772300a377c5990b2e2492376cc8f052e34da082c72d0d121a145b4804f8b262a7c2c18b6a809b0414344868515d628845c6807712ba013c0268b690b0e2ab2355c159016a09ac073405f81ce0ddc02f86aa8d6b00b40f8804122c9175e2eb85488d3f0814052469195ae42ec578468d8656045c218851f02a5198e10680a68c830b4c332434f8a8614f41a745b78d0616da304c5db0cc51806342827d0ba618aa09ac1610269037689b86a081af037400180d68bbb09d40294485894e147429d442582ae101403f852f22b6050a089c681093614ba077c49701c503160ac82bb00820492061c22504563baa060c32b015a113c2174053895603aa028c0c500a603bc02880330d0a24ac4968533062a0c348548013015a0a7c5a98c7f0c8a191c2be84e880a7030418d83150d0a14dc0618461172e1a1c5d78053018231ba077c0c3002a1822062c31f062a45d41e580c380a20314061803300760c7c18a9172818b03043428687175e0c8429b831f06360c5400b8019026a02a412080ef13ba2584589897f0166310c5e185c9005a2e5c19f8b6681871a14495892d002612140768601018a03043428687175e0c6c18a8c43084a030a062c685064214dc18d831501620314077897f084a2e5c05a89dd022604d2212c0c10a6e117421286b4818b12142a680c4890b1a143438baf124a0c7c18d819914f2155c24240ed8d121a1c1bd8a4c80a326a4342831f0642014407680a712c214cc18d830d02a628cc03c8b9306ba1bfc2ee460981821a14190853706360c5412080ef15721184589897f188602dc5cb4485818234a4655868506360c5411c8cdd044a2c4a076c641124a1a143438baf16ce15545eb89250d0a2d9c2088687175e127c02883530aaa0ddc37787190e660304344867b06360c542b7854d01da090455c8a45162503b6343868900a215bc2a68685125a0d8c4928b6708222ebc24f83530aaa0ddc37687230d4e030419085370a660c6c18680b102a628cc0ab848508fe2f6c0768bdd12fe182407346418d0a2d9c1908537063e0c6c0538961005a03b44bf4485979e03045ed86850a6e2f5422c8439172d0a8e136818c81872e5c029c5c9163101460288685063e0c8405389610186153434486870636063c2b8405180a21a141e58aab1701014634283210a660c34028815314650146028831f0642) (ReplayFast.packedGroup 6 0xeac1dc834d0d97005c6a7460b82fe05a2261c1af033e073c20b84c30a9a0dec1b083cd07220eac1dc834d002e05a40bf8d4e898706bc0cf81cf02250d6e07d835b1e550dd626183d90729062e2d883750c1606a40d883b70315182e0e8866f0b350dd62d881a1033e162c2c682d9039213fc159818b875e1b9c389860b00ca15742af818b06e90f3e00b835086b72f240d786e10342067c16c918b0aa615341ad8ca107560ee420e843306a20d2400b8367173a38c21add02d08420d6c1c8858d00460f3c0f685b70d9607521adcc9d071a0d9c1ad518b9cd640ae00f8d8a9cd740ac8ad8dbe973b0f541ad46e197922e742a6837b06c20f343704ca18722165c2c64c9d87560ee41a68bdb802e38da5d3c1af174d2f262348f4508c61bd45cecf4b0547456c6c540fba31603ec5ed919123262e740d881a91a0e18c40d18021231e39bc2a98e6b06c20d9c151824b049a091c14c86d70db61b166508c9d0db90a8e0bb85f70bea007433e82dd04da0a8c5e486c4a323341c23484630042464479851958d820c0a8c9c0251a0e07340e28f310af239ac2d64b9d9a0e15e45ce8f2f87663cba8c8d13b1cd70f341fb8f9d1cd52f6e8c580fb17b6341c8c7c0251e6145d61258f2ca1f344643a34bdb9a0e0dec07686f506c214741e683f70042303c5ed8c051bf9437e00e8daca15b1be438946f586f60d8a07dc0fb0dea3caa817cf9d1e85403e1c684208deb06bc2bc86f50341341e0d78cb98342067c14381c519712f6e00b8bdb094a14ea38fc4a90c551b861c883ab22ea0d22233c6e10cb61cdc38f40fba31611a4232846721f23f1c85680fb20392f4680790df205d03ee0d781a10716403c07d8d0717a143e6231836322760dec25ec3cd231e06bc1ca8391215a06840cf90eb02da05a425e83af197a0ab416c81e904ca1b9a76cc3250a9a15225e8d0f91db202ac00c821304320894817845717a2036c09383c8a31f3e747e2518d9e820a4478b518b8b2201f42c8838b082e1baa8c3c1b307722e9e5d3918589760e4a8c1c1af02d92e9e0d0858f050e2e9a8bfc3b322fb0e441e6917b86c20d9c36d5175886610728b9c3b3098e0e4a8b6c29b053a0c8a8b3c4b701b1458616981348e571cac39b865aa2b706bc8875159843208528a9c4691e61453e83485a4a27341a41b0511d84161702887c18702d142b61d990ad066d442e0bc8168a21339bc85bc39508c642da883c367066544161fb8360973b067c1c8858d038a2e72881c2d10ccd43e61118212a1e310f420e50e7838a067a872c3cd06c1437621d841c9f3b0ecc1c84cc1806a005c192801293b70c944ed44258872107207dcf9d1982131c1488393072a03ec0d183b705ca109286bc7170e95432e1b383608deb0a1c37a50bb8aba16bc2d250b7879a44ea856c419072542a61d98336a14b06cc1dc858e80fb01f47955071a27641a61e683909fd30d6c1c8836707560d327eec0350156049c08a4c0587720e4236dc3b3066501f60d7807d033e06840e282870db6301480b4cb98af219242d684bb21c91b6e2348f4508ce119423181af033e068416c90eb02da18c41568cb922760f341ca8391098e12f41d782990db614ba775c21902d939be263842080fb01f40d781a11a0f083c0b6407d835e01f40cf468d815e1a32668c2e3221d017e250805e999b056489c46b588261ad25c2c67f22b12d86340916095a305648784743893a2b42357c4fd0d5d02f619280bc8e73056487c472f807a2e12355c49d0d551c8e340917c81df056c077471b82b22d8238cc03521511c5613982508dd31a1c88246118d021842307c6810c1d048e0ac812282430564090411f82b2047a092c159024919d633e86748cef19f433b46718cfa19c2339c67d0ce502660ae80988c1b1a04306409f82ba027a04dc15d0135039e0ad80e681c7056c07140e582b6039232dc67f0cb51b6e37486da8d9b1ba436646b78dd21ada385c7190e151c1638c87048d831c6436046f98e461be2381c72f0e051c2639c87088de71ce437946d98e721b62383c7430e0d14be38d852e8e271c5429747118e2614ba387c7110a5d1b96387852e86071b9418146e38dc60c0a594c67f0a0e18cc27a8b28991f0c94856413f82ae04fa0a0c157028104f60ab813c813b057404e414382ae050a641c57d14d11826342860898a31a1c88546418d0a190234fc1650d3d014e0b180528d37057434d4c19864a437205fc325017d2f461928bd094b70cac52d4bdb864a44225eac6ef21cd02a60b280a88147059405140a782ca029a098c16102610d36192834c814b0594052412f82c204ba099c16102650e9619483a482a7057c0a9414f82be053a2dfc6890b7d16f634485bc8b771a242dd434b864a0d2a1a8c32506a110b6195842c88570cac21546e18d0642921a4c32506910d8e193836286c30c9c1b0442f865610ba218c32b08610ea619483a881d3058c07440eb82c603aa1d1c32907450e9e19483a68ccf1a14333462f8d0e18ba316c6870c5918ae343862a8c531a1c31446278d0e189a0a6c15f029905460af81508ccb1a1433246618d0a198232fc6850cbd198e0b286628bbb058c2ee46c586061b8439786c4974f193c325407d842e084c11282231e9a0a1c0e281af17b601f25cec5af079a16a2373c3030a5e4474373407d872a))) (q (q (ReplayFast.packedGroup 6 0x44c0d18287231e164c1a582590862118c8ba85f6869745ec7e2424d831608a60258f2e83170124025817d03160e448cb83cd2325062e024817d033e06cc03e804b0b2216142ce859b079a0f641ee838d0cfa08a4126818b04b302bc1db418ba3220eac03e804b04b2389c025807d075609645f88bed17de0cb402483530316123c1a54259802e323c1b08c770a8a0de4541834a849b077c6078c1306c20dec1bc85bb09aa2bd2114c04b1e5505f6024804b0227073c795407d809601f479a404b8092012c0d7819f19420ecc0e78f42809705f402481af033e073c0d08113045206bc0cf81af19420ee41d581d3039e012c2a6824d07aa0e5425d842f0862113422584631fd2001400f8426849b38c400b83ae809706bc65083b90756074c0e781af193a39ac1ea8395097610bc218844d0896118c0258fe922b60cf46f2411382fa01240d7819f039e06840898229815e4632089c1af033e32841dc81cf035e08a42a6837b04b2044c00b8019089605b471c822b1c1908a60d7822922b60934226844b1ae6450c6e3424d885a11d45e68bcb069508a66648cc704660d6c2258edf228641020bec049035e067c0e7807d02fa01240d7819f19420ecc1dc83ab039e01f425e824c80e30ecc114406d886642a2000c071000201b2119c42f046610b22b0c64d0987190c233c2c70ccd0f3e166866686ff09dc31542598a9a0dec36b836084af0964183825680930dfc0128048876f3c548688f2c822710bc1a484bb217901261bf81130092437a1bfc0491e5508a61c984bb085e10cc19b4113a2fe08a4024811286eb112c890434b89aa0edc218411382263ce41ba8579230e2a0c193834b07220e4c1e684bb06c244ec1bc847b1c2e0dfc19d83390a92003c217437f802e31dc29d434b8af2461c54183ab06fe00841b083f7181e37f400b834a86ff15e48c38bc907563cdc1b3837f2176181c65c85850ac2060c6da8d450a9e112c1e7437f8af20f341ae8395097630c2089c07d1fc60e2c0898391079a0d841bd86ea822701f41d583b91c4a005c089854d06f60d32114c0491f9e08a48bf8fc4845301f47e58c9b193215e41148fcd230e388400b8cb906fe0e441e6836122760de41dbc47b0a750dfe64c8c9b075616141a583670aba181c7e8854f08960d421a5c36107e60d2c222853a86b702b42268a5b085e08ce23a84d4845315341bd8ed9000a44841b08445224d012631881af00920ecc1c9858f0b1a0ccc19b816d02d213c415c85cb08cd012e820816d044a4052024c07d076e012c11981af06b606840cf82d9038e01241148d07004a421a114c1af03420a1c305837f0d96130c1d58228898715341a8844d089635fc8a18df286ff15340d781a1050e182c195857915062e9c2a483ab000a0d341a8837f089a112c6a88c7709aa19321adc07d076e012c11981af06b6408c0d0819f050e071432481af0342138c261435b835e1534683835b034232f421784bb07260eac1dc8bdb06a10ebe2a6835108962f42119cbaf02fb40a400f8dc080970edc0d786e1075e182c1198b9c809306bc1dc804b009242940b483910b1a056415f840b030205f48764233835e067c0e681a1050e15e45d39187075608cc0d7860b16163772119c579150607143058ddf09760e541e682330b51109e6aa8c8f1aa108ce119842706960d2400180190a9e3792213c44d0896109c6f2cd551aa2005c6478541069935466a191431aa135566b491431aa908ce27185c106220c7410684d5088a129c52d8233085a04c41a0800900d2023c6a04ddf838a19221d7cd07075d0d6e226844b06b532f60578fa30522405a26ac4d50a75327600b81691c6a061c6a34c77863a0c4c0b0816522dd30c619584310856003c19e85488dc301f41268b0b1ef10ede0d783b71a0e1b845d790228dc315341bd8361079a0e44370860b19392f262a6837b1db20d8400286d7879a25841a646c584963632261d0fd1f3512f680f8e330a9a0dec232c01706990ede68383af035e182c5858dea875f40fc8ad8dc486b741148a18ee0849b40dc8ad8dc0848f153c1a64233885a000c1a841d18142019a0d8c2330bc906a62bc82f881f710cc20f407d875e0d6c03e81d10c6203ec79c81cf076e39bc1c98391033e068c25d81a9036606c4143918f0d06164c2fb824b049a091c14c86d70d8a1b7486e8c7717da3f7461843b788c641c48cc43af80fa0d6c0e883b306eb00746d5433186ce0cc20e8c1af03420a1c0e882298726163c25d918a83a306bc03e819f039e182c1ad80fb0766377a03ecf2b06b606bc03e819f19420ecc0e8901d07aa40ba0e8c1af033e0ecc65e83b91c5e0ebc1db81a1050e07240e890eb06ea11947378f9b04523b5c59d8fdc845310740b6843704520ab4373446586ea118c23284bd22750d6e07d835b09862f246f29153201e46661c883d521bd454e6f29152a32f16c41c981a30b1212ec143918a9bcb37940e781a3050e403c1c88393079a12ec8c785b123273cdc8c8c37b06c1463e2c4918b8c9e191a807c1cf033e1614807859c9bcb118c0e786f51bca16c479b4de588c616742cd83cd0bda0d7c00e83670aba36c25e4c4c31792353e0128fec9793130c20b81130a9a0dec1b083cd07220eac1dc834d002e38a2261c1af033e073c261860b173b00946f246e18a9a) (ReplayFast.packedGroup 6 0x2a5c5488a93152a2a142c98c0e95ef00dc1e183a495db00b48b24a438376019a51fcc171949274e69990bf1a391bc634483b90de2300c2bc8b9f0b4d1bc652b8a028b571a142d584bb03420a1c53c8647069117d6234841c8abf0f546524465964e33ba07dc68901f611942af85790b4e16940e283cd169625722afc0fb148614cc1fd85f508ca157c57681c50d121a1c34285b11752465c2c3819e8beb03ec684836d17b1157e681836d17a511964e980fb86ce03ec2af846522723462232cd1907560d2423286f08abf0d9c2af86890af2169c1b1846321c20f340e28bb516962cd4686455f8abe31dc5218367063e0c340ee8af721ca0e447ce83ab125a11948a2455f94860d9c2d890e50bea44942af8c8702f2071451f4c878d0e0c6c18690c9199d31de1b38d1321ca30c689281cf19852ed65618a4306ce2ed42fa80491a2517d62d890e506c644942af84630bea05bc0248cc2976b2b0c85f8bb50b6234ca5dac327217e290c1b386890d0e247c2a485791a66439489281cf199d2bde34486870d0a2bf457b858122712e7e0e28b4b8d0a068c63b8394966b1a140d18c770841095618d830d04a92b0e344857915861692521c5550ab61a1c18d830d2192154c344831f06360c341298a9f032e290a561c689063e0c341fb857903b6169a55cc31f06360c5418681af1969295e0d781b317e1291e6478c2293a703ec685836d17c1194e38c845a8b570ecc0cf83950b561bbc67b43499a320ecc67f40fb86ce1a1c342863101f6249459a86330ca2194c4e98349148e0e4c2ef8d14948f1a241e28b77124a1a1c2198a510bf62dcc2f6833719f90d261a48a57148e10cc196916b1572118c20d83931a192ae649286890d0e2e642f685fb083e2ae252bc6310a66139c8b58a46869344841a480170791291e1c98d1493a71a243438533173e247c5bc8b5309da0f2466083c48ca72cd407d89250c6a18c434486870ca645dc5a54653966a03ec49286330c6214cc18a830d0ca603c427682a51679194e2a9836701f60eac59a85870ab6295c32889250d0e1a143298511148e0ecc4e98ac31a29291e4928a6119dd274e59a8587076605b465346538aa60d9c07d83ab166a161c2ad8a57148a2ed424f840d0ca619ec3878a4721de274a5dacbb507662eda522ca45190d295e344834d1496457451d49d38c620d9c07d8925166a18cc32986550ab6295c32885530d0e1a144e983b3186234542ef8a5106c5274e49286890d0e1a146778cfb0772177c0918a510bf6274c2f68b2294af154c52b4a478ab62cd407d89250c660d9c2a98a47020e295e8ae8a56948f156c59a80fb124a18d41b3855322ba291a5d1c1590576011c88b4b5185422d3259ac0fb06ce32f453b4ac38432178207dc0fb158615542d885830ca216045a886350c6637943188315061a0a8431886870a662cd45d183c522d6139a5a8c6310a660c54186872d078a37948b582a109ce2d426f2ca031a6132f62a9915c940732f42d5c689033e16ac1ca40fb81f633bc1b78bd281f715541b38553158603ec8ae8a029587154c8ae8ba481f718c434385330c66160c3288d1522d634342738ac3149603ec8904c9d8526068a621c68515c92e961b386870d0a29dc2ac855514e92d3e0d6914294db310c67d8c9d19e610f461a4a518a66108c2734a4f949e2942535c689063e0c342a290a703ba0fdc2d24a5194a229e45364a4f8d121a1c3428a6b14f218cc5a68b4f0aae293a535c685167a2e8c2ab8a6b0c6a29225d1c6870d0a2e8c31a8b4496a31a1c5d28a7916a1306e1f880231835320e344831f061a07740ed83f10b492e1e18a830d170e320c14f4ddf8d120fa42d24dc78b9605b26bfc53708461162662c1811989355621c841a84ab42fc12a4d51904e20b42ca88049a4721cc2c9886c9a0f068c377839494c71a243428a6299931cdc3874cc78c0e34c257fc0ed22b92bb657f86890d0e2bb257cc59315f132f653c81a099730e5c2734c43993a348421d8c42993b10e421f8c3c95b32b643448c9d15c1328669186691a4932762c98adc993734bc3348d2a9933073c0cf4c7789760a1c3234aff8dde1a243438af70b262bfa618cd111a060da46774ab18dde1a24556859515612f5e1498216979b2f3464d8cab195a28fe0e78a3e979b30c45eb8181179930c60bf81871991303e2e38d3097f3057438987110d1e1a9404e830101cd2fde0978133059603625f7c2010b79273650e80f313992fb617a815097b716c42c64bd189c602bc2174bcb84ea094a5e4c093011a2e9e0ff80a8973b0d9c1b14b0b85662a0e32d87370dbd05f60be819e8dd70bbc14f46e1804a421236bc4e3015e10c2365c02520991ae6160829e8c93170418886668c170cac35c45f78656451a2e6c361094e121a2cec3cf0c89166e5fc8bf7064512f62ed864a884f181c2e643b7849605da1d7c1b3033d0d6e21c8ee286970ee41d98e2e84b3081c2de424d86de3642114d10d0ced062e2639108822716a4106808e80fb12ec20f404b883a0d9c231836280930124089804b00fa062c1c8407d80fa08a20bec3910b0a167203ec049022601f4025817d033e068c0d98287049a0e441c983d507ba12ec7368e231f8e096464785450c9909362c2859d03170f54798411380fa012c024818b049a0e441c983cd0976)) (q (ReplayFast.packedGroup 6 0x14f40308d1d1bbe34143448c1b0b49018602b806123120402030c53d02020d1409b85b10b120eac0308a57006e0e9c25d839a80c304dc2d88061124a19a42f48100868b018409b85b1124a19a408083450bd306bc65943458b622494319839a826f018408081370a960d1432881af195d0d1603080510cd204dc2a5853700ae153422c81010d121a141a28d3919fa10e45ca8585066d0d1603086870bf6118c5c881370a96338403086870bf6118c5c8854d084a334a152c0510d121a1457c8aee826f1ac4080c061054a0c84080806100ae0a9449285b100a219441a28687026e17ec231854b172233821a2cd1b0a963482152c057068a0a9468d8ca9198a05a2152c05700c20d14318853d0a6e14cc18f831b062a0c342a6854b08b233cc6908ca90ca2163c1d583bf054a166c8a1816d09d630f410c8015024e02ac06d4345826e0d14030839b0c66163a1cdc68721aa17ea1a2c0610d0e04dc2fd84630a7a0eac59d82a58c621a1418f8315061a0e9c01e8037054a06fc4958a79135104de030863100ae14f4342831f062a0c3409b83ab064219a46508345074e00f401b82a5192606fc264892a868b18c409b8321194219a434285370a660c7c18a84eb068a34e4328839b0a9a33f422c843903762ada1cdcd2b0b62162a1a2c5410a7e1a1c34285370a9e33f465983bf02da300410c86530bc50c86492858100a104de344868700c619a40288651020215342a58cfb195e05a45898332820324942d886870d0a04042a78cf5195605b419b82190866178a080c92500a216c45ac406397b634ac2c7854b0ca234e2030c53d0d0a018432180630b2214cc18f8315061a00f401d8037192e05441528c2903c2300c0df81d30366278c53d80f914f9018e342853d00c2190c1d383ab1572018c2a6810080c71a1429e80610c86015c1d383ab1572018c2a5810197b634ba031ccff1a4a433c69d406180ae14f43428533062a0c3403090cd09d5018663a853d14d1015e29e854100c604dc02b803d09c202bc1cd810f020210bc1a183cb00c217da02bc32100ae0d1456a853d1702015c1a2830d062a0a9418f80510b0606ec54b43458a7a2a4a02bc063026e015c29e8b81062a0c3451a82a5068a0e5c2f4868d052e3122346c137146a14f45c089dd0a7a2e041868315054a2494190859100ae0c7c85f83eb03c21a340e98a63172d17a63448685063e0c545a68b330b0e06ec54843458a7a2e041868315026e28d4152892505d21a2434285e9068a02b463f8131169a2d0c4df863301ea325a2f4c53d17020c3418a8137146a0a9449283210b22015c344831f217e0fac0f0868d03a6298c56e86c315e90d16218853d17020c3418a82a5082e0e2c29b8533091617ac63f89250d121a145a68b291685018e190859100ae150429e86890a6e14cc18f831b061a1bb454e806313de054c0a7808907d61384057839b0bee10bc1a38345002a0e0c230854b033217a45e68a5893df015c29e8b810d121a1451789ef09c2040451383eb0c6627724f7c6890d0a28bc18a830d054a325c31a8a1080c72a7437683210b2214f45c08685063e0c542ca85b100c62bdc64b8c8b0a9632440dd8c7b0ca206bc4f74af7953a0c842ca85b100c628d629e8b81062a0c3401e84e1015e0a8408b40638642164402b85410a7e14f429b8533063e0c6c1868153029e02241f584e1015e0e6c2fb842f068e0d1438c806308c20e0c2a58cab033206bc5e68a34953b015c2a0853f0a6e14cc186892500a216042c1872d072e2bdc0a9814f07d602bc2fb842f068e0d1438c806308c20e0c2a585e915392bde49280510b060c7c18a89a1837627c2376c53d170214cc18a830d01e2053c15286ed18fe285a376c53d17020c3418a80f1054a14cc0a783210d121a1437689a1145e284431a89dc9343165452689dc8ddb14f45c0830d062a03c41528533029e0c842c88057063e42fc1f581e10d1a074c4f98297172d040629e810107351a366148c270cd2249402885b10ca230742a58c248643268402b868d074214f4190839b17020c7c18a81bb0dda2bdc59546ed87e21bb2595c5410a7e0c5403790c702612bde18f8315002a2d5c0988ad9837600024d0c53d06420e6c5c08315061a2bdc1528c7f063e0c5403980a502660c7c18a81bf17ce06cc4d046ed8dda42ca346c53d06420e6c02b8b810d0e14dc29983a7001210c463583e9165e122a1cdc03d09c20e9a190c05715b204040398b2a8203015c1cb80af085e0d0c1e5839b0a8214fc1908533061a054c346810f00c2040256cc53d17021a1c56c8b2f8bfa090c63f821718a92bde595805695b30c5456c853300ae0e6c1cb8537063e122c218842b000602b41a18131079606ec0338af7165731ac1f88c0895ef0c7c03980a695b314f46ef8c6a951b18cc50b40578a7a2e0429f8315061a1cbc152853d0a7e1cbc8708b8100ae153c57b8a571519015e02b853d0a7e1cbc549cb8118fd015e299830d0a7a14fc397814f21c22e042a086890d0e14dc18f8b2b15b2078401d808d07520e941e58057002610a42fd913b07062a4c29e90e10bd2152c54681af15722cc46594a9395262cba598c669124a01442c186fd152d2cae29e90e121652b665698ad895272cac2c98b30951b0c5418f81bb061a0a9434486870d0a0c6c63f8239151a) (ReplayFast.packedGroup 6 0x153c33786510d6232dc55c910f17c11ac6342853d15c919be69486511a5e178e342853d0c8a0a1c32184bb1a0d0ef62a7854d030a015c030853d0d0a16c42c08d111a52194469783418c8612ec1c74185883a01841e683bd06820614358833b06c106161a083bd0a9e15340c283cd083a15042f1913b06c20cec19e866f0db6042c64786c31a522fec1dc81008db714f43448685063e0c5432186db071a161c0dd8ac08db72494344810114822dda361c5410d121bf4647846514ae0ee4552466f8d1229742c386fd1475178e1a083bd0a9e1534030818507ba0f3420e86890d0e304c60e8c2506c20cf43618bc086830ef42a7854d00c2061437783cd083a15043448685063e0c3402882a50b2629c489d836106760d0419e8b7b172a0ee41c68ba107b2042c88f846500660782232cbf1030e2efa085c0570a7a1a14299842916a613a4085864487b31a143438689175234a42e48a7316210ef61de83cd083a14dc1c4836087a306bc55243bd80ae0f140c2841d00c21a2434385530a9615dc1b383bd0d620f441ec83cd063e0c6c18a830d08ca1b6c64f446580ae0f14344866f0bc6297453283b308c919be36d853d0d0a33ec3288cff227635fc32145e38d120c7c18a85e316da161c0dd8ab28bc71a24343867b09f611941d98b79020209b424d8bbb1599157e88c871088cb33ec08085cb0b0e05b21dec6890d0a01442c98a7116f60ecc6518bcf02fe32fa0c2c061079a107402b86890d0e1a1418d8315176e329c2af80510b2614445d48a7106c20d9c3768cef030a34442a58d1507762e542e4823916210eee02b8464830b1a243428057078a2dec1dd83bd0d0e2ea41368553030a154459385c30d0a1a1c3448ba900a219ec5ca85e30936086438b852f0e661834337816d125b06d45e146ed80ae1534688818717a5157e02b8ca7079a107403086890d0e157c2a6854f1a2234542d88361067a2f4c361c187166e29ba2afc06100ae0f142af86b18b262c622afc057194e33bc34486870abe1a3668a85510aee0d9c19985870bef05b42e583348abf015c67783c5079a1a24343854b1a22157c2c3858994ba2de42ad83328abf015c6778ca7083a1a1c342816d0432178c2198425a1960cd220ec05700c214f4342841d0c8a0a1c21286ef084e06bc0ce44278abe329a212c315063e06ec02b853307f601843448685084a2abc5c685b10b0a2dac1e2854d0d61109618a831f0376015c29983fb00c210942c38105078a0cec2a68a530d611096342853d083a190c25d8315063e06ec02b853307f601843448aad0b62160408283c50a9a2b1220ec05712ba018420e86ef07aa28fa20ec315063e06ec02b853307f6018420e8ab117aa2ae42c38651020a0f141a3833b0686294c05e441d82fa018209bc6850a7a190c25d8593071d0406344868716f217145b64061995a06bc08080611a6632b420e8d371a4e015c68985410a66255c52784bb09ce2d4c85f8d0921c604dc1c98a471259107629e86850c8a0a1c5b240618202349c3448687063e0c5409b854f1a62181c030841d0b0e16040dd8ac8883b04dc0808d27195a153c69886070d0e1a1453a842702ce1bf456740618202349c09b854f1a62181c343868500c20cec20e8d370ca22e945b1441d80ae344c29e8685230a190a030c1011a4e04dc2a78d310c0e1a243438685063e0c545bf806116f104de02b8d1319ee0ecc1e281011a4e1a243438685195a1544854833308662e942f1821902da05ac2c1855b16f104062a68cf70d121a1c2bb836700ae1b6c68940618b0606ec55340578dfa018429e81371bbe1094699868d00ae15342a78cc71a4d015e29e81371bbe018467b868d0202109469985890bee015c29b8533090e2afc2f7841c8d1b04dc21285890bee015c34385370a66121c55e46538ab205a2212c1370bee018429e8ddf0d121a1c3428425159e2b242c08aa70ca6153c1a18cad1a62371c55a465380c214f409b8ddf0202162434385fd048633dc20ec41d020201843438685086610e43468d30884b040429e81371bbe01842c486531a4e15342a584248ca7040429e81371bbe01842c485f70ca6153c698841d0d0a0c6c18a85c50b9208e45434653820214f409b8ddf00c21a1c2fe82430b121a14212865308661a362f182190426337a329c53d026e377c03085f7195a194c2ad81688ca714f409b8ddf00c20cd467b45f780c214f46ef90b0884b33dc2128d308b13018429e81371bbe42c429e81371bbe018423186870bf634cc89d86850b1217b4190872d072e190c56381a114f234da2c4c53d026e377c18f830d08c60184343913b07d607846118b67150104de09b853d0d12018468485a7038a28fa09bc10100c214f434486870b12169c09b85fb170e118c66f8b911a6d04de030853d0d1216242d38057026e040429b853309062b5c8588abb0b022a842fb854d0a9633dc8678d308bef1a1c55e86891576349c59085551531162608080570bee439c2c484690bd1162609b90e70b061a24299853700ae14f42fb84830b0e2dcc49281af0d0a16242d283f1072e190c5cc80230c6630a22c4c061195904de030853d0d12162432981370b4d194e3428315061a2e1c66f82a11a6e0a4c54a45f78d0e14dc29990aa8b13018429e8689026e0d162d390b0826f14f4641410180ae)))) (q (q (q (ReplayFast.packedGroup 6 0x317402489d287a3041c14f43bd8a8a19121ddc4e907370a7c3234373836627a44a6834980f20e421a3c5450c86042432243438792323c1e2434198ba0c9c344868706360c3400986fd04a217f454f88370b0622a219ec50302490cee091869b04db1a3c359425586421cb2080c6870d12013c5448100836b09bc251860f030b16dc3908730820b04141c74103809e1a1c3428baa817f013c21980bf18322ffc21e8be282030c7c18d819918ce040425d863122ee293a080cc610c62317402786890d0e1a14299810309da139c85f8101072a0f341b0913b14a2177c0c280612292182c2a28a6b04aa438454f869115d6216a0c2c1030c6231746308101072a0f3489d8a5106c20eac193804f06a200148a4854914ae280c2bf4105879a435489d410398ce18c418f831b22ee063c527410187263182032c1a10b0e18ea031c1791555015e5a380f313b1013e02b8063009e14f4344868500ca191468c85a7038a327466c40658a7a0a1c344804f15c6169a031c53d0d12013c2d283cd12c214f4344804f0b4a0f341c8853d0d12013c2d283cd0b4e071462180631572067a031c315063e06ec032853d0d12013c2d283cd00ae1a1c3428af30202153c2a583b30642291467a8ca314c2018c0d7914915962b3c2aa8a9a80c714fc2a087190a9e1a1c342853706360c543058062820304042a6853d0d12013c2d283cd15e60c5418f81bb00ca015c2a0853f0d0a0c6c1d98321148a328c67d8a610e3206bc61a824104562a1a080c53d0d12013c2d283cd15e601942a8810118f606bc5014101862a0c7c0dd80170a7a1a2402785a70b4a45a489a406580ca14f4344804f0b4a0f3437840658a7a1a248a7804e80c30c7c18d8315061a0ee41d98bf2809f013c030856522b9018e22d86c8809f015c0278ca7035e442c030404f80ae018c2a6854b078a013c18a831f03761a1c3428d31195a33dc1d981af15520614553404f80c60c5418f81bb00ae15341e2854b00c205e408083b3009e0d840328aab195d01961d98315063e06ec02b854d078a04dc02b8533080215341e2872d062a0c7c0dd830d14ae00cc03285950b06077453f404f8e5a1a24342853307f6041402783d1084d04060318315063e06ec02b854d078a0c6c1868c9f035e04dc18d8315063e0c3464f81af00ae16aa068c10306ed019602b854d078a152c2a0853f0d121a1418d831500ca2dec0688100830b171419b41378e5a1a24085caa5017b164c1c840658d121a1c3428b7b16f2171c5844063a2ba018602b86890d0e01840c2834100a2042c2d8859500c615dc0be8d1080c7042c030834100a216540c2817d06ce042c031858500c20d042d88185083a015c3438685194e34442a6854b19de34541dd833502da450c21c85c9187234345c7835d14b5018e030810b0b62015c344868700c634442a68577220e33ba031c0610682014408585950b6216d40c2841d00ae1a1c342867b0a66019405e8b6b15d2297c5bf840106ba022413685fb16ea28742f684950a1a055c1748cb30c1e1ca439a8741178619d40da8062817b015c19d83c480cb0d040288061021616540c280570d121a1c34285330aee01945c78a7515fa2d8c20080851636257a032c6890d0e15dc1a08061021616c402b868500ca2d541e283470686153c05e8b5b14e61724582406580c2042c2d88bb9068201442ca85b3030a10741a980570cf6127c19e8065026e34bc1c7866b097e1c4a19ec6850a660dcc1bb832d078a2dac5748a5f08020214017895a82170d040c2841d06a6015c34486870d0a2ea45c68a7104da042c2f585fb06ba15dc5af8a77093e3444307873100ca0cf45bd83c50a9e0d2219ec40d07660dca085c0570a661a143448341030a2e3420086871752014420e80610216153c2a583c516f62c8c2f68b9b0c0e428c1d98a7719e9042e02b86890d0a0c7c18a834916f60cf4085803f0772070c65381b715950cf634286870d122ea402880570aa22c8c2bb85ed06ba2e6a085c6850d1229c43438ba900a21534085833d06ba2e545cd83d90bda32cc0c38bdc8217153402885410a7a1a1453b836317f6326c647810b0c850d2602b86890d0a0f1419d83430a9a29dc1ec8b948683061420e806100ae1a24343839b078a0ef42c485510aee0d0449285f706922de45b4835d16e617b469c86510bc634fa1a4c057164619a435883488bef1a2434385370bf642fc1ae845917162da45c183b30b8a33ea1a0c36700ae0f14343831f062a16041a085fb06ba06ec08243418b06160402b83c50e5a1a341a08d3b19fe17dc65b43418a7a1a141a045898b1206141de8581072116262c483bd030a1ac22c4c9250a960ef402b839b078a061420e80610d121a1c3378c9b0b121a3602b86690c662c8c1c7466f924a152c02b83c50d1214cc85f84e70cde33d469783b30c662dda337c0570a6642fc27386870bf624941e286890cde18cc2c4ccff06921622337c68917120d7453343bd877a181e2a5806100ae34440c28c30877b015c653839b19de1a24343868c8737107402b86890d0e15342a783bd0736329c6888d150ca234643378d170c0e1bb4537466f8d0a14f432184bb00ae1a1c2fd90bf08c61084686439b877a24942a78185083a0184337839b0d6234ea1cdc6690c6634e485f839b1a4119be03081850a9a) (ReplayFast.packedGroup 6 0x1b7436a824e92bf09844aed195028501860af81610c7218d4030495b82be0584319805580aa28524abc01700d1255664283b917d12496305813691630c74189816102ca290a398c7311da210ec7f34731887210f4762472d8a3e053a394c27d0baa18ba37fc2050151114622881368dfb03a425584b108551bc616482368ddf06f442045618afa158220dc431083610ba376c57b07511ba628c83a68db7077404546c982ca057c04646c382ca057c1f5808c8d67048409f91370d591ac607186918d4a2f1a346c51505d20502344c2bf0cb510761e6808c817702ec01483348383145c20e41bd837a0c440e0468783f210542db448d84de128c072916301391226246853109111a161d683b10e2119ee137860c8cdf132420f460b895a12941b1460988f644ea303c2cd0c1117de2bd83f1074917a61c483628bc7178c2f483dd07be41622f4d06b07ae417a2f1ce8d1d0e0f5474445b383fe021405245ab8b4a16b42d0c2010b8114ce28b85328b37332432d458b86de0cca2bfd05d06d641420ccc56d0331154628c851d086114ee1b483348a6f137c2184533894e04da296c2f309ab147c0a9448785de054a242c5210b5911962d182010b7d109e28f814c883712941ddc51d026d0e76177851b0212053a1cdc2cf02610e662d280850b4d0dce01d857d074d0d162fc837e868712a43164341894a108c243433f8a5214ac296863505ba2a0a198c2810dd10c8e05980ee86430b5c12e86de863f0b44332431b896e0a0c0754315841a02a2186c5a10b790be62e085bd055319942bc82f90ccd0a9e00a80d2854b12dc3174255859a15242bc8664846715042b8404d809a08ca11fc04d09a908f6026916c833b01342424137809a14ea085c04d0645040614982971d7d03b615383050551013e11f830f04790136026804f0afa2e1a05fc5830b2a0672030c0571455015607a89c280a32b7c570863315b5013e0288c75009a0ca40278685063e0c5418682a100aa01842a481bb1076215431a885280c30144026857b18ea01843288d3119be1a1c02786850bc2086407d8c7480c30144026857b18ea337c1498315061a0a8402a8685063e06ec54a405580c201343448c830689014663a804d0652013c3448685063e0c54186805514f201442a481bb054220ec4618583118d014663a805514f2013418a830d00a218cc49282550b060e641508ad30339014663a805514f21644026831f061a01440ee80bf073229fc0d2819c80a331d4028805514f21a243428315061a16545a840bf97aa0a9202acc7500aa19440288669062a0c341508687163e0a4c63f8ce50bf617f423180bf0b62165466e804f0d121a1c2b8817918ea0a4c1218177197502fe63a8651009a0ca402786890d0a2cf449084e10a92336c1ce8d550b16106c66981b30866436405f405598ea013c343868501da17ec08085e10432015467280fb8526085202ac6870bf616440268329009e0c7c18d830d0cd2095412981dd00aa0e641cb891d0a9103b602786870d0a03ec08085df0bc210cc10c8c75026e03b4149810a81db14dc2998ce519a625548b580ed19b904de63a804f0d121a1c085829319ca25543348cdd06420cc42b740ed81da120a085cc75163a0854672410198ea34e48a88b1c81f71a1c4d985fc80c301342bd90b0809b040463a8c6118ba013407d8061217e042c2bf804d01f631740308ac3217e318402481368217013407d806104aa31843448a4b002e0eec52b8be70772042a07dc3c9002e0f12030c04d00c2005c29b801508b6318402786890d0a2bec4588a6d01f60ecc61a8cfb19a6089c5868581161d03ee343868516e22dbc5ae8b0680c30c7c18a81c3009a018407d81b30d122a9412a8c5d18c22b0c05e8c6a81f70134030825518ba31843448a5702162b0c5fe406198ba318402786890d0a0c7c18d8315061a0ee4030859b01da292c57f80bf17f6119407d833f0b0e1614538433f946e0cfc51c41039056209c2c18802809b040c63085b30682109c635804d06e60d0c2f18c08809b109c6358c5d18c20c7c18683b907662f9c62c803301da16ac60481e118ce0f742d8804c86e7040c1a0842718d63184299831f061a0dcc0198c09080207841ee81d315cd0dce299830d02060d041b9814f062a04cc2a8437398c214cc18f8315061a00d401c83c917ce06fc0a98b5718120ee41b9410398c2013c29b85e907922f9c1cd83b9015e02ac632860706a2117408185f68c0f30b463282550d0e14dc22d8c5921ba10ec2318b6f0dfe17b463945e9801e17a41cdcc6107361bfc2fbc04918e517a66308c5d064e182c38c8c65185a012463986ff0206118c8788c6e88531454174913287b30ba433b43bb98ba105c56183d887371a142998315061a0eec214839a8bc70f744b045b58b263e722d5c5330b5516ce005800f068116ae64784270801162628a82e90dcd04de6998c61063e0c540dd85e9026d15fe0248b228683317419386870d0a0c6c18683410026094445685fd153d15de3a0867687371a1418a830d0735159605784e3021d154618f8315037e0f2434290b50c8e12ec2b285510d121a142bb897f0d121a144e68583143603cc4e545779516268c07989e88acb31845f583928aa331841dc8be6892b260c4f580f713cd109e5618c5c883b108c27443d998c2)) (q (ReplayFast.packedGroup 6 0x16442a981390cee015432387470e961d3427a9119013224ac4d98965133902660b281611272055413784a30c221c5c32c840b178626e40f585a3135501860b0815f06fd015e0af816100c2283c1bf816100c226f40af8a0f118222fc18e811d168616f42e0813900ae0afc281859102c625e404c8b45094609bc0cc816512b201440aa89c50a2a19dc3a5874d0e2e2f0c20581eb1672168c56d41a98a2a0f6209dc72b0c2104e618982a8823b058c030897901322d14251826f033205844de816512b2057c507815506260c74294811d057606ec547411d827210540fc86e70606047435480e2827307e409d813906061a74354825881330664030816312f205844de816512b2057c50780510a720c640aa831305f60264135826714922c0c4d98b43138a105428a81a90cce18ac19880570bd62cb428184a1085106a60b1897902c226f40af8a0f02aa170c2ea85d3167e015c27e849d0b3506660af81610cfa271204cc0610a520bec04c816312f205844de816512b2057c50780510a720c640aa8313063a0c0c36f869d0d5206a439b8b2d051e292401586ab167e0664333862f00ae159c5a184150b06027c547852b807e070a147c0610a520bec04c8051051d14a60af8a0f02c20dfe17489c485f7058403089bd02be283c18982b7057e2c0c1868056851f058c4bc8161137a05944ac815f141e14e40aa83030dbe1aa439b81a9165a0cc40cc8b3f093a02d407141a98d521a7425089688333170c2e880570a06196a04cc16512b207d40fc8a4913662d0a030c05102ca057c0aa816100c2066407982b112820264292852b0a52127425084a31446286451481a9138a0a3c17d8bc303ea07e44f0856b144d0bee29c815f04d6099c4f089fd0baa0cc2147c5390632057c3a6873f0cea17ac31585c30ba225ba0d4c15f02c20b744e2409982be0664079805102c202644f089c500c209ac0b2815f01e625040fa802b0562055418e867d05ba1a445e1830302361d3434e809f0a4e105433b8a270b2216f204cc15f033203cc0b2894100c201440aa81610626195c0d482fb04c209bc1338a01145227f44d98a27082a271414785eb0bf2289428686750e961c5c04c830d8ba6199a147c15f02c203cc4e2816512821054158853906320554300862d06fe026451586470aa6170c69e865b0e761cf439087170cda1a1a0d4c28f033203cc32b816502be2504028815502c20c4c18e81a903d607e44fa8a27061a16f42b585910b46286450f89c50c9a104c28886650cee026486b496f8cb628aa0d4c19901e6057c0d489fd00c205944a081550cae0ac45e386a506061a744b48a190ad6289c189896f0cce176c4cf8a22835305540cc80f30cae0ac45e386a500c202cc0d480e6933f02d401380e692df0664079815f02c20c4c18e8a2b12d7160c0dd84948ad70c742b585c092d300b4209893b81ce046c04f465782be1a0c3408a27136628a20d4c19902be03cc0308165004e25020ccc061063205940af815502c20c4c18e8163132624ec16d865713b2199c0d485d30ba226c406b89d1055a099c05b849d17621a444cf89b313aa07e45e386a501ce00b40cc89c88d2300ac0fa869101cd1f5601f809e835305840b2893b063a195c4ec806113ae09bc25181a90b8227540fc86810626199c2e1815f13260b6c0288155138a14541458bc30e9a1cd433b85b10c2106a60b089d70d020c4c33286670b86057c4c982db02ca24ec3ea87d302aa0c742a981a90c2216f439a89d503f22f0c15781bb1349195e0af816113260b6c03082b312d2275c13784a30cfe05840b2893b02be264c0288155063a271428a86570aa617044ea81f90b6208a232bc15f02c2264c28a867f02ca24ec0aa896b13aa07e420a8bc30dce1cd432b861092d7057c0b089930a2a19fc0b2893b02aa0c742de85910cee1d1c3a5874d22322f0c30881eb0cae26b438b85a30816273a4b4c2b30cfe193c0af816113260b6c0b2893b00c2014429c831902aa0c7432389c512d21704316862f1a5a27542f585c30b6207e433987450e9a1cdc5e1865b04ce13ec4d885d513a125a6028816102ca24ec5ef802d005627242b6899e92cb00ac5ef495b82ca057c49f81f9142124ae0af8161142603d44e0405582be058402a471382be05840b1896501ea25aa12cc69b0236038a04cc0f30a0628aa030c15f02c2058c4b780f312d1014618986310cca05940af815502c20c740b189c50cfa01844ad8a0f12b22d1c4de89790a2a140c4d489c303e207e40fa81eb12562d0c524805104b217042b4856b0b462d145968b39094600b420980790e262fe4347811b0131270e0b089bd062618c43328b470a060afc0af8a0f0a2a0ba40b1897902ca256433e8155063a270c5e1874d0e6a43cc2f589cb168617042a989cd168a159c596841309421b9a4e6c3130c6219945a3816312f2128c3288610939705545e1872702c625e40b289590a720c6420a86870dce154c251862d1689270e0af8a0f0a2a0ba40b1897902ca256433e853906320554135826104de099c5248b15168a2c0c4d98b43082a270c31687290bd617e459f90f31682124486b49c38aa615b42db8b2d0e4a128438b49b3863a15a42e049a9862618c4332815f02c22714030895b063a16442de8b430b2a014418e830b03b9260e34786e292c3) (ReplayFast.packedGroup 6 0x325404380550b060c4c18e80910c6e06ec4f5409182be021c02a858306260c740dd89e6810f057c0b08111004e32541898665012101860e2816502be0f340304055804e057c0b08111062601543328c95010e02465158a150c7228ca043c15f00aa009c0b08111192a021c5468a0e810f057c31b86351459015602a802702be0584088853502ca0c4c18e83e50c9a16f42be8a111442100404389f70116066c01981bf13d9021e642816502c2021c1c883ab076625544ab8c8080ab009c0af816102220c7418583cd07ca19342de8c8d0afa289c5188599190a27dc1c681e100aa286a030c09100c101561e480330d910146013815f02c2044418e87b31312264c3da8055132a16f42e0813900a101560af816113262624088802700aa0146028899880af0714045405582be0584088802700aa32341898665133619342ca85930afa05f4642405582c2057c013811100aa015c4cc406180f6302a02bc3130cca15e4333816102be1ed40b189630f6601842eb89871322035c05b8c2e80ab057c0b0899313120444013864f00a318dc3238c94804f14e418c816502be05540b0831302c6014402b802701f203dc4b1893500aa265434181f9082a02640cc8591138a0f9416e86650cee26643a287490e8213d415987370e421b9432d85b70946170c2a9862f132d06660cc816100ae009c07c815f01ee0c4c333899900aa265418e896a833302640b08057004e03e40b2815f01ee24d402a8995082a07e4341816312c601440aa85c30332266427a82b30cb61cf438b849d094626444cb85d5130e2714133833e833302640b08057004e03e40b2815f01ee24d402a8995082a07e4341816312c605540cc85d30bb6265c4c8826f094613c438b89c505ba0a2c18141998626199404c816100ae009c07c816502be03dc49a8055132a07e4341816312c601440aa831d0616261c1568267138a193416e857d06062f0c34e874d0cee16544c281e100e61a6c01f83c9037e263402284948133015c0b0815f055101862ec825480ab015c0af81610552015c01380f901ee018402a815f02c21ed43d9831d0b7a170409c8999056613d433f8165126a058c4b1805102aa1c5c297873d22aa196c04c898b005a191c5ef40998b8601840af81610f6a1ecc18e85bd0b8204e44cc8165126a058c4b18319062609642b58997130209bc2e3802b130e0904073406182be058c0b089630942128c4c58259132d0156013815f00ae03e407b81610f6a1ecc18e85bd0b8204e44cc82b30cfe16440b2893502c6258c02881550a4e102c209898f1316168c12c89c5130a265c16e81eb04de08a2013c05700a205940af815502c20c4c18e871300c21fac4c4893f0fd2066404c892b04de009c29384150816284450485bd0b460be42c889c513e6015417381eb057e08a2013c0570e26026449584a304de06640af816100c2262427b8165127e01440aa831d138a141c38b852f0e9625dc8aa80270b7a164433b82fd12d2070c502802b0ad6277a013c0570e26026449584a302aa057c0b08061131213dc0cc89c50a0e14bc1378165127e256c01381c3a2aa25dc49d40998332057c030805702c2070c14780990553141c4e2428f82be01840b0898900ae1c4c29c8319093a125c2508a0b141a28144e2825912b60a3c154862d0c5e1ca42fc85d113f627fc02a82b90166099c1718ad0855309644ad815f1422070c0b2893f063a0c2c2a9856d13be00ac04f869d0e4a16dc2c8859503ba27ca147c15f02ca24fc0b08989007e010c6738a0684b30c7408e41c382be059449f831d082a104c5088a05023b159c2e0409980ae057c0b08061131213dc0b2893f0e26055418e87170e1e14bc39e90ef12ee455404c8a110b8226cc2b389df140a07d413589688133015c0af816100c2262427b8165127e1c4c028831303f202642e1866700aa16042c18a07092a047450581c313f6099c8b88969007e339c50241c382be05844c482bf06320c4c0e1803f067a0906058824083870c4c18e81c2823b057c0b0898906260c7405a852b0e3502660af8165127e05844c483130d12285433385d10ba6282c4fd8267133d018602b871302ca057c0aa81610626058c07a85091272271433e8099137e105403086650cce19342e1857d023a24ac2e885d3137626bc06b84f1093a02dc3878c372226131c220411d86260184332864d0afa14f433385c302ca058402b80f5127202644df841502be271433e85090e2609bc2518259051e15544da811d02c2015c07a8099137e14240af89c50cfa059449c84150e26128c02881550e2e1d2c56a81a8851f055468786110982157a12cc60502ca058449c89bf082a05542a9856f0c221ccc38b811d89e613c44db90b91375018608e816502c2015c07a8939013226fc20a81f902be271433e80610a121c4c028815500aa191c27a8d350b6234b412c892b04de128c37387170cb21ccc308425982ca058449c8bdf005a00ac4da856d133904760b2816100ae03d449c8099137e10540fc815f138a19f403085090e26014429c831902aa0c4c2c886770e921d2c39085b70aa60f94332805509ea1c5c251892b0c5e170c3a287370e9605540b084f50cb61c5c15c849d135e17544dd409982be05844e2867d00c2059402b80f512721f143e185090e26014418e85bd0b82))) (q (q (ReplayFast.packedGroup 6 0x25061498fa486ef0ddc796439f9e8200746c6437792820e7c1bb496b9e2e254600e8d86928325444a049699ea2255600e8d9c92a345fc4a889651f910f962bd83e4873f003c008832d08fe15241b1913b06ce0e7c593842a92a345fc7eb437786ee250414890c51e551c4e2be854886ef0ddc4b28fd286ef3fec0578f94865b1c4c19689511d623d5405583771e3525464a88713065a1cbc7aa49518e260cb4798493d9e8a00847264939844e3fba1bbc67b1e610cb6196917f1eae255472580211e810cb64ba896912d60cb449e854b12723c940558eba865b25d44b4896b0a7a0024196833307560ecc49d895512a20e941e68977015638f41bb8eb892ef39141bb8f2292eb25a44b5896f9d5202ac78a496b8e5e012c4a0896992ca19ec79549658522085c0ba81a292c7019c1e5437783a64492065c60f01960dda4afc3f5026d256e24083f52275256618481ba92af13941d349558a7a00241ee495385e2076a36fcee30042390a1eec26d07b9012e21d804b0dbd2546001800907d20f941d288b10795253e30285fa866706bc19943dd87d60f724a6c4e90c99252e13b862e92933d640568eac9287199c32249419e2a02bc79a493f817a457c072493d9d6e02ac790493b9d6602ac78e4939844a460a49bc521029d1cf6177814e8a5f1324297470b8e161cf249ac2070b811cfe8aa873e9257088c70947c5810a16223dac4e507511ece111816a8e77007c6c647338976434a397c22323051cae15887428e530da46ea471b86d236c2389c01f004a362a386cfdb03063f0a371c1811b7916360c08d8a86671634199439b80d60e6c03446df88760cd2329c4ab01d11636329858c8dab0bd40a746c9840a06ea361c13100cd1ade28c84ec8d6b049c06a46ad840e083403546a98752145c27542c9859206ea350c2390596035234dc4ab21f51a460b0816500cd118625284608d130b0411c437382ae0dca33dc29116c919b608386568cb30bac085460987ce182232bc2c50261191e23a860b085918de14890c287770eec1d4460185ea16b22ecc51b0299175e72f8e6307aa39722e9ce4b052239122dac2f502a5166e0b1816101a516260ff80a68ad715ac72182231d1d15c623a837d06c515ae112822b1c7d157e14882148a6b14d4740454f88ea0d8a29ac0251d2514be32882950c7514ae25786268a530fa489d4527802a036226fc4ab01b113065be84c08837137c20d83a889832e7419a44bd898a430224ac29316c9110e30c85fa88530a5410a43e587d20f761b0913b0a660ea21ecc20103b501f603e83a886ff0eac1d343738cfa16221a7c15b12bd0d1633e8cd08133127404c408782b6021a1a0c15708510cfe2808ba280bf056c02f415585ae0552070c25f01c10c861568320867b128435a433b82b62d82091c1ed02450c8e1338322817b128c05e43318a061a220cac54f0032115c8904193832a0c5c0c942fb8af2169217cc4a30cf50aa628b8340854b0cac397428f85e21c52145c2f30e5909b601d86c284b312cc198425585060a92127c4a906890906184831704a107861668660838707ec0ed4155855a097437141238b2e16da088c317062208da070c2e7092e17cc0b780e5049e1b5435040bd84de183a04cc0b5012b039c22191130d4501d6125889680c306b40b6405788fe10c2028c2930341009e0af81610222009c05e8313063a06ec03a803f00ae009c0af8161022201440b280011296254449b83ab05b6142403084f70562048c31886ad226e1c1c0a084d101220f94646407580ae009c0af816102220594189831d17d206fc0d98075079225544a6407582be0584088802700ae0c7418981bf17d206cc0b2894b12a201843188937056213dc028850902c624bc18c838b0afa134438686b7024202c405980b51292253c25e823a80c305941898665192a18dc4a94057804e057c0b0811100a2015c0308c85012a00ec03a4095875605940b08313063a0e9c2be8665192a2b640b2816106260c745f481bf008606cc49e89a50c66269a030c3ab02ca05841c583b312aa32040008017034a01a401980951815015e0af81610222009c05e802702be0584088805100c2015c64283c906920264605409784da027a03ac0751815015e0af81610222009c04b8c0b033e00ec0b2815f00ad025e028809580ee067a030c02702be0584088805117660554189831d02c6070c5f481bf134625d45518a8b09ee142416d82b100c232140f0863106e61344605870d0e12025404b86b717861c3c070812083c30c4c3328c950c6e2aa2030c39100c2067a0e1c16502c20c4c18e8ad88333152c309856e82fb152c3098570827313141c940bd835e31e204cc03320d21b22048c3dd0721021e13784a3227d01564ed83c480a3021c02a802702be058408883e50c9a191c646857d00a2285c2ca80bd13e501460af81610222009c02a808707ca0c4c326857d00a2059418e830b0562026427b8091128604e40f08073067600fc02081bf13e104e60af8313063a27e40cd89a0812332140488c8c817b3234642831d0616078409c86c90066255405e4139863a32342d88c890626199c29e85af0a6a057c1fd813906f615bc1a785d3185e31e40dd8c7d044606bc4f24139990a16d46404099991a32140af8a2d012316542c9817c810f057c0b08111004e) (ReplayFast.packedGroup 6 0x191e35b84308c0b112c00045f792fe2a2a2cdc59b13961c8c462459b8b361e340cd872310a1166e3c5872310dd15f620e83a700b603522afc57d07b90006000842c8a93232c466854880030004477453980022642229c00108a514ce000898e88a300044d3441d8002268a1ddc0010775106e00089a08693000432c431d8002249218cc00112bd0c4e000841a86170004228426d800214ca026c001009908fe000823e847b000411e419d8002067209bc001026d042e000810a8477000489d85190c8e04da0b2c05d0dfd058e01c814717910586027887682bf18d45c240d7844a061c0b540918ec605bc3af403b807617da000c9e5180e08ec000402788ae0d42000cc5f004e0eac0b2816113be00041dc8be480ab0734418402793ce009c11d8c5e804f035c636816502c20e2c4ef8163004e00040af80550af20f1400b8691006602420afc00b000a1a42013c02704da301c4ef816502be0c741858c4d03b607344a3834913c5009e1899185004d0c4e0b2815f06260c2c14f839100721072136c1b317c9058e189830b230a278206bc0d70432314c0b1855f188d058e0b180d713ca301c62980ab0b360a1c8ac423b84da27aa0b1c5c30632035c189823a81af035c62b8163066e035c62b83bf0a71058e06b8c5702c2058c219843f0c0914e65f285c301ae14e46158c57087e05940b089df21b6000206bc9e5180e035c5f28017006622c22cdc15f02c2166a06bc0d718562d3c6254971850e08522cdc0390219107e059897a81bb037409e40d782c20c4c18581630032035c8948433089a318c20f84bb13b914e629c816102c6035c00a8459015a166a4a2ca3d128a00b44b849f1835e163a4f7c1ad044620d24f6d0bd00d127ae5e2801f18b502460488c5e93d3063c2b949e7980e279600d8bc493c30a8401349df86260c740dd409198d2024460349dd853e009a229c453026d276e13f805293b312bc8b349d78c5a0d0c4eac4af0859274e25584b10859274610480a8939f39ec74083d51cf1273614b82931f1d24ce1838305046d1c4e12e820f045d091e22d824708b9034624f802f0ab6034404e470f8e1e3eec38990908e1f1c3c84a84cb1f791c3e26384c51f7d1c261c684f30e1e134638484d09263272c3c6c78d139a004a497c931125e066c49949cd8f0e066c3c5478d8f12066c3c649cb8f2e1e64009470b840a06e232dc70b0cb51fbe3f687ef00251fae3f487eb00251a7e02c869e9393016c09949c580b60f224e1c9c319e230ec21f8d1e9387270c619843d19f1270e21c843b187d27060b389b2937f016c1e549bd859608da34dc2750d3526ee13a90fa93730b940a0465984e219624dbce611d2a132c74e49b5936a26dc26384c9211526de84684cb211126d67dc8fb7098a3ed24d9c9b31f2e3e4c2628f9093673fd426584c91fe124964928402865b0cb481e8fa1099640c2196c32d099213147cf432d865a3e924d8c39709d90d6e1ad901f204a10f476b435b93620d6c76e49b1887e10ec81d45cd8b9a122249bc08b126e023a4d7c2ad135b099436e40c7818e04c24d5c52101060532366c6cd0e9926a610680a4934f0bc4100810a934b112c21649a3894a0eea4d0c4a50a2e04da4ccc5df059a08da477c9992241160e47986ef0b0623ba4cfc5750ade082c0c7499d85e6094a4cdc0ed05420bbc08749998a6610ba4cbc273031d26562a0827904fa15d24c9c87911020d544434991a242263e2528136931b043428d8114931707340e99038931321b4418858310e1261e06e8140869f0b841a743458a1a0d1204cc4fd01310d0633e8340883715f420d41238812048a3dac03d0f691cbe01e872e930b049c086497584f608e24b7c4db0751255e10182d1037d252628e860287bb00ec1ee493b86d241ea3dac57d12ad1cbe2be87b48e3b12942ff47138992424a32ac209014d18f613982528b63131485b8b24865b131c81a4199840a0b22025d13d0c190026004804b065a06644ba8f5d0b623d020ccc00922fe3d5a004c04b0e5e00244a48199001e0cb400885488b6306bc64c4333852e2c720ccc5b122e619542be857b009600241968f5d1ec6132431e82970cde2bc47af8b1d08c60ccc7b0913b03323d6a32ac0091ead16c600485b10ca915761f5913a86bb008472a400986ba012c2ae917f001224ea302c0d718551576007832d002215742a445b1a2fe24ec0258009835e3264004435d8cf6012a0ccc1990c260d742fd455d809645fc389857d092a3e940558ee6866710cc0d785b1066605b419782190c0a1572389cedb01563e7a0ccc613033215d4382c20b0b79181630285e48da704cc06b4693852636e2335c01b1b15195676a80ab1f3110a62b68c50801300241f284288c7b10e4337463ba1e6050c297c6930e990fa60108e4087cb0fa42bd83e506160c74136847383b616b221ac6130bc910a675c80ab1e450dde0108e5e852b008472741978c26041614081968097012c0828377052a25ba1bbc0091e72312c1f2429580963cb41bb810506a61c4c79f84c90a5e0a54337842917262bc438e863d0c7610d412e866b0caa08c423987050da51c4e1968011001e1c4a082c04b06ee041479949818c2617ea082c3b3020a131c4b7404b80960dda4bcc0211d290dde1bb8f3492ef366400e8f4c92eb0044007857b0a91)) (q (ReplayFast.packedGroup 6 0x220443c840709422224448867f0e1221f2158c307061e09dc13e82810c42185c31180e109060d841ba86930a8a0ac42718bd10ba2192a349c2a1146221d4404887710f200c4349874314b2060452dc24b1bdd29661498dca946328c440688151022083c394c57f1b9a1ca46e7457f8afe295e1b6836f2099294e6d48fd506da3f6a518ca311076225c4598167006236a451ecdb70496369a518ca31148600c4107883d02ce1c32518c69302ce20dc501c20f0e8736ec0c08dd48d271a4c6d442b18c4618840708483050209f413b830f02620ac43e387bf0f6e1f043e187bb0062083c0b38da88563056c311862101c2120c140827d04ee096c29782b1016602d443a8809110221dc43c8835110607bc16b84a1080e1744448867f0a061b9a241c387142a04da158c37514160ac4404887710f200c46b782911ae90dd6002854106e90ac61588165225e02043a18167101a204424187dc8e8720dc41d87df0907083c0798f1885630ac40b38837107620f40b7820f006236ea158c803033620420b2c80502ce20c2070c6170c42188c0058545050209f413b828304b60c3c18b83070562059409b80a9014e00fc02d848311ca44ec1c38a030a3602040a383a9053e1934518852f01c202cc3a1886910ca217c43583550e1d1d0e51e8743148629467568a4584963af2521c80d006222623a1cd6f0e8635ec3378d8481c321d4404887910b200c40704a038c420c1c18b80a70016024c0ee85450b55239609b800b0a8a290a241c137001e002c2a2878f0f061e1c0b383e10a3e145c1d4810f0f520a7c3268a0287c31e8489d87a7070e1e6c1aa8f308563185c31086230b8600142a0828104fa09dc141825b061e0c1c522834d06c2091c2f382b1090623941f044838a3e120a472c3610a8200141a688e5049a268443c48e586c21504002834d1326268447287cd026a01645254a47908a0d5442549a1902a23544688a3b016e268450542b186c21504002834d09120ac409a8059148e29244c98a4b102a2344527c83d016e059c5054a4b949e0d5440e8a4b1089293e411884b149700c40b38d88948f0d842a08005069a0f863cd879f0f461e9c3d0832f06aa3d92158c36109120f8452382b10c7e0a82523c3610a8200141a68a4714932924126cf65049a3db2524c489102a235451d8f3102fe3642523c36109121504002834d13261f3435988e51416205446a8a3b134305fc6b643e1801e002c087829f05620f844c986b30f9a239444c88b311ef083c75648e5948e0d5440e88e5134223da523c823120a23ac4d0c031065e02623e6c7c70fa20d543e546b3816e02cc3e643e182b60d842a2800b074a3ac4359888110fa0f8443c46b381661504002834d0f8e26843e68a111df50ac6007800500161e4c3c7879f0f461e044e5877f09f2284417082b101e61aca522c6210c46002c2a28317060e04dc05383872276290e28f80930b560772520c03f037204d43c380470efd28fe042912e947b0cb4426819b117d27064068a3513822292070c16f065a24743d480e1122128ee7a28f5108d23d2251cc1370702285422d4a378f0605bc3c5472b8f1e1cac43b4a35906e01643e04a33906201643de4a318f761efc3db87d302ce280a297c2b105760adc542428d851a14541488293027e14bc33a4a2f8d0607dc36e4a2d8a1e145448c42698b9209a43064a1994323dba515c02520c5232e007800b01da0bb44654a298a5e43ca50fc00f143d289e007844908592896088893303b9288e4518355113128860fe81da943f12b4253842c943b0d8c1b08a1b8a3a04da50cc0251ea1285e007842d0a2e10ba50ac00f08f644ec28c8430942700b40158879101215b62b6819287c3101c4438493111213cc1c68d01204e1b94874802107c1284605c80b70efd283e493890d0b9222424ccc541009e09ec4cc4a0d801e001400588bf01ea1faa505cec11d8a35c4766836f030620521c2c3850ef6282c6d58dad06d22822505c77b03063f141b78a0991ba155c46d477b904e20a42aa8814859300140078541059206ec069830f05a2063c3bd88df0bc22244415802f0f19281e16382a0940b23242cc885c9407003c00589b313360452500c1b31c1527364e68a008e631cc47f18ff9087e3b2a500cfdf05223e5a4ffd179024127f60d788348ddf06dc1dc86ee93f7132c4fcc297117d27de101818e93eb27d4111822b20f127d678582251de127ce16889eb840e06ea4f3cef9044a3c4a364c00500160b0c0de86c900d1266e007800b13352796202838d07c5278e0fd81dc93c3003c00582c11335269e45b88f50c6a06cc4d349df8042050a4eec303169204824d3c1af1c59268e46388c50b8a22ea4d0c7cd065e1f224c8c041008621024c7c17f102125ee2d181dc833300140058069033201ba35cc2ef0d71257e4bd84a9094e257a4bdc84b06c612cc428898f0bfe20dc4bd85f11b3a443c79e498f86c612cc4bfc5fb04ad25ee2598851109617fc41b85f11f05257e2558479107a21443c38257106e064c401855b0062251e6e18def04963752226c1f9013902b60568019089a0002492d13b11df146409b48cd801a002c87b48cb821e0b1415048b185a604c23c6c6ff1b5236d41138d708dff1bfc6ec822b1ae91bfe11282231b011a466f68db1044a375232cc51d0a71) (ReplayFast.packedGroup 6 0xd9e384805f0e1a189c140828304ee09f440486c3103a04dc2828783101a151418b83070a3e145c3ee882d104a0b841b388150ace209c2d285931f0e3d741f1c24b1e990d9e33e87dd103a056c2a0800b06ce128401684070ae61d6433180730126050c0ee86bf226e1b042c886f90dca1d2c0d484bf07c51c3614182770502017c13e88090e121b0c09b85050f0620340058317060e17ac30d86030902147c1c3882d0fba2054171802d0eb2029c03980930286077436085910e9643ca361c13712921b0a384c281000a150425484b3095e189440a8363224209341b5836d1ed11b0e40681370a3a185e41688230beb17cc1c4cf611e7a08947c5405f801e15141408277061e0c1c311861700be0e242fa880d026e1464290851d104a10c43ee88230be63d847be828d0832204440f8a3105411a8e3ac8621805a20522fac05f0c2e1884311828104ee0a0c18b85f48cb7088c6d845f58bea10dc3c945f5826e10dc2c6802b14861d8c1c383f5014d16362c68d96886f10dc4a3858d8b1a362221bc0e1045a3cac1f0c1871e9508b60bf822c8713017c30b86210c460a0413b8283105a003c09b85190a3a1ec4457843112320e241c38a3b11c200c41e8824b1b390e262908801062e0c1c1f983f503ba029c439877d02de01dc0158d5a80bf017c3118505026d08b60c1824b20010386386817f030e405202fc283061e0c5c02f80e104590dce017879a81c30a0c02f80e10e9e0e243cf82810f0609f43c782770f26185c31086230a82059c1b985e721fe0d843cd802f147a294a1b9c2810506017c3c1827d0f1e059c0d280e10e9e09dc3c986170c42188c00780050016096c1878317060e174406c87a30cb6019c36186a306e617d41e843738f460ad40b381f50f42102c3c9800f000a002c386820f139604dc1f0810701fa285c47287a90f621e04278837300f210dc73846a39ae21a4e76081831d99196e09a877f14220104705438985060a043c1827d0f1e003c002800b061e0c5c1d583890ba203643d18a4103761e1c0358167026a28447054389861e0c5c3d78587045b06ec3c3405f850208b440e827d101209dc406805f0c42188c1878317060e04dc1c3913b0b8206ec472851f104e200c89787dd0d0607cc15a8389100908b6116805f01c21884311827d04ee00ac3b0876f0ec60c3c18b8307026e0e1c89d85c10376239428f87770eba44bc3aa868303ee0ad43af838980fe0d3a116c05f01c21884311800f000a09f4141822d01b2115c1c443759082269c479422d8c2e1884311828104fa09dc12d830f060e08b42e88375101a202440f85f5016e35d21bac3d10cb617d41ba88a1016e35f40c08d708cb70f443b088810cb6220c20581f51ae6127405a80e50f7e1a9c09a868f0fa908b62a085e7045a112c51c45f586ea092c3518db686eb369c1118d72845b1514005845b06720e941c3800f0016151489d841b026e147c32182a1022e08c202fc0e10c2e18840028541050209f413b836100be448422b8375086617d444c8815056208b44a38693030236a22fac5f5006200b43ac45f586c208b43498ddb1b9e17d46e946938cb61a4c3518223101a06046be4693804a36b232dc8751012251c12581811b6d08b61b08dc91b7e17d46e0405f86c2038430b8621050209f413b805f045a1a4c32d880d0eb200b426789470d9e088c3518d728d9f37341b48dce8d47088c1258d828d2721d440482b114be133c3378a5b1b8519be0c08dbd06d236fa32dc2b114be133c1118d7d09eb06046b944cf9b5a1c6c6d5422d8c420a0413e82771132205443c82b1045a22cc10783d18e8636a2116c27d10f20a0440a86210c460c3c18b8307053e0a8411685d111a206ec527422d8c6203c443c85c30a82179c46f845b0572105c27188d909ea196c267405f86c2056c07086170c42188c2e1800f000a0a0413e82770506096c1878317060e02c406c80d3089e17441e882b10cde226443c88cf11be1d9c33f840b03ea08b4459829f024e06e4244805e845b280c116466f856204dc007800501a603641b086a30d2610cc2a286451b3e36543378d868d27151409381b90d26137432546a3801e00140698361053e0a8407881270e5e041c31881b9078e2924384848914950f460ad880d1012207440a882b0eb21284203867f057200b407386a30d4a1b3c388871309ea20441e888248907207440a835510450ac601580310ecd08c66cf8d9313f6361a02fc361056208c443c899300bd08c61b08231107a1d9c0b3802b1b1108c6250803101ce1a8c367805f148e059c15a823080bf00c46d68dbf0302017a158c36114b9038630b86210c46003c002828104fa09dc141830f062e0c1c07080d901a6115c2e8838906c2120c1584a5d90122054525824c89070e242a280a9024e016414f86450d250ac6007800501a61e4c3c78783001e001400583610f36297c10780a91396049c14f40e18c42188c007800500161514140827d04ee0a0c187830701c2120c1b0837505621e6c3c9878f0f0629742e8813714be083c4e5829f0542135c3214a5f94a615fc3a14a5d942e04da158c30f062e06ec158411f856e047a395c80910f21efc44180310e550ac607086230c42120c1ba83610c2e1514140827d04ee0c3c183869305620a7c2718bd114631744321470982b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d409b41d18a2e13b2019c03303a124c60fd81ba8e03146c5f646d9a276146430581368643088c839843b20a90a66156820f06421b6414c46e586b605fc398412181ea04821a4c2c1069111be372870108dd23f6259862a8e3b12bc38e4623860a0c440ed41b18c4611540d848fb885a11dc09b48f383fa2fd40c7419f835a067a472c27104a60c1411c48cf8e061d1a350c6a101b123360878487022920ae188831704711f565fb80d48f5f107421746d38956035211dc23b08610e8629386d2818b113c2164097818a010404b42db8cfe0b6c5854015826604c400a806b074200cc20046cd8a2a01fc2cc863a83ab43cc36681d48f5709fc0c7479f8a0e0b8c2f7867521f2183a3bec2e10a26050a3bbca451d551d0e46683e48e4f129c09b468788261284016826701664592021c0430166350a226c68712fa1132392c499065e4452363c56718a11b1616989c88d4f1744317468b8c3e04da2b1c5630b81189e16d81408c4b1744315449b84c20392134c49b04d1187614184b721f5186e34182dd0b2618d42888228889b105422645f5835e06cc711436788fa10c2140c311031d09f64c58e7c831b0b04048c2ed0215017e140827d04ee0a0c007805f06ce02440c685310a32147421886030c4e186c2fa87931486159c30e45f58c061894345802b0f1e1ec42fa87a68d171df43ba85f50ec1189618b8a3f014e0c64312817f02de3cf443985f310d1189651d8f2b1e823d3c11288868c3b180c2a283170f2622bc45188a900561d8c51f80a70732216c18c8595147605fc79c461b831a017c13b80910a3a180c13e82b18562185e2808d8a8563185c43a418d850209dc141818d0f260dcc52182b086e712cc09b42b184fa09dc0c6887500be003c002878d13b204da0c6c18d026d08b615883730e9d06361b3861d0c4a10da092d045044a405a08cc5450b490246048822d0b1a0d9a048c22d06ce017c007800504fa09dc141825b062e154c30d80910e8604942b380a90a021e4c43a88990f1a128405880d301ce04643538a350d8e059c0f7818c824b1d0c30d822d024a14063628d9c824b0c5c048828304ee09f41b3822d014e154c12d830f0f26227c454812501021eba15bc1f703de213a092c8751152216c0fb81230e4a1c9c5a4868b031a059c41b81b900ba00fc51a889d056e02cc28081248e8708b46c5471b90ca23f42ca89028e1b003c002800b126102461168d8b0c4a04dc116800b0a8a0c3c1838091011a051c28d829f07521934118409186ce09dc897809104ee0d9c897871b05060a042d78553045a017c13e825b061e0c5c205870d0ace1d0c43a885b00f635a46ac82251ab91d0e0fa879f02de1e3442f80b10942039c8b286a7007e1b1c0dc816503191c3638d85450b521c34436816f11511c6e44f816f10c91c3638d887510b6165c386471b8f3e05bc386859310e516be51b8792845b0d9c02f828104ee0a0c11681370b5e1ddc3c987a10e9e00bc3cd87430ace1eac3ea912f146e1c6a3eac00b0a8a0c5c18387d5011d1c6e2a2912f0b521c6c2cb807b1d011dde11681370b5e23cc1b3805f0a8a09dc141802b05621d8c3b787430c36159c3bb882b11ca16943be912f0b261c6c0b78f4c905700ac3b18775071217cc3be47438c4e0e1e1c38739890244ea116c8f306ce017c00780050a820a0413e82770506187425484b3095e18944ec913b224210b41168031134108b607087930f4608b41ad45af862e029c0058545050209dc141830f060e1d0c2d787390f2625244674739862e029c3a185af11ca0d9c0fb80a911e6017c007800b0a8a0a0413b825b061e0c1c0ad87af028e146c040829f075210c4326866105721ce441588fb122221ac48e8597068920ae196817f13651ce601f88af10b622b44e082e701661ce23d7c5af0016151418b8307119d0ae615682b9118d1d0e2988317014e23cc1b3805f050209dc14187af0c4e038441585eb0e86257401885c111b52576039800f000a002c1878317060e1e4c3d5820f0b7e272c2c887b112920a7c17190f50f0203c43f7c74b0d821a323d7c505062e029c03988f306ce017c14082770506096c18783070fde1e4c3d8867d05c625243c081570cce06ec3d78787057207bc4ae49a7a26e050a4a4c00f0016151428f81470a36020414f83a908621ea451b864d06591fbe30d8317014e23cc1b3805f050209dc0ad80311292159c52188e105c619f41b08505001e002c3f7809310be147c28d816f11aa10c451d47ef80e6003c002800b04b60c3c18b80810fde199c0dd814311be20f489b82b903de1b724a4c8a911ca244c1c485f3124523ce1b3805f04fa09dc14183170f1e284c018876110f2029c25981371056154c4798567111923ce282888110ea151418b83070b5e07dc20488f310b216a40b785971e9923ce03981dd010216443f185b705c2455c0a148e58016151418b83070a3e233e2d281dd012520ae259862712b60e1a3eac5a503b91e7e3b0888100162164047816f00f6356a3a1c7a10062233a38dc78b00561d7a389ce6721863a0a388d03f030e3f3a386cdb31bae08946f9436785020d9c13e880900be185a384c51f026d1b0e3ac881d00161f7404680791aad185e6c48d8d044a366a1b3c27d0502202413b880d00be1c341b38616897f092c7aa84691eb1) (ReplayFast.packedGroup 6 0xffa349c2ed0c89133e33784ce8cf3146c177810902a119c60b785971d01192602e870a8af70bac129411b9a9a046c6d244f5845a1632192c4f5064a1a4a2b1c7d70f9a1f1c3de87cb0b2e156484b454d80ee3a7a2a4c68b0b7d150e28b81368a7f12cc1c0453d9c9e39448578e4c89bb14647fe44d59ede3dd41eb8e5288e317cc23880b8883f00c420f86e31bb9126605e84a322be038a234c54d09ae04da207c1b31bf90e8e4958227044a382a1b7c57b0da100f6270803d07460f9c217853308610d061bd853c8657023436a808e86530bd426a432582fe061c76f42659ff2089c7ec40439d62010c75e4105820a3aec7b5843b1ef504160828eb5087e3d9a12ac18713e9090e79d8f2d044e3aa2082c43d08723aba05cc5f30cf102662988cb8808711a475a402f87ae078a008c15702b6270c4b6400d85361912003c00704160412003c789048612dc2598563000e0c3400889d9095e12a41948325078a24d4006806b04aa458402180b9005e192404c402f86560c941328729005e170c405881b0e62088c51c409984ee18a42e1802f10161d6c3c287b904ce0262132c02f10161d6c40787850f72097404cc02d013100be192832712ce00bc3378ddc805f00bc018875084ab001c006806b00220c9419380d922c2010c05c87cf10260cbc267802f0ed902e6003801101b221ec41f88170ed202e4015879c8487090c1638665026e14142b18325065620e488e83270702090c19483c5061a24d42a186310c7e16842e085bb0b5612140f28317041a164428e862d0bd60954132879911a5099629f854309ba0d0441f8549102e21843b488e311ae0ad4132815d081e1244373434189320dbc1a0840d08261db226ec4f909e223b21b7c325064e20bc3618856868319f433883410e961d5c0ae871684ab21ec442887f112a1f9424c840d09f20d02121c773026e1dcc12a85c30ac60ca419283c5065620e4419911d0f220c3419387290f2a090c37084dd06de133a26ec505064a150c3d2821717ae0a446f084dd1b451e961928327030e0db4410880b103633a467582230e49137626e864c8f2b158c1948325078a0cac3b9883910660c9c3d286e18dc2408212ac56306520c941e2832b0ee620e4419911d064e0e04008830d000e095431780d904ee1e543d2888510161b946ee48398ba21162419d11d0f22158c1938325061a24d43e7896710271f3c4098167110a0cbc43f481390920cbc42147cf90420cbc40d436f864a0c9c1b6836f1fc11e962b187730f4a04dc18687910b4220cc3e78641002200344c647cf86560ca440984ef0f9d20ce2a1864d0a32145c2d686030c5a0c5c2df481386560c941938329136a0da438747cf9116230410788a68f4b158c3c88729864a0c9c39447918ac60c9c1928773070222d42e08207040220fc0cd88608f1308342e047738ac600441868007095e12dc25989d90c921e443b988d30f3a22d405b825711ee226a3b9c7910c920c342b18011000e276425b84af223a095c2e08773040e08043cc87a502ce20e43c48833016e05bc75547a590261e1440780b711ed1dce192832712ce133c3b987848f330c9419388490d8620823c8d11d0ac612dc1868791096621ec1928327101600c42678791101600c419283270cde365a3cac325064e1e343d2857f0ee61e5410787988f4b0cac19288d3146e205a3b9c325064e15fc0188813041e203a324c6150c91010e3e788d30f4a23a444288210ee600c402146b1844608ac7af45638ac60c36166830c8ac7158c117800f000a276435846d187da16aa358c13700be18b44e3851d0d611b3642c82e50d991b0e0b38966845f08bc2b146a3800a150489080310dca2342117c22f0d461ac630182410b811a8e25481370a3a271a295c0b3016a220a1a1c6a30d850a0e1058190845f27cc02f800f050614ac1a1862d0c521b1c4eb848f0b86095c4e38465045e1e9c3c787930f621e1c3c585f3056a079c35883451962338c1118c448d6316442dd422f84ae0d8c4f9815b045e228442389051106243c43382b503ce28ec0e78344845f056c12b836313e61ac448c884b1146221c43482b504c202dc0f389450eee1b4411746b193e6056c12b8a3b148e20dc42d8875115e0ad40f382e704ce02dc33e86b0948f294405b817510b1290612b88e111a221e444c879b11aa02dc2f98ebc938f15142d585ba92cf107c267836f06d63faa20fcdab1fca060c7e240b982ce35c405c89c7016e259a05cc0b9083d13d66be84f51ae125ce6a28d4d0302351a392c40d09f21c924a2c67d05ce2f1a114c67d045124be24c84a112e514ae2e8852a850712dc141862c8dcf19f4173850d0dcd1c462e787111b89173e0bf81811bd515de4a28031005e24ba2b1c5630622199c2bb85cf21ee16ea2b1c5770ac643dc2df4a3d9dde3bd421c8ee894730cbc77e83631aee0db477d4a378e6227d40c0835a919f3b2c78382251ddd19e6171867888e3233c238492b9c5624ac71d45778b820c4433242dd8cfa0b742bb89ae946b00c40734a3185d219d223ec47d026d280e1b488149383146428d80929343112c21742a7824e0a9a2a6c431093b11ec09b409783e2025a04ac49d012914f61b183610a9a196201bd0d9078600dc29e83a492fb135c1b3495d87e604da2bcc57905f616b410089529293)) (q (ReplayFast.packedGroup 6 0x19be89d8a3b097e3dbc79e8f61101629421c2c233045a0e1419b8ddc870b08cc1c2866f141122162a2851b0c991ace50886b30f4521fe02f85fb04ae017c43dc5ff10c31d6c4b44857808a387241fc5bd107d215612188538d623ab2424c88710ea210e25f8a3a907f15142d483630bfe1d6c371880e90731514322839d0c8519e62a2864505de19e23d0c54500160e944ab85f510721e542958f050dde38423cac7950f4120e66a78fce8b9f1c442e78fcf03063ffa33cc00b0a8a191432181090cf21bac047883386220772417c30512b11d760d78e28808b01143ae88409043151407f80fd0c99206e84c80252085205e47088db0b2a217a409c855109e1654418476985e62f2a3adc7690eb62452407d07f200a4274787880b8446264a3f2c7110fc91fee2a0856f0bf620a43bd87691f051f961c28ffe8ed31da448c85ef11451f5e179863c8eab0bd43aa47cf8f9e247c2ac88dc8f9f155c2ad88da893309bc24c45cf9b66173c6e247c98ade064a3cac7a70f361e543c3459b801e0014005859a891b00ac246476b8f7620d405987868ebb01143ae87ba808b0114020876a808b1d4c02287c88f9b06bc50047cb8ec6083c3b247bd9b861ee60128de28c97151407f864a8ed71d743b54799871a21323aec991008e1d722c1c5830dcf1b9c3cc47a58eba00b43c345f58f761f342fa479d9046200c40e87951029192e07e864a8f33213c2c088528eeb1dd43ae876f0ece1e561aa85f4830b06143084331899a1d6216bc7c1066222b214cc2d705311e4614881a28f1309244c1444d82fe11323c2c9e509e642b2198c3310a0627fa3aac1fd03b9163e2c78e4880f301e43f0807b0ea901e603f80790ebd1dce7a68f3902fe36621a1c3430f050a0e02f85690505061e7e9818720851cfe0d789668e773d440e68e528ac7158c3db4737837a20da38dc1ff03b51c1e25b85ff12d10dae1b588148df728ec25f89688deb3d7c1258f8a8da308240c7463f9efa092c7ac458f839e39422c6c00b03ba077c0ff808c899b1634266817f07c113362c68f2b03063cda248c5410bca001489084910e62259c4684491864a15042f280052242124443c82550f1912462a085e514be1b441118883111e10fc21d855b213d0dfe1bf8183030e399a220c1cd03a640fa1bfce7302fe39fa191c37f064639da1bfc1cd03a6405a191c1cf1d19086e2a082cb046e2c0411c41239e2e092c79340c5821e0a7a021c54502461c6c39d80431232095c45185ef122a0314443830d12e21912062c2571146092c795800f0a8a083c45e8223044a1ddc7a780c51e92086c59d864284373cac00585450c9e18fc02481af1e8e0dfc2c7421190e617b443740bf919217b446240438e761c6c10d8a2d0246095c3b4875b00861bd42f9821104321dcc2e180bf0c7e174445288a10922106427883230df6110405880b706361e4a191c6310e0e012426640bf84ae1da43ad86f50be6084410c87730b860ba402f8a2d0a82151431886430bce22b43a884af017e1cdc075866d0f261f04198873f06451cde00780c50f0902fe14386bb0d821cdc3a583310cee1f0405f85910daa22a418485bc8f0b0ba44ef8a3a842317cc14382108deb095c3b4875b00be003c2a288af04961bd44498689061a1754321842d0ea228ea37acf2b00be003c00285450432088c11287771e9e03144ec8a3b0c5a18743a886f501b220e432140438e36048c12b87690eb61cec2a28645061a010c45788c9041e224a021c71b0246095c3b4875b0a8a19343a88645061a003c2f987730ba210b430e8257114221d400780050f26036405b80428ee7017c12b800f000a150431588fd13b212bc890842d020a22823abc75704460894781475792723b1a39dc73b0ead1db601290128eaf1d5c38d812304ae3d541b1913b0ed21d6c1b983e700923d5a3b4c5ed0be222ba3adc9290be622aa3abc71b02461cec48c800f000a151412b88a30bde3d5448a836322761d4402f84b30d8e0dcc32186250632244c1f9830d120a077c87d888710d21e9c06c8595016e3ae23a8c36309662492394c2790d111c6e09189688e2f0d8c25a89248c4f095c44b423f847e10c216ec2c1046d086e09188010fee095c3f381f78be625a2091c5fb00be180c091817b860a0942091c5fb00be180c37485fb0e2e05ec091854511de19320bdc6150ccd048e2fd805f0c06151409186e90c99048e2fd8717061a180c2f5800f000a002c2a286310c7e1ca416a830905e216b4049817b0fd61fdc40087f30fc61f8428686750b321d2439081230fba07a416e8c1f039a332a091c05f0322154c2b481230ff505ee02f818f145a055c2a285ad061a05ec4648903112620b443981e900fe07dc4d389ae83ef304460a8c2102ce32620bdc1570cfa28c43a587410d821d440fb807f0b32189c73a8e811d1a21dc408821d02f6086c36e41f790b2201438d81f703de21b44f988308c4f01fc2cc862705223a323a8c8b91102207443281e9135d1ca62fd805f04a2180a38dc85d135e201238bc5fb00be180c2a286450dd30bac12846d5820e1b52373c5850b0e2482370c6e110c51b8e38d8d230b32165c49146e19062161c43846d5858a0a7a07bca0d01ee03cc3fc46838d061a0448f46d192ce1b440c3817f20411b462678ddc8d87002c2a284030dd2) (ReplayFast.packedGroup 6 0x3e1c0078005110a1d6c257830d01aa180c442875b109212bc3598eb884c7010c00683e9029e151439e864d060a191409b8547001e13a489884470ccd047e44f885b0b3222ba019c545008600341f4873d0c9a053409b8547001e182c2af9130801b010c410800d07d204dc43f8043001e00142a08569006612cc25680d50de217942fd899d0eb6226a019c569001a00cc1f4813710fe010c1b1811f086612bc2fd845f133a020c4fb84b907f60d1c13187b50ff60eac881830b070912e6021803306c6117c044887f001a151413185a6823f21fc1b1804308be05141288603001a21fc2b489f707d204dc25c8541023e18a41318572823f003443f8569000a00cc021836308be020c4fb814500e6003c06a86f107d204dc25c80f10a82187c2f38331037a0b4401f8a410216104c0f2809b0d2e1a6487786a50aee1acc192811f0f6d15de3c788830f7e202450986aa8ad300341f4813710fe12dc4178251045f1d6c383400d8af21b5c07883e9026e21fc00780050a8200341b1860b06fa0de425a84b301aa064c0eb85e50d5e1acc1928105103d075e2a08568801b15e41f4813710fe150400684b5096612b411781d70ad3013c11b865d0bbd075e43f804308be051412886d70a8217940eb400d90fe010c2bc845f028a09443018675045e002c00285790066010c22f808300ce1b5c1f4813710fe003c2a0899d001a12bc8908577022a0a6c11b80970796011204bc0050016019c2b48e1d012e212435987771c1d15de002854107d204dc01980430af2117c041800d095e4484005806709ca0f1c0228576812f1f0441b889911421d8c20980b509fa00b404b45779c36009470c445f80660fa4007800b07fa1394466400d808621fc4ce875b0cea0fa409b84b9045e15e401986d7000a002c033800d046e387479e8f6113de3af216bc77f0f0e01043a7400d801e00142a0800b0536003408a845f22460d32117c57900661b5c07883e9026e21fc021800f000a002c31880d301aa12bc22a85fb04721a244ce830505560b3408a815309ca020c04480670aee448c16b8587008a08ba33ac3e9026e21fc02184b70bf6267444287068beb172475d45799042010a2b4c7a70f2608be37a8a3a82b305740ad874e806700142a083e9026e056425984af224212dc021822f028a21fc128872f22761b5c007800b0a8a2084301834701aa0c34019831105a219741638629078a01bc2bc85690b4a077437187a08af344ec002800b00de1e5400780d50f3a02a413586a3008a1e34395403387d204dc43f810b067e0c3425784b3096e199c30f8032867f002c10281fb011d00ce0c98005001e035489d80330f3a1e5446085f4801b151432e800c82b3010c117814510fe09442ff85450eb6056413185a513c61b8c7c342638a8a27cc103823d0c890566021822f028a21fc128875b10420fa409b848f0c620cfc48a88a30fa2246447c884b0d02098c0ac82e30a220aec33a87470e9a44645e1860f03e6154c4e38912867f010c410822f028a21fc128872f0dae03c41f48137000a002c19f83c90066019c11e80810af10cfe2ff848f067e44ec37d433f9156227c45787c1106e22743408511080a0cfa37ac4bf1c39161e48b884b0b0e23aa229c1e713b90b5e05888ad106e0b5c2c385c5113a228422983c48af315e433cc89710b6066c41b4579a27617fc37d457790de23140cd885083af17fc37a888b1129044e005854503ae044a2b1c2d30ccd08be1f481370086151c0078005104215dc30185fb0c2a15e425b8619096612bc06a804f0ac608bc33186788ac7064c002800f01aa077c89d86e30ac614ac1928ee1114e3902295c6b30a561e3a2bbc7750086208439786d707d204dc43f8545133a054c243830506120bd432287070aee203c2ed8238901f0fa409b84ad095e15142d6804310420014894883e8aef04dc00780050a82035411b857709661dc62f2889a8aef001400780d50a8a16b489d81370a82002c89084b9101e290437189f3050615241e280a70ee201bc0228d53039e15da3bac04310421cbc36b83e910fe15142f58775021219144ce8137110a17ac89d800f000a15143ad8153061a12bc4ec830905ea21242d686b311a61b8c75c48d3826e12bc35980050a8212cc890830d001e276400589f3078a029c03780451c0d22162f584b70ed21d6a3bac00f001623321f4c87f0086003c00285410016151429885210a36221489d83a90862190c17782c7053e03f4896814703ca094430189690eb618ac18685d11092036c18d86b307d21b1c10689f32242290403383c50bea1dd43ca80450d0d0fa62a285a503be1b8c1f48ee08c4308b43ac86210f050956018896704aa1e3a2bfc57f01c220523b8c35b1176211c0cd886680571e8c40f802b0ee11abe002800f01b2223c3c78809106a220c3df86e505761aba460c52b064922d6786907d0446400a2b5c2330ad6207c48588671212155c4fa8fcd039a39ca2b5c73106b627d42b58181114f073440246918a8215d43c18809102a1dec3ac802d0d21226e2ff889b0f5a1e3c3d185c90d663aea44dc89b115621d445085c9016e3c4244dcf5114a20e2429587be912b245448288870b92284475d488b8df622ac43a88a10b9202dc75d46f58bfe1e9c3d6878f0f461e4c51d85c90de9202e7b783891325))) (q (q (ReplayFast.packedGroup 6 0x2c04681df0b9e0fa41bf83291ab206046ad45978a8a190c36a86448b0f3a2c73982251d4115a62b4830a8807100c2bcc479026d15a6119800b01160fa42728805104e165c40e454d8a720f1a272c7cf0651137600685450a2e190a24fc00d0a8a09b4321449980f21fcc3b7807710c9121e350813488bf1fa43b2807710b90fa603c81d310c90ef675186371ce90ca61bf8d64861715042b9830b0f9e1c447ff430b8a8215cc005808b0fba1d64402877b0a990106006851f026e01041de830b001a12a419484e30a3e0cf62fe85cc8653003419e842680830cf40068427000a003428f8041067a028c0ce85410cb20ef4005854509ca03fc20088390652169c4f983c500dd0ef619e800d0a8a193428f8486870b0c3c333433d8082020c2a280810b5a003419e84a70a3e00142a0853909520c2c1168347841a16f2116c5fd0a8a16b41b085410ade1b8c116433d8e12003216bc0d305930e6c75c422d83261f94416880d10521dec2f7881a8083003428f804102f312ac09b41558bfa122a020c54502f2010422f830d02a901061c28179040e064c310804105960864185822d060e0c2411b85fd0b820b24406877b128d0b261e887cf00c108b6020800d0a3e20840a742078a8226544cf40619b62018433d8d4d024e36920d9c1930f062034414877b04de14ac6e1417980822084020817905a6003428f800f116204cc299852682f301042a2864b0c8a0bbc131865680830e14002830b001a147c2a0800b008200fc0338179045a0b242f381b3040e06ec2e08137061e12a44fb857483670e6c002800f01a606d40f2820303650b26299800c845b05e400580050082019c01f83850616003428f89f305a206ec0f282030a6606ce2a08573000a003c069839b064a1e0c4068827102a1d64497826108222bb20bcc00b000a01040338385001e05e4327830d0592440c1f4811082f30d1c1164151801e00142a0815082ab1ae4322415181aa177c0274041801a147c007800502f201040aa8151009d05560bc8041070a00140aa830b001e150416b830d0bb606cc2ba80d50222170216bc179008208b635c83bc836b15040d0856f013e064c14241a18a82017c25489e90c5d046e28f85328083003428f8533000a003c069804107361f3204fc541012e15d41928690808306f40208179070a0014185800d0a3e003c41b883d0f761e9404f81550236054629987d48237200c41e8541009e054405a88470baa15d4428855b023505466b78d750cf635c204fc00f000a034c3b588351aea083c0d0404182f20e14185800d0a3e1e4c16b879b0e9e104c3bf8159008205440aa8783045a097c04f4155801e001413c8097031e20ac08885d50fa905463a7877f008207c40d2879b082600140ac800f01a61e3c0da822d0f060cf40c78307061e017c0a886eb0f5a01cc3cb868101361a3c0aa433d862207f4375870c85af06f43c3417982f20a6400642bb907a20d43d2878c8533147c0dfc4a9026d027e5de809e836b14dc6a282231a8505e61c280050616003c0da81790576025c0c9820b061e09e42a981bf01a60b5c14c88dd0f3622643e3876710f2010405985770932383214cc30b070a06d40bc82bb012e09e40c9855304160c3c0df82d705321eb43bc87d909ba223c0f8868685330c2c1c280050c6203c40da81790576025c12d82790326154c105830f037e0b5c19e800f01a60564340849f0ad215e43a7878f03e20a643cb81090f521e7c3d84579805a1d4c3b080b30aee126470681ad1d8115de70781ad1d8512661258498867b1e4c3b187c110ea02cc19e45698a8e14dc24f868102b214ac3a7877f0826027a2a3cda7035a351a29bcda9035a3522295c24b127d0b5e002800f01a6214441e876b106a1e1c3d28d711aea089439142bb82b220a440688150f061d643db868104de00b4209809f037a200a04fc2bb03e2010404f8d470f1235220bcc3850a8205e4116857512e60b5c26e855b0f8e1d9c02081bd107913763bc87d9008206f442844b99156156c44c42d7870a15040bc8575045a25cc1858db1035a1cdc1c2854102f215d411681731b8506d61c2830b036715042b78193037a06cc40a878310061d643bd87b7005a01046a641b3837a15042b7822d056e0f444b982d70f9e370c0d98851107a213c41b8411049606d40d98c9880ab06f4701875d00aa38da22fc30d068d0fa62ed80d487371acc29587be81d303240744385801a147c393430b801a147c393800d0516095c41082f304a209d400282712252147c13985f9026e010e2a08575094a11e423b85e5002b12440198808801b0c2c00a800d07d2010c2a2814d0e7a0e141f8894c870b1514300814e861700341f481370086003c2a2842d088e053c39e83051285030e3ab906101863f52131c00f000a0a7c16282c101a5095632d83d0812f15040c78193041615ba034c031005a202436887608067064c02780050a8244843c6857f0eae00cc4688255103d00ce39886e513ea0db440a401580860fa409b800d0e7a1514322814f060a0c24179864d0066003c1318537061626ac26e80970c0601a4417801480d3001400580690372215a04bc603001e001400588850eb612cc257830d01b204c41cd81b9008a025a185c14f05e6180c17a8309029a04dc005854506560e9436285bd0dc6) (ReplayFast.packedGroup 6 0x391c0d5817d0016024c86183228357002c02080931c8e00a441887e110ca216c0e0886f0f16144c34081ab069d0abe143800b0082024c0d982af0376068a157c20500be06cc0058041012600a412f88310fc2219442d81c110de059415a85130d0209fc1a7878a84bf0c8c112817c84bb002c02080930052216444087e310ea20d444781bb02ae0b8428981e70d0226e489b81ab0db908160d9802301e2002c020809300521a2411e8209041a081412e817d03760894446888110ea19c440441bb837639d20bec17d1d45097641887e110ca216c42c880510da055c170851304ba0ad4517913702810816734832302ca21620d9c0230e5e002c0208093001a06cc0d283610e4e07e626e8467059106ce02081fb0932008c0058093001e06cc143820f021a080c027882b024e02920d9c1b303450706014883103e6198c43641b3808207ec011872f005218c40e982df036607043f987df03ce07e43ee816f04be332c8198fcf07b606ac114880083f300a402087df093218c4104823d04b6017c13f82790ffa1e04101868102b60ad436e874103f220020e0c04103f612640058093005201fc42280a703a61264104882b103a080c0b781671f9d06ce0e087e8804701040d98023068e12620e0c07f1171008e0058041012600a4102802300160104049802903820cf426c88310fc2219442d8513055d031e16580c6855f0b840ab82af0522396472b8c0d028209140d3919489b30a440e78e58893f05bc0b5433d90ba073c38942059cd20c8c0d7883083670814005804101261b8c0d9420580460b24020800d0a821264393833d040a017c254862f05ee15cc104810a840b0104006802900460b243938205089b15043e442058a8215bc0fd8687040a080c0cc83cf13110cf60118545067a11061668644867b003401182c900821c9c0fd8029040606fc18783110a8215bc0c8868704090b2600685450a2e1932102c44110ba05941078fda80470104014800d00460814164833d0dc50ef62c3860110b10cf60058093000a0cf403789a9093201147008e051bfa18dc6fd433d801e00141628657053e0c1c3448137094a137a102c2050593119c26e4205840a00340028541026e1294253912107890816006800f0016151410240238016003400785450046081618983a909b201742a141b39cc60ef4746405d89520cf2011c1b300ba0d8400580410126003400780050a8206940e084990046137409b854d094a12ac02d84a902a20b5a011c00b01260d840d281c100460b1c14f83070d120814101402380463fb2102c2250046426a101c859110201fc3f141c1877a398a0d9c00b0082024c0d98667001601040498545074a06cc14f83070d120014006800f09ba190c0e080530cae05e406c41b3805200140058311058a01bc02a80a50089014e007800501b6014c164405d80ba0b1c24f40778cce190a02ec667093d00a60068545037a01dc02e80590052129c0d941fb8fce227c03f885a83871ddc75641b3826e145c364864c834b178c1918864805300a44fb844d036500a60068541005215cc2ba89f30952176a014c0290d2a01dc01487c5034a15141cc8077040a17020d2c1c303bd00a603b82050052029a0ccc1d30b9e207403f87dc805306f403b805900ba0104006800f000a150400580930a3a04dc25284a90956035401486290aea0694192819907350696002800f01aa15041a687b7103e1e0c40a8819016a0cbc77e8d77034a0db41fb8efa834b3b5c0e78efe80530164002800f01aa01742a0834d034a28cc431885f10ce1e2c19780b5005235da0d9c541032627dc02f856e80f3073c6ad40778082002c03c81c50116003403b84a70956150425486290aea18840d981fb126a1a1a0fdc1cd1ac906ce00680770956129c31486210a8212a42ba8dc30d0e003403b84a70a8212a43148575126901e60068077094e12ac25480410a82002c0d981fb0c5201e42ba86210cb6370a0fdc541040615d431081fb1b85080e2a082028367003403b84a7095615042548041036619d4101c2030d2f064c2de856e8ceb07ec33a8695905e278a0fdc5410aea156c0fd85bf0d0f1f3c3bd41b3801a01dc25384a90082002c31480790366196e32d855b0f9e168c04681c28367003403b84ab094e18a43108541095215d4020800b0cea06cc04683f70f7106ce0fd800d00ee129c25586290c42150425485751baa123c0e189530b4613340d946758a8215d4310800b011600846b24079801a01dc2538541095218a42ba804100160f3404681c3100a01e42ad8328838715140e1869313e616922adc85f10de156c402465b903a20142d1877a8c53129c2548541032627dc2b7844d861e27aa03bc5db13e60b4403b893104a715142d341bb839e399a0bec1cf1d0501de00685db13e6150403b817d033a0b44314857282fb01dc2a985db05a227cc020800b011a077c24c86e31cea3a04746882f0376440c18b820302fa094c752824b0ec622a4226880c80ef176c16880770c53080c0dd40778c5201dc02083e90c97286c00646298bb627cc020800b0a8a20bc20a81c30b4d105604683f9026d07e60d486730ffa17bc3f340778bb60b444f981bd007e1d644988827082a07e402087dd0c62201403b809b0d2a1d046a881a91059180673f81cf1d3d176e26e813687d3)) (q (ReplayFast.packedGroup 6 0x9ec02080230022096c2c880290c621f7c3ee88010fce1e040f782e302b608a415e83cf0ffd06860d081410d1a0b8445741a18d7a1b04352874b035224a43d884a301c505ee02280878fe223d43f781a8802b07e400a4045810e01140a086bf0d821be43a586771206279448e40878fe61fe427989e5071a134437b404582ae0bfc17482e1120624a448e88af080a1e1413a84a30f6100560068727002900ae2e58a0e802b003400780050a8200540228311062e00ac106866709ba04dc29c84a50956021c35086210f1a05f2015c045062e0c4400a8011001a003c00285410a8a031409b8539094a12ac04386a102fa12a4002800f062e1a843c68545001a004406285410ae617f434384890b9a0fdc4fa856b0e6207fc01540c58a3a1692043c00d001e001425284ab03561a845e88130808b003402284ab010e040c09b4087802a011400684ab143a021c183805f0bfa122c24485170122285c06486fc81230104006800f0016145c0624087802200342a2813702161474164807785da16b2022c0150022003400780050a8a01dc02286a1094a04dc28e82c9020602442d64045802a01dc00680450216040c09b80870355040e26e82c7059101de02f8284808b0054008800d0a8a0c140818045094a11742118076820715142d281a104661a1c2d387c50bfa06d4310869104aa251c43a4045860a005400680450bfa12a4069c1370cce1372022c011060e0c1402080150b220034318871f008a04c414e8bd105920bdc2d185cc802b00442c88041001a003c00285410a8a18c412785750206034c182830705d60b24326817b08361774022813117a20052069c00d001e00140e0869b01b2003425281c1001e00144dd80d30ac6165a0e0c00d0382129422e847d04ad070600685dd020615041278575038220244148783103e02dc2e48ee3004a3c0a0e0c00d0bba040c192849107362f4445885968207287423c8256808b00142a091210aea0e6c1928a0b101220543ee882d2236207c3db86ff13ea0dc449781570a2a06a427e90d6802300a4006800f000a15042a28011049e008c0228307062e09cc13a81c109ba165c321813701a6106c253839b0aea0c942df810283830e1402241b39102166442c40c5818a0b22022c011048200442a2804502160bac4a1417b826e14cc25586a082f314540a1404582f60042011c545105609c41a4844104710046014800d001e001400580230a3a06cc022806b00de04dc25284ab002210043da81790a4e20ac0534179826222c4182859680230014014800b03660114037801101430c14043c2d30b2d0046022800d004614740028029001606cc035813709560284037854502f2042c008804f024e098c2ce401180460014014800b036601140358133001e0104006851d026e12ac25484a500de06742a0834d08c6149c142813103261ed45e8855304be00440be80870e6207041158320838300142a0834d06b61cc451e88cf055e291411287e71132108462085090e49021e42388670fea22843d1890b121e0ad40f382e10bde1a04043417d820a220a0bcc045001a008c28e80050052002c0d9806b026e12ac0508133001e0104252806f060e1a84098823d05ed04ce04281de808b0704022882b02f901160068029004606cc09981c1008a00140ce8541069a0104007800b0a8a034c06d84ab08b2108c2b2864d05da20cc14f40458b6600140ce8541069a1474027804508c205e41cd4045809e01147078e0b074627f2157c04f10fa17d4478425d83a6073c6ff41c182660034011851d033a07040d58136838304cc0d9800d004614740148041001e001400589d1008a022c0e087ab031e09e406981370d86100418e84790f6a0e6c70a8e0d1c1e434470441c1804600340ce851d062e06fc04b41338366008c020800b038227440ee808b02660abc0c74133801a147418781330f6a10020eec1fd031e0c1c0ee4205839a3f3a0e0c00d004614740df8005001e0034011820504ba06cc0ce8029008215040058575055e05f404581c105960b4c37085bd0d0e0c2c0e983bc838306cc00680230a3a010409987b5038105f62a2817d03b90abe18483110537199c2cb425f8a3a04dc23c83fa84bb147409b80a9094a12ac1888486840b06cc00680230a3a01041838317061e077409987b501520706005808b080106ce0068023033a00142a0865907960704007800d0046147409b84ab095212940ce80050a82016c0d986a103ae025c310857500861e3443a8437101106ce020800b060e0c5c36d81b283830034011819d0a3a04dc0d580050a8219641e5800d0a3a04dc254819d005200142a0800b00ce082434b41b3801a147420083970ac106ae25284ab000a003c06a804f073612a42a0857500860c940e1880c804701042a280230b1a05f618286670d25008e01480410016024c01180f1036605f40d588310fc2219442d875f05c2144c20581f10137050435f868f013606b472341ab8366010400580930b1d05f60d980230e5e002c020809300520034007817d022e043416484bb0e4e0d840d281c1035606ea0e0c72710b62174107885910560b2c11c8279132a017c40285bf09c906ae393836104be06ac24f89cf072a39ea0d5c8370336225a0bec00b0082024c01181b301e20a1c14d820504b6017c157825d12ea) (ReplayFast.packedGroup 6 0x11e412b802909521504253857512be00142558531002212942f282190a72003c00585bb0b821d0c1068111078a18840e0806b0a6e151c030850109722032022c00d002a12a42a084a70aea009c020800f0016011412985c1041a022c8888313048217f42444045801a00542548541094e15d425580110052123c2e185bb0d0e0114401881510521e0c41381e704de10446a88184808b0054298800d0952129c2a08575005216ec00285390fca204c00680150952129c00285310a8215d429c873f001a005425388db0b2a2382013c011001a00542548541094a177c32e85e5005214c425380050a7201042a28361004e0114039805300ee15d433180870b520662043c5410aea20c442f873f100901de029800d008200a400a80110952150425285e50bbe197401384a70a8a09e410481910ade16b43824053801a00540208029002212a42a084a50bca177c32e8027008a01cc2c44045801a01040148015002214c42548541094a17942ef865d004e129c1b080050a72003c00585450c6201142b78575132a082c3828237021616440e085ad038a11440c681d900ba1934051831309c6016c02987911cee042c0ec81c50f22009474340539cb6397c1d98086808b086400285410a720d840058193008a024c2d0868703260d840298803107a05b44b34053835e3cda022c1930cc6011434381af1ce5009e25383610a6200142a08539095612a4005808d040e064c3108027093201140d78d58804f129c254820703260864002800f0b4244bc34382371baa01840e04015802a192c03b8073008204dc16486630122126200ac64b00ee01cc013801500520104006800b0a8a18c409b851709ba03141dd81df100a20c43f0886510da12643718873056e10240d487490e4216dc2c285530aae218c43789c500be1a9c186805280ef003450d8027005201040058077013604dc164810301260bb42c6410383be20c437181af1ce9026e09b8077004e00a4020800b0a0a0b240818bef0b7a20c43f0809310ca21cc18481e5041a0ba414f875f01e2102c04d407780820034005854502f60bec09b8543059201dc06983bb05da2714100841503b505ee00580410356024c0ec81130b22003431881370a0a145c1648103053e042c078805f02f506ae0068545026e0b2406280d301230bb41ec4055835e103a022c803107a0ca41bf84ce804f15140e2864b0b5a002c02081c50c96024c0228029001a15140dd81370a2e13741dd81ab004e1b8c74b81af108a1e6442040278022040c01480050a82002c2de83090d5a024402a8027026906ae327800b0082071404983ab13e206ea022c1c5001a1514022813701a714742d6404583a600a4006800b0a8a073409b851d0a2e0eec81981ab090201244b44015808200340058015008a071409b851d0592024c14380d30caa12620d5c0a1039a40cc81681af07ae2112069cb65037502860e9820480ab07140dd805504ba06dc42083b9077e3a4202ace970dde0152022c041008a1f840148831002a003431881370a0a1474432887305d21c1443686e303e6102433b87490e4216dc2a98192808b077400ac00d14361644020800d0016151431885ad0b4a07f414181370a0a145c164810300ee07fc176829f021601cc20a80f1008a274402d80868023005400880a103de01dc09b40a181420054069409f906a1e1c05b8846808f055c0ad8780802b011c058804f001a1294255839b01420054183829a802b003425384a9012e0052023c0470142034c333800d095612940238015001e15143218645020e19b439483a0805700ac50785c5111d011e0d58015036a0bb438a81b5001a01040148011002a06ac39481f9045201dc09b84a7000a150429c804705da1c6c04284a9013e002c02e8565053e0c3c0c741b5801a01040088015035601dc09b84a9001615142d681b507ee08cc183830f04e60a7c2fe8565091108ce008800d002a06ac0fc822900ee04dc25384a9013e063a0dac005005200540068011035601dc09b84a7045207e439485410a72011c2a286630b4d011e25384a9094a001400580670576025c13985fd0796011c0da88e6845307e400a89db001907fe1768a2080ef00342a2851d020601dc04841f9835600340fc841b0a8a130a0fcc00f000a035406d827b0d11070625286d283570034007800503de12ac0d584a501a906ae00681ef094e12ac25485450c9a1914007800b0082043416480150052106c04f81f903fe06ac11481c109d108a6006800f00160c4c1cb805c83ff18f4182866683f300342548015132e17f20f7c2c9026d070600780050a8200042548477078a06ae12b804f000a002c03781b5035622ea0dac005001601bc02782af008e21442fa8834808f095c02785770eee21d43e08047074506ae42388831142083c2bb41a1885e173204fc04f062e0824105809e804719fc3408926802b0054011854504720b34344864480470054006827b0082008c008805f0bfa096c02780b10b2218c40d0852503561f743fe88010fce1e042f7851105c619cc3f98747033a1a9451a87ec8357144c28a8903105a22bc0ce8995086d068600a800d00220c1c4158545034201cc0ed85a70b5a06744ca85c0834318c40088591002a008c02780b104b6017c13d81ab061e0c1c2a281a101e20a7c2ce41ab802a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c00585450f5e10c200fc285001a03b4007801f015a3d5c059818d0c8e0a744fd8fa8853b003c21784a50632257413bc32303be21cc435863910b906361428f570566007c0598277033a236400680ed117e06341e680050a8214e409b81ef094a241c197838e84ef02b400680ed003e02cc45f8233031a3d5c15d829d03ae014c0c081931049063600f80b31eae02b4142800d01da003c28e8431056622fc11983f507e60c8c0ef886a8167003435b40ad84ee007c007800d0166191c28e84ed015902ce00684ef016602b601282ba803f003400f84ef01660aec01280ac8167003427780ed1f5602cc0c688be815b0a1400680ed056622fc119913b08c62c947ac401f815a0a1400680ed001e007c21782a71eae0ad445f84cb1f522854013836085770a1400680ed13f63e6215ac00f085e10cc006842504650a9e00f8285001a03b40db89fb04ef009480841b7804a3e62059c285052e3eaa00fc417015a0a1400680ed097613b428d8517142a285c219801f1f56416414b88b9016622f200fc433015a0a1400680ed003e246445e82330c6a14ec48b805302c226042e880e592d2095c3ad4053850a0a5c7d7401f850a10cc28280ad003e0034076800f000a002c07285eb0bf6017c0db80530a7e065414d867f04ee1fac459815706aa124c23687030d0a0e4a14dc00d01da231c46f8355046506de14280ad001a03b44c08161032a0a6c0db88c6853700340768285032a02b4059865120c109de00681b7816608ca0cac8b9120618d44804161801a197a072c433050a0034076896901ca22e448186350be617b4480889f11fe09dc03040e5815a02cc66a8cd707260cd41d683b1036d02ce1aa8334815b007c142800d01da15140f78fa7209e22e44fd84ef09da145c2988a15117a41341ea835520a622cc2d283810ace02fc2fd8968803f00340078541003e3f5c15384ef09da145c05689a50569007e0b08285001a03b415d84ef05660a7445f80b32276007c11940b3850a0acc00680ed117e02cc0ca829b11120af4006866105a2039416d429b801a03b445f81e1057908d600285410e4e44820cac00d01da22fc1428457032a247431a891b063e213414d8889046a199214dc5410432059c2f2856d104902ce14282b305360b2444480b30fa604c4188830f059e063c16dc84d02ce2092059c0b30ca61ea2164c00d01da22fc14282c9120e247431a891b11620c343e98999016a1ea2164c00d0c0e0af648d863512390aee00780050a8202b4000844b056b0a1400680ed056a0a5c78c42af856e0a1414b82af02010ade00689cc856b013c42a887682c30a1400680ed001e15046d08dd113f60a5c27784ed0a2e02b44d2878d02c10ace26284cb1f590abe1158fb0854f0a1400680ed001e15047d58297117e063405689a11dda013c836822b10ed0a7e027800d01da08cc0618876853b0a1400680ed1f1e27ec7eb429b850a003407689fb1d7d0a662a285ad02d90a160068f6284fb17ec4a5860284cb37046f481811b5d01be47d84d3085d005e00b806e84c7074c0e78e7a84bb16440e7827c84ab262c74d423f893a08fc234864706bd094e09b84a913a908f60408bec83e711140f9423384660a4414b906484673ea41498fbe8453112c21542058e4e0d820ffc4810af107e6136912083af075c1b141839e86363c0c18f6883e7134c09b41f188f625220f7c29705263e9a0f3c22b04c9076e6ae81cd1b75075e1be813680533bac01441d59ea612f47a34189989e2582073c4a322321a9405e818901cd03a625880e8837712ac2a14013900e201400941418a2605020dbc50b06aa124c23741b58942125c52a40398072024a01ac035130906c61f7813683570de42a741a98482254a0d2c1a51c9200746ab41a5804219aa0ccc427029a148489d418d831a41d42659066831b131c264906e830b0b9c0ea417b82ae0b6a0bcc2b30c3505b61ff81a4807b02bc01e41218a1a11c2081ca570d9d0396187828081a3104c068402b886600aa055c4f70241026e24b80e481330ba40bc409581560a9a043c09911dd01de100897a80c312bc3124053895e1a9a023c519136100a62a58434804f12b409b400380060d0200ac603053217f2008c2231ce900362a0800d0022005425284a90956129c2f280270052011c51281111266075c2d181db04f228fc4ca868707ee18843de40478052009c008800d002a12a42a084a50bca129c00284ab001e06c40e087c5012e188410c8207012e168434380611ba9010601680310f8a025c3ac4029804e004400680150952150425285df0cba17940148531094e001429c84ab091e003c0058545008220c4437878b10be09bc0238863078a0f2c1cb803f00a608dc058857d0ebe104c0f88aec80a7217c3c58279132a20142ad803100ed011e0068015094e010442f84ab0f16129443384a90a8200442f28531000a14e4197804703ae09e44ca841f1009011e0068015094a010443384f9094e217c19784ab0f1612a4437826f0022170c2a080b103620254018809710090106008800d002a12a42a084a50bca129c0208279012d0116130826f11550106020800d002a12ac02384a70952123c00885c3005215042ba804512be079c02986830d0e13343ee88290f060b9413786110e6a24b479b4077835e36c2029c015001a) (ReplayFast.packedGroup 6 0x74645c885d00fe00342a28e85039e16b4753418d8976003407681a9112e06dc0c6835d1ea506de000800f1e3a048c72283d700ae3c6a0c6c00d01da27ec14a8f46829f00340e84131801a0a4c7c4412d801e17642138430823b007c079c00d09de03b403788bf01e6047426584c91ee504767bb84c71efd03ce00680ed09de22fc7948f1f098a3c72037c001001a0a441498f2880d70034277800101da0cb445f82911281007e000800d01da002c2a2801f0d5244ec037860300d628ec45e88a30522048a035c06b003e03ca037c06b001a002c2a2801f0d52003c1d484eb0a3644ec29883a5000a095c12085fb12a6017c08e85ad04a21b8c1828e510932272405283c30a7e260403740f3801a002c2a286a92276000407981c503be188c89785a50402114408e86030eb61e4479340f3801a03b42a285ad01e6073c432885d04660f7c2e940f3800200340768e511f120a4c0e6885c80df116411c82d680d701ac006800b0a8a007c1d484eb0a3623cc2d686550932394438286e280d700340058545003e1aa41d484eb0a620e942a0806b0146198c2c480a7078615cc18b82410c0618b4116406b801a002c2a2801f0d520ea4275851b0a82188403585750ae6017c89d800d01da355c6c584990c4611443018501112e00ec119406b8c4200340058545003e0ea4275854500160ea428d836f0b76077c37184991acd007e2a2800b0752134c00f813680a70c946be8d79140635da00fc54500160ea426983a5001a003c0028a1f029a007c51381c108921f5429384a9025a27243328207043616ac0c985bb225e15a200fc00d001e150400f8447085a12a42f285df059a199200fca1f06c2003400382330002003c027801f085a264c257820f12fe00ee511889e803f013c2a2800b0752134c50f80050a82108c23b84a90a72095c00f839b02620c14188862308e616f4116401f84ae013c00680010eee21d47548bd713cd001e50f83610a8a002c1d48001001a03b400780051166272c45c8007009e0a7c43b8355117a108c23b88bb04ae02dc3bb8896800f000400680ed001e1504223842d00de22ec25482570bbe225c4588777016a1f0a000c00700023d040e68e4a800300040c6800d000e071401d84eb003e014c0d8800f085a12bc2fd82570eb63d82029c001001e06340068007038a00ec275842d003e15141ee80ed00160e940db8027116622e445e813706aa289c223829e8077002c4e04001800e07140c6801f001a003c002800b0a8a145c275842300020e5c01d8093011e150c2d681bb029e0c1418389c9038208dc0f7403b803e06340008397000e07142a285ad064500060c6800d0a2e13ac211800f0a8200140008007003e002c2a283a5033a04dc23a8053007601ac0c9857f03b501ae00f805300760634006851709d6003c003813713a6002c2a283a5033a018c21180050a8215bc2ba85b9040e18a405380d900d604bc1cd80f2813f027c0e2819b0e1a07ce45d80b710ed03ce76a81cd1c7d014e00f818d001a145c2758007026e11d40058545074a0714361805301e616f20f7c39b1daa073c77940f380160c24106893680a7007c0c6800d0a2e13ac211800f00de002c2a283a5033a018c2a0856f00a6064c3434053850a0034076805320f641dc33488c880c7145c0df4007831a018c28b81bf000e0034076818d00c623142a180f3031a018c1368361001a145c27580ed000e11dc12b88c9112e17bc515901a81e700340768007031a018c28b84eb084622ec0078541000a0004023819d116e22cc09b832f08ea1b2c8064063801a0634007806301e61464275810193aa04da079c00d01da001c45e88b906b206340318751050a29347d44063801a03b400388bd10ba063400f800f0bf602fc031851909d604dc21681f3143e182c82b88b3056a24ec8314063917a44ec45c835920c5001e142806303de084400385fb04ae1d6c14b4007850a00340798201023a0a6c003865f0c82184c080429ba27600340768195001a08cc15786350536245a157c91906aa2382079c18d0016007c2a283a5036e146c269913b050a16940ef858d011a0c1417889c91262180c08080f30c6a460449140f3922e22b43ed87ff147612fc0798fb28203017c142800f000a0c3403080db06360e6c0804211801a018c0f7913b046621941ac886883df018c0c68285001a003c28c84eb085a07bc439863510e208442e8865e8423018c43482850bf6084414bc2971f6507be142800d031a011c2a080050a32003c275842d004e0d340f786d9046604dc51384af088e0ad402782af00a60da443c4063831a007c142800d001e00142a0851709d6108c00081ef00c6011c0ce8277026e01bc23a84a90466095c15a82b300a50ade2f7901a856b15042b785750b460772031c00d031a007c136836104660a1428b84eb001e15040028423000207bc09b806f0952095c03182b386d2238444c88dd054f17bc7b04063831a145c15b854104da04dc254805300c615d214ec05b014509de4318867065e217a0dbc00d031a13ac007842d003e0e5c0138137001a0634007842d0db208cc5138447009e0abc4c9418d803e002c2a28285001a03b40db818d07ba0f9413b41b7803e02b4142800d01da06dc4fc84c90ed9063600f80ad050a00340768fa90466416c26488be815b)) (q (ReplayFast.packedGroup 6 0x16f44614047801a03b4013885d000e147428f858d05e2225c18388c9001e002c00287eb05d2145c29885450776141400f807300c21d2c3608098800f04dc00680ed004e2174000800f000a002c24784ab0952129c4e588c5116609bc0238897000e04cc15a876508ca00b40c986870a56362a003c00d01da0014005800f0956009c42e8047095217f4252801f0a8a0cac2e6823d085e16342768305000e0e944e481c0808f0034076802710ba0bc414580470b19009e0138257004e007c0e2800b0516024c0208047060e0c1400680ed000a003c25589cb0952231413784a511761fac0ab851d11920b9c33e808b0a8a11dc12f84eb074e22fc4e4864909e203543e1883b046e03d405a852f08a5011e25484a509560674007800504ae09441388273008703640214027838a007c00680ed004e1e5c25587090083002c50d8092804f0034076889705be00040ba8f4d03920854795826102b6037c000800f000a002c2a28219044a088c10e8f4f1d56062401380d90bd601ac154841c804f3cac00780050432088c755844f01b1008600780050a82181200fc00d01da01bc00f81df00a9007e010800d01da0014005800f00de272c01380ab112e007c0ce88b30a3a04dc254804710ba44bc02085fd0c2d011e00680ed00de009c00f851d00ea04dc25288bb095215040ce80050cb2002c1f280ab112e22cc00085fd09121cec056824b008e3d0c19788b68157008400680ed000a002c007806f1396007c013819d1166128421387eb0a3a06a412b85f9119221742f588c505ce145413780ab0b2243cc09b8747094a446445d860d04d2170c4d181e110ed02ae12b801f004e1474201402780de007c03a802707da077c00680ed00ab21742c781d3039a3d32013c00d01da003c0558055085a009c03788bd11660d5c49e4055804205340558075026e02e4063824103521514005800d09d60e9c076806f01920f0c05281bd08be015441d40c98bf6003c002805f095e185445d86a10209031e00780050a821c742ff805f06e6186430a91210d42013c060c03302f902e600684eb01560004076825700de22fc44b88bd024628ec31f824b09923e32055c075001a03b4294836303be0dcc2fd82570eb601bc39d885c80eb02e400f80b3004201d40ce87c5015501d6060806b001a02e400080ed0352180c037807512d102e606080b900d5030600f800d001e01fc323894907f902e600f80b3001a03b4037885d117e07347278e4509963952055c005001a03b4007800b00de08c402bc9cb116600b43b240218042015c055801f000215040ef85a307da04dc25584b5096e15bc2fd81a9024622ac3ad88a9113215547e0402180ae02ac00f80c70172008406440b9801a03b442e81cd03a63e8c06083ed015a22fc09b8fa1095612c405c40c78156007c000800d01da399472c829310ba073c73183ed018204dc05688bf095612c473080b9917a106445d40578156007c00680ed0166015c45f80b91cbe399426280c7136d02e605c800d01da015c42e801f039a01ac063c07f0199015e00680ab00ad02e6055801f001a077c05c80c704660094064c001001a2502063c3f3019902e60ef801f0b46003431180ed118602e400f80ab079a033403f806b07220dda05cc00d0b02199446340ab8192003c05c80c900020a4400680ed0a8213ac45f8137095612c425b88bd1176231420c80eb01ee1f0c06380ab0bca17247bd40eb829a03260008291003e0034076800b0a8a14c428e85190a4201fc45e88bf01ee1f0c07583ed074e077c42e80f3083222ec064845b078604ba079c25d04a903ae00680ed00020a4400f8519117e01fc03580eb13f613244bc40eb803e01fc035800d01da00041488519117e008474c84c7136d033609b83fd095612d41b140c18a320302055c8770fc603e4444407f801e154200fc001003e0a4400f800d00af00041498e6500423e9200fc01f0016151402b83a90182003407688b900ae002c2a283a90156217400780050a3616b450287eb00fe3942060c00d001e13ac05cc9d3026d02ae2a2800b00ae0ea400f81bb001a03b445e800f001600142a2805707521c043f581570c4624c441d81df0b220004464811d0cfa0ba444b86030be602e47a88f3d0e9a069c122892c80af003407688b9003e015c0a78717117a2324055811d112e180c2f984d48157015c006801f029e1c5c007800b01da001409087eb1172151442e85ad140a01fc29a4057803e04b4255800d01da22fc45c800f0016001409087eb0a26232402b82e903be188c897811d0b22225c030874521de03cc075842f0162030406680c90cc221dc3e182b90155018600680ed117e0004007867721e618cc2f5824b0bde231c19688c500c210ba096c00f086203ca090c00d01da22e4096806b0332109c0a588bd05e6225c00a84bf09a904762a281df0c4644bc22885a480af003407688b90a8a21742d68a0500fe398c74b89fb1d4d007e00f800d01da003c002800b0a8a047420b812d00de272c45c87eb00ae22fc276814f142a22f44648497024221742d6807f0a7904860ef81a90b22048444b4057801a03b445c800f001604b400287eb031a217403f84bb03a2015c44b81b713f6393a02bc00d01da22e4007800b025a00143f5885d00fe151412b80570b5a28142eb89fb1d2d) (ReplayFast.packedGroup 6 0x1ae006854509120f74273404180be17f402f804100d61eb43c9804b0f2e004c0e2851d0a821ec409b85ef094a1e8c05682790f1e179410785c9210102b62a085750b5e1e0c0c38dc8813f0c94408880d14a2009a035c06b015a010404f40ad80be17f204fc09f00be15042ba80ad0c2e133440640ad80be15042ba804b0c42290c04184cd0fba2044414882d0bde0a3204fc05f0a8215d47a085fd015a0384521809f105102b628083d11019027e153882c80d70104025805f002614740078005032609e42a981370bfa123c25280d900d602b45288629013d02b6187800d0a82017c2f286610096096c455889710ea22bc45088ad055a172431a84fb027502ae00681f3015621d44498891049618d47c640ab841e02dc450406b9e82009c44b8877117602dc3bb40279e8200341498f52802701ac42f802700821e2c055885b002602b402f8279009621bc42c885d041e21cc2fe82b6802714740df8012815b00340c7830906220824150875f10ba00b452c8dba8157095c12085f9132e004e42f800f000a150400580130aea156c0188dc28133012c374406f85c2037424d4027804a009a035c027004a021402080550c42362a02ac19303fa0ad402f818e80831a6c0354027808201bc02a809907e215141ee8085004e01ac6df81dd0c41026625d851d079a00342738089072a409a044c475063101560448001001e01548a6406f8082009c42d8f45063207fc254886f10e617bc7a8406b8a3a12ac30e831902a9012e006806a8083009c28e800d0a8a04dc255806f00960f7423a804109ce015442f878b10b61404018802d100a1d7c104818f00d70c1c18782a080ab003404488ca8097147409b84a5095612a402a806b10ba0214025406b8a3a04dc252800f00de122421784ab0952150400286590002041c0e08099032602ac04282ed00d502ae126885e8133150410382b50bca030c42c406f8a3a04dc25485fd004f003412b81ff004e0bac150830f04a1009e12082570bf21a6c28e8137091e129423b806f0132009c17882b500d7188403b806a8133095c2f580010016217c437878b01161d7c1378145082600b412880cb04e6156a037c073000203c4006800f0016021404180a910be21cc3f08867229a043401f805b0d1a139c43182770d760e2c20684f90de60f0202ac28700820152035c6871bc501560068f5505263dc2025c00f000a15046c886210326081c15a885901b2179406140418a3a0004006800f0a8a0f7418c847503fe139c2558257229a0224041885f0f16216c3af802d0a01009e14785fc803f0b341658150800f06cc449400180de003407680010082001c00f88c90c06012c42e81d90e5a003407688c90096217400080410bfa180c254889705c617ac0038591003e01cc007800500161fac20a8515010a43cc45c874b0d821df2000c0410bd6001c2c8801f00020034076800f000a002c02a82fd0602009c462806b051623243f5804b0a2a217487981d90e8e4464128828f04ea09c440889cb10ee039c11382f8804f00340768027119101ae4a7804080ab0034076805511910186287815702861af489b86a50dba087c0774055808217ac0038591003e000400680ed001e0014005867d009621740ec8027118a17ec14587eb02ae145417490f30e8e1d0488c825104b609d413886dd139621dc11082f8804f001c00f800d01da012c42e81d9004d012e02085eb000e164400f800d01da003c002800b0a8a071417385ad0b4e0fc41fc80b3026e22fc28390f30e8e446402584a900be0dcc1418253096e12bc30c8615117a20444e588bb0d421a8c20c8264809700340768007003e0fc405988bf07f204dc1fb80410bd6003c0028541001623142fd819d095614e423b88b3139626d4387836901790106003801f00020034076800f0a8a0104464805510ba12142d682e7026e0fc4041848f01661d9445f815d03d6018444b828b133a22f4323825b00be09c44d988c5017e012c43b4061801a03b402088c9000e151402a85ad003e0fc405988bf0a0e2174041876503d605742428137091e0b9c2d3867d0b220004030824b048a05bc87988110e8e1d34141820b22322f0c462860f0c1a154c110819104f221da030c00d01da010446480070a8a01542d6801f07e202cc45f850710ba020c3b281eb090a1644039800f030a01ac2f782531189015600680ed0082007c04488b901021d942058073001e001400580550ed226743eb89cb00be204446281f50919015600680ed0082007c04480810016225c195800d01da0104464851f03ee22f2020c00d01da232400680ed00aa189c007800b001a03b400287eb05d214540038591003e01cc2f985ef013222f446286c10952017c3a58041082a021409b85170dda018202ac00f0016003407680050fd60ba428a80070b22007c039863a800f001c02a8603001a03b402a8897000e22f40fb88c880971a04112821d009501560038055000e02ac0238256815700340768007117a003c00580050fd6143c00f807305aa0c14183830905e2050c42e91370d821d2c12b88c90cfa22f42878157001a17ac2fd90f30b2a230c2df82831302204411c866103d221dc15c89ac80eb18742fd405584ae0bcc023c5fb004f017c1284007801a03b400388c90a3e1474013885d0b1a0c2445c80470b26))) (q (q (ReplayFast.packedGroup 6 0x3c06a80a9019a0e6c75540cd803e09e411b40a98bfa02cc05c80270151032e00983611431032603980ad10f5031e0568073013e046c43d40bf802644ec0068a3b2036412c14988bc815b027c04d807304a202b408d897e815b00342a0830f04e2179433040a9918a17bc464409f801a002c007800101360274320810c813b0034503409b801a0c14332408b8b1e0212043c5fb01c90046009800b012621d408f81fb00210216439886f0bde216a041c621016501ce00680730cc900be0098203005e088c0b281cd1dc100be0068ff31fda401c0178ff680230044720407f80260004005854512dd01de00983610c2e00ec6c8407382c21744186805f0002003c002800b05a60b1c06d810d022a146c09b84b70c2a187c1cd899d0326027a020c5450b4e15042b98815102e173a015c02b0082220a037c273012d01a62e78deb211e0dac84b406186120c441504047801a0b0415040418056283c2e3890a805b003484082932141004e009819d005a095c04c80ad06e617ea016c013033a180c009819d008e00b4259875a805b004c2a2819d008e1d6c02f86c7026e02b4290800d0a32232c2d38041005a018445488af10b616543b94061815a14840068519119601fc2f98873123a05bc51d8f531e923d341f383f5098a098a023c0470081015e000800d001e00142a0810901fa278406a8770808f3d4479e817f1b390106009819d0082203402b8860808300b4009819d12d21d6c2f98057105900b6009819d1232004c0ce88a3001a1514301802d0082208c023875b00be0dcc3638521015a244c46588690b4e05bc2ca8f4c808f004c0ce8041104600b4301804712220004006800f001604544f0899b110e0b0c163884b122e059c319900a808300b4009819d0c06010402b875b008d015e02f8428808f2444301800d008e22f431c8f8c808f2444283860311460b8c00080f1001a03f446587f71ea204fc43481cf14510106000800d001e002c08a899b00960a02016c013033a180c451800f000a14641b981370eb612d425687a7120a00b406a87d1016a3bdc5228ee4805b180c000810701fe22f43fb828d1ec1004e009802d008243ec02580ad026d010625b85fb04ae08ba016c02d008e1b4402040558886095c00780050a8212bc30f91210d42013c0be81050712241445085f3121d010601680470026063c1208603005a011c0c78309001a0c4415080ad0482082c0f281930aa6025c4fb805500260104035868b10550106002800f0016018430b804100ae185c0ac82ad00d2066c3d2406991c2235446d8595068901860ac885b11321e4c44b88af0ec622a4209826705b20ab42ca90ec805b011c009800d060e017c139804b04f217fc3ad806100ee01a40c9855300d600b430b8ddb1bf20a4c44b402d808201bc44c8793005a1d8a037c15900de1e9c3a787ad0f2e07ac039406f8bfe01bc01681eb11aa23744598073855a4502037c7cb1ec101ae43a88790f1e1d84016861680d3011c009805f04e6003402585ff0eb609e400089d1012a3af47b08f8d1e7a088c034406180be1134023c0470026026c009897f00c101a61498876808f018404c8257034a004c000800f00d245340a2804680d3004c0d2806104ae090404c8069015a00141b1800d001e1504273808703620d342fd805f0c3212bc30a8d970d42013c3c68809099e21e2034c0ad06c60004007800b0c42020c0548137021a00d409585fb00be18642578615046e00cc43c80690f1d01860d2807300260004078806b010601842668783101a1f740da806f0c06004c411881506c602142f888290136210a042cf8306da3dba030c013034a01ac041808500e60d8c00685410aea180c04580b9013600c451d85af097e09846388f611f1a3cf4124829302fe20143ee81c700c20852018c8230f4e00c446a409b801e01fc080408b9b22362c2d78d8b000203c430b8d9d101a216c45187e708d609ac0e58987013501ae0d28013079a00342a0800b0c4201ac2ba8573013a022c0e285a31b3e180c6cc859f1b39027602f8001001e00140a380be80d718840d2807300260004005833100d6022c0a286030c4205640068617101a216c44c88af0f260f440f4826b082619f4173809d0d3a0c0c15582a10512225a035c01308ca180c30b806b1b2d02fe09b86030c3e12bc30b86a1009e1e3443a40bd8c4213d46c588a71aad02de04c8602815b0004007800b0a32148408b401380260692020c85f0f1600b43af4025804a030a009c0410482265c02082570bf2090434d8013038a1474000800f000a002c09b84a5008609c41288305028a08dc04586b50151010e2528005001e010a020c51d037e0102035c899101a156445440418bfa010400980730a82147409b848f095212ac25280970aea02b403580b301720b7c05b84cd0f0502de04b85410aea00040788045099a207c3ee813d0d7a1a9407180b1016e0b7440440b994861e4a059c5410aea003430b880d09720f445eb8df0815b010428e81370952025c255801300e6150400286590106188405683530c2e20340f48899115620340688762815b12a42a080970aea12942558001001e0014244842f01fe0704029839b046e0b340a8406b8a3a010400981c50002003c005854501164534086806b011213841fd82f70b4e083418a812b0215) (ReplayFast.packedGroup 6 0x4dc2e1862b002a0094000800500ba44a4094809500ae004c39c807f001a003c005804300de045c46582a101260c24035406f804600dc25781370b86017c3158057004a0174021801500020254009873900fe002c20d860304820944178809300d70a640528225093239c200ac01500010176067868900e5015e000800f12f9010e0118037095e04dc2e1805f0c56001400080252252010c02b40158292094400a405790ee007c448800d112618d47bf404380260004006800f0016151407e810711960d9c04982030b5a001c74d4037806e170c011805f003e003400780050d42016402780431122015c3288f0880af170c027801f1122015c44184390ca2013c00680050a823c04773912104b220240bf8d8480af003476980fb1d85010e011805900be170c00780050d4200dc00f8013001a1504467804300ae3b147699121096623f409b862f0e7201fc2b380c31d92046426290af1d9d015e2e1800d00b2233c0028541044a279c774912106a212cc1d5813700fe04e477640438b86003446780130016151421c890d008608944f3833707560e9402b8eed098a241a02bc4bb0b86434c46740438e6600347698013001615141d48907098a3b2201bc5c30046007c00680b1009e009401b890d1106089c11586511fbd00de01185c30162009402c804f006e10fc21e81e70046016402f804300ae18aa02cc001001e10bc26b81bf0859015e0118043026e015c28b860280af17ac009888100020034007800b0c06147c08b87e31126232c3664043802600142a084b309520d8489089932105009602f800f095e009409b845d06ce18aa01bc5c30162013c011805f00260004007800b0a8a093c04c825122760c1417982f1021a045c04985ad026a0094055842d00860a641918037020a219a021c0130a8a16b42e180b1009e089c0038130804b0004257813709ae1172011c01f00021504012802300860bcc04c825704a209cc13885e100ae051c09b805900d600aa02cc48f0a8217842f5805d00b201ae25284ad0aea133404b405d801a3bd47718f131da20a4c4628797102205fc19d405981560116022800d1ebe00741498df680af095c29685fa808b003405640438046009400f80010a82010c25d80ff0a3604dc02285e100ae17fc38e847708c600ac1cd84211e0d015e02280230086146c09b800101fe0e74012801f00ae106c1cd809a80af15042f0875b113612b403540458046010c28d8137091e000407f839d004a007c009800d0016151402781510b86111c219841b0e3a139c3ad80bf008a01f431f40458f2622ac45688af112e1f04022815e8087008c012801f0a82010c02785df00ae04dc252860b0e3a1d6c50c4057800205242fe80470139010e0118025003e003c2a085e1008614c428f85fd08621d6c04e845d00ad010e09b85fd0152218201fc2cf00b21c2a011c025003e0004006800f0a82002c011810f022e232c02582c504360a842f082eb0bfa25a400985450b5a002c049808506460044045824b040602840e98124804700942a0801f010e106c2ef804f04da145c09b802304ae01bc0214023803e0094043841b04da145c09b85410bbe013c015848f000a07e428b80230026000400685450bfa0174152803f013602ac04f80ada0920a4c80c40ab83e61e5a04fc02d1ebe092c0558792813717f42a085df009e003404d8a51115622b444b88af10ea171c31a8f12813715042ef800d1dc63b547738293134500fe02784bb0002041c1cd809b007e070c009889f115a22bc44c87c1057e140c28884071999026e7598e0722963aba04bc04f002644ec40484830185020e009803b1326090c42986b10eed01ae009913b1015009600f8001001e00142a080250252049c04d808300d6027c2ef80d90d4220ac13881b904da025a04fc0830836021a035c001004a020c07f8127003e004c00780050a82002c035809f011a18840288499225e086c06c85e1083606a42ff82b080a300346a08d5d1ab235ac0d68050813f004c00080a3174e00e2035c001004a020c07f809b024e04a400f8013001e00142a0806b04121c2c0528039013e106c2ef80d904f21a8204fc28f012f17fc3ad809e80d70004012808301fe026c09381290162004c00780050016023403788f3012e064c24c831704f2154c0dc80d9083617fc7258e470b3608940354083801e000404d800b022e020c05685fb0bfa147c128813704e609c42538042815b003c000809b0016045c0418025024e04a40098257013a04dc0a980a90eb602b419f809e815b06e404f40a98026003c25281a0813f00347c68f611e7a387414981ad1075027612b800f0002002c08b851f10c1020e0008025024e007c0078005060e0c240a4814505e6086c09b80a50bfa036425680970105026e0008025024e04a4009800d0016151407e81070542232c18482eb012616b42fe80a50932022c7294025800200340029129004a04dc03989e10a2e021a039c001001e002c4c64025800a003c06a80012252070422a85fb11ca0864006875b1f1a03ec7b0401f813601cc04f80ad018e032428f8137094e12ac00983610a3e08d42fe809d0002003c00285cd085e03fc06a80cb0152009400f8237019a265405980b9049615fa012c005001e035400983610bfa15042f2839b14a2009443a40a9800a)) (q (ReplayFast.packedGroup 6 0x3417688cb008e041c01b40258002003407e810913c200da010c00f0046005409b84a90022017c2bd84af00b2001400b8013000201dc31080310172028c05386b5022219ba00ac01700260d84008802300be15042a28531002a15ec31685730042024433186210c2e227c3b1885b00f601e46af8d6701a600ea010c0110046017c00a857b002e004c1b08001001a051c01c88cb00c6135c03b89690062210c05c40158022008c02f80130002003400a80210072232c03180b68043008c02f801500ae01fc00280170022001c0098001001a002c01080910cc6188424c8d691ac235ac6ac8d5b1ac6184c2628d6500a206044f6810710490086011805f002a015c03f8531000a005c008801f002600040068541001615cc08c862f00420a840238311058a0b0c2f380a72252019c1e482468043005c0098309014e0fa41a140178022001c011805f002600342598137005e159c01080170c26005408c81df004a0b141508309014e1b8c24c8ea2804b008c02f80110d12001c000800522521b7c012839a8043004c000800b0a8a051c046803905da0e642c640178066008c25981370022017c2bd83830c560084244802f0ace01fc00f800d000a150400580270542011c00b82c50586179c033912b0b05009e00880130a8a0bbc17685ad0dc6009c2914033804600bc2b384b3026e00440098001001a003c00585452276147c28b80c51196043c3718093058a0a8418480a7006900be259813700be004c1c3862c802f00342a0800b0542011c18882c50586179c0528339002d009e03f816d0046004c0318e510c0607ec1f189688023002c00880130046017c013856d0506063c4fb81fd0412023c00985450b52002c1d4836102da0c240078001022e09040a986e3002a25a41f18678804f003c000800b0022045c2a280130752008c02f801f001a009c09b8149028e147c00a8251227600bc36386630c42185c45788a5112e00ec31c8de6805f004c2a285a503be0a64371896907c6227c3c988ad115e225c40688a910b6056c13581ed02f1009e00780010016004408a854500260ea4003802300be007c0028541096612a425784312242009c35086b50c3e0f1c0de89c70b05009e02f89bd09661504257801306c212a42f3802704ae00bc04180c2805f00142a0912102f9009e00984b306c212bc30c8033008a21da008c001002203fc002800f0046146c09b84af01aa12cc0318007003e00bc01f85b5010228943aa8621004d00fe00f8023000e018c008800101fe146c09b802f0016004c2a2800d095e016427383a5000a12cc2a0912100be00fc0c789f70412258a01fc005001e12bc06a84b30a824484009913b006e013c088861f0b7e1b8c02080690b9e040c0988810806f001400780d50a82179c1cd8027012e3b8c0bf8ed0805f004c89d85450b5a001400784af01aa12cc2a0912100be004c17a85b501020944089818f0c42009c02786150c3e185c0298793114202d43e04027800a003c06a85410bce0e6c6c040118046018c02f80130002003c0058545021a009c1288011005e16b42d28201021600dc0958162805f0044011806300be004c2a28137096612bc02c85ad0b4a01542d040118046018c000805f004e002c007810d002600342a2858d0126004409b84b3095e01642738055074a064c14e80bc8023004c00580270b1a024c01180630002017c128800f021a44ec00f80050a8214c403f84d70c0618ac31689690022179c16582370d6a00bc890856701461b8c01ac4991ca100be0098299003e00341e381bd06ea19e4125834b1e8d0046000802300be094430180130b1a44ec00580930532003c0868007003e00342ea8849002200d40948457078e042c0de81e506ea00bc1258793115a22bc3f3889704ce13fc31a817a805f00347a481d51e850046008824b0eee088c79540278002008c031800b001e0434009913b00be007c1828309005e023401c81d9007e0bc430180430a6201fc26b862b12d201ac02e8457026a016c2de86e70bee23ac44e84bf004d017600f8001001a003c22d803500b901ae011805f003e004c000800f000a15042f382370d6a058a02ec3c706ea16f437340438026002c0468023001a00142a08545026e12cc25780592242139c4df83a4805f0c240118063002644ec2a2802f05e2077c2d2803780460a0c02f86030d8e029c3108076805f0c24182800b001e000408680070046017c00f80130a8215142d682f7006e126434f80a5024e016c11b83a504060a642de86e3116a179c257813709ae095c0cb802e806f004c2a285ad0612001c0118001006e3a3c14c8e8d09b615243714037802615142d683090046017c000803709c2136c09b84b30952015472885bf0dc500de17b80130a8a16b418482d5003e0004078800d001e001400580371d4e3a4c74b8293032a0f4c3f588c902821b043a590f30bd6095a01bc0130a8a16b4011801f001a1b8c14185bf0ace029c3108d6b1abe35841ea8194800f008c02f80130002003c00585450b8600dc2578025026e18bc315807f0e72017404a80150086045c20d86030482094417880930b5a0a6405284991ca2063c37180070ace08943108d588087170c021802300be00dc25781370c5600540128001000a017489480130866041c5be85228087008c02f8037095e) (q (ReplayFast.packedGroup 5 0x85a003c00300020e7c0118175041e068a002c001175a000e0168f2a800340ac7a08f450002000c7a582a31e5500067a18f45000a3d247958d8b000e3d1c00083b3035e162c7a5800d219e3d3a003c495000e3d4a001c1a5000646441f58f47001e00a470c40078abe0692000cbaf1ea200240009191079a012400381e31ea50006008800107c21eca000c0490012004c00385b1064e3a147738019000200aa009c01b0023012400385b11b9500265d78f43000e0c9c004818b12d6130421d801122fa0ed470c401180223b9c14984c500ca04e2004cf430026001c193818b12d6002400a834b22f9005600880491dc9004e0248dc88013088c21d80ba800f001479a8009002600740034013800a0c9c6e080171a9600440124009804e001479a40079e9200160d2800508fe001c4ad81d6800f001423f8363002a17a425985fa800b0e7c003800912aa00c400280090026095c076803d0496434479482930cd22c5a009c01303e21b5a009c0370092434478e40099ea200147a68031006e3d1c0048f53005e3c5a004c0371e8e00840048f42800b0014003c1a506ca11ec3939104800b0e7c0028035003e02bc0098033000e00ec0e78038803f00d45d7801f12d500d60028007006a3d2a019c6d700662f42002c39f000a25da01ed0d11e4500164b4803f007a073c1db801d193a060c6cf800517a210cc8548d92807b00fc7a18005007900fe01f8f2712ca3d4201fc03f21a2254201fcf43007e00f60048f46800b02bc0d284e1007a0014880842e807f06941f5855d08f6081201dcf811f0a366406b8f388073327479f819f1c3d00de2b88036806302bc01840378c1204da01acf2b1e9e035c6c5402180060082019c445093900c60f8823a805f132c199402d803a3622015c18b12d500960128d7a80530f3460240278cf625aa011c0230425009611187b302e6084a00bc1ad002d008e0b9816a80430dec0268445047d007e8688f3c802f05a40b883ae802b001c23f81ab04f900060008cec80270004660401180021c62007c001191d00360368028800f07c40034005800a0d8a005c19b02ed00260048070800f08a40d58924800b02241b040018002001403a8005000e12c409b84b101d243ec0258072800f000400282570c3a001c11790fa800f150400f80050c3a177c12b8001009609ec13f802b0eb637d4804802d131e411a000c0050002003c00584ab026e147c28b8117009643ea002c02300be0044002818f001a0182002c011000e008c02f801f0026003c00285410016005c1b08015026e12a425780592242009401380930042185430c86890d420302013c0250002) (ReplayFast.packedGroup 0 0xc1cf8001000a008c00381670016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32282 : (runProg 6 (evenMask 217) (s32282,get4 s32282 0) p32282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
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
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h21 h50 h51 h54 h57 h68 h75 h82 h83 h85 h89 h104 h110 h115 h118 h121 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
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
  have good : Claims4 f s32282 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4250 u127 127),(R Z7555 u82 82),(R u65 Z20 65)⟩,⟨(R u96 Z1236 96),Z5253,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2027 u104 104),Z6096,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z6890 u89 89),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z334,Z4438,(R Z7730 u89 89),Z334⟩,⟨(R u96 Z1457 96),Z5428,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2232,Z6310,Z2232,Z2232⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7103 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z650,Z4642,Z650,Z650⟩,⟨(R u32 Z1636 32),(R Z5597 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),Z6571,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3716,Z7256,Z3716,Z3716⟩⟩,⟨⟨Z993,Z5057,Z993,Z993⟩,⟨(R Z1865 u104 104),(R Z5816 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u54 Z2748 54),(R Z6761 u68 68),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z4054,(R (R Z7384 u11 11) u75 75),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4288,(R Z7591 u83 83),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1314,Z5288,Z1314,Z1314⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6155,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3093,(R (R Z6946 u82 82) u83 83),Z3093,Z3093⟩⟩,⟨⟨Z382,Z4486,Z7852,Z382⟩,⟨(R (R Z1514 u85 85) u89 89),Z5475,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R Z6363 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3432,Z7160,Z3432,Z3432⟩⟩,⟨⟨Z694,Z4714,Z694,Z694⟩,⟨(R u96 Z1657 96),Z5684,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z6644,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3829,(R (R Z7301 u11 11) u75 75),Z3829,Z3829⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5091,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1912,Z5864,Z1912,Z1912⟩,⟨Z2817,(R (R Z6782 u68 68) u89 89),Z2817,Z2817⟩,⟨Z4090,(R Z7416 u83 83),Z4090,Z4090⟩⟩⟩,⟨⟨⟨Z261,Z4334,(R Z7620 u83 83),Z261⟩,⟨(R Z1359 u82 82),Z5337,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2159,Z6223,Z2159,Z2159⟩,⟨Z3151,Z7049,Z3151,Z3151⟩⟩,⟨⟨Z491,Z4536,Z491,Z491⟩,⟨(R u96 Z1546 96),Z5499,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2304,(R Z6415 u83 83),Z2304,Z2304⟩,⟨Z3465,(R (R Z7202 u82 82) u83 83),Z3465,Z3465⟩⟩,⟨⟨Z748,Z4779,Z748,Z748⟩,⟨Z1754,Z5738,Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z6713 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3880,(R (R (R (R Z7321 u11 11) u75 75) u83 83) u89 89),Z3880,Z3880⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5145,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1946,(R Z5960 u68 68),Z1946,Z1946⟩,⟨(R (R Z2892 u104 104) u118 118),(R (R Z6811 u68 68) u83 83),(R (R Z2892 u104 104) u118 118),(R (R Z2892 u104 104) u118 118)⟩,⟨Z4142,Z7477,Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z291,Z4384,(R Z7702 u89 89),Z291⟩,⟨(R u32 Z1419 32),Z5393,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u110 110),(R (R Z6264 u11 11) u75 75),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3206 u118 118),Z7075,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z581,(R Z4586 u127 127),Z581,Z581⟩,⟨(R u32 Z1578 32),(R Z5541 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R Z6524 u89 89),Z2339,Z2339⟩,⟨Z3616,(R Z7223 u83 83),Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4903 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5785 u127 127),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6740 u68 68),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3998,(R (R (R Z7351 u11 11) u75 75) u89 89),Z3998,Z3998⟩⟩,⟨⟨(R Z1198 u85 85),Z5203,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1999,(R Z6028 u68 68),Z1999,Z1999⟩,⟨(R Z2994 u121 121),(R Z6847 u68 68),(R Z2994 u121 121),(R Z2994 u121 121)⟩,⟨Z4198,(R Z7522 u82 82),Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4262,(R Z7564 u82 82),(R u65 Z28 65)⟩,⟨(R u96 Z1244 96),Z5260,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),(R (R Z6108 u11 11) u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3056,Z6902,Z3056,Z3056⟩⟩,⟨⟨Z346,Z4450,Z7741,Z346⟩,⟨(R u21 Z1471 21),(R Z5453 u127 127),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2239 u75 75),Z6326,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7120 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z660,Z4658,Z660,Z660⟩,⟨(R u96 Z1645 96),Z5621,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z6588,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3735,Z7277,Z3735,Z3735⟩⟩,⟨⟨Z1008,Z5062,Z1008,Z1008⟩,⟨(R (R Z1870 u68 68) u104 104),Z5828,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R (R (R Z6765 u11 11) u68 68) u75 75) u82 82),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,⟨Z4064,(R (R Z7394 u11 11) u75 75),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z4302,(R Z7598 u83 83),(R u3 Z150 3)⟩,⟨Z1321,Z5304,Z1321,Z1321⟩,⟨Z2122,Z6168,Z2122,Z2122⟩,⟨Z3100,(R Z6955 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z4498,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5479,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R Z6376 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3437,(R (R (R Z7174 u11 11) u75 75) u82 82),Z3437,Z3437⟩⟩,⟨⟨Z703,(R Z4726 u127 127),Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5707 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),Z6664,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3858,(R (R Z7306 u11 11) u75 75),Z3858,Z3858⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),(R Z5101 u127 127),(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1923,Z5869,Z1923,Z1923⟩,⟨(R Z2836 u115 115),(R (R (R Z6795 u68 68) u82 82) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z4102,(R Z7435 u89 89),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4344,(R Z7631 u83 83),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1371,Z5368,Z1371,Z1371⟩,⟨Z2166,(R (R Z6236 u11 11) u75 75),Z2166,Z2166⟩,⟨(R Z3155 u127 127),(R (R (R Z7055 u11 11) u75 75) u83 83),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z498,(R Z4550 u127 127),Z498,Z498⟩,⟨(R u96 Z1556 96),Z5503,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,(R Z6428 u83 83),Z2314,Z2314⟩,⟨Z3515,(R Z7207 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z766,Z4800,Z766,Z766⟩,⟨Z1759,(R Z5746 u127 127),Z1759,Z1759⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R Z6720 u68 68) u89 89),(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3884,(R (R (R Z7325 u11 11) u75 75) u83 83),Z3884,Z3884⟩⟩,⟨⟨(R u21 Z1152 21),Z5152,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z5973 u68 68) u82 82),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z2962,(R (R Z6816 u68 68) u83 83),Z2962,Z2962⟩,⟨Z4154,(R (R Z7493 u82 82) u83 83),Z4154,Z4154⟩⟩⟩,⟨⟨⟨Z295,Z4398,(R Z7706 u89 89),Z295⟩,⟨(R u32 Z1426 32),Z5409,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,(R (R Z6278 u11 11) u75 75),Z2203,Z2203⟩,⟨Z3222,(R (R Z7084 u82 82) u89 89),Z3222,Z3222⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z4596,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R u32 Z1582 32),Z5557,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2343 u110 110),Z6533,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3620,(R Z7238 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z4916,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1821,Z5792,Z1821,Z1821⟩,⟨Z2672,(R Z6745 u68 68),Z2672,Z2672⟩,⟨Z4012,(R (R Z7356 u11 11) u75 75),Z4012,Z4012⟩⟩,⟨⟨(R u32 Z1206 32),Z5213,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2015,Z6042,Z2015,Z2015⟩,⟨Z2998,(R Z6863 u68 68),Z2998,Z2998⟩,⟨Z4210,(R Z7531 u82 82),Z4210,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4270,(R (R Z7580 u83 83) u89 89),(R u65 Z32 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5264,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u48 Z2047 48),(R Z6115 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3078,Z6913,Z3078,Z3078⟩⟩,⟨⟨(R Z351 u67 67),Z4462,Z7769,(R Z351 u67 67)⟩,⟨(R u21 Z1483 21),Z5460,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2243 48),Z6340,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3337,Z7129,Z3337,Z3337⟩⟩,⟨⟨Z667,Z4674,Z667,Z667⟩,⟨(R u96 Z1649 96),Z5648,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z6608,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3759,Z7290,Z3759,Z3759⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5066,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z5836 u127 127),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2787,(R (R (R Z6770 u11 11) u68 68) u75 75),Z2787,Z2787⟩,⟨Z4072,(R Z7403 u82 82),Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z161,Z4314,(R Z7605 u83 83),Z161⟩,⟨Z1333,(R Z5309 u127 127),Z1333,Z1333⟩,⟨(R Z2135 u121 121),(R Z6177 u82 82),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z3105,(R Z6962 u83 83),Z3105,Z3105⟩⟩,⟨⟨Z459,(R Z4512 u127 127),Z459,Z459⟩,⟨(R u32 Z1522 32),(R Z5487 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R Z6393 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3454,(R (R Z7179 u11 11) u75 75),Z3454,Z3454⟩⟩,⟨⟨(R Z720 u110 110),Z4737,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z5716 u127 127),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2473 112),Z6692,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3862,(R (R (R Z7311 u11 11) u75 75) u82 82),Z3862,Z3862⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5122,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1929,Z5887,Z1929,Z1929⟩,⟨(R u54 Z2841 54),(R (R Z6800 u68 68) u82 82),(R u54 Z2841 54),(R u54 Z2841 54)⟩,⟨(R Z4118 u127 127),(R Z7441 u89 89),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨Z281,Z4358,(R Z7691 u89 89),Z281⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R Z5372 u127 127),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2176,(R (R (R Z6244 u11 11) u75 75) u83 83),Z2176,Z2176⟩,⟨(R u54 Z3163 54),(R (R Z7064 u11 11) u75 75),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z505,Z4562,Z505,Z505⟩,⟨(R u96 Z1560 96),(R Z5507 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,(R Z6448 u83 83),Z2319,Z2319⟩,⟨Z3566,(R Z7212 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z774,Z4808,Z774,Z774⟩,⟨Z1763,(R Z5751 u127 127),Z1763,Z1763⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6728 u68 68),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3976,(R (R (R Z7330 u11 11) u75 75) u83 83),Z3976,Z3976⟩⟩,⟨⟨(R u21 Z1163 21),Z5173,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1980,(R Z5996 u68 68),Z1980,Z1980⟩,⟨Z2984,(R (R Z6831 u68 68) u89 89),Z2984,Z2984⟩,⟨Z4166,(R (R Z7498 u82 82) u83 83),Z4166,Z4166⟩⟩⟩,⟨⟨⟨Z299,Z4414,(R Z7712 u89 89),Z299⟩,⟨(R u96 Z1440 96),Z5413,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2212 u11 11),(R (R Z6287 u11 11) u75 75),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3232,(R Z7088 u82 82),Z3232,Z3232⟩⟩,⟨⟨Z618,Z4610,Z618,Z618⟩,⟨(R u96 Z1603 96),Z5574,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z6541,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3660,(R Z7242 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R u3 Z942 3),Z4938,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1837,Z5800,Z1837,Z1837⟩,⟨(R Z2676 u115 115),(R (R Z6750 u68 68) u82 82),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z4022,(R (R Z7369 u11 11) u75 75),Z4022,Z4022⟩⟩,⟨⟨(R u32 Z1215 32),(R Z5221 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2019,(R Z6048 u82 82),Z2019,Z2019⟩,⟨Z3009,(R Z6873 u68 68),Z3009,Z3009⟩,⟨Z4218,(R Z7539 u82 82),Z4218,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4278,(R (R Z7585 u83 83) u89 89),(R u65 Z70 65)⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨Z2084,Z6140,Z2084,Z2084⟩,⟨Z3086,(R (R (R Z6919 u11 11) u75 75) u83 83),Z3086,Z3086⟩⟩,⟨⟨Z375,Z4474,Z7785,Z375⟩,⟨Z1489,Z5467,Z1489,Z1489⟩,⟨(R u48 Z2253 48),(R (R Z6350 u82 82) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3394,Z7151,Z3394,Z3394⟩⟩,⟨⟨Z671,(R Z4690 u127 127),Z671,Z671⟩,⟨(R u96 Z1653 96),(R Z5671 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z6628,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3763,(R (R (R Z7296 u11 11) u75 75) u89 89),Z3763,Z3763⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5071,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1900,Z5853,Z1900,Z1900⟩,⟨Z2807,(R (R (R Z6775 u11 11) u68 68) u75 75),Z2807,Z2807⟩,⟨Z4080,(R (R Z7412 u83 83) u89 89),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4324,(R Z7614 u83 83),(R u65 Z231 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5320,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2144,Z6204,Z2144,Z2144⟩,⟨Z3121,(R Z6968 u83 83),Z3121,Z3121⟩⟩,⟨⟨Z478,Z4522,Z478,Z478⟩,⟨(R u32 Z1532 32),(R Z5493 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2292,(R (R Z6405 u83 83) u89 89),Z2292,Z2292⟩,⟨Z3460,(R (R Z7184 u11 11) u75 75),Z3460,Z3460⟩⟩,⟨⟨Z739,Z4757,Z739,Z739⟩,⟨Z1749,Z5727,Z1749,Z1749⟩,⟨(R u112 Z2483 112),Z6704,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3875,(R (R (R Z7316 u11 11) u75 75) u82 82),Z3875,Z3875⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5140,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u54 Z1934 54),Z5930,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2873,(R (R Z6805 u68 68) u82 82),Z2873,Z2873⟩,⟨Z4128,Z7452,Z4128,Z4128⟩⟩⟩,⟨⟨⟨Z287,Z4370,(R Z7697 u89 89),Z287⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5378,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R Z2183 u110 110),(R (R Z6256 u11 11) u75 75),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u54 Z3176 54),(R Z7069 u83 83),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z509,Z4570,Z509,Z509⟩,⟨(R u32 Z1574 32),Z5534,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,(R Z6504 u89 89),Z2335,Z2335⟩,⟨Z3591,(R Z7218 u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4854,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u3 Z1783 3),Z5765,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2647,(R (R Z6734 u68 68) u82 82),Z2647,Z2647⟩,⟨Z3986,(R (R (R Z7346 u11 11) u75 75) u89 89),Z3986,Z3986⟩⟩,⟨⟨Z1194,Z5185,Z1194,Z1194⟩,⟨Z1991,(R Z6016 u68 68),Z1991,Z1991⟩,⟨Z2990,(R (R Z6836 u68 68) u89 89),Z2990,Z2990⟩,⟨Z4178,(R (R Z7515 u82 82) u89 89),Z4178,Z4178⟩⟩⟩,⟨⟨⟨Z309,Z4430,(R Z7720 u89 89),Z309⟩,⟨(R u96 Z1450 96),(R Z5417 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,(R Z6294 u82 82),Z2223,Z2223⟩,⟨Z3236,(R Z7098 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z634,Z4626,Z634,Z634⟩,⟨(R u32 Z1627 32),Z5582,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),Z6557,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3684,(R Z7247 u89 89),Z3684,Z3684⟩⟩,⟨⟨Z989,Z5007,Z989,Z989⟩,⟨Z1846,Z5811,Z1846,Z1846⟩,⟨(R u113 Z2718 113),(R Z6755 u68 68),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4038,(R (R Z7377 u11 11) u75 75),Z4038,Z4038⟩⟩,⟨⟨(R u32 Z1221 32),(R Z5234 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2023,Z6076,Z2023,Z2023⟩,⟨Z3035,(R Z6883 u68 68),Z3035,Z3035⟩,⟨Z4234,(R Z7549 u82 82),Z4234,Z4234⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4254,(R Z7561 u82 82),(R u65 Z21 65)⟩,⟨(R u96 Z1238 96),(R Z5257 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2028 u104 104),Z6100,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z3051 u115 115) u121 121) u127 127),Z6897,(R (R (R Z3051 u115 115) u121 121) u127 127),(R (R (R Z3051 u115 115) u121 121) u127 127)⟩⟩,⟨⟨Z335,Z4442,Z7734,Z335⟩,⟨(R u96 Z1458 96),Z5429,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z6312,Z2236,Z2236⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7104 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z651,(R Z4646 u127 127),Z651,Z651⟩,⟨(R u32 Z1642 32),Z5603,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6572,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3719,Z7262,Z3719,Z3719⟩⟩,⟨⟨Z999,Z5058,Z999,Z999⟩,⟨(R (R Z1866 u68 68) u104 104),Z5819,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u54 Z2749 54),(R Z6762 u68 68),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z4058,(R (R Z7386 u11 11) u75 75),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4290,(R Z7593 u83 83),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1315,Z5293,Z1315,Z1315⟩,⟨Z2110,Z6156,Z2110,Z2110⟩,⟨Z3094,(R Z6950 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4490,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1515 u89 89),Z5476,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2261 48),(R Z6364 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3433,Z7167,Z3433,Z3433⟩⟩,⟨⟨Z695,(R Z4718 u127 127),Z695,Z695⟩,⟨(R u96 Z1658 96),(R Z5692 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2453 u127 127),Z6648,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3830,(R (R Z7303 u11 11) u75 75),Z3830,Z3830⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5093,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1919,Z5866,Z1919,Z1919⟩,⟨Z2823,(R Z6783 u68 68),Z2823,Z2823⟩,⟨Z4094,(R Z7419 u83 83),Z4094,Z4094⟩⟩⟩,⟨⟨⟨Z262,Z4336,(R Z7621 u83 83),Z262⟩,⟨Z1360,Z5359,Z1360,Z1360⟩,⟨Z2162,Z6224,Z2162,Z2162⟩,⟨(R (R Z3152 u121 121) u127 127),Z7050,(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z492,Z4538,Z492,Z492⟩,⟨(R u96 Z1547 96),Z5500,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2306,(R Z6420 u83 83),Z2306,Z2306⟩,⟨Z3467,(R (R Z7204 u82 82) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R Z749 u11 11),(R Z4783 u127 127),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1755,Z5743,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z6714 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3881,(R (R (R Z7322 u11 11) u75 75) u83 83),Z3881,Z3881⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5146,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1957,(R Z5964 u68 68),Z1957,Z1957⟩,⟨Z2946,(R (R Z6812 u68 68) u83 83),Z2946,Z2946⟩,⟨Z4146,(R (R (R Z7490 u82 82) u83 83) u89 89),Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z292,Z4386,(R Z7703 u89 89),Z292⟩,⟨(R u32 Z1420 32),Z5394,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R (R Z6266 u11 11) u75 75),Z2189,Z2189⟩,⟨(R Z3207 u110 110),Z7078,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z588 u11 11),(R Z4588 u127 127),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1579 32),Z5547,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,(R Z6525 u89 89),Z2340,Z2340⟩,⟨Z3617,(R Z7224 u83 83),Z3617,Z3617⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4904,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5786,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2665,(R Z6741 u68 68),Z2665,Z2665⟩,⟨Z4002,(R (R (R Z7352 u11 11) u75 75) u89 89),Z4002,Z4002⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5208,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2001,Z6036,Z2001,Z2001⟩,⟨(R Z2995 u121 121),(R Z6850 u68 68),(R Z2995 u121 121),(R Z2995 u121 121)⟩,⟨Z4202,(R Z7524 u82 82),Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4264,(R Z7566 u82 82),(R u65 Z29 65)⟩,⟨(R u96 Z1245 96),Z5261,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z6110,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3061,(R Z6903 u82 82),Z3061,Z3061⟩⟩,⟨⟨(R Z347 u67 67),Z4452,Z7747,(R Z347 u67 67)⟩,⟨(R u21 Z1474 21),Z5455,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2240 u75 75),Z6328,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3331,(R Z7122 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z663,Z4662,Z663,Z663⟩,⟨(R u96 Z1646 96),Z5623,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z6600,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3739,Z7280,Z3739,Z3739⟩⟩,⟨⟨Z1009,Z5063,Z1009,Z1009⟩,⟨Z1871,Z5832,Z1871,Z1871⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R (R (R Z6766 u11 11) u68 68) u75 75) u83 83),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,⟨Z4066,(R (R Z7395 u11 11) u75 75),Z4066,Z4066⟩⟩⟩,⟨⟨⟨Z158,Z4306,(R Z7599 u83 83),Z158⟩,⟨Z1327,Z5305,Z1327,Z1327⟩,⟨(R Z2130 u121 121),(R (R Z6170 u11 11) u75 75),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3101,(R Z6956 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),Z4502,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1519,(R Z5480 u127 127),Z1519,Z1519⟩,⟨(R u112 Z2275 112),(R Z6380 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3439,(R (R (R Z7175 u11 11) u75 75) u83 83),Z3439,Z3439⟩⟩,⟨⟨Z705,(R Z4730 u127 127),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5709,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),Z6668,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3859,(R (R (R (R Z7307 u11 11) u75 75) u82 82) u83 83),Z3859,Z3859⟩⟩,⟨⟨(R u21 Z1100 21),Z5104,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1924,(R Z5870 u127 127),Z1924,Z1924⟩,⟨(R (R Z2838 u115 115) u127 127),(R (R Z6796 u68 68) u82 82),(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,⟨Z4106,(R Z7436 u89 89),Z4106,Z4106⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4346,(R Z7632 u83 83),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1375,Z5369,Z1375,Z1375⟩,⟨Z2170,(R (R (R Z6238 u11 11) u75 75) u82 82),Z2170,Z2170⟩,⟨(R Z3156 u121 121),(R (R (R Z7057 u11 11) u75 75) u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z500,Z4554,Z500,Z500⟩,⟨(R u96 Z1557 96),Z5504,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,(R Z6433 u83 83),Z2315,Z2315⟩,⟨Z3536,(R Z7208 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R Z771 u75 75),Z4802,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1760,Z5747,Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R Z6724 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3885,(R (R (R Z7326 u11 11) u75 75) u83 83),Z3885,Z3885⟩⟩,⟨⟨(R u21 Z1159 21),Z5161,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z5978 u68 68) u83 83),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z2965,(R (R Z6817 u68 68) u83 83),Z2965,Z2965⟩,⟨Z4158,(R (R Z7494 u82 82) u83 83),Z4158,Z4158⟩⟩⟩,⟨⟨⟨Z296,Z4402,(R Z7708 u89 89),Z296⟩,⟨(R u32 Z1430 32),Z5410,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2206,(R (R Z6280 u11 11) u75 75),Z2206,Z2206⟩,⟨Z3225,(R Z7085 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R Z614 u75 75),Z4598,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1599 96),Z5562,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2344 u110 110),Z6535,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3652,(R Z7239 u89 89),Z3652,Z3652⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z4926,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1822,Z5794,Z1822,Z1822⟩,⟨Z2673,(R Z6747 u68 68),Z2673,Z2673⟩,⟨Z4014,(R (R Z7359 u11 11) u75 75),Z4014,Z4014⟩⟩,⟨⟨(R u32 Z1209 32),Z5217,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,Z6044,Z2016,Z2016⟩,⟨Z2999,(R Z6870 u68 68),Z2999,Z2999⟩,⟨Z4212,(R Z7533 u82 82),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4272,(R (R Z7581 u83 83) u89 89),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5265,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),(R Z6116 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3080,Z6914,Z3080,Z3080⟩⟩,⟨⟨(R Z352 u67 67),(R Z4466 u127 127),Z7775,(R Z352 u67 67)⟩,⟨(R u21 Z1484 21),Z5461,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2247 48),Z6344,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3339,Z7141,Z3339,Z3339⟩⟩,⟨⟨Z668,Z4678,Z668,Z668⟩,⟨(R u96 Z1650 96),(R Z5652 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z6616,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3760,Z7291,Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z5068,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z5837 u127 127),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2795,(R (R (R Z6771 u11 11) u68 68) u75 75),Z2795,Z2795⟩,⟨Z4074,(R Z7404 u82 82),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4316,(R Z7608 u83 83),(R u65 Z221 65)⟩,⟨Z1349,(R Z5312 u127 127),Z1349,Z1349⟩,⟨Z2136,Z6193,Z2136,Z2136⟩,⟨Z3108,(R Z6964 u83 83),Z3108,Z3108⟩⟩,⟨⟨Z471,Z4514,Z471,Z471⟩,⟨(R u32 Z1523 32),Z5490,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R Z6396 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3455,(R (R Z7180 u11 11) u75 75),Z3455,Z3455⟩⟩,⟨⟨(R Z721 u110 110),Z4740,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5721,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2475 112),Z6696,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3863,(R (R (R Z7312 u11 11) u75 75) u82 82),Z3863,Z3863⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),(R Z5137 u127 127),(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u54 Z1930 54),Z5895,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 Z2843 54),(R (R Z6802 u68 68) u82 82),(R u54 Z2843 54),(R u54 Z2843 54)⟩,⟨Z4122,(R Z7442 u89 89),Z4122,Z4122⟩⟩⟩,⟨⟨⟨Z282,Z4362,(R Z7693 u89 89),Z282⟩,⟨(R (R Z1408 u83 83) u89 89),Z5374,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2177,(R (R (R Z6250 u11 11) u75 75) u89 89),Z2177,Z2177⟩,⟨(R u54 Z3166 54),(R (R Z7066 u11 11) u75 75),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z506,Z4564,Z506,Z506⟩,⟨(R u96 Z1561 96),(R Z5508 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2332,(R Z6496 u89 89),Z2332,Z2332⟩,⟨Z3569,(R Z7214 u82 82),Z3569,Z3569⟩⟩,⟨⟨(R Z775 u75 75),Z4811,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1765,(R Z5752 u127 127),Z1765,Z1765⟩,⟨Z2628,(R Z6729 u68 68),Z2628,Z2628⟩,⟨Z3978,(R (R (R Z7331 u11 11) u75 75) u83 83),Z3978,Z3978⟩⟩,⟨⟨(R u21 Z1164 21),Z5179,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1988,(R Z6000 u68 68),Z1988,Z1988⟩,⟨Z2985,(R (R Z6832 u68 68) u89 89),Z2985,Z2985⟩,⟨Z4170,(R (R Z7499 u82 82) u83 83),Z4170,Z4170⟩⟩⟩,⟨⟨⟨Z300,(R Z4418 u127 127),(R Z7715 u89 89),Z300⟩,⟨(R u96 Z1444 96),(R Z5414 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2214 u11 11),(R (R Z6288 u11 11) u75 75),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3233,(R Z7089 u82 82),Z3233,Z3233⟩⟩,⟨⟨Z621,Z4614,Z621,Z621⟩,⟨(R u96 Z1604 96),(R Z5576 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6544,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3672,(R Z7244 u89 89),Z3672,Z3672⟩⟩,⟨⟨(R u3 Z944 3),Z4945,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1839,Z5803,Z1839,Z1839⟩,⟨(R Z2677 u115 115),(R (R Z6751 u68 68) u83 83),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z4024,(R (R Z7370 u11 11) u75 75),Z4024,Z4024⟩⟩,⟨⟨(R u32 Z1216 32),Z5224,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2020,Z6062,Z2020,Z2020⟩,⟨Z3018,(R Z6878 u68 68),Z3018,Z3018⟩,⟨Z4222,(R Z7542 u82 82),Z4222,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4280,(R (R Z7586 u83 83) u89 89),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1309,Z5281,Z1309,Z1309⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6144,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3087,(R (R Z6923 u11 11) u75 75),Z3087,Z3087⟩⟩,⟨⟨Z377,Z4476,Z7791,Z377⟩,⟨Z1502,Z5471,Z1502,Z1502⟩,⟨(R u48 Z2254 48),(R (R Z6352 u82 82) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3395,Z7154,Z3395,Z3395⟩⟩,⟨⟨Z676,Z4702,Z676,Z676⟩,⟨(R u96 Z1654 96),(R Z5679 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6632,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3764,(R (R Z7298 u11 11) u75 75),Z3764,Z3764⟩⟩,⟨⟨(R u21 Z1044 21),(R Z5072 u127 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1901,Z5858,Z1901,Z1901⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z6776 u11 11) u68 68) u75 75),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4082,(R Z7413 u83 83),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4326,(R Z7615 u83 83),(R u65 Z233 65)⟩,⟨(R Z1356 u89 89),Z5323,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2145,Z6205,Z2145,Z2145⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6989 u89 89),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4526,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1533 32),Z5495,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R (R Z6408 u83 83) u89 89),Z2295,Z2295⟩,⟨Z3462,(R (R Z7185 u11 11) u75 75),Z3462,Z3462⟩⟩,⟨⟨Z740,Z4763,Z740,Z740⟩,⟨Z1750,Z5728,Z1750,Z1750⟩,⟨(R u112 (R (R Z2487 u104 104) u110 110) 112),Z6708,(R u112 (R (R Z2487 u104 104) u110 110) 112),(R u112 (R (R Z2487 u104 104) u110 110) 112)⟩,⟨Z3877,(R (R (R Z7317 u11 11) u75 75) u82 82),Z3877,Z3877⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5141,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1936 54),Z5942,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R Z2887 u104 104) u118 118),(R (R (R Z6807 u68 68) u83 83) u89 89),(R (R Z2887 u104 104) u118 118),(R (R Z2887 u104 104) u118 118)⟩,⟨Z4130,Z7453,Z4130,Z4130⟩⟩⟩,⟨⟨⟨Z288,Z4374,(R Z7698 u89 89),Z288⟩,⟨Z1413,(R Z5381 u127 127),Z1413,Z1413⟩,⟨(R Z2184 u110 110),(R (R Z6258 u11 11) u75 75),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3181,Z7072,Z3181,Z3181⟩⟩,⟨⟨Z510,Z4574,Z510,Z510⟩,⟨(R u32 Z1575 32),Z5537,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R Z6508 u89 89),Z2336,Z2336⟩,⟨Z3596,(R Z7219 u83 83),Z3596,Z3596⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4874,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5772,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2648,(R (R Z6735 u68 68) u83 83),Z2648,Z2648⟩,⟨Z3988,(R (R (R Z7347 u11 11) u75 75) u89 89),Z3988,Z3988⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5186 u127 127),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1992,(R Z6020 u68 68),Z1992,Z1992⟩,⟨Z2991,(R (R Z6837 u68 68) u89 89),Z2991,Z2991⟩,⟨Z4182,(R (R Z7516 u82 82) u89 89),Z4182,Z4182⟩⟩⟩,⟨⟨⟨Z310,Z4432,(R Z7721 u89 89),Z310⟩,⟨(R u96 Z1451 96),Z5420,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,(R Z6296 u82 82),Z2226,Z2226⟩,⟨Z3264,(R Z7099 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4630,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1628 32),(R Z5583 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6560,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3707,Z7248,Z3707,Z3707⟩⟩,⟨⟨Z990,Z5014,Z990,Z990⟩,⟨Z1847,Z5812,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z6757 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4042,(R (R Z7380 u11 11) u75 75),Z4042,Z4042⟩⟩,⟨⟨(R u96 Z1229 96),Z5236,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2024 u104 104),Z6080,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z3046 u115 115) u121 121) u127 127),Z6886,(R (R (R Z3046 u115 115) u121 121) u127 127),(R (R (R Z3046 u115 115) u121 121) u127 127)⟩,⟨Z4238,(R Z7550 u82 82),Z4238,Z4238⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4258,(R Z7562 u82 82),(R u65 Z22 65)⟩,⟨(R u96 Z1241 96),Z5258,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2032 48),Z6104,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3052,Z6898,Z3052,Z3052⟩⟩,⟨⟨Z336,Z4444,Z7735,Z336⟩,⟨Z1463,Z5432,Z1463,Z1463⟩,⟨(R Z2237 u75 75),Z6318,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7106 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z652,Z4650,Z652,Z652⟩,⟨(R u96 Z1643 96),Z5615,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z6576,Z2401,Z2401⟩,⟨Z3722,Z7268,Z3722,Z3722⟩⟩,⟨⟨Z1002,Z5059,Z1002,Z1002⟩,⟨(R (R Z1867 u68 68) u104 104),Z5825,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u54 Z2750 54),(R Z6763 u68 68),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z4060,(R (R Z7392 u11 11) u75 75),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4294,(R Z7594 u83 83),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1316,Z5298,Z1316,Z1316⟩,⟨Z2113,Z6160,Z2113,Z2113⟩,⟨Z3098,(R Z6952 u82 82),Z3098,Z3098⟩⟩,⟨⟨(R Z403 u104 104),Z4494,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1516 u85 85),Z5477,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2269 112),(R Z6368 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3434,Z7168,Z3434,Z3434⟩⟩,⟨⟨Z697,(R Z4720 u127 127),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5704 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2457 48),Z6652,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3831,(R (R Z7304 u11 11) u75 75),Z3831,Z3831⟩⟩,⟨⟨Z1095,Z5097,Z1095,Z1095⟩,⟨Z1920,(R Z5867 u127 127),Z1920,Z1920⟩,⟨(R (R Z2834 u115 115) u127 127),(R Z6787 u68 68),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,⟨Z4096,(R Z7422 u83 83),Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z263,Z4338,(R Z7627 u83 83),Z263⟩,⟨Z1362,(R Z5362 u127 127),Z1362,Z1362⟩,⟨Z2164,Z6225,Z2164,Z2164⟩,⟨(R (R Z3153 u121 121) u127 127),(R (R Z7053 u11 11) u75 75),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨Z495,Z4542,Z495,Z495⟩,⟨(R u96 Z1548 96),Z5501,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,(R Z6424 u83 83),Z2312,Z2312⟩,⟨Z3510,(R Z7205 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z764,Z4785,Z764,Z764⟩,⟨Z1756,Z5744,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R (R Z6717 u68 68) u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3882,(R (R (R Z7323 u11 11) u75 75) u83 83),Z3882,Z3882⟩⟩,⟨⟨Z1148,(R Z5147 u127 127),Z1148,Z1148⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z5966 u11 11) u68 68) u75 75),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z2958,(R (R Z6814 u68 68) u83 83),Z2958,Z2958⟩,⟨Z4148,(R (R Z7491 u82 82) u83 83),Z4148,Z4148⟩⟩⟩,⟨⟨⟨Z293,Z4390,(R Z7704 u89 89),Z293⟩,⟨(R u32 Z1424 32),Z5399,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2192,(R (R Z6268 u11 11) u75 75),Z2192,Z2192⟩,⟨(R (R Z3208 u110 110) u118 118),Z7081,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R Z590 u11 11),Z4590,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1580 32),Z5548,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,(R Z6528 u89 89),Z2341,Z2341⟩,⟨Z3618,(R Z7225 u83 83),Z3618,Z3618⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4910,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5787 u127 127),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2670,(R Z6742 u68 68),Z2670,Z2670⟩,⟨Z4006,(R (R Z7353 u11 11) u75 75),Z4006,Z4006⟩⟩,⟨⟨Z1201,Z5209,Z1201,Z1201⟩,⟨Z2002,(R (R Z6038 u11 11) u75 75),Z2002,Z2002⟩,⟨(R Z2996 u121 121),(R Z6852 u68 68),(R Z2996 u121 121),(R Z2996 u121 121)⟩,⟨Z4204,(R Z7525 u82 82),Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4266,(R (R Z7578 u83 83) u89 89),(R u65 Z30 65)⟩,⟨(R u96 Z1247 96),Z5262,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2041 48),Z6111,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3075,(R Z6904 u83 83),Z3075,Z3075⟩⟩,⟨⟨(R Z348 u67 67),Z4454,Z7753,(R Z348 u67 67)⟩,⟨(R u21 Z1477 21),Z5456,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2241 u75 75),Z6334,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3333,(R Z7124 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z665,Z4666,Z665,Z665⟩,⟨(R u96 Z1647 96),Z5634,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z6604,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3741,Z7287,Z3741,Z3741⟩⟩,⟨⟨Z1015,Z5064,Z1015,Z1015⟩,⟨Z1873,Z5833,Z1873,Z1873⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R (R (R Z6768 u11 11) u68 68) u75 75) u89 89),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,⟨Z4068,(R (R Z7397 u11 11) u75 75),Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z159,(R Z4310 u127 127),(R Z7601 u83 83),Z159⟩,⟨Z1328,(R Z5306 u127 127),Z1328,Z1328⟩,⟨(R Z2133 u121 121),(R (R Z6172 u11 11) u75 75),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z3103,(R Z6958 u82 82),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z441 65),Z4506,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1520 32),Z5484,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R Z6388 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3451,(R (R (R Z7177 u11 11) u75 75) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z714,(R Z4732 u127 127),Z714,Z714⟩,⟨Z1712,Z5712,Z1712,Z1712⟩,⟨(R u48 Z2467 48),Z6670,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3860,(R (R (R (R Z7309 u11 11) u75 75) u82 82) u89 89),Z3860,Z3860⟩⟩,⟨⟨(R u21 Z1101 21),Z5110,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1925,(R Z5871 u127 127),Z1925,Z1925⟩,⟨(R (R Z2839 u115 115) u127 127),(R (R Z6797 u68 68) u82 82),(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,⟨Z4110,(R Z7437 u89 89),Z4110,Z4110⟩⟩⟩,⟨⟨⟨Z276,Z4350,(R Z7688 u89 89),Z276⟩,⟨Z1378,Z5370,Z1378,Z1378⟩,⟨Z2171,(R (R (R Z6242 u11 11) u75 75) u83 83),Z2171,Z2171⟩,⟨(R (R Z3157 u121 121) u127 127),(R (R Z7059 u11 11) u75 75),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z501,Z4556,Z501,Z501⟩,⟨(R u96 Z1558 96),(R Z5505 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2316,(R Z6436 u83 83),Z2316,Z2316⟩,⟨Z3543,(R Z7209 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R Z772 u75 75),Z4804,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1761,Z5748,Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R Z6725 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3886,(R (R (R Z7328 u11 11) u75 75) u83 83),Z3886,Z3886⟩⟩,⟨⟨(R u21 Z1160 21),Z5163,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1977,(R (R Z5980 u68 68) u83 83),Z1977,Z1977⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z6829 u68 68) u89 89),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨Z4162,(R (R Z7495 u82 82) u83 83),Z4162,Z4162⟩⟩⟩,⟨⟨⟨Z297,Z4406,(R Z7709 u89 89),Z297⟩,⟨(R u32 Z1431 32),(R Z5411 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2210,(R (R Z6282 u11 11) u75 75),Z2210,Z2210⟩,⟨Z3228,(R Z7086 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4604,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1600 96),Z5563,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2345 u110 110),Z6536,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3656,(R Z7240 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z4930,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1828,Z5798,Z1828,Z1828⟩,⟨Z2674,(R (R (R Z6748 u11 11) u68 68) u75 75),Z2674,Z2674⟩,⟨Z4016,(R (R Z7364 u11 11) u75 75),Z4016,Z4016⟩⟩,⟨⟨(R u32 Z1210 32),Z5218,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2017,(R Z6045 u82 82),Z2017,Z2017⟩,⟨Z3005,(R Z6871 u68 68),Z3005,Z3005⟩,⟨Z4214,(R Z7535 u82 82),Z4214,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4274,(R (R Z7582 u83 83) u89 89),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5266,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),(R Z6119 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3081,Z6915,Z3081,Z3081⟩⟩,⟨⟨Z356,(R Z4468 u127 127),Z7781,Z356⟩,⟨Z1485,Z5462,Z1485,Z1485⟩,⟨(R u48 Z2248 48),Z6346,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3392,Z7145,Z3392,Z3392⟩⟩,⟨⟨Z669,Z4682,Z669,Z669⟩,⟨(R u96 Z1651 96),Z5658,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z6620,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3761,(R (R (R Z7293 u11 11) u75 75) u82 82),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z5069,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5848,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2796,(R (R (R Z6772 u11 11) u68 68) u75 75),Z2796,Z2796⟩,⟨Z4076,(R Z7409 u82 82),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4318,(R Z7611 u83 83),(R u65 Z225 65)⟩,⟨Z1352,Z5313,Z1352,Z1352⟩,⟨Z2138,Z6196,Z2138,Z2138⟩,⟨Z3109,(R Z6965 u83 83),Z3109,Z3109⟩⟩,⟨⟨Z472,Z4516,Z472,Z472⟩,⟨(R u32 Z1530 32),Z5491,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),(R Z6398 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3456,(R (R Z7181 u11 11) u75 75),Z3456,Z3456⟩⟩,⟨⟨(R Z723 u110 110),Z4751,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5722,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2476 112),Z6698,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3864,(R (R (R Z7313 u11 11) u75 75) u82 82),Z3864,Z3864⟩⟩,⟨⟨(R u54 Z1113 54),Z5138,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1931,Z5914,Z1931,Z1931⟩,⟨(R u54 Z2844 54),(R (R Z6803 u68 68) u82 82),(R u54 Z2844 54),(R u54 Z2844 54)⟩,⟨Z4124,Z7445,Z4124,Z4124⟩⟩⟩,⟨⟨⟨Z283,(R Z4366 u127 127),(R Z7694 u89 89),Z283⟩,⟨(R (R Z1409 u75 75) u89 89),Z5376,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2178,(R (R (R Z6252 u11 11) u75 75) u89 89),Z2178,Z2178⟩,⟨(R u54 Z3167 54),(R (R Z7067 u11 11) u75 75),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z507,Z4566,Z507,Z507⟩,⟨Z1572,Z5526,Z1572,Z1572⟩,⟨Z2333,(R Z6497 u89 89),Z2333,Z2333⟩,⟨Z3572,(R (R Z7216 u83 83) u89 89),Z3572,Z3572⟩⟩,⟨⟨Z777,(R Z4812 u127 127),Z777,Z777⟩,⟨Z1770,Z5759,Z1770,Z1770⟩,⟨Z2645,(R Z6731 u68 68),Z2645,Z2645⟩,⟨Z3982,(R (R (R Z7344 u11 11) u75 75) u89 89),Z3982,Z3982⟩⟩,⟨⟨Z1173,Z5183,Z1173,Z1173⟩,⟨Z1989,(R Z6004 u68 68),Z1989,Z1989⟩,⟨Z2988,(R (R Z6833 u68 68) u89 89),Z2988,Z2988⟩,⟨Z4172,(R (R Z7513 u82 82) u89 89),Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4422,(R Z7717 u89 89),(R u3 Z305 3)⟩,⟨(R u96 Z1445 96),Z5415,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,(R (R Z6292 u11 11) u75 75),Z2217,Z2217⟩,⟨Z3234,(R Z7091 u82 82),Z3234,Z3234⟩⟩,⟨⟨Z622,(R Z4618 u127 127),Z622,Z622⟩,⟨(R u96 Z1606 96),Z5577,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z6548,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3680,(R Z7245 u89 89),Z3680,Z3680⟩⟩,⟨⟨(R u3 Z953 3),Z4957,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1840,Z5805,Z1840,Z1840⟩,⟨(R Z2678 u115 115),(R (R Z6753 u68 68) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z4026,(R (R Z7375 u11 11) u75 75),Z4026,Z4026⟩⟩,⟨⟨(R u32 Z1218 32),Z5230,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z6064,Z2021,Z2021⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z6881 u68 68),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨Z4226,(R Z7545 u82 82),Z4226,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4282,(R Z7588 u83 83),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1312,Z5283,Z1312,Z1312⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6148,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3088,(R (R Z6930 u11 11) u75 75),Z3088,Z3088⟩⟩,⟨⟨Z378,Z4478,Z7792,Z378⟩,⟨Z1508,(R Z5472 u127 127),Z1508,Z1508⟩,⟨(R u48 Z2255 48),(R Z6361 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3397,Z7157,Z3397,Z3397⟩⟩,⟨⟨Z678,(R Z4706 u127 127),Z678,Z678⟩,⟨(R u96 Z1655 96),Z5681,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z6640,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3826,(R (R Z7299 u11 11) u75 75),Z3826,Z3826⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5077,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1905,(R Z5862 u127 127),Z1905,Z1905⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z6777 u11 11) u68 68) u75 75),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4084,(R Z7414 u83 83),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4330,(R Z7617 u83 83),(R u65 Z238 65)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5330,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2146,Z6208,Z2146,Z2146⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7037 u11 11) u75 75),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z488,Z4530,Z488,Z488⟩,⟨(R u32 Z1534 32),Z5496,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2300,(R Z6409 u83 83),Z2300,Z2300⟩,⟨Z3463,(R (R Z7186 u11 11) u75 75),Z3463,Z3463⟩⟩,⟨⟨(R Z745 u11 11),(R Z4767 u127 127),(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1752,(R Z5731 u127 127),Z1752,Z1752⟩,⟨(R u113 Z2507 113),Z6710,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3878,(R (R (R Z7318 u11 11) u75 75) u82 82),Z3878,Z3878⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5143,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u54 Z1941 54),(R Z5955 u68 68),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R (R Z2890 u104 104) u118 118),(R (R Z6808 u68 68) u83 83),(R (R Z2890 u104 104) u118 118),(R (R Z2890 u104 104) u118 118)⟩,⟨Z4134,Z7454,Z4134,Z4134⟩⟩⟩,⟨⟨⟨Z289,Z4378,(R Z7699 u89 89),Z289⟩,⟨(R u32 Z1414 32),Z5386,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2185 u110 110),(R (R Z6260 u11 11) u75 75),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3191,Z7073,Z3191,Z3191⟩⟩,⟨⟨Z511,Z4578,Z511,Z511⟩,⟨(R u32 Z1576 32),Z5538,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,(R Z6512 u89 89),Z2337,Z2337⟩,⟨Z3614,(R Z7220 u83 83),Z3614,Z3614⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4879,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z5779,Z1796,Z1796⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z6737 u68 68) u89 89),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3990,(R (R (R Z7349 u11 11) u75 75) u89 89),Z3990,Z3990⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z5192 u127 127),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1993,(R Z6024 u68 68),Z1993,Z1993⟩,⟨Z2992,(R Z6842 u68 68),Z2992,Z2992⟩,⟨Z4190,(R (R Z7518 u82 82) u89 89),Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4434,(R Z7727 u89 89),(R u3 Z319 3)⟩,⟨(R u96 Z1452 96),Z5426,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2227,(R Z6306 u89 89),Z2227,Z2227⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7100 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z647,Z4634,Z647,Z647⟩,⟨(R u32 Z1629 32),Z5584,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6564,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3708,Z7251,Z3708,Z3708⟩⟩,⟨⟨Z991,(R Z5053 u127 127),Z991,Z991⟩,⟨Z1852,(R Z5813 u127 127),Z1852,Z1852⟩,⟨(R u113 Z2724 113),(R Z6758 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨(R Z4046 u127 127),(R (R Z7381 u11 11) u75 75),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R u96 Z1232 96),Z5242,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2025 u104 104),Z6088,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z3047 u115 115) u121 121) u127 127),(R Z6887 u82 82),(R (R (R Z3047 u115 115) u121 121) u127 127),(R (R (R Z3047 u115 115) u121 121) u127 127)⟩,⟨Z4242,(R Z7551 u82 82),Z4242,Z4242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4260,(R Z7563 u82 82),(R u65 Z23 65)⟩,⟨(R u96 Z1242 96),Z5259,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R (R Z6106 u11 11) u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3054,(R (R Z6901 u11 11) u75 75),Z3054,Z3054⟩⟩,⟨⟨Z342,Z4446,Z7737,Z342⟩,⟨Z1466,Z5441,Z1466,Z1466⟩,⟨(R Z2238 u75 75),Z6320,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7119 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z654,Z4654,Z654,Z654⟩,⟨(R u96 Z1644 96),Z5618,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z6580,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3733,Z7275,Z3733,Z3733⟩⟩,⟨⟨Z1005,Z5060,Z1005,Z1005⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5827 u127 127),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u54 Z2754 54),(R (R (R Z6764 u11 11) u68 68) u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z4062,(R (R Z7393 u11 11) u75 75),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z4298,(R Z7597 u83 83),(R u3 Z146 3)⟩,⟨Z1317,Z5303,Z1317,Z1317⟩,⟨Z2116,Z6164,Z2116,Z2116⟩,⟨Z3099,(R Z6953 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z4496,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5478,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6372 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3436,Z7169,Z3436,Z3436⟩⟩,⟨⟨Z702,Z4722,Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5706 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2458 48),Z6660,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3832,(R (R Z7305 u11 11) u75 75),Z3832,Z3832⟩⟩,⟨⟨(R u21 Z1096 21),Z5100,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1922,(R Z5868 u127 127),Z1922,Z1922⟩,⟨(R (R Z2835 u115 115) u127 127),(R (R (R Z6793 u68 68) u82 82) u83 83),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,⟨Z4098,(R Z7434 u89 89),Z4098,Z4098⟩⟩⟩,⟨⟨⟨Z267,Z4342,(R Z7630 u83 83),Z267⟩,⟨Z1369,Z5363,Z1369,Z1369⟩,⟨Z2165,(R (R Z6234 u11 11) u75 75),Z2165,Z2165⟩,⟨(R (R Z3154 u121 121) u127 127),(R (R (R Z7054 u11 11) u75 75) u82 82),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨Z497,Z4546,Z497,Z497⟩,⟨(R u96 Z1549 96),(R Z5502 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,(R Z6426 u83 83),Z2313,Z2313⟩,⟨Z3512,(R Z7206 u82 82),Z3512,Z3512⟩⟩,⟨⟨Z765,Z4799,Z765,Z765⟩,⟨Z1757,Z5745,Z1757,Z1757⟩,⟨(R u113 Z2520 113),(R (R Z6718 u68 68) u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3883,(R (R (R Z7324 u11 11) u75 75) u83 83),Z3883,Z3883⟩⟩,⟨⟨(R u21 Z1149 21),Z5150,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z5968 u11 11) u68 68) u75 75),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2959,(R (R Z6815 u68 68) u83 83),Z2959,Z2959⟩,⟨Z4150,(R (R Z7492 u82 82) u83 83),Z4150,Z4150⟩⟩⟩,⟨⟨⟨Z294,Z4394,(R Z7705 u89 89),Z294⟩,⟨(R u32 Z1425 32),Z5408,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2201,(R (R Z6272 u11 11) u75 75),Z2201,Z2201⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7082 u82 82) u83 83),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z591,Z4594,Z591,Z591⟩,⟨(R u32 Z1581 32),Z5551,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2342 u110 110),(R Z6532 u89 89),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3619,(R Z7226 u83 83),Z3619,Z3619⟩⟩,⟨⟨Z894,Z4911,Z894,Z894⟩,⟨Z1818,(R Z5788 u127 127),Z1818,Z1818⟩,⟨Z2671,(R Z6744 u68 68),Z2671,Z2671⟩,⟨Z4010,(R (R Z7355 u11 11) u75 75),Z4010,Z4010⟩⟩,⟨⟨(R u32 Z1203 32),Z5211,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2014,(R (R Z6040 u11 11) u75 75),Z2014,Z2014⟩,⟨(R Z2997 u121 121),(R Z6855 u68 68),(R Z2997 u121 121),(R Z2997 u121 121)⟩,⟨Z4206,(R Z7528 u82 82),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4268,(R (R Z7579 u83 83) u89 89),(R u65 Z31 65)⟩,⟨Z1255,Z5263,Z1255,Z1255⟩,⟨(R u48 Z2045 48),(R Z6114 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3077,(R Z6906 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R Z349 u67 67),Z4458,Z7755,(R Z349 u67 67)⟩,⟨(R u21 Z1480 21),Z5459,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2242,Z6336,Z2242,Z2242⟩,⟨Z3335,(R Z7125 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z666,(R Z4670 u127 127),Z666,Z666⟩,⟨(R u96 Z1648 96),Z5636,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z6606,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3758,Z7288,Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z5065,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5835,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R (R Z6769 u11 11) u68 68) u75 75),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,⟨Z4070,(R (R Z7400 u82 82) u89 89),Z4070,Z4070⟩⟩⟩,⟨⟨⟨Z160,(R Z4312 u127 127),(R Z7602 u83 83),Z160⟩,⟨Z1330,Z5308,Z1330,Z1330⟩,⟨(R Z2134 u121 121),Z6174,(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z3104,(R Z6961 u83 83),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z450 65),(R Z4510 u127 127),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1521 32),Z5486,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R Z6392 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3452,(R (R Z7178 u11 11) u75 75),Z3452,Z3452⟩⟩,⟨⟨(R Z719 u110 110),Z4736,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1723,Z5713,Z1723,Z1723⟩,⟨(R u48 Z2471 48),Z6672,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3861,(R (R (R Z7310 u11 11) u75 75) u82 82),Z3861,Z3861⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5116,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R u54 Z1927 54),(R Z5872 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2840,(R (R Z6799 u68 68) u82 82),Z2840,Z2840⟩,⟨Z4114,(R Z7438 u89 89),Z4114,Z4114⟩⟩⟩,⟨⟨⟨Z277,Z4354,(R Z7689 u89 89),Z277⟩,⟨(R Z1385 u11 11),Z5371,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2172,(R (R (R Z6243 u11 11) u75 75) u83 83),Z2172,Z2172⟩,⟨Z3158,(R (R Z7060 u11 11) u75 75),Z3158,Z3158⟩⟩,⟨⟨Z504,Z4558,Z504,Z504⟩,⟨(R u96 Z1559 96),Z5506,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,(R Z6444 u83 83),Z2318,Z2318⟩,⟨Z3564,(R Z7211 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R Z773 u75 75),Z4806,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1762,Z5750,Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R Z6727 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3974,(R (R (R Z7329 u11 11) u75 75) u83 83),Z3974,Z3974⟩⟩,⟨⟨(R u21 Z1161 21),Z5167,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1978,(R Z5992 u68 68),Z1978,Z1978⟩,⟨Z2983,(R (R Z6830 u68 68) u89 89),Z2983,Z2983⟩,⟨Z4164,(R (R Z7497 u82 82) u83 83),Z4164,Z4164⟩⟩⟩,⟨⟨⟨Z298,Z4410,(R Z7711 u89 89),Z298⟩,⟨(R u32 Z1432 32),Z5412,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2211 u11 11),(R (R Z6284 u11 11) u75 75),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3229,(R Z7087 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R Z617 u68 68),Z4606,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1601 96),Z5564,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2346 u110 110),Z6540,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3658,(R Z7241 u89 89),Z3658,Z3658⟩⟩,⟨⟨Z941,Z4932,Z941,Z941⟩,⟨Z1834,Z5799,Z1834,Z1834⟩,⟨(R Z2675 u115 115),(R Z6749 u68 68),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z4018,(R (R Z7368 u11 11) u75 75),Z4018,Z4018⟩⟩,⟨⟨(R u32 Z1212 32),Z5220,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2018,(R Z6046 u82 82),Z2018,Z2018⟩,⟨Z3006,(R Z6872 u68 68),Z3006,Z3006⟩,⟨Z4216,(R Z7536 u82 82),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4276,(R (R Z7584 u83 83) u89 89),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z5267 u127 127),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨Z3082,(R (R (R Z6918 u11 11) u75 75) u82 82),Z3082,Z3082⟩⟩,⟨⟨Z357,Z4470,Z7783,Z357⟩,⟨(R u21 Z1486 21),(R Z5463 u127 127),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2249 48),Z6348,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3393,Z7148,Z3393,Z3393⟩⟩,⟨⟨Z670,Z4686,Z670,Z670⟩,⟨(R u96 Z1652 96),(R Z5662 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),Z6624,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3762,(R (R (R Z7294 u11 11) u75 75) u83 83),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5070,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z1899,(R Z5852 u127 127),Z1899,Z1899⟩,⟨Z2797,(R (R (R Z6773 u11 11) u68 68) u75 75),Z2797,Z2797⟩,⟨Z4078,(R Z7410 u82 82),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4322,(R Z7612 u83 83),(R u65 Z227 65)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5317,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2140,Z6202,Z2140,Z2140⟩,⟨Z3115,(R Z6967 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z475,Z4518,Z475,Z475⟩,⟨(R u32 Z1531 32),Z5492,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),(R Z6400 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3458,(R (R Z7182 u11 11) u75 75),Z3458,Z3458⟩⟩,⟨⟨Z724,Z4753,Z724,Z724⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5723,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2482 112),Z6700,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3874,(R (R (R Z7314 u11 11) u75 75) u82 82),Z3874,Z3874⟩⟩,⟨⟨(R u54 Z1114 54),Z5139,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u54 Z1932 54),Z5922,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2865,(R (R Z6804 u68 68) u82 82),Z2865,Z2865⟩,⟨Z4126,Z7446,Z4126,Z4126⟩⟩⟩,⟨⟨⟨Z286,(R Z4368 u127 127),(R Z7695 u89 89),Z286⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5377,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2182,(R (R Z6254 u11 11) u75 75),Z2182,Z2182⟩,⟨(R u54 Z3175 54),(R Z7068 u82 82),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z508,Z4568,Z508,Z508⟩,⟨(R u32 Z1573 32),Z5529,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,(R Z6499 u89 89),Z2334,Z2334⟩,⟨Z3589,(R Z7217 u83 83),Z3589,Z3589⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4848 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1774 3),Z5764,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2646,(R (R (R Z6732 u11 11) u68 68) u75 75),Z2646,Z2646⟩,⟨Z3984,(R (R (R Z7345 u11 11) u75 75) u89 89),Z3984,Z3984⟩⟩,⟨⟨Z1184,Z5184,Z1184,Z1184⟩,⟨Z1990,(R Z6008 u68 68),Z1990,Z1990⟩,⟨Z2989,(R (R Z6835 u68 68) u89 89),Z2989,Z2989⟩,⟨Z4174,(R (R Z7514 u82 82) u89 89),Z4174,Z4174⟩⟩⟩,⟨⟨⟨Z308,Z4426,(R Z7719 u89 89),Z308⟩,⟨(R u96 Z1446 96),(R Z5416 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2218,(R Z6293 u82 82),Z2218,Z2218⟩,⟨Z3235,(R (R Z7096 u83 83) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z628,Z4622,Z628,Z628⟩,⟨(R Z1624 u127 127),Z5581,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2352 48),Z6556,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3682,(R Z7246 u89 89),Z3682,Z3682⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z5001 u127 127),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1843,Z5807,Z1843,Z1843⟩,⟨(R Z2679 u115 115),(R Z6754 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z4034,(R (R Z7376 u11 11) u75 75),Z4034,Z4034⟩⟩,⟨⟨(R u32 Z1219 32),Z5231,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,Z6074,Z2022,Z2022⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6882 u68 68),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨Z4230,(R Z7548 u82 82),Z4230,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4286,(R Z7590 u83 83),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1313,Z5287,Z1313,Z1313⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6153,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3092,(R (R Z6931 u11 11) u75 75),Z3092,Z3092⟩⟩,⟨⟨Z379,Z4482,Z7820,Z379⟩,⟨(R (R Z1513 u85 85) u89 89),Z5473,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R Z6362 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3399,Z7159,Z3399,Z3399⟩⟩,⟨⟨Z692,Z4710,Z692,Z692⟩,⟨(R u96 Z1656 96),Z5683,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6641,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3827,(R (R Z7300 u11 11) u75 75),Z3827,Z3827⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5083,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1911,Z5863,Z1911,Z1911⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z6778 u11 11) u68 68) u75 75),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4086,(R Z7415 u83 83),Z4086,Z4086⟩⟩⟩,⟨⟨⟨Z247,Z4332,(R Z7619 u83 83),Z247⟩,⟨(R (R Z1358 u82 82) u89 89),Z5336,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2156,Z6221,Z2156,Z2156⟩,⟨Z3141,(R Z7042 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z489,Z4534,Z489,Z489⟩,⟨(R u32 Z1535 32),(R Z5498 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2303,(R Z6412 u83 83),Z2303,Z2303⟩,⟨Z3464,(R Z7191 u89 89),Z3464,Z3464⟩⟩,⟨⟨(R Z747 u11 11),Z4773,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1753,Z5733,Z1753,Z1753⟩,⟨(R u113 Z2509 113),Z6712,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3879,(R (R (R Z7319 u11 11) u75 75) u82 82),Z3879,Z3879⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5144,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1943 54),(R Z5956 u68 68),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R Z2891 u104 104),(R (R Z6809 u68 68) u83 83),(R Z2891 u104 104),(R Z2891 u104 104)⟩,⟨Z4138,Z7460,Z4138,Z4138⟩⟩⟩,⟨⟨⟨Z290,Z4382,(R Z7701 u89 89),Z290⟩,⟨(R u32 Z1418 32),Z5388,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2187 u110 110),(R (R Z6262 u11 11) u75 75),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3205 u110 110) u118 118),Z7074,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z565,Z4582,Z565,Z565⟩,⟨(R u32 Z1577 32),Z5540,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,(R Z6520 u89 89),Z2338,Z2338⟩,⟨Z3615,(R Z7221 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4901,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1812 u115 115),Z5784,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6739 u68 68),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3994,(R (R (R Z7350 u11 11) u75 75) u89 89),Z3994,Z3994⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5197,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1996,(R Z6026 u68 68),Z1996,Z1996⟩,⟨(R Z2993 u121 121),(R Z6844 u68 68),(R Z2993 u121 121),(R Z2993 u121 121)⟩,⟨Z4194,(R (R Z7521 u82 82) u89 89),Z4194,Z4194⟩⟩⟩,⟨⟨⟨Z320,Z4436,(R Z7728 u89 89),Z320⟩,⟨(R u96 Z1456 96),Z5427,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2229,(R Z6308 u89 89),Z2229,Z2229⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7101 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z648,Z4638,Z648,Z648⟩,⟨(R u32 Z1631 32),(R Z5585 u127 127),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2362 48),Z6568,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3710,Z7253,Z3710,Z3710⟩⟩,⟨⟨Z992,(R Z5056 u127 127),Z992,Z992⟩,⟨Z1858,Z5814,Z1858,Z1858⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6760 u68 68),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z4050,(R (R Z7382 u11 11) u75 75),Z4050,Z4050⟩⟩,⟨⟨(R u96 Z1235 96),Z5247,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2026 u104 104),Z6092,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z6888 u83 83),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z4246,(R Z7553 u82 82),Z4246,Z4246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32282 ok32282)
