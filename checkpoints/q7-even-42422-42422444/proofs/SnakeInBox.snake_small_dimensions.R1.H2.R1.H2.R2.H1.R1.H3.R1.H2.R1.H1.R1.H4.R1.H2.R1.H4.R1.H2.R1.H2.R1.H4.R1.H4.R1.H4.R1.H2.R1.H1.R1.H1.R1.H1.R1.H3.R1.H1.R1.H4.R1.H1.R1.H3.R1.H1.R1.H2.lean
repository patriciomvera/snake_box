import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s15042 : Store4 := (node (node (node (node (node (lf 1204363) (lf 113813078204559) (lf 3391821) (lf 1157562556342026308)) (node (lf 86871620378770) (lf 135804116164759) (lf 98966986260532) (lf 891802895702867982)) (node (lf 16174686353) (lf 66528037642313) (lf 1144026467216113740) (lf 7453367393773962166294)) (node (lf 48933166964805) (lf 2039929) (lf 1157509776159227918) (lf 1126034058268065908))) (node (node (lf 10403045515) (lf 14027432081) (lf 3473789) (lf 1157554862176436328)) (node (lf 120407060603019) (lf 16711885013) (lf 117658683932758) (lf 945838390622994452)) (node (lf 417819) (lf 8389533805) (lf 1144050656471924856) (lf 1062939682348564506)) (node (lf 15638012101) (lf 139654823035098) (lf 141303753916436) (lf 8707773037675025088580))) (node (node (lf 43432789811215) (lf 8929206034056095482002) (lf 927831143637172248) (lf 76969169551372)) (node (lf 103364831715468) (lf 120410617757850) (lf 9371648634557661675544) (lf 111061680865300)) (node (lf 2105533) (lf 13577380161132188991568) (lf 1144026463994871884) (lf 127554355527730)) (node (lf 8634058124478159274122) (lf 1056895) (lf 1157540563290570778) (lf 8634058124478159274122))) (node (node (lf 14026940559) (lf 65426915254355) (lf 963859941058854942) (lf 1125990076192342028)) (node (lf 1319071) (lf 140751985574048) (lf 9372062967922403770396) (lf 90170020216854)) (node (lf 116561655931074) (lf 136355885498548) (lf 141304022384673) (lf 1098987171736354886)) (node (lf 130306155323533) (lf 3490073) (lf 141303620075636) (lf 130306155323533)))) (node (node (node (lf 106663500726410) (lf 114363102445710) (lf 3514795) (lf 1157559257941311558)) (node (lf 1261056276323049494) (lf 1108004270019068054) (lf 1117002669690388552) (lf 1062939681543258126)) (node (lf 103366442524836) (lf 65978214719560) (lf 1117005968963469390) (lf 9224254824853300346902)) (node (lf 12101532535098593321028) (lf 13872528070710259515480) (lf 141296774037518) (lf 1126007667169984562))) (node (node (lf 1155085) (lf 8855378520966094717072) (lf 3408255) (lf 1157559260491448428)) (node (lf 981871590655615122) (lf 16711884953) (lf 131954482577520) (lf 1125982378402168852)) (node (lf 172631513251866) (lf 131957302051020) (lf 1144013269855338548) (lf 882790193923768346)) (node (lf 1663051) (lf 68727732084845) (lf 1157540563022135318) (lf 8707773038774536716358))) (node (node (lf 113810124972175) (lf 64327135158293) (lf 89620399226904) (lf 7231799293808627335180)) (node (lf 10551960966121102983182) (lf 6241755165) (lf 9371909843336049639448) (lf 134151425392660)) (node (lf 2105505) (lf 16443662547) (lf 1144030862041382996) (lf 891820489365307460)) (node (lf 42336231399437) (lf 2105599) (lf 1157562553523453978) (lf 42336231399437))) (node (node (lf 14161207443) (lf 52232641470487) (lf 113261375938638) (lf 7453367388276404027404)) (node (lf 1351843) (lf 1892515) (lf 918821193724297246) (lf 945846091768283158)) (node (lf 47284235075655) (lf 69827109511255) (lf 90169348988940) (lf 1062960573740580938)) (node (lf 1062963875027697804) (lf 3440927) (lf 141300532297778) (lf 1062963875027697804)))) (node (node (node (lf 13490135185) (lf 5436448785) (lf 3375481) (lf 1157554860163170378)) (node (lf 1269787) (lf 8120901719) (lf 1080976071694614604) (lf 909805195020877838)) (node (lf 134153036538020) (lf 136355080093896) (lf 1080981569990950998) (lf 9002956946363166375958)) (node (lf 13490512069) (lf 9445854496202495295672) (lf 1157554856136638478) (lf 1107994367903711282))) (node (node (lf 5167620109) (lf 6040502355) (lf 95668451541008) (lf 1157562559563251828)) (node (lf 15944730714125) (lf 50033349713947) (lf 139648916504700) (lf 1044919782924828692)) (node (lf 17114325151) (lf 16108069068) (lf 8043708269816829296716) (lf 9076680874462378754074)) (node (lf 6040420427) (lf 2089087) (lf 1157560354231730198) (lf 9224480056511715786868))) (node (node (lf 927828394321764490) (lf 134704470319301) (lf 927831143905607708) (lf 90169349128204)) (node (lf 720663361889681550) (lf 8523604055) (lf 1080959578550435868) (lf 115454224252948)) (node (lf 1663171) (lf 2007157) (lf 1080983765658763354) (lf 1062957275205697604)) (node (lf 114912724082885) (lf 3482023) (lf 141300398850116) (lf 114912724082885))) (node (node (lf 46732801155093) (lf 65426780905495) (lf 131953073610864) (lf 78068681179150)) (node (lf 892941) (lf 1990851) (lf 954862088726675508) (lf 1107975678353915926)) (node (lf 127007486189767) (lf 69277286588502) (lf 1157532865769537548) (lf 1062964971787092050)) (node (lf 5302214727) (lf 3359035) (lf 141303082745906) (lf 5302214727)))) (node (node (node (lf 1638552) (lf 14027448521) (lf 3473785) (lf 1157552661676752978)) (node (lf 6107160603) (lf 14564384969) (lf 1117009266760155220) (lf 90170019987476)) (node (lf 7986372631) (lf 16846250187) (lf 1144034163797508186) (lf 891802896508174362)) (node (lf 15638012103) (lf 8389615707) (lf 11006124052) (lf 1126015363751493682))) (node (node (lf 112159850864778) (lf 133605092909203) (lf 95668451606552) (lf 7231763265011608305676)) (node (lf 103914386186381) (lf 120410684874907) (lf 8043699229632225706000) (lf 1125984577425457172)) (node (lf 1564849) (lf 917582) (lf 8855419052257054507084) (lf 107763145932850)) (node (lf 129206375243915) (lf 1153061709118619838) (lf 141298251284506) (lf 129206375243915))) (node (node (lf 1225023081257508878) (lf 134154915848402) (lf 89620667662364) (lf 945846091097194508)) (node (lf 270367) (lf 106390194915959185433296928) (lf 8855355975473992138780) (lf 1098993765584617492)) (node (lf 5704884293) (lf 68727329169461) (lf 1117024657305698416) (lf 909835987386449990)) (node (lf 112713566560397) (lf 3440913) (lf 141300801503306) (lf 112713566560397))) (node (node (lf 47830836387863) (lf 119311441649815) (lf 927840490224205876) (lf 738675010813771790)) (node (lf 104465417232526) (lf 15638257863) (lf 1117002670428586056) (lf 945838390623223830)) (node (lf 1035945575462789314) (lf 1144050661371822294) (lf 1157554856002420748) (lf 1108013062688784488)) (node (lf 5302181903) (lf 3522881) (lf 1157552660737228868) (lf 5302181903))))) (node (node (node (node (lf 1335435) (lf 114363102478534) (lf 3375457) (lf 1157536168196784198)) (node (lf 963857191877664914) (lf 135804116066455) (lf 918844286085726280) (lf 909817294212382734)) (node (lf 434227) (lf 8121098345) (lf 963883581632593998) (lf 7748515298953851863062)) (node (lf 57729259987013) (lf 66528440393833) (lf 90170759168014) (lf 1126035157779693686))) (node (node (lf 13624270987) (lf 16174948553) (lf 3506557) (lf 1157559260223012968)) (node (lf 120407194820755) (lf 14564368537) (lf 1144031964036055126) (lf 1062931982679457812)) (node (lf 1007667) (lf 7584194637) (lf 139649654702204) (lf 1098968479367594010)) (node (lf 15638077641) (lf 139654822969562) (lf 141304022384660) (lf 9076707919149887209540))) (node (node (lf 96216999387275) (lf 1744981) (lf 954852741401444376) (lf 909804095509004300)) (node (lf 17044242358287) (lf 137453652033690) (lf 711652312329994264) (lf 115459727441940)) (node (lf 1515697) (lf 1153054011597390000) (lf 1080977168588996686) (lf 129753378816050)) (node (lf 1679437) (lf 1056893) (lf 1157552657918656538) (lf 1679437))) (node (node (lf 14026940557) (lf 48934106587159) (lf 98967724777524) (lf 945832893065084940)) (node (lf 1319069) (lf 1925351) (lf 1144000075715805212) (lf 882795696984981526)) (node (lf 116561924366530) (lf 1117027414004367540) (lf 1157503178955145228) (lf 1107994370991112262)) (node (lf 130305886822541) (lf 3391773) (lf 137449960644730) (lf 130305886822541)))) (node (node (node (lf 172045) (lf 113813011087502) (lf 3539297) (lf 1157560357452955718)) (node (lf 1261056276323049492) (lf 1108004270018969750) (lf 109962102538312) (lf 1125990076326559758)) (node (lf 1098981675520925860) (lf 1117024664621465800) (lf 113261375619150) (lf 9076689879462610255894)) (node (lf 114912455614661) (lf 13872528070710259417176) (lf 1157533965415399438) (lf 909835981346619442))) (node (node (lf 1946296333) (lf 1728595) (lf 3441023) (lf 1157560360003092588)) (node (lf 981871590655615114) (lf 1794139) (lf 136350381604984) (lf 90170288455700)) (node (lf 12685058205) (lf 16108069098) (lf 8855365006862502707272) (lf 1098962979258777626)) (node (lf 50033081294923) (lf 14020102025499227619420) (lf 1157552657650221078) (lf 9076743951245441122378))) (node (node (lf 113810124955787) (lf 64327135043605) (lf 810737553593761820) (lf 8707538819708075819020)) (node (lf 87421577519247) (lf 8389369885) (lf 9372062965723380514840) (lf 135250937036820)) (node (lf 9445588753034933305504) (lf 16846348531) (lf 1080981566635507798) (lf 909834887874822212)) (node (lf 59929625469003) (lf 2105593) (lf 107763145932833) (lf 59929625469003))) (node (node (lf 14161240211) (lf 65426781003847) (lf 113262785314894) (lf 9224254819355742208012)) (node (lf 1351842) (lf 1990891) (lf 963857189998084126) (lf 1044925283570614294)) (node (lf 5235081287) (lf 8523817079) (lf 90170759151628) (lf 1107996570014367818)) (node (lf 1062963875027648652) (lf 3473695) (lf 141300800766002) (lf 1062963875027648652)))) (node (node (node (lf 1245328) (lf 7583965257) (lf 3408249) (lf 1157559258209747018)) (node (lf 2080612379) (lf 8120901705) (lf 112161125793868) (lf 8560181040999756775438)) (node (lf 1098981675520925860) (lf 136355549880520) (lf 1117010367009980502) (lf 9224480004834669281302)) (node (lf 14027399367) (lf 2056315) (lf 1157560353694859278) (lf 1044950569250865202))) (node (node (lf 112710479126669) (lf 120410953392339) (lf 918823943845543952) (lf 1157562559697469558)) (node (lf 51129237020685) (lf 67626072694811) (lf 139651063988348) (lf 1062934181702746132)) (node (lf 21475885088) (lf 8523751503) (lf 8855365009061525962828) (lf 9224254827052323602458)) (node (lf 6040436811) (lf 8523833463) (lf 1157562553255018518) (lf 6040436811))) (node (node (lf 927837190414786698) (lf 134704738771141) (lf 954852741669879836) (lf 882795696313892876)) (node (lf 855771900802187414) (lf 6376054815) (lf 1144009973333737500) (lf 134148203626516)) (node (lf 1728707) (lf 68727597867093) (lf 1117012562677792858) (lf 1098986072224727108)) (node (lf 130306155323595) (lf 3547567) (lf 108862657576993) (lf 130306155323595))) (node (node (lf 46732801187861) (lf 119311441748167) (lf 136351120121976) (lf 882783596853755918)) (node (lf 104465417232526) (lf 1990819) (lf 1116991675312308276) (lf 1125990076863430678)) (node (lf 127008023060679) (lf 140204444672215) (lf 1157533965281181708) (lf 1108000968060878930)) (node (lf 43435743043599) (lf 3375425) (lf 141303619682354) (lf 43435743043599)))) (node (node (node (lf 9597722763) (lf 14027448465) (lf 3506553) (lf 1157554860700041298)) (node (lf 87421711769747) (lf 16711885015) (lf 116559172304980) (lf 82466727706644)) (node (lf 974871) (lf 137454793089226) (lf 1117024660661141616) (lf 909817295017689114)) (node (lf 128107132035269) (lf 8523833435) (lf 141302814277652) (lf 1108019656671526962))) (node (node (lf 112160656171146) (lf 8929206034056162730178) (lf 107214061895704) (lf 675616911396077580)) (node (lf 87971467575436) (lf 138003407855771) (lf 1143993478646038544) (lf 11006263316)) (node (lf 2105535) (lf 1974385) (lf 981896877275037772) (lf 108862657577010)) (node (lf 8634058124478226456770) (lf 140754603163838) (lf 141297579343898) (lf 8634058124478226456770))) (node (node (lf 1225023081257508876) (lf 134154915848388) (lf 95668451655710) (lf 1044925282899525644)) (node (lf 270365) (lf 1777873) (lf 918820094212669468) (lf 738675011350642710)) (node (lf 46184589230149) (lf 65978550091828) (lf 1144046255204171888) (lf 945864784405479494)) (node (lf 130305886871693) (lf 3457297) (lf 127554355527713) (lf 130305886871693))) (node (node (lf 5838675991) (lf 135804250415255) (lf 954862087988478004) (lf 7231817309306648477710)) (node (lf 104465417232526) (lf 16577781959) (lf 1144024268192858184) (lf 1044917583901769750)) (node (lf 1035945575865442498) (lf 1117028513516142806) (lf 1157560353560641548) (lf 1126027461198299240)) (node (lf 114912858300615) (lf 3547567) (lf 1157554859760517188) (lf 114912858300615))))) (node (node (node (node (lf 1335443) (lf 936862535504150670) (lf 3408225) (lf 1157552660871446598)) (node (lf 117657945956498) (lf 1108004270019068102) (lf 963880282359513160) (lf 945846091231412238)) (node (lf 1482805) (lf 7584161865) (lf 981897980142108750) (lf 9002893895968383074326)) (node (lf 57729796874311) (lf 66528440295513) (lf 90169483993102) (lf 945863679390810162))) (node (node (lf 13624369291) (lf 14027399313) (lf 3359103) (lf 1157560359734657128)) (node (lf 711654513434574986) (lf 16711885001) (lf 1117024659922944112) (lf 1098960780235292692)) (node (lf 8254808091) (lf 8389501005) (lf 8855355988668131672116) (lf 1107975678622351386)) (node (lf 15638143177) (lf 138004951548122) (lf 141297310908438) (lf 9224281871739832057924))) (node (node (lf 113809185431691) (lf 64327135158341) (lf 963859940656201752) (lf 1125976880844013580)) (node (lf 52228882882575) (lf 137453651968154) (lf 918817895189413912) (lf 127554355527700)) (node (lf 2105529) (lf 16577896691) (lf 9372062995410194464846) (lf 135250937036850)) (node (lf 59928820162635) (lf 1056889) (lf 1157554856941944858) (lf 59928820162635))) (node (node (lf 7674638256168252850316) (lf 52232641470535) (lf 109962841055304) (lf 1062926485121548300)) (node (lf 1319065) (lf 1990887) (lf 927837191353778206) (lf 891802896239738902)) (node (lf 1630279) (lf 136355885252788) (lf 1157507577001721868) (lf 1126008769500627014)) (node (lf 1062963875027697860) (lf 3490077) (lf 141304022728826) (lf 1062963875027697860)))) (node (node (node (lf 565261) (lf 1712209) (lf 3457393) (lf 1157562556476244038)) (node (lf 14563877015) (lf 1108003719927611542) (lf 927853684363739212) (lf 882783596854001678)) (node (lf 134153036562613) (lf 136355549880550) (lf 1144027566727741518) (lf 9224263832052555104278)) (node (lf 119310502125765) (lf 13872528070710125199448) (lf 1157536164438687758) (lf 945864778902454322))) (node (node (lf 42333143965709) (lf 5772050515) (lf 3539327) (lf 1157562559026380908)) (node (lf 981871590588432522) (lf 51133398278219) (lf 136352529088632) (lf 909811792090447892)) (node (lf 12819226783) (lf 131957302051020) (lf 9371873840927309676616) (lf 8560172040397571784730)) (node (lf 49483258363979) (lf 14020102025499227553884) (lf 1157554856673509398) (lf 9076861044835752968266))) (node (node (lf 113811198697611) (lf 119311307530437) (lf 900809546141335580) (lf 738675010679554060)) (node (lf 105014032031895) (lf 8523604059) (lf 1143997876692549656) (lf 137449960325140)) (node (lf 1614019) (lf 16577880275) (lf 9372062999808240975958) (lf 945863684893851716)) (node (lf 59928551710733) (lf 2105585) (lf 107763146694724) (lf 59928551710733))) (node (node (lf 29139004497941) (lf 47834326425623) (lf 116559910821972) (lf 9076707888363561631756)) (node (lf 12080947362) (lf 1925315) (lf 9371927861033094037534) (lf 1062939682080129046)) (node (lf 5771952199) (lf 8121147479) (lf 141298251169804) (lf 1126010968523882570)) (node (lf 1695823) (lf 3522847) (lf 141301337702450) (lf 1695823)))) (node (node (node (lf 13423018128) (lf 7583965201) (lf 3424633) (lf 1157560357721391178)) (node (lf 50029859676187) (lf 8120901657) (lf 113260637421646) (lf 8560199055398266290190)) (node (lf 417815) (lf 16846266603) (lf 1144031964774252630) (lf 90170288652314)) (node (lf 128107668906183) (lf 69827377979483) (lf 1157562552718147598) (lf 1062964968028782642))) (node (node (lf 85771571798154) (lf 120410819158163) (lf 734172511369134104) (lf 639588114242846732)) (node (lf 10478164982626875818004) (lf 67626072629275) (lf 9371648630159615164432) (lf 1098962979258581012)) (node (lf 1564861) (lf 8456634446) (lf 927853681746493516) (lf 9003056027753991962650)) (node (lf 120410416455883) (lf 14093889002893577470046) (lf 90170288513050) (lf 120410416455883))) (node (node (lf 927837191354310794) (lf 1098997070630109380) (lf 963859940924637212) (lf 891802895568650252)) (node (lf 855771900802187406) (lf 6375989279) (lf 7822230220953321111580) (lf 135247849472020)) (node (lf 1613893) (lf 68727597867061) (lf 9372063002007264231514) (lf 1107993271479484484)) (node (lf 114912724082829) (lf 3375377) (lf 108862658060358) (lf 114912724082829))) (node (node (lf 1237015) (lf 135804250415315) (lf 139649655005310) (lf 738672811790483470)) (node (lf 12752126127) (lf 1089999768120737954) (lf 963880283097710664) (lf 882787994900512790)) (node (lf 963883583378350274) (lf 9372063017957968363734) (lf 1157536164304470028) (lf 1126015366570393682)) (node (lf 6375989323) (lf 3440961) (lf 141303753916466) (lf 6375989323)))) (node (node (node (lf 10403029131) (lf 14027432137) (lf 3391869) (lf 1157560358258262098)) (node (lf 120407194837147) (lf 14564384921) (lf 981902377450422358) (lf 882787994900283412)) (node (lf 12416622745) (lf 1941613) (lf 131953073291376) (lf 945846092036718618)) (node (lf 14027399365) (lf 1144052310303654106) (lf 141303082745876) (lf 1126035154961088562))) (node (node (lf 112160656195725) (lf 8929188018558074372242) (lf 810737553325326360) (lf 693631310173995020)) (node (lf 103364831715482) (lf 138003407790235) (lf 5829873772398985314328) (lf 107763145932820)) (node (lf 1548473) (lf 7584194665) (lf 9150666036628746534988) (lf 111061680865330)) (node (lf 8634004080183119200394) (lf 140754603131070) (lf 1157533966220705818) (lf 8634004080183119200394))) (node (node (lf 9731956877) (lf 1761367) (lf 810737553727979550) (lf 1062939681409040396)) (node (lf 270361) (lf 2105561) (lf 9371909845535072895004) (lf 693636809342795798)) (node (lf 117111747322053) (lf 68177573347380) (lf 1144050653250683000) (lf 1044943976207810630)) (node (lf 130306155323589) (lf 3490065) (lf 141302814769256) (lf 130306155323589))) (node (node (lf 5838725143) (lf 135804116164807) (lf 963869287243235380) (lf 90169483345934)) (node (lf 12752117902) (lf 135255501365446) (lf 927853685101936716) (lf 1098960780235522070)) (node (lf 1646665) (lf 1144050661371723990) (lf 1157562552583929868) (lf 1108015261712040044)) (node (lf 114912858300559) (lf 3457353) (lf 1157559257807093828) (lf 114912858300559))))) (node (node (node (node (lf 1597587) (lf 114363102478478) (lf 3440993) (lf 1157554859894734918)) (node (lf 117658348609682) (lf 972895731106496662) (lf 1080973872671359048) (lf 1044925283033743374)) (node (lf 64324987412501) (lf 8121032777) (lf 1080977171944439886) (lf 9076680872263355498518)) (node (lf 12101532535098593321030) (lf 13872528070710259515496) (lf 141298251186190) (lf 1107993268392067122))) (node (node (lf 909811796654784651) (lf 16174948497) (lf 3383707) (lf 1157562558757945448)) (node (lf 8043492070650799079562) (lf 14564270233) (lf 131952335093872) (lf 1107967979624251412)) (node (lf 1007643) (lf 68177238007884) (lf 8855392017465150701620) (lf 1125990077131866138)) (node (lf 8560262142083443769540) (lf 1144052310303654106) (lf 1157532866440626198) (lf 8560199086184591867974))) (node (node (lf 96217938927759) (lf 46734814781461) (lf 1116982327987077144) (lf 738672811656265740)) (node (lf 10551960966121102983190) (lf 8389369933) (lf 963853891463200792) (lf 129753378816020)) (node (lf 2105521) (lf 16846332147) (lf 9372062998708729348180) (lf 137449960325170)) (node (lf 59928551710789) (lf 1056881) (lf 1157560354500165658) (lf 59928551710789))) (node (node (lf 10403111059) (lf 65427317907539) (lf 112161864310860) (lf 1107962482066341900)) (node (lf 1319057) (lf 1892547) (lf 8855355976573503766558) (lf 909817294749253654)) (node (lf 47834058006599) (lf 2023543) (lf 1157509776025010188) (lf 945866983428735050)) (node (lf 936861435992506508) (lf 3359007) (lf 141300398063666) (lf 936861435992506508)))) (node (node (node (lf 565269) (lf 7583965261) (lf 3482023) (lf 1157552661139882058)) (node (lf 972878685320454294) (lf 1777753) (lf 981896879892283468) (lf 891790796242960398)) (node (lf 134152768102564) (lf 131957033582792) (lf 1117009267498352724) (lf 9076707893861119770646)) (node (lf 128106595147973) (lf 136905775554793) (lf 1157552657113350158) (lf 1098987168514752562))) (node (node (lf 5167521805) (lf 6040485971) (lf 734172510832263184) (lf 1157560360539963508)) (node (lf 1286173) (lf 67626072694859) (lf 1144050655733727352) (lf 945840589646282772)) (node (lf 17114325167) (lf 15906717900) (lf 1144024264971616328) (lf 8707745992987516633114)) (node (lf 5235114059) (lf 14020102025498824900700) (lf 1157559254720086038) (lf 9224480033421971603530))) (node (node (lf 783713206245908618) (lf 134704738771155) (lf 918823944650850332) (lf 7231817308207136849932)) (node (lf 105014032031887) (lf 6376087583) (lf 7895918118056491204636) (lf 108856349179924)) (node (lf 1630403) (lf 16846315731) (lf 1144031961553010774) (lf 1044942876696182852)) (node (lf 100344827939109294114897932) (lf 3449251) (lf 107763146432580) (lf 100344827939109294114897932))) (node (node (lf 46731190542357) (lf 65426781003799) (lf 117659422449750) (lf 90169483100174)) (node (lf 2424936) (lf 1925283) (lf 1144001175227432990) (lf 1098968479099158550)) (node (lf 5772001351) (lf 8523800663) (lf 882794047046451212) (lf 1044950573277577298)) (node (lf 5436465227) (lf 3506473) (lf 141302814277682) (lf 5436465227)))) (node (node (node (lf 1638544) (lf 14027448525) (lf 3449251) (lf 1157562556744679498)) (node (lf 6107144219) (lf 14564384981) (lf 963886879429279828) (lf 693636807732150292)) (node (lf 974899) (lf 15906726091) (lf 119858445385818) (lf 882795697253416986)) (node (lf 14564270279) (lf 8523849851) (lf 141297310679060) (lf 1108000964973576242))) (node (node (lf 918820095555379338) (lf 120410953375891) (lf 734173610880778264) (lf 738668413609689100)) (node (lf 10478164982626875817996) (lf 138003407855819) (lf 1144009972528431120) (lf 1107970178647539732)) (node (lf 1564857) (lf 1032304) (lf 954875279510765644) (lf 9224416956638909235226)) (node (lf 120410282221707) (lf 140754603163894) (lf 90170289299482) (lf 120410282221707))) (node (node (lf 10035389081661512728588) (lf 118761551708356) (lf 1116982328255512604) (lf 909817294078165004)) (node (lf 855771900802154638) (lf 8523603999) (lf 8043699236229295472668) (lf 1126007667169984532)) (node (lf 5704851525) (lf 66528305913909) (lf 1144034160576266330) (lf 1126007669988999236)) (node (lf 130305886871749) (lf 3408145) (lf 141300533067846) (lf 130305886871749))) (node (node (lf 2080579607) (lf 135804250415303) (lf 900818892459933748) (lf 675618012786769934)) (node (lf 11812593806) (lf 16577798375) (lf 1080973873409556552) (lf 891795194289471510)) (node (lf 1035941177416278210) (lf 1144050661371822310) (lf 1157552656979132428) (lf 1062977066414997608)) (node (lf 5302214671) (lf 3506497) (lf 141304022384690) (lf 5302214671)))) (node (node (node (lf 13624254603) (lf 16174948557) (lf 3416479) (lf 1157562557281550418)) (node (lf 120407060603027) (lf 14564368585) (lf 1117010366271782998) (lf 909809593067159572)) (node (lf 16711622809) (lf 68727060930637) (lf 1144046258425413744) (lf 1044925283839049754)) (node (lf 128107668906181) (lf 139654823035114) (lf 141303619682324) (lf 7453376426261984362564))) (node (node (lf 1171471) (lf 8929206032956583854226) (lf 900809545872900120) (lf 90169348882444)) (node (lf 846764701413228684) (lf 137453652033738) (lf 7895909108658213191704) (lf 108862657576980)) (node (lf 1548465) (lf 7584194641) (lf 1080976069077368908) (lf 115459727441970)) (node (lf 8634058123378647646346) (lf 2105473) (lf 1157536165243994138) (lf 8634058123378647646346))) (node (node (lf 114908697059469) (lf 48934106587207) (lf 918823944785068062) (lf 1107975677682827276)) (node (lf 270353) (lf 2105553) (lf 981870488995971100) (lf 9076491721079005593622)) (node (lf 112163609419970) (lf 136355885498580) (lf 141303753916449) (lf 1062958374717325382)) (node (lf 114912724033677) (lf 3424537) (lf 141303083204716) (lf 114912724033677))) (node (node (lf 118208171548823) (lf 118211661586583) (lf 1116991674574110772) (lf 882795696448110606)) (node (lf 11879702673) (lf 1908841) (lf 112161863991372) (lf 1107967979624480790)) (node (lf 44535120453701) (lf 1144050111280365782) (lf 1157507577135939598) (lf 1126029660221554796)) (node (lf 114912858267791) (lf 3539273) (lf 1157560357318737988) (lf 114912858267791))))))
set_option maxRecDepth 524288 in
private def p15042 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x64442180db06a2147c1df82dd0b3618641c6806f082a106c2a484170812057420383e10a82022410782c900ea098c1fbc2870a9d0e1e0c8884301b60d441e483cb0aba147c1df80110976085418186190c0a0fdc3128387068a10541af841702ba0f642a0802d00b50fde1e482dd06ce09ac142854e8313084c180829303110f3e1fb8132836f166c2fc82470c31025e1e48149028204ec01181b7004a035405f83a3012e138a1d7c2df040d02d61e483cb0aba0b74144854f06da01f42d8402789a6009c0a780b500ce00240a2814101d204244164331829e06440af40b5909e02d442183af0a02156c19883af85be079c0f581b9862e06e2198c3cd066220d205ac84f0292051416e808f028203041a8851f07960f2414483af03020c8405a84e109ba0db42dd40b5909e0b741448351028205240608145011e0ebc0c080dd09a602440a783cd07960f241df83cf016a1534037807b0a8e16b412b833103720574171817883030f240c085bb0a9d0f3e28f83bf060610621d7c51f07960f241df84c10996133426483cf05960c84148881f075d1f4e1a2883704860d7a05ac2cb075e02d43e7c42307cb10241f247b7832200621e7c3cb07920f3a2ddc07b0b6113b619e85c2816315dc2e180b10b35134e18e84d3004e053c1e583c9068e0e7c177831906be1f3c16044d3863a0f241a383a0896f053c03483490f6d0c7618e8127024217da04cc0990b910fb61e482c505820c543e943d387a60fb204bc3c9012e0c762e481230b75009e01380230282052418e80bf029e0f341e582df096e0b8c175835f09a60cc418a87fd058a05dc026881c89a7008c0a782df03d2140425a855b008a18442bc8177039206442fd44b7804605040a480bf07920b7c0dc81e90a0212d42ad84ed0086134a0dcc3cd0655009e0a08149063a02fc1e682df028e04ec0328027096a06e407c8851065612da428c51f07920c8429144b7828e04ec07c82df029201941e48579096e00ac26944b5879a1404198855b096913b62e285790162167204bc097012613b2427c345106520761e484d30792148c40e85189097025c2e4431d879a0b7c0a4814702820c7401080650182212c2808331096b0f242bc802f006212d2425c02505be00841e681e910961ff4195814f05be0b8c1038176909b189408b85ee90970b7c0f38849829e06440b04847832200522b3c5bf039a159a40fc81f07110c7618e82df004a07a4422c55b0a01209e010882690870f2c128834906bd2106033883f803a00221fac13301120fd41efc41707bd20c60a4801b106120f60a48141013602f241dc1990615147e3ef83c9079a147a045c3890116106c20483e087b718140f8860e87a30f441ed4839884e0f9a41bc3cb07920d141ba825d045920be1e583c9105d20d62d685f1023218aa419c3cb07920bec1bb4831803a201a417c28306e920b61e582f306c120ae303861b04d618aa2adc3cd07920c94191855a81db03a407645ff8bfe071c30a43cf89960db4264418187960f242ae836d0a9d03161e4813b0292035c27783cb0aba0efc16f82dd034e163c2fc86050b5614bc062818105b20e341e784068f9b1f342fa48298342057a061c0c30b1d14061e48147027603d4280436587960b741b083650692095a410c291071910361e8840c88330a54410440f815e0c84015803d0af10ff61e683cb061906261c681890832103c1fe482780ce0022412c0250011208e10a805a90430b2c1c683af103f104c20ec41f0839207604b83990b91206e31885f3824617ca40cc1490282030240bc06b001120560f8860c90270084056481184fe05ea407c06b101b0084004480b87920b82404c0a1017d05ee0a7817a900f04ec06a48058256200e07180bc9003038c04f80bc8fff038c17047eb878a0e6c3f547f5828604dc0794571868e0bd2055c29f04b102a60558001015115be0a682190fea0b840da829f02c5052e2b7857102951ff60ae81e68ff70d2c1bb47f9867a0ce23fac2190fea0b823fbc14d02c11fae1da87eb02651fd60c682048fe7053c004437d86360bd21bcc37905ca0df23f8c34b06e9102e1e9840a879f0f3c20a47ef8ec61fb613687728fd70fcc212c42708491fa63ba82b10ed91f9e18a832e8fcb0c5419645e38bc617940a547e386960bd23f0c31505e909a60a682f484c709a413182d887e3109c1f843e3883e0f8a161c1490276028c161806901a51f7e0a3813b01e91f761a687d08faf07b40d947bf879a0f2c185817d02d516861e487bf0b420e8a3e4c245045d16862d087d705561efc0a3813b0bda03d43ec83cb07920d2c2fa87c904611f6e0a881d902c5170612e82308b431f5c3ed83470696168409085c08c5f063c18545a1822e18bc155822f049216823edc7bf0fb30f241cf47d78f7e1f561e487d3869e0e7a3e8c3cb07920dda3e7c23500111f3608a85b08f97070c0d847c986da1f1e1b785208f8b07c40d947bf87920bac18a831907421ef416082ab05da0bac17187bf036607b40f886070f8605ec315827f023616b23dfc7bd055604ec0a380f50f7e06c23e1c3cb079209f41ba47c180360174029404b85be01a413f817b010e081c02580088f7f0f3419183250a391ef62df81210bd51eee0f883388f73006c00447b784fe09023dac01500ba07a23d9c1f102dd) (q (ReplayFast.packedGroup 6 0x17c40da832886830b8c1e683cb07920b7c16e851f0a420cf418083410be10f9e09185ee80b7060418e813b028e03d41ec838d05ba0ecc059805b00990f662fb811507ba16ca1a0c4fb06820ca211bc23706f10d060eb81a6858708040e080550586002210ac7cd022e046c2d241818302185c09185ea8303060416f834105ee0bec10183d904290f861e4850d0a160e561ca81b287b3010c0a3813b01ea0b7c17d820307b20f2c1e482dd06f20a1c03582ce842b051c09d80f5079a163c2c581f10a0e0cf410a859087bb019c16740b387960f24059434186820602059c0b306d60f241e580b306da14521ecc0cb00a90d061c383d5028e04ec07a804305d20b9c1d9834100990f561c3838d824617d21c3c633022e17da1a0c817057d0b3e02182e905ce002210ac2e3079a0b3a0c4c39b073200420c0c18905c60f341958181058a04ec0a3821505f603d402683b3024e171a10ac181058a0852189c1f10c0d085609d8147024e17142de81f1067213b417b80f50b8e0ecc026418185c60f340c0832b0c5906061e683cb028e04ec0c082f905f6189c07a8633067a147c1b5851a83030f2c1e482df028e04ec101881506720cf431382f701ea18cc0a4c50906d61432077c2e702bd010e17282e307920e7c02182e3079a0c7400e8025042901361e4801107321462021c043007e0f240a3813b0352013407c8313003a031407783410302143428583950a0903be021803f028e052416f8313003a0194062813b035203e402682e3079a0504404832b01de0d040c083970a150d060fb80428627010c02682e505c60f2404c839d05170aac0dbc1f7036502660a3803f027603e40d482c5029200fc40383c903ee1394286850b0a0a0e5c04c4043808601340db802100461ef2026c2e3079a06a41d7801b00420114026832b0b420a2a167c17f06510a2e0d48141029202fc07782df035207a414584ff072e0b3a0bfc1c3035d010e17183cd008605fc00d8023042b15d419580f10c2106262df81270c2d05fe02182e3079a163400f8214808706dc01085a10282052400d8021017e0b8c1e6832b05be06a40f482c505160d040bf818900860c4a0bfc2e3079a0cac16f81a903d214040bf8180868314041e68539066614c2189c1a90282052405f80ef05be07a4162828b059e0e6c1e6853909ae14ec20784b8859f15f4078862c851706a414581270ace1712145c57d039a18b20dbc2e305ca0f241cf828b003a06dc2c0428b85c60f3410ac32b0b22083e0788562836f049c2ca4189879a207419984d10736212a0c0c57d05c60f3416f832b03d218b40e680c282ff0e5429a40c585ca0b8c3ec40c38a020f342998333064214d2060c3cd0a0d02f61e38305068102ce3e38512813f038c060405985320864170402d853a023a008c0b3005a006c01f83c9096212cc28f81490282017400484bb0022037c10a805909c60f5405e883d013e109c04884ef0aae0f9c16780c881670f2440c801109c5025e1a5839e8023030c00883c905ba05140a0825b0a9202cc039809681670f2400882dd0186096c2a483cb0aba05140a080b30b3d030e1e683cb018a030a077c2df03d212d2062c1a10625030e062859b0022188c1e481450282030a062c3c907961574181851e818704342f781070a5102d61e683cb05f218ba04ac2fb012902ce1ab8097821a14a204ac34d0f8501e6035883e805b051c09d802c80b70ae4142402d81f60f242914011812a0bfc1a883c9079615741e683bf02920b740a080b3033201e406084e301b600442668295071a106c20483e1011201d418682f705160602008c3c90282052403c80c109c6036c04a80b303420bfc1e584b109660b7c16e8145011e0ff400882e305ca12ec1af825700d2002402d802d0a82025c3fe405b8a3e085402d83dd08120fbc0774079812a02cc0d083c9079612c4259814905ba051c0a2813b00f2133404783fd05ca0d7c12b80690012006c079852280f300a404a82ff06a20f241e5855d0a3e0efc06e8295071a105420b83d900f2208c25d407987920f2c2ae829501ba0d4404a82ff077e0e3420d840907c2022403a80b303320f340a482dd0276017406b830d09de0bdc03c828b0a9d02ce04a83cb079a0c4a058c34506e902560a08149012a030405e801d01220d441e483cb0aba12c4259851f077e0b740a2800900d620f404f806709de155c04780b501b20b3c2668367068a0a541c4835f0822095c213815507ce0624063852f00f206441fb409587920f2c2ae851f06060f241e5855d070e0a5410784e301b60d4425884b3077e052409d859b036e0e34037841b0a9210241f0808900ea02c4059800900d608d406985c30aae025427740b3879220c400e801b09de030c2e140b187920f2c2ae8387052a138c06d8351077e0e3420d840907c2022403a820f036e17e42cd84b109660b7c16e8027016215dc0d3860500d602cc297817f101a03121c3c20f0792138c06d83510796157428f83bf02920b7c16e8145099a023c1c381a70022009c25d8029042a0c0c02d81b707ba09fc204854f083620821c3c3c9041e0f2c2ae851f0a5e0c04131c59b001e17e20dbc3c905ba095c0db8548841f0f241a883cb0aba147c1df8155041e0624297420f8792138c1e483cb0aba147c18183c9079615741c384cd052a) (ReplayFast.packedGroup 6 0xcde10982ef09fd03be191833903e2045c39d403d825200f40d882ab01de0b0c13f81f5823604ce08b86e0807b00f40948153038e17342e884e106460ce40f681f503ee04cc3a782f909da1372099c1c70b96173c0e68133070a0c240be817705d213ba01ec03d035e13440f684b3022e1d0201ec0f10252070c1918339066e07b40fa81f7078213dc01e80ef80d601a408d84d6807b04a40e1803d0ada15a42b58133051e0b840c584c8807b084c077803d05de06340c587d505c113de2c1858701de063427b40ef81de05da130c2f904c104a609481170e7d13fe1a783a489f30b0c12e87b289ef062c17044ed84fe20440bc821909d913d608c873a89df194c3dc867e89db05e40ca82e089cb1d3400786c289c707cc1e1440b84ba102a1e1c3c302d5138603484dd82361b8a26bc6db02421b82264c56b0032005c3fb82a300c20b821f8c25d02d9038e08d81170ced00f607180e700790f1e00282f4867f09440b142c3869e0902130c19902ed072e0f881ae838b06843fb4129839607141c984d104c206f40d882ab07460f1c08b812907e213241a0800f0b310986137825d058606c40d782ab056207b40fb817b05f20cfa0e5c1c50396071c2e585cf04c1134e17c819902f1099e0be815a838b071413381cb058706bc0f8811b0585099e0e2826b04de099c161c1af036207dc15582b105861a02268c33d066e06c41d884cb85560e82133c26b0baa174c130c26704c204ca260c18b02ed07160e281bd039606bc0d881ed03ee0aac1d1833d02360cfc259c2f9031e05da1d1c33707620e861d182eb07410cfe38f86eb01fa1a1a0e5c32309820ce20e2c25d038a099c13081cb078e0cf419f83230bb6132c0d841cb86de0cda0e2c2f9096504ce0e581c5026505a60f88168899b06440bc44cb855a04ca264c5cf0b960d02259c18f02f1102620484b2898306ac11844bb8fee0a5c17044b984861fda25ac717001e1aaa259c41b0fed12c6158842b836208bc0e1824302c5109e0c8817686b70e0c1ad441f8812057a20dc2430459105e15881b0882b07b40d7440b8fee10260be816c880b1ce4201c00f0d7510063a4800f0d7d0ff6124822c87b3053c0748840878706bc0be81c302bd0ed60a78840837b0ac4118404b82a6012a045c3c50115036e0de83d8816f036c05b438987820ed206fc3c50711015e06f80568113037404443ab87860eaa1d6c3c307590fee20f840085b3101416c43f988060b62109c14d0f71031e06c80c68193036406440bd842602f2016c0e500590fce01f882e82bf05340af406581ce019205dc0e3017502fe07180be837b00fc3ee40e182a206f206bc0e101ad034e07080d286870f341a14163829a058a11ec153047908ee0a9823a82f3053c0bc4175829e05d20bbc14f02ed08fe0a9823e8483054c12041bb82a206ea0e0c1510381023e072808e837f05440df439187960e421dec3c9077903ae07480ea81a3038406840d581c203521ddc3c907750ee61e483b8876f0f241db43dd829a20a2099c13305b2102c1fc43af856206ca1a0c3f302650bf609983fb07f10b3e00d805d00710b0e372871901fb019c065881281ef03dc09c80fc846f09b40b74181869e0bd20b9c3cb0792147c2a283010a59025e1e4809681f7147c1e680fa82930ea431140fb872e150a062c60b0c0a18341ea805b8766147a021c7bf007f03ec02d803f028e04ec0798173018a010c17c82fb07fa0d02021c05b05be00fc1048147027603cc07d804305ce0b8c1e4831d05861024286850b075e0e5c17b81490c6505ce07d82e302e6060417d85f50faa048c3194181828e04ec02d803f01e60bfc07d804305ce0b8c16f820905fa104420481c1046e0b3a0b9c1470276016c01f80f307ba06040b980b287bb0d9c17f82fc87ab0cf430343af80b6102407d82e30faa189c1ca860e85870ae40e0414987960f240a440fb80b60b0c01f813b028e03ec17d82f900860b9c17183dd075e189420881f70c2a07041c583d488230f341e585090606141a1d7c05b075e097401f813b028e03ec05943dd80b60b0c1d7825d007e04ec0a380fb05f60be40b8818106810ebe16182fb00860ba417382e505c60f2416e8009075e0a24033839f06390ebe02d803f0276051c07d841100b600fc09d814701f60f2428a83cb0a260f3428882fb05f20b9417183af02e213d418086250766189c1ce838b857a1682161c2e505c60f241cf82c307b20f7418e418187960602161c05b007e0f2c1e483bf05be0b740a3813b050a0bf410480fb05fe02cc305861d03f2140c286850904be0994161838b072610541da84170855101e30684070c651066302862504d61862208c3cd0792140c28883330a290b0e28583c90a1a0e5c319418185860602207c3cd0a0e0c84285440983ee07e4301440784d6187a1fec2fb04fe08521fbc3cb0792147c1818554858b0b1403582be87df0f3428f83970aa108de1e583c9046d0f9e155823087b30f2c1e482dd07b106061e683cb03010f66143837880b70f2417282e3073e016a1a0c0b30c490b0e181830509f1060628d830709ed016e0c0804305d20b9c17181470276016c17d80f50586164c08b8588836b019c065808680b7060418e813b028e03d41ec805b05ee0f9c17183cd0312048c1a083970a3a145c199833d0a16))) (q (ReplayFast.packedGroup 6 0xfc1e583c9012a0d2c30d837504ba0e1a058c04307da02c202dc33d00b5036e06d81ac837300fc1e587d2816306242748393008600fc05882bf012a06cc0f68811042903ce0d980db83da17040bd40b1863a02c40f6826307de010a058c4e9031206ca021c0b10086104431384e905be051c09d820301ea0f6c1f040438086036c05884110bb9010e27482df040a06e41768147027603cc01383cd0086142c17f860685db0c3427441b985be081405884e907b60c2206dc5a10822008407480b10792036c004837105da0bc430c81b907ce0e7206dc4e9004e02c431085a100ce036c14986248613009c3108147027603e41e6850b05ff06bc18f8506857309fc1204183804e060c316414b828e05140a0813b057207340a581c70573009c2fd81c90af1095619981ae834f200400441498a3e004419e814882e7009415c81be818b007c00440c3803e076407040b181620314184802705be080c0b981e901860bfc0e68572818707c40d380c282e70b7c1018309018a009c1e68147027605cc0d383d504aa162c07c81f70a0d09560a3813b04a9069e1e681a685ff009c1e683d50a7e14cc1d484d1102905ce0a3813b039606bc0fb82550b1502c618480b102e60b7c18480b10c1203141e68203034f0cf40f883250a8505ce0e58608818b009c0b985f1018a097401383cb0792048c09083790c5a171441580fb85760e82062c02702da181a058c309004e031430380fb1086069c17f8027007e0f2c1e4825d016220aa17fc0271086186c1e5841f02ba08c41af82af068e18b20d3c0c501f6210c3fb8243004e186c01f8837105608b207dc027018a17ec007859c818b05cc18480c507960d7c17f83cd05be0b74101833d01f6150c2958325034e057429940fb83e203ac2eb40c5868a0d1c1a482ff004e0b7c10180c5067a07c40b480fb080d0c2630183830c2a009c3088173067a147c184836902d90e0e301817307060d2c1a68617057e0c721c1c03f07960f241f8837482e705cc0a3813b060e0b7c10180f509d9095607a87c082e705f40b9838307c6095430b43e3804e18b40e1815f03050e5608680ec870705f421387f90705095620a8254870f0f24265823087070c1c01385a1029e0f2c0a3813b01ea11cc27980210012019c2f881150b590df64138206864f051c0a281410276178a18dc5df01e215b2189c2590fed0c060e181ca84ab00fc0bb41838c2e071c300417384aa05cc1c983cd03060afc0c4855085d70f8c05b418387960f340b98559095205f42538183007e0c0417582f506920c9c0e1815f0bfe0e0c30981c70bf90bae17583cd02e612a4253803f05ea0e4c013831a86030f3425484a70831060e0b98393004e00fc1e6861104aa129c25481830aa20abc30d805b06fa18aa0c1c3cb079a05cc12a85590a3e0e4c01382bf030618ac1c183690c52152c1a4838706bd060e15f817d004e00fc1e583c9012a0d34303837503060e1c3fb85fa84ab05cc1cb851e82e70fac0be830107ee0cf401382df04aa0c4c101839502e50956213839503660aac12a4427807e07b40bb43f786020fac1e584ad09560f242ae8027067a0fdc20c83b30c5510661c98027007e0df61a6837c87ef0e4c01383cb0c360afc157855287d7009c19e861087a30f441f543ef807e109a1f6c3cb079a00fc41d438784660afa18ec31d03120fda18ec18907de0c0c1e583970aa509561e583c9031215520dcc03f07960f2412e87f10831042e0c1816a804f1f7c01383170a0206e40a7803f09ee0bd2013c3c90a02009c18a839e809b11d41998470804f009c025c0eb0bc9009e28081b9004e20cc1c64027872605041c381b9007e0b7c0a283670766009c2f9804b02160854026881104fe081c0da831c809b00441e582dd04aa13c2025c1b9007e03a41c983670766085402582bf0099009e28081b907960d7c10a802709fe0b741ec83ed096e095a1c3c509070e14140dc83b309f50e1e28483670372053c280803f09ee0bd418a83868a1306e40a78501007e13dc17a83150a1220cc3194509871a140441981b88a0b06e40a78501007e13dc17a8315037202d42f781230c4d13b627683cb0a1113ce27683cb05be081c28444f189e613c428744f386a60d6427944fb87960f24290851f0602064427d4503804a0702278c35509e114061e682eb065513fe0a2814102120d9227ac1f102d50c360fb81f10b1506e61e583cd007e0c340dc409981321652208c3cb079a00fc18641b983721044274c0eb0bb1104620881f109d213d440a44f7879a0bbc19544f5824617a2277c3fb039d104616f81b90406104416f81b904060f8431384e9879a13a2276c3cd07960f2428d83330a4113a618a832a89c30c5c00f81db01c11376011800889b713a404984da89af04b406a44c9869e0aec035823e8813070c1ee43ff82fa0c3a1e0c00f0c810e8e0fb8336870b084c103407982a601e21b8c153101d0bf61a383a4852703ac01e41ef8546023a0c3c26b081104a6110801681df06bc11681ed04ba05d201ec03d025203bc1e084d1035e06c40f881ef0556174c2ea874907460ccc1c2834f058608fc12e824306e2056c14982fd07fe061a1e0c1c706461eec3a44337835e0c8c19c40ef807a04a407880ef035e06c40f881f705561a0432a8337070b01ac03484f509ad) (q (ReplayFast.packedGroup 6 0xd5437e40bf8d1e07c434840b5804e0a6414b816081670abc11740b1855e06ca057c2b70585029e12386ba80b70bec02d40a185c6064419887f702f205dc10b809b852e009a04cc2b7037d025e1658031064a02dc3e783ac812b0a64153808480eb0aa4047405b850605ea02cc1e302bd004600884ba8097004402c4043802215ba01fc0110ffd009e00882e08037044409e810e802300fc013801b00220c643fc81ed0716140c2d0403f8036004418c809708222132013c0270be2004400d83c902420e8415e85c4802300fc00881ac807f012c013803e8023010c12e804b031208c4008404380860f241e583788023016c0088075069a010e0258123008501d602581230bd9016e20880110096009c02d86210c320d240a4405b8096009c01f833d0a3d010e1d985f48023009c008804b007f048c2f840118096010c1d48011076600fc1e583c902460ddc2fa4043809600fc1e583c900860dd41c68147027603d405940438796010c40d835f0486012c04a812305ba17d42f3805b108601d42f74095809600fc1e683cb024617d402d83b30bde156c133830a80eb02d4142404983b20f72021c03f0fa1006e00d80b1064e13a400d80b100860b7c013809503ca07a40e180490b6600fc1ec8075035d025600d80ae80eb17240f684b11022187a00dc3c9014601d40218099029e002404a802101420fcc00d80fb01e2026a050c3c90305026e27480fb052615ea04ac075012a010c1da820e812b010c01f807505be081c408821480eb026402484e900ea044c04a809b04c602842bf4095809203ec02184e9028e04ec0e681c70aca169c00d80b5012a15fc07c85ab03ee0cf4060409b8092026408984e905be051c09d809b003615fc10380f903ee13f204dc13b0132044c04d80d3028202fc160409b809203ec00e80f10ac9026602484e901f6009c16f82dd013607a404c85a100d616a4086816304b206e4053410d8092165c00785a68137026404d40a9849208ba04dc00501361682053c2930b61026e02484e901f601e42d48597052616c404d81b904ba0ff42d74099879201a403381a6809303ec1e683cb0092026405383230ab1029e07d83250131026e01f83cb07921fc204cc09909d2026c0d740a183ee05fa04dc2df004e07940218191084d026602483cd079614f407d884504aa13a204ac2df070901d600180050225012602482050142026404a8075014e168203ac2050092028404c809509d203ec01f83cb0792026c04882930ff60b740a28075011e081402480a1021a00a405882890abe02a40ae814b098e01dc275415d899e01dc25f414b877e0b2c05b83e5079d02a6168807d00f60e2426184bd08520b2c175409b840a01240508099042a0256058809b058a02a42e480950162187c2748043007e057412e814a82bb06f4274414b82f607b41d740958162010c04a836b0c6502be05880af0b4504361378141004e0514086831b068e0e52086c0430142026401382df03d20574024814b02820f2c16e8145063603b4086835f0662095a10ac3c9034d052e1a780a7042a050401382df03d203ec27483cb028a08d41af8163021a052c07682cf0b71029e03582bb014d026602480a1013209bc1608021041f051c07d82df0276081c07c820f01f613a40fb840e8583009c16f81e901f60f241d082ab059a0b04167c3cd09b60c84273809309b10b3607d84e90ace06c2160c02705be07a402184e90662052a137c0b10afa03c407d4183869e069a04cc01b003a060c04c41a785820e8204cc2df040e02c404c84e8830700742d040a18282060c0d382150142200a10ac3c90741069e0c183c90742010c0a78141034e0f24051418385ba051403a808f0162168c40c8043004e0b7c05781e50066211a057c0b10086003c1988600813702c4021814f015d012603a80b10086053c1e4813b01ae034c0108049013602741d080af801203a419340a385de0bcc1cf40498092010c03a813b01ae0b740a2808f0322009c16f87b500860cc4024c0a3009201d409d80d301ae0084058802705be0b740a281e502ba01ac057808f0b46095c0c184c500de14da0aec043029e009c00480e900760c6a051c04900ea04ec06980d700420814058815d014602bc26f82150ac20b341b387ea82bb11643f98042809301d409d80d301ae0084058804902b9098e01382df03d2084c0f2415d822601d409d80d3028a050404d806b015e187c10a81b9021a057210ac5f7023218ca0aec2dd04b218c41a9835509a9044e021814f007e0f2c1e4800905e60ddc10a404981d60122057c3c901460e82024c049004e0b7c0f480fb028a05040578109008617841988364815f0f340a2814106a20d540898321064a1492024c2cb015e01d409d80d3012202c401480b707ca108c1d5835106a60d5403a813b01a6035c01080fb0086009c01f83cd05be05140a0803b03ca00d4024817702ba04341908526840b03ec0d6c51f0642004207dc027016218b40d6861b079203ec2d0420383860b3a0d6c0270bbe03a41158027016218b427483cb05ba080c314834706be090c12b84b10b8a08b401381ad0c56010c0a7803f05be0974137817b06fa16b2101c027035a18ac101826f0b5a00fc021825d02f6009c058862d05be16840da82068407009c1fe859c835b02c4013862d0086) (ReplayFast.packedGroup 6 0xb6c3fb81e6838b134c0e28261052e0fdc01344c5831e0be413e81788277007c09d430d85420c32261c1d9066112fe0e8849a87130a7c01340d38262034a168c2d1071102de16580b6897b04bc1dc419f833e1fda25dc64d096f03c4390438986de0e22256c75f01e21952254c29d004d126e126802689030a9423cc219004d047e08f84790026009a1edc00500060f6a009c013044a006223cc11f08ef0a9400c426b8dee09ac37c445381261b72226c115022e1a9a21dc07b00ee1182216c44d08aa059c22842d780e201b4229415b85ae048409180c702b60e2220ec2f3000a10720dcc1b901d20f9c07a441d853e0a6411e43d7800a021a1d6c0e90de1084610882c700ae0eb420e83d680e701cc0388434885312ac24d83570901109e17980e906be006a211c723020e1aaa20cc0e90831107e36380f10c7d10661f580e90e8e1056090872684a71f3c12941c781d2194c0e38656882303a43bf440f81d204aa203c0e90ea207243b441b981d206e21ffc6a5022a1b4a1e2c3c501850fde10b819b02bd051605a823c81cb03940a2409b81ca026a1c2c0e5070904ee072813a83ab03940ea414981ca0522086c0e5021904460728110816b039405a40a181ca0282008c0e50021012e072804a8087039402143f581ca202a1f9c18b03a2057a1f8c0e5013605d2013c0e5004d05c6072819104fe05d40bc81710fee085c126802682e305c40af432f862e0cba1f7c1f7075d076e1a581da87db0a74151823c87d7049c091871487cf04dc09a810887cb021406843e3823a023a1f0c15110490f6e21d843900110ea611383da825704ac08442b58256027a159c2b30e4e1c74157871a85671fa415a82b30ecd0a3639083a90e450a261468289053205da09fc13f10050f6e080806487b3124c1908490828b051440543d588ee11e40b3847c87a707640af43cf85f20bec3bc418182a20602162c2c50ea504ee18c813a816b02d40b1427785f609da0cac2f9032906fe01281be8583009416043cd82a21372137c14f0f71076e07487e082d7076c0b54267801e09bc13380eb05090e76007839c878b07b40b7416b87fe05aa137c00f04de04541e241bf863206fa160c31905810f2e182833887930bdc3f143c582ae1b3a1dfc71900ce1b92186c29706f5099e090826682af09b4116815702d90b9e13687b2859b003c36a426f807e099e00783be83c304c41de41db86760ce20acc3150ae100fe08a8117001e00fc09083c480b70ac420b8159045d00fe08a800f007e0484173403f82420034007800505f6001c02d82f506960d1413b803f00ce048c35c403f81b6099c13782cd000207840ed803f0075016e007812105f6036c1338189062e0c341e4806700b61ae40f680b087930bec06d8267079206260038005031109be1e5800f061a09bc15787c88797003c35443c9801e048c354439582320e5206dc00f01d61aec07580db05f6045c36543c58d6e019c35343b38e4a019c37843278de6019c393415b87a610b206dc0eb001e0f14142800f0d760ecc06d815b024a1b320adc007000a000418c82f5068e1b24122822d02b608ba06dc00f07660f1436081c7064e036a1e2c00f022a1aea1dfc0eb0d750ece075831d8766003c39f831d02421c721d9c0eb0743003c03586ab073b048435d4395822a1b7a0c0c31903010e3e3b9806b0e490e36083876081bb0f1406e438b82361b521c3c27d02f50e160ff802682ff0af40bf41bf857a06fa0adc25d055605e40df817d0386056a1c1c00d0c6909de13b819702f106560ca837d84ee05e21bcc73f00d21b821b9c37300d601a436d43738e3a019c37443698e3e01ac3b743658e9a01a437143498dc6019c38b43338dce019c38d432785620a1218fc69900d21b0a18ec06b0d850c6e3b8806b0e410b9e18d82e700d21a5a18dc09100d60b9a186c6ad00ce1a7a184c00d0cad0bfe007800d0c790bf6007800d0c850bc600786c085db00341e042eb80161b0a173c6a100ce1aba170c65300161af216fc2df001a002c34e42df8c92003c31d42dd85ba003400586d685bb19ac0078644859f0034007863e859b18ec033863c858b003c36442c3801e1b42160c2bd03810ae639981210f110a1634c80670d5509be35280670d69098e131871484d31c7c03386ea84cf1acc03386a284c7019c370425b80ba005a12bc00f0d3105b6136816c840b081433f4255852e095a0f0c1e100c600e20eac1d5004d069e12d823c81af04b406b413b856e026409d81c081bb03740d3410d803e043205ac14d0169022e06e808a839b085c0e6416985ee05a2129c2cb075508d603482b881330c6404c421582620ee2107c13101ad01d608f8074840b003c33741e583ae0cc20e6c21902bd06f634981f10d2906e60a1813f021106b617181d102be086407041a7852a0fd20c4c34b0fc1060e00f81be82ff0c5c00f81db037d05a61c7830a82c30dcc1de410d83b2030c0df810d0086057a0aec7f702fa05a20a5c2e905ce20320a4c253004d051e0bc821902f505160df82170381050618a82fc816b1fdc10e80b4827b0c641ce413b842e0d3c161809b047d044e17b826881cf09b41fe40e581ce039400941118032004c14c8225004d043e14f829702f10436011820101c103ee136822c817f02fc0fb81f90f1503e609880d48183)))) (q (q (ReplayFast.packedGroup 6 0x47c14d830f072100be0168013006e013c174830b01d200bc03f80978036118a03fc0e902061d02027c299044a009a023c0bf08d100de0278468805b02ec0168013012e028c05582e9044a05dc16d8037008e0aec143807f0221011e1d4804701f20132051c02d016e02ec01b809700260bcc174829b018e0aec06880cd04f60ef405140d18512083c1bb40c7812e0bcc17780f9073d02ee04b802d0026086c01380bb01a209e410440bb805a025c10d8037057a081a055c0ab004d02de0318026812f004c04b80ab853a044204bc02d00c2009a016c02d002d014e00982ef068e1f9c195829703fd00b6016803785de0bcc1d2402d816e014c01b8013005a01fc1778299004e087411182f306520d8404b809d0175025e055806d012d02ae11980aa816f000c0098299004e087401c40538146014c09c81610025014e009805302620582029c0130532009c111804b01a6013201bc01305de0bcc0748037023e042409a8161073d00de01b80130006012c05b81b900a502de07483e701a900de01680cd0122004c03f82ef0006012c14c8027043a0384111820d05e603a41c9801b06a200e415a802b01460d7c09980b7077a0a541b382810506037c12a80370826055425382c709dd01b6063806d089500b6009811d028600b408840b7889202dc21a411d80260a6401382230096000c06980f580a6083c02640d3825a03d201dc0e900361114223843d087e1124220835502ce0e343c740138076009c08e813f00260bcc17780d3073d04fe01d8027070e04fc0514089822a022209fc13f0026033c135413f8076009c00980a3041e023400980a3041e00140424133895602dc22b406d818e01b421e411d800a05b2039c005010a0ba4179837b00e60474223843d08860d5c06383fe823b03a408e4073800a021424f849708fa0d5c03983fe823b01ec37840c780e60b5c22140bd853e006201dc03b0145025e074841e80bf03dc026403180620dbc24f403186da0dac251402f805e12941828488805f0c0c1838486805700bc0158030805f10bc017844e8077004c098803b012e03e405e805f017502f600180bd007202ea05ec003042e014c09f80f4812f0bcc177809d074900ee01d809384320b22018c031086500ee1c9807d05d20844001803b04e2051c17780e901c2024c1128037012e10bc2288459095a00bc32b81f30265025e177800301c200dc01d80e900620784177800301c200dc018803b01d20c9432e40938726004c063807d05d20bcc1bd8211000600ec138811f028e0b6c114830f012604741c882cb06a20eac210840d0522018407c8091012e12440188321017a120a148c0b70122018407c427185de0ca4108c21d0251024e049849483c3078424a403785de0ca40748003006e10cc246844f0056078625681f10cad04ce2538210823b03a421684ac812703a425080930915031e0f080128127059c25640898f2209b43cb404f88b60104218401387ae013c08e8075002501f61138223002d013e0278089012601f407b845a809f047402780a2811304740518089009f013c097826a811303dc1eb8133023a0b6c04982710dfe116c239810302420b4c1488463018e0fa41f183df011210e2138c2f305d20dea135c2f305d20dec1de4133800a021c174811d028e024c09982710232139a099c0e902650476049800505d2021c08e840f02f2009c21b82f3000a0fb4135443785d20bcc154837b02f203a437880e90ec60bcc00283ed01d21fb2135c117023609aa207c11d072b0a9c0134381822e1c1a07fc00301ea03dc07f8050823b0474095c477004d047617482f306f6024c06e8005010e03a409986f081bb01f421d8436818302340134093800a021c049404f8006013a049c46105e60ba4049837b01820372027c061009d037607486e1020611f40dc846e81270374002800301d2024c24f84e90702040c23e8121023a04ac05243818126127c27484de818301dc257409381ba03041c082f30942024c23e836102060d5427540938942118403b844507020bcc00280030492103c24b835f014a11541a98093072a1caa060c0dd08c2001400184ed0182103c052845308a90306250838105e6030423e44ed88c20014001810308fa103c05284550126047608b86de81bb047c24f811d088a10ec06e40c186c2030208ec11f093e0bcc174811d06f611f408184a106c20d5437e84eb82361e6a274c43b095f01d4222438d871a1afa0eec19d03ba057a1b7c36f095d139e08d86f689bf03a437044dd828e009a253c323064a129a164c21b002d01360268468858f0b1c164845886c7109c1b144d7825e0e7a1a3c347062a1f9c195821f06be009c1c3c2a908ed0a8617d838683770c6415b81ba849718dc0788688849304740f7419f8542067a122c2450d4a1c141238710848b0914350824b0e05041e37786e1020e1a62122c249048a1a72023c04709ad01b6036806f08f5136e154802684a7113434d40b784a602da0ffc21f004d062e0ff818b02e90f0e0f883c28993074401344bf899212fc0df44d98432089402841698fee05a410f8148866b0cf419a44b983fa03820b6c08d010903ee0b6817d097203ea26ac2210661133e0f98336899707e43fc44c784420cb21fbc2fb04fa0f4611e8147021e009a02bc05707a203220f3c2a70546) (q (ReplayFast.packedGroup 6 0x12a400d402f803612a400d83950036136c17982e906f6006408e8003007600bc0678054805f00ec097802e807700ec017c031005d00ee00983b8805f04740da802f00360bcc01d849f00da09241af849706a601ba036c49f05e60d84044403b823a06d400d8437004d00be00c82e902f61254250848b0956059c1b6816c803704ac017811d00260bcc00280e90076032c0428027052e09ec1af8215003603dc027809500dd00ee017811d05e60ba403882ab013a009c040836100760dec186827504ba013c03682310db100ee040802f00e2009c08e809d0026085401d809b00da01da01dc2f306c20064174817b006201cc14f803b075a01ec24f84a1011311f41aa806e810300bc013801305e603a4174801b084e093c04d810f061a085401886f10026022408a84a109460e5c3ce407185e603a4038801b06be02f40134071805e01c409682f30032004c00282e9004e04cc10a808102f60904018815b01120eb2038c02f05e60d841748027051e02d41b3830d009e01c404540b58032004c179800501d20ba410a808102f60904018815b0fde0eb2038c0e9003601c2017c02f01360bcc1af80e9016a006c02782c480ef0bcc1748377026100be08e82f301d20ba4017807701ba0dec0b4811d0026001400180a5077604d404f4077823a001400180a505d20bcc06e8077023a00bc00c817b002603a405c80db07120eec09b810906c2047c00c80e9020e0f5206dc2e905e60dec06e811d005e004c018871302461bfa03bc11d005e0bcc00280e905d20d7c11e818101ba0dec0b4811d01d2006c00980050006036c3ed810700ed060608e802f00260bcc17480dd06f6063c04f81350301063e08e8005000602920c0c3ad077200c2040c01905e6001417482970101056e0ad84a282db1c2c08a8790812b11d41b5847280ff0bcc151836280a7047400980050006036a027c07f02da11ea00cc09500a6013c046801880a7014c04ac219004e001404a804e82db01fc2148355093101be009879b02461ec2027c04f00960bcc174806f09020dea037c04f0096004c0378181054a0edc018406f80de013c0c0841d02da0eb20c0c479009d05b60cb808880df013c025801305e60ba403784a3090205b2037c04f00960ec40378481006101be027804b00de056e24e82f305d20ec41bf801307361e7408a871280df0bcc027804b05d20ec41bf82190902009c01882a7053e111424b815b08aa01bc22686d482b70bcc17483b106fe047404e80dd08c2056c37f404f809e00640c08053031b0bcc07482e905520c441ba8031086e127c24283070ef1060600c804f00a60aa400982f305d205b61bd83b682d300c4378416180260eea09fc4a707b104e633281150c9501c61ed846d00e2118a045c3db011611ca099c01305e60ba41dd8376826311341c58252824b09cc1c2411f80261bdc091870c823b004c20c40dd88760374222408387ca020a088c1fd004d040e0cf8102821b1dc4078865882070be40c783108047008c25c410186761f9207fc2b9024e048c39440df8d6e003c39840c582a2031206dc215057e02b2064c0c90d7d036606d86ba800f036400080070d761ce40d680d501b7002c32840d58fb60e241e940078242001c06a40d1822e1c52003c0070e3e0bdc39281170236098a003c0d905c6001c06d874f0eba1b14134826d078a034206dc06705ee036c37881150e89036e03381f481b3099c1ce80d586e60da417b811b071d031e133873e800f031c06a80d9000e1dbc035874102421c7a003c10100d2001c18b80df01b61d0c08a86ec81bf0d9408c8738800f0be40028101000e03fa06cc0d5018e0f3c06c80df02031d3401f873e81bf001c00280df01ff0bd411c84d281bf0c5c03580df01b603e639c81210e2d037e18d81210e8503661e780d5018e001c002874f0ede1de406d834d0eee0c5c17a40d5838a031c3b7806b0e3e1d0400280d5030204943bd40d5838a1b14171810d01a3002c32d40c781aa0714068874104d2046406a81c5079e1de4055c0ab018e009a06ac0d104ce1d3c1a4826104ce1ce40fd81190eaa065401340d184ce0344069c1210e7103460e28741038a04943bd8319021a196c00586c48193002c32a40c7831a0df205fc3fd0d7902ee0e18416816f13340c88011802202ae0e684c0814708041f8407f848601fa04bc007078d00be0338082805b05a40af4013805e0bcc009802d05360a5c1af4041891a117c0208432805b004c016804b00a70b24013402d815600bc016802700a60844001809700c2014204bc2ef0006038417480f708d2119c23883230146025a055c07d004d028e0c98176812f025c0fc81f70f51025e074868880ff01fc214835308fd020611f828880ff0d642144077800a020422e847b087a01dc122402f802600bc025804f802e044410d84a8805f00b417982ef005e135c07f4047844e131a017c02d000603a402a802f0122011c22d846901b20b5406488390b0a0d02023c02f0582000c016805500260ba401b807f008e013c0bb402f800600b402a801305d200bc04b8037044e04041d4804f004e0d0c2708177052e0a6c02384270206118a04bc003005a0154074867d000600b402a80e9024219e2017c02f00fe000c016805501d219f203fc0e90206025a017c02d00260ba401b804f005e) (ReplayFast.packedGroup 6 0x2ae25883c3077d029608a808881331b0c007874d07861d6a044c0890132098c1bc8267000e1ce204cc0890e7e099c39c8039012f046c3a240898e7e1cec044804b04c5022639f873b04ce09b439c808902b9014613f818b093500860108050812b0ce40e1810080af0bdc02b4033833200ca049c78d00fe198a019c2f9006500b60d0802c811309b420d40838f3e0074334407b82ca07e407b820b08d5018e0a680aa80a30534004401d803a018a025c1f1075d010e1a78088804709f417d84cc803f045c3d1401983f205aa003c0bb0661001600c800502760adc18c818303b201a401480070032001418e813a800b0064002801f013d001606c8019069e0adc120823f052e008c00281bb0126009a011c117013604541408647001a1b8a00fc34f056e0c6400080990382001411d804b0fed0066003801f00321dbc04a871d058205fc0f687f90ee1006600f8019000e007c18c804309c9007e003808e8033007c0d2825a800f001c00c81bf03b205440118739022a01b437140238046100c08a825680531ce408a86e28047001c00c815100d9006600380a50632006401480230e2d00a60038151012e006600383190086029425a4007814a05440038019037e027c0eb807100a200a40058115050a00ba028c0af0ca100a608a86468033029400c4007814a0c6404f80070c9a0b040df81ed03ae194432e81170cbe0d2c03d87f90cb5001e041809f005206fc0eb8051015e045c07881bf03ae009418c877d0696001a057c0f10e8500a6052802880a3027c05782c1037e07b40eb80510caa19743fc84c90206196a028c09f00a20322057c09f014a1c6432681e5096d02b613383488157019c00440a58456025204fc2cf05c1001e0a88009000e132c04ec65d00161b1a04dc755001a197a04ac1210632025439f80d90136008c39c409b82a2025e1338078812b036439f831900861ce4133802a811f0bac32c4007800e025a043c00d0ca1021631b8083801619ba028c00b03ca107a00fc01f063204440ea80e0800b07440eb82b700a200040024051813602ba027c279011a020a011c1d900460352021c1d90186060c021815e809b075c1ee4047855608d200ac031002a00ec38f80470e3207c41e584f4808f1c5417d81170e4900c600a82f7009d005600a80850076011c02680510062021a045c7cb02c5021e39a8737055e02a4358404d8076013c25a80850696013438f87210746134425d82030cf1011e00a803b009e12d41a28051008e08ac01d871905661f12018c71900621c8a023c04d0e321c8400dc1f1066d005638e8047096a013c00a80870e2a1c64393808b0e460d340aa8089051a006c121842306b9006e00d823c810f013c0238085096a00ec1a6804d0e3e021c38c408b822a0dca00ac047096a00ec00a8718808f013c38e8715069a011c08a86da8113077424d8144810f1c840f887f8810b021401d804f096a021c11582b3081206c2043c34b009a1c8419b81ed03e212cc38c4085809e12d401d871d098a015c38c4003800620fa040c00307c101fe001826e80fb000c1e4407b8006044a03cc0030f7101de00187e080eb000c03c407380060dc2038c003104d01be00183b480db000c420406380061fca030c00304250026001800880bf000c17a405783e205aa029c24306b5014605b84b4809f0344392404d800605343f04033806605e2023c27f00d20f42020c00302b100ee075871a80730bec055401185f600440bc403784a22122019c12502ed00c601883fd0d5500c62db85b504ca097c355800f01520ab415784f5030a059c1fc82d90016072c21283fb039e0b4419a402f80060f32015c003018900a600586aa8037102c38b40198d56002c326401586020cfa009c2a3053e0052002c34f03d607a4126831901ca04f2001c01b042200c400980050036000c177801901ee018401c832d027e04e200cc031005210c400c84690026006c106811d012200bc22d803705aa015a014c01908d200c4238802900060bbc0708013000a006c174822500c60184023817702720cf401940298062000c00c82ef01c2004c002801b03460f74114806300c2011c09c80f7038e119a009c01b0062084401d801b05de04fc23383290026018407b40138052006408e8013000600ac249804100a202742478399082101062338005003203a406b8041049500ee0e1813f0006006417780e100360cb401d8229033a101a01dc2ef03860cb409f80030032038400d822502be101a017c0050032000c07a40058032000c017801b0076088402882db01d203dc01b800503aa074c1254005803600ec110802f0032000c02880f7043e001201dc02f0062000c00c82ef01c2006c01d84d901ee0016026802f023a004c0028003076e02b40438281057d00ee001801905de038400d822900c203dc174830f003205dc234847108ca0c14019c1bd03f207dc3d3403180fa006a017c11d019a032c0b0801b003201f402f401b8036030400c82e9007600bc00d811d00260bcc002800305de01d41bd806d0062083c01383b907da013c09a8053014a038404f8033006e038a018c03b003601d40188027009f00ec17482f3003601d41bd82a300fe109c02783ad022a1e6a036c03b05d20bcc00d807506f600bc00987f5011e0a9c25e818c80ab045c08a870e8077))) (q (q (ReplayFast.packedGroup 6 0x52009c00b002600b4271808500b205f427a402d829a01c400ac04b0029004e005814d0096005403680710026133c04e40078016001c013c1150dcd001e005804f00ce001a00dc00b029a1da4027806d01e2195a00cc01b0dd9004e00d868880230acc0d9400b802600440138019009200c408b800b005a1b2a018c1210c99006608a801100260094018801907a61f6c0cd81488063002c03186988033009408a80630c8d00460b281a90022001400c86cd082a00140a6800b022a198403686f2803305940d481230021004e0098027000a048c36681210016045408b8661064e1e0c03082f700321a2a013c027009a1d0a013c0f100921942009c0a5002605940d48011000a009c09186cd0ef61dd43bf81210152132c073872705561a2c07e86f2804f048c3c0401382ca06a40088013062e075c0b9800502461052009c165035200440a6800502461b343bd877f0242002c39384cb0cc201ac03c868a8023004439e4007800e00843414007829a07e411b86e700da001a008c0130021007601582e08027004c39d8405004a018c07d86e080271cf400e873f0e76004c33e806b005d004e3a0801303f2042c39c401f82a601e404f401d80221cf2009c74109961d0c0eb81dd0936058a008c715000a049c3a3400381d6004439e8001806e03ac0088001003a00440094001802200040018014803b099c39c40038e7200340a780030ca1004600080310076004401c801d00ce015200ec0010062004400e814f03221fdc01d80b705c60b94121803900061edc15181170cda03c409187ad0f5e08bc0ee82ab07ea0e9a00ec01d016d004600080310076004401f8067022a1c02008c031000200ec0a78003003e0bf4008401f85f6007c08b804680230004018803b029e00440b2808301e21e8408b87a303b6048c3d2401d80120bec08b87aa80230004018801d0322009c008833302321daa013c191000200ec0a780030cae03c43b481dd02be1edc0f38026803b0004018803b0e9600fc00e403181d6014c01a803080a700c402980090322053c000801500da1fdc3db808d062605240ee810c80a70024028c1150dd100de0c887f7066204a40e18009035e07b40ba829702920c4a01ac19102be1fdc1218034802f064400b822100c900d60e180ee806303ac0008031059e00fc0a78003002900c60188035006e048c16e4037829e01b409180368083048c3ab4037822a1c2201ac03501d6053c3a782f904c207b401b834b00ee0cdc3a8403789a6097417c80090e9a053c3aa82930ea2010405f8752806b00c40758009029e00f40018653015a0bec1a5805f01e20c543a84031800203fc01880150e5a053c01a82fb03b61cbc07883a309a2193c101867a806b045c398403181d600c2019c1f7012a06ba000c121000203ac39e40078d82002c32b40018066001c00040338012048400081270f3200240c880390f2e1fdc0af81c3038a1e4c0d881af0236134415581ed0df21e540ba827902820962000c121006600dc000809904ce01fc1e040018242002405d8037006602440288001001a198a000c00100ba03b4402803480a300240908037006605940068092806f03ac06940338066016c019812107de1a32019c12100121e1400482c2804702243b740138e7e0026011803300d2004c03f82ed0011004e011803300d2053c038807f0012048417f4009829e008c0198071006600240b880fe801300dc011803300d209fc1a7823d00a2053c00481a7032e004a01bc023006601a413f834f047a093c0138385032605d2019c02300660a8413b8384806700dc0198022806f01d40378037012e1bfc37d86fd0dc203b408280531091025e03780750046046c36a800b0cce064412d4075804601cc08b811500e901be037809701d61b8204bc06f02360b343c3406f804601cc037811700eb048436f406f804601cc08d812101bd013e090803a808f0034336402381d6013c037804f008e01d4011876a80eb011c08b873c80df0fcc0c8849b0fed007600e806e809f1014027809700d201d204bc117005602ac04d4075822a025a027c047009d01be184874a809f0bc43a54047808e09f417d827709b9011e023807500de013c02340758322212400b84d502e20196032814303de1eda027c34f01422124198824d03be0fd41cf404780de0d3c0278075001e19c436a811b008e1a6a03ac04f00de0d3c3468787023602ba027c04f017201bc1a78115008e0b7a027c075009e003c08b81210d6d013e0378115070201d41a7827f00d208d402782ab004e064c3eb8174812f095c371406f80de09f417d81a902f6051c103406f81d6025c0d48171013e01bc00a80bb8242101205cc0b90c72002c33940b9801e0e0a04bc0eb012e1b8405ac1230de5025e08a8096815f1bd4023c047036d010e034804281570d341fb40a583ae0cba04cc1c9082d0226044873f022a1ba4047800500de011609080148027004c0228174811313943ad808909c61a12044c14d007a01e4047403d807a0014044811502420cca044c03d000a1cf201ec089013200fc01e80a5015602b608b875481570bec0c48751066e13440d580f2814b022408b8089013200f421582b1007204541d9403d8112026401f86c30e9a002c32c803906621dcc0f1803d0ee1026604c80a50156099c056804b0e91) (ReplayFast.packedGroup 4 0x1d6c15780b30486091c04587488017001c007815100160044006809f010201b400940118e76048c3b2400b82a20244038802f00160044009c029007e100a008c19110920fcc051400f80061d62006c02500c6064426187f7002e057a005c73b022a0efa003c00b001a0e84005800d00d6001c07c400d800e002c00680c70e710036005800d04ce003a006c007002a1d34002874b05ce1d3400686e2801f003c08a831e80170054009800b0022001c102828b09f100560038015001e100c09186cc802b010439c40138022001c00f4011800e139400880070052006400982e7002a045c02b86f0803300a400c86e104da029c116401982ae1b9c00280b4802b07c4173810b0dd5004e17386e08023004400384e48023002c0d48015000e002c00681f103520594008820b01ee11ac03682ce80231ecc12e81b4801b07c41d78717035205bc12e81b50cfe01ec036809e8017002c00680450e790036003802b003a021c003801d00560034018400b8016003c04086c08017001c040874a800f001c00583c30e79001e1e1800b004e002c003801b0086048c3b64007800e0144003800b0ece07c40a6801100da023a008c7670022008c20481ae800f002c0a6800703e2004c1738019030e1bc405886f309c60c541a5867500fa017c375803d0296)) (q (ReplayFast.packedGroup 2 0x24003873b00e6002a001c00d000a000a006c0070802001c002875900020034340800f800e0e8c019875e801b001c39d8001001a1d7401e8021001500360d0825b0191001600280008017048438c4001800e000400480108003000400583eb0e8d002e090800107d61c9a000c007001606a400086bf0eca) (ReplayFast.packedGroup 1 0x7580070006002420080030012001c00286810e76000400380090016003c3ac400b801212fc00540058006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15042 : (runProg 6 (evenMask 217) (s15042,get4 s15042 0) p15042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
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
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h19 h21 h50 h51 h55 h57 h67 h68 h74 h83 h85 h89 h110 h111 h114 h119 h126
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u23 := (R u55 (R u21 (R u19 Z1161 19) 21) 55)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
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
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u20 := (R (R (R (R u19 (R (R Z959 u3 3) u17 17) 19) u23 23) u51 51) u147 147)
  have u27 := (R (R (R (R u19 (R (R Z962 u3 3) u17 17) 19) u23 23) u51 51) u147 147)
  have u84 := (R u20 Z989 20)
  have u22 := (R (R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u23 23) u53 53) u149 149)
  have u29 := (R (R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u23 23) u53 53) u149 149)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u32 (R u22 (R u20 Z1212 20) 22) 32)
  have u91 := (R u27 Z1360 27)
  have u28 := (R u32 (R u27 (R u20 Z1418 20) 27) 32)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u32 (R u29 (R u22 Z1521 22) 29) 32)
  have u31 := (R u32 (R u29 (R u27 Z1573 27) 29) 32)
  have u18 := (R u22 (R u20 (R u2 Z895 2) 20) 22)
  have good : Claims4 f s15042 := ⟨⟨⟨⟨⟨(R u65 Z28 65),Z2016,Z3672,Z6568⟩,⟨(R (R Z559 u67 67) u91 91),Z2231,(R Z4462 u126 126),(R Z7086 u18 18)⟩,⟨(R u96 Z1247 96),Z2645,(R Z5558 u23 23),Z7354⟩,⟨Z1820,Z3052,Z6112,(R Z7565 u18 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u112 Z2071 112),Z3877,Z6656⟩,⟨Z653,(R u112 Z2280 112),(R Z4686 u126 126),(R Z7181 u74 74)⟩,⟨(R u29 (R u21 Z1483 21) 29),(R u22 Z2749 22),(R Z5585 u23 23),(R Z7406 u18 18)⟩,⟨(R u68 Z1860 68),(R (R Z3154 u93 93) u126 126),(R Z6228 u74 74),Z7743⟩⟩,⟨⟨Z309,Z2135,Z4090,(R (R Z6906 u74 74) u89 89)⟩,⟨(R (R Z723 u74 74) u110 110),(R (R Z2343 u110 110) u111 111),Z4920,(R (R Z7207 u18 18) u74 74)⟩,⟨(R u96 Z1651 96),(R Z2866 u24 24),(R Z5816 u126 126),(R (R Z7516 u18 18) u89 89)⟩,⟨Z1923,(R u48 (R u32 Z3274 32) 48),Z6324,Z1923⟩⟩,⟨⟨(R u68 Z386 68),Z2192,Z4230,(R Z6958 u18 18)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112),Z5191,(R (R Z7309 u18 18) u89 89)⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z2994 u114 114) u126 126),Z5950,(R Z7536 u18 18)⟩,⟨Z1966,Z3437,(R Z6392 u18 18),Z1966⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z2028 u111 111) u119 119),Z3763,Z6592⟩,⟨(R (R Z590 u4 4) u28 28),(R Z2238 u111 111),Z4578,(R Z7090 u18 18)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z5563 u23 23),Z7361⟩,⟨(R Z1844 u4 4),(R Z3075 u28 28),(R Z6128 u89 89),(R Z7696 u89 89)⟩⟩,⟨⟨Z247,Z2079,Z3882,Z6680⟩,⟨(R Z667 u93 93),(R u112 Z2287 112),(R Z4716 u126 126),(R Z7187 u74 74)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R Z2781 u114 114) u126 126),(R Z5652 u126 126),(R Z7434 u89 89)⟩,⟨Z1871,Z3163,Z6268,Z7771⟩⟩,⟨⟨Z335,Z2146,(R Z4114 u126 126),Z6922⟩,⟨(R Z748 u31 31),(R u48 Z2363 48),Z5046,(R (R Z7212 u18 18) u74 74)⟩,⟨(R u96 Z1657 96),(R u113 Z2927 113),(R Z5852 u126 126),(R Z7522 u18 18)⟩,⟨Z1931,(R u112 (R u96 Z3300 96) 112),Z6348,Z1931⟩⟩,⟨⟨(R u65 Z447 65),Z2202,(R Z4390 u23 23),Z6993⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2514 113),(R Z5283 u126 126),(R Z7313 u18 18)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z3005,(R Z6045 u18 18),(R Z7541 u18 18)⟩,⟨(R Z1974 u110 110),Z3463,(R Z6500 u89 89),(R Z1974 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),(R u48 Z2045 48),Z3858,Z6612⟩,⟨Z618,(R u48 Z2248 48),Z4606,(R Z7120 u89 89)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z2678 u84 84) u114 114),(R Z5573 u23 23),Z7380⟩,⟨(R u68 Z1848 68),Z3104,Z6152,(R Z7703 u89 89)⟩⟩,⟨⟨(R u22 Z267 22),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z3994 u23 23),Z6708⟩,⟨Z676,Z2313,(R Z4730 u126 126),(R Z7196 u74 74)⟩,⟨(R u96 Z1608 96),(R (R (R Z2786 u86 86) u114 114) u126 126),Z5791,Z7451⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3211,Z6288,Z7852⟩⟩,⟨⟨(R Z348 u67 67),Z2170,Z4158,(R (R Z6948 u18 18) u89 89)⟩,⟨(R Z772 u111 111),(R u48 Z2407 48),(R Z5111 u23 23),(R (R Z7241 u74 74) u89 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z2946,(R Z5864 u126 126),(R Z7526 u18 18)⟩,⟨Z1951,Z3335,(R Z6364 u18 18),Z1951⟩⟩,⟨⟨Z475,Z2209,(R Z4406 u23 23),(R (R Z7042 u74 74) u89 89)⟩,⟨(R u22 (R u21 Z1105 21) 22),(R u113 Z2518 113),(R Z5514 u23 23),(R Z7318 u18 18)⟩,⟨Z1797,(R (R (R Z3020 u51 51) u57 57) u187 187),Z6064,(R Z7547 u18 18)⟩,⟨(R u55 Z1989 55),Z3589,(R Z6516 u89 89),(R u55 Z1989 55)⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z191 u66 66) u67 67) 68) u84 84),(R u112 Z2061 112),Z3862,Z6632⟩,⟨(R u29 Z634 29),(R u112 Z2273 112),Z4662,(R (R Z7174 u18 18) u74 74)⟩,⟨(R u27 Z1376 27),(R u113 Z2724 113),(R Z5580 u23 23),(R Z7402 u18 18)⟩,⟨(R u68 Z1854 68),(R u29 Z3115 29),(R (R Z6177 u18 18) u74 74),(R Z7717 u89 89)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2125,(R Z4066 u23 23),Z6891⟩,⟨Z705,Z2339,Z4871,(R Z7201 u74 74)⟩,⟨(R u96 Z1645 96),(R (R u55 (R (R (R Z2810 u23 23) u51 51) u53 53) 55) u183 183),Z5807,(R (R Z7512 u18 18) u89 89)⟩,⟨Z1907,(R Z3259 u119 119),(R Z6296 u18 18),Z1907⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R (R Z2185 u74 74) u110 110),(R Z4182 u126 126),(R Z6952 u18 18)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2471 48),Z5161,(R Z7275 u74 74)⟩,⟨(R u2 Z1730 2),Z2965,(R Z5869 u126 126),(R Z7531 u18 18)⟩,⟨Z1957,Z3394,(R Z6372 u18 18),Z1957⟩⟩,⟨⟨Z519,Z2224,Z4438,(R Z7068 u18 18)⟩,⟨(R (R Z1198 u85 85) u119 119),(R u113 Z2604 113),(R Z5548 u23 23),(R Z7346 u89 89)⟩,⟨(R Z1815 u67 67),(R Z3048 u91 91),Z6084,(R Z7555 u18 18)⟩,⟨(R u55 Z1996 55),Z3619,Z6548,(R u55 Z1996 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z2024 u111 111) u119 119),Z3758,Z6572⟩,⟨(R Z560 u67 67),Z2235,Z4554,(R Z7087 u18 18)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R u20 Z2646 20),(R Z5560 u23 23),Z7355⟩,⟨Z1821,Z3054,(R Z6114 u18 18),(R Z7566 u18 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2073 112),Z3878,Z6664⟩,⟨Z657,(R u112 Z2281 112),Z4690,(R Z7183 u74 74)⟩,⟨(R u29 (R u21 Z1484 21) 29),(R u22 Z2750 22),(R (R Z5586 u23 23) u126 126),(R Z7408 u18 18)⟩,⟨(R u68 Z1863 68),(R (R Z3155 u93 93) u126 126),(R Z6232 u74 74),Z7746⟩⟩,⟨⟨Z329,Z2136,Z4094,(R Z6909 u74 74)⟩,⟨Z735,(R (R Z2344 u110 110) u111 111),(R Z4935 u126 126),(R (R Z7208 u18 18) u74 74)⟩,⟨(R u96 Z1652 96),(R Z2890 u119 119),(R Z5833 u126 126),(R (R Z7517 u18 18) u89 89)⟩,⟨Z1924,(R u48 (R u32 Z3280 32) 48),Z6328,Z1924⟩⟩,⟨⟨(R u68 Z392 68),Z2193,(R Z4370 u23 23),(R Z6985 u89 89)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u113 Z2511 113),(R Z5192 u126 126),(R Z7310 u18 18)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z2996 u114 114),Z6032,(R Z7537 u18 18)⟩,⟨Z1969,Z3452,(R Z6398 u18 18),Z1969⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R (R Z2029 u111 111) u119 119),Z3764,Z6596⟩,⟨(R (R Z591 u4 4) u28 28),(R Z2240 u111 111),(R Z4582 u126 126),(R Z7094 u18 18)⟩,⟨(R Z1355 u89 89),(R Z2675 u114 114),(R (R Z5564 u23 23) u126 126),Z7368⟩,⟨Z1845,(R Z3077 u28 28),Z6136,(R Z7697 u89 89)⟩⟩,⟨⟨(R u22 Z261 22),Z2083,Z3883,Z6684⟩,⟨(R Z668 u93 93),Z2295,(R Z4722 u126 126),(R (R Z7188 u18 18) u74 74)⟩,⟨(R u96 Z1557 96),(R (R (R Z2782 u86 86) u114 114) u126 126),Z5764,(R Z7441 u89 89)⟩,⟨Z1873,(R Z3181 u30 30),Z6272,Z7801⟩⟩,⟨⟨Z341,Z2156,Z4138,Z6927⟩,⟨Z761,(R u48 Z2364 48),Z5055,(R (R Z7213 u18 18) u74 74)⟩,⟨(R u96 Z1658 96),(R u113 Z2930 113),(R Z5858 u126 126),(R Z7523 u18 18)⟩,⟨Z1932,(R u112 (R u96 Z3309 96) 112),(R Z6361 u18 18),Z1932⟩⟩,⟨⟨(R u65 Z450 65),Z2203,(R Z4392 u23 23),Z7000⟩,⟨(R (R (R (R Z932 u66 66) u84 84) u86 86) u114 114),(R u113 Z2515 113),(R Z5301 u126 126),(R Z7314 u18 18)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R u27 Z3006 27),(R Z6046 u18 18),(R Z7544 u18 18)⟩,⟨(R Z1976 u110 110),Z3464,(R Z6504 u89 89),(R Z1976 u110 110)⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u84 84),(R u48 Z2047 48),Z3859,Z6620⟩,⟨(R u29 Z621 29),(R u48 Z2259 48),(R Z4614 u126 126),Z7139⟩,⟨(R Z1359 u74 74),(R (R Z2680 u84 84) u114 114),(R Z5574 u23 23),Z7397⟩,⟨(R u68 Z1851 68),Z3105,Z6164,(R Z7712 u89 89)⟩⟩,⟨⟨Z288,Z2110,Z4014,Z6712⟩,⟨Z689,Z2314,(R Z4732 u126 126),(R Z7197 u74 74)⟩,⟨(R u32 (R (R (R (R Z1642 u24 24) u28 28) u30 30) u31 31) 32),(R u55 Z2795 55),Z5792,Z7452⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R u55 Z3222 55),Z6292,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩⟩,⟨⟨(R Z349 u67 67),Z2176,Z4162,(R Z6949 u18 18)⟩,⟨(R Z773 u111 111),(R u48 Z2408 48),(R Z5114 u23 23),(R (R Z7245 u74 74) u89 89)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z2958,(R Z5866 u126 126),(R Z7528 u18 18)⟩,⟨Z1953,Z3339,(R Z6365 u18 18),Z1953⟩⟩,⟨⟨Z478,Z2217,(R Z4410 u23 23),(R Z7043 u74 74)⟩,⟨(R (R Z1195 u83 83) u85 85),(R u113 Z2519 113),(R Z5518 u23 23),(R Z7319 u18 18)⟩,⟨Z1799,Z3031,Z6068,(R Z7550 u18 18)⟩,⟨Z1990,Z3614,(R Z6524 u89 89),Z1990⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u112 Z2065 112),Z3863,Z6636⟩,⟨Z645,(R u112 Z2274 112),(R Z4666 u126 126),(R (R Z7177 u74 74) u89 89)⟩,⟨(R u27 (R u19 Z1380 19) 27),(R (R Z2731 u85 85) u119 119),(R Z5581 u23 23),(R Z7403 u18 18)⟩,⟨Z1856,(R u29 Z3121 29),(R Z6212 u74 74),(R Z7730 u89 89)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z2130,(R Z4068 u23 23),(R Z6901 u74 74)⟩,⟨(R (R Z719 u74 74) u110 110),Z2340,(R Z4903 u126 126),(R (R (R Z7204 u18 18) u74 74) u89 89)⟩,⟨(R u96 Z1647 96),Z2840,(R Z5809 u126 126),(R (R Z7513 u18 18) u89 89)⟩,⟨Z1918,(R (R Z3261 u111 111) u119 119),(R Z6308 u89 89),Z1918⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R (R Z2188 u74 74) u110 110),(R Z4198 u23 23),(R Z6953 u18 18)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2481 112),(R Z5163 u126 126),(R Z7293 u18 18)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z5871 u126 126),(R Z7532 u18 18)⟩,⟨Z1960,Z3395,(R Z6377 u18 18),Z1960⟩⟩,⟨⟨(R u27 Z522 27),Z2225,Z4442,Z7072⟩,⟨(R (R Z1199 u83 83) u119 119),(R u113 Z2615 113),(R Z5550 u23 23),(R Z7347 u89 89)⟩,⟨(R Z1817 u67 67),(R Z3049 u91 91),Z6096,(R Z7556 u18 18)⟩,⟨Z2004,Z3620,Z6552,Z2004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2025 u111 111),Z3759,Z6580⟩,⟨(R (R Z562 u67 67) u91 91),(R Z2236 u111 111),Z4566,(R Z7088 u18 18)⟩,⟨Z1307,(R u20 Z2647 20),(R Z5561 u23 23),Z7359⟩,⟨Z1824,Z3060,(R Z6115 u18 18),(R Z7690 u89 89)⟩⟩,⟨⟨(R u65 Z238 65),(R u112 Z2074 112),Z3880,Z6668⟩,⟨(R Z665 u93 93),(R u112 Z2285 112),Z4710,(R Z7185 u74 74)⟩,⟨(R u29 Z1485 29),(R u22 Z2754 22),Z5621,(R Z7409 u18 18)⟩,⟨(R u68 Z1864 68),(R (R Z3156 u93 93) u126 126),(R Z6252 u89 89),Z7747⟩⟩,⟨⟨Z330,Z2144,Z4098,(R Z6916 u74 74)⟩,⟨Z742,(R (R Z2345 u110 110) u111 111),(R Z5027 u126 126),(R (R Z7209 u18 18) u74 74)⟩,⟨(R u96 Z1654 96),(R u113 Z2921 113),Z5836,(R (R Z7520 u18 18) u89 89)⟩,⟨Z1927,(R u48 (R u32 Z3283 32) 48),Z6332,Z1927⟩⟩,⟨⟨Z403,Z2200,(R Z4382 u23 23),(R Z6987 u89 89)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u113 Z2512 113),(R Z5227 u23 23),(R Z7311 u18 18)⟩,⟨Z1765,(R (R Z2998 u114 114) u126 126),Z6040,(R Z7538 u18 18)⟩,⟨(R Z1971 u110 110),Z3456,(R Z6400 u18 18),(R Z1971 u110 110)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z2030,Z3829,Z6600⟩,⟨(R u68 Z600 68),(R Z2241 u111 111),Z4590,(R Z7118 u89 89)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z2676 u84 84) u114 114),(R Z5565 u23 23),Z7369⟩,⟨Z1846,(R Z3078 u28 28),Z6140,(R Z7698 u89 89)⟩⟩,⟨⟨Z262,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3886,Z6688⟩,⟨(R Z670 u93 93),Z2300,(R Z4724 u126 126),(R Z7194 u74 74)⟩,⟨(R u96 Z1606 96),(R (R Z2783 u86 86) u114 114),Z5767,Z7447⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z3182 u30 30),Z6276,Z7810⟩⟩,⟨⟨Z342,Z2164,Z4150,(R Z6932 u18 18)⟩,⟨Z762,(R u48 Z2404 48),(R Z5056 u126 126),(R (R Z7214 u18 18) u74 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u113 Z2933 113),Z5861,(R Z7524 u18 18)⟩,⟨Z1934,(R u112 (R u96 Z3310 96) 112),(R Z6362 u18 18),Z1934⟩⟩,⟨⟨Z471,Z2204,(R Z4394 u23 23),Z7014⟩,⟨(R (R (R Z933 u66 66) u84 84) u114 114),(R u113 Z2516 113),Z5306,(R Z7315 u18 18)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R u27 Z3009 27),(R Z6048 u18 18),(R Z7545 u18 18)⟩,⟨Z1977,Z3467,(R Z6508 u89 89),Z1977⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),(R u48 Z2050 48),Z3860,Z6624⟩,⟨Z622,(R u48 Z2261 48),(R Z4642 u126 126),Z7146⟩,⟨(R u27 (R u19 Z1374 19) 27),(R u113 Z2712 113),(R Z5576 u23 23),(R (R Z7400 u18 18) u89 89)⟩,⟨Z1852,Z3108,Z6168,(R Z7713 u89 89)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z2116,Z4050,(R Z6884 u74 74)⟩,⟨(R Z694 u30 30),Z2315,Z4767,(R Z7199 u74 74)⟩,⟨(R u96 Z1643 96),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R Z5794 u126 126),Z7476⟩,⟨Z1899,(R Z3234 u31 31),(R Z6293 u18 18),Z1899⟩⟩,⟨⟨(R Z352 u67 67),(R Z2183 u110 110),Z4166,(R Z6950 u18 18)⟩,⟨(R Z774 u111 111),(R u48 Z2410 48),Z5120,(R (R Z7246 u74 74) u89 89)⟩,⟨Z1712,Z2959,Z5867,(R Z7529 u18 18)⟩,⟨Z1954,Z3392,(R Z6367 u18 18),Z1954⟩⟩,⟨⟨Z512,Z2218,(R Z4418 u23 23),(R Z7054 u18 18)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R u113 Z2521 113) u114 114),(R Z5545 u23 23),(R Z7343 u89 89)⟩,⟨(R Z1813 u67 67),Z3046,Z6072,(R Z7551 u18 18)⟩,⟨(R u55 Z1991 55),Z3616,(R Z6528 u89 89),(R u55 Z1991 55)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u112 Z2067 112),Z3874,Z6648⟩,⟨Z648,(R u112 Z2275 112),Z4674,(R Z7178 u74 74)⟩,⟨(R u96 Z1451 96),Z2734,(R (R Z5582 u23 23) u126 126),(R Z7404 u18 18)⟩,⟨(R u68 Z1857 68),(R Z3152 u126 126),(R Z6216 u74 74),(R Z7732 u89 89)⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z2133,Z4070,(R Z6902 u74 74)⟩,⟨(R (R Z720 u74 74) u110 110),Z2341,Z4904,(R (R Z7205 u18 18) u74 74)⟩,⟨(R u96 Z1648 96),(R u55 Z2841 55),Z5811,(R (R Z7514 u18 18) u89 89)⟩,⟨Z1920,(R (R Z3262 u111 111) u119 119),Z6316,Z1920⟩⟩,⟨⟨(R u68 Z380 68),Z2189,Z4202,(R Z6954 u18 18)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2482 112),Z5182,(R Z7296 u89 89)⟩,⟨Z1749,(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z5872 u126 126),(R Z7533 u18 18)⟩,⟨Z1962,Z3397,(R Z6380 u18 18),Z1962⟩⟩,⟨⟨(R u27 Z531 27),Z2229,Z4446,(R (R Z7084 u18 18) u89 89)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R Z2626 u83 83) u119 119),(R Z5551 u23 23),(R Z7350 u89 89)⟩,⟨Z1818,(R Z3050 u91 91),Z6100,(R Z7559 u18 18)⟩,⟨Z2007,Z3656,Z6560,Z2007⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2027 u111 111) u119 119),Z3760,Z6584⟩,⟨(R (R Z564 u67 67) u91 91),(R Z2237 u111 111),Z4574,(R Z7089 u18 18)⟩,⟨Z1317,(R u20 Z2648 20),(R Z5562 u23 23),Z7360⟩,⟨(R Z1843 u4 4),(R Z3074 u28 28),(R Z6116 u18 18),(R Z7695 u89 89)⟩⟩,⟨⟨(R Z244 u85 85),(R u112 Z2076 112),Z3881,Z6672⟩,⟨Z666,(R u112 Z2286 112),(R Z4714 u126 126),(R Z7186 u74 74)⟩,⟨(R u29 (R u21 Z1486 21) 29),(R (R (R Z2755 u50 50) u53 53) u182 182),Z5634,(R Z7410 u18 18)⟩,⟨Z1865,(R Z3157 u93 93),Z6256,Z7770⟩⟩,⟨⟨Z334,Z2145,Z4110,(R Z6918 u18 18)⟩,⟨(R Z747 u31 31),(R u48 Z2362 48),(R Z5045 u126 126),(R (R Z7210 u18 18) u74 74)⟩,⟨(R u96 Z1656 96),(R u113 Z2924 113),Z5851,(R (R Z7521 u18 18) u89 89)⟩,⟨Z1930,(R u48 (R u32 Z3284 32) 48),Z6344,Z1930⟩⟩,⟨⟨(R u65 Z443 65),Z2201,(R Z4386 u23 23),(R Z6990 u89 89)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u113 Z2513 113),Z5281,(R Z7312 u18 18)⟩,⟨Z1770,Z2999,Z6044,(R Z7539 u18 18)⟩,⟨(R Z1972 u110 110),Z3460,(R Z6496 u89 89),(R Z1972 u110 110)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R u48 Z2044 48),Z3830,Z6608⟩,⟨(R Z614 u74 74),Z2242,Z4602,(R Z7119 u89 89)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z2677 u84 84) u114 114),(R Z5569 u23 23),Z7375⟩,⟨Z1847,Z3080,Z6148,(R Z7702 u89 89)⟩⟩,⟨⟨(R u22 Z263 22),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3978,Z6704⟩,⟨Z671,Z2312,Z4726,(R Z7195 u74 74)⟩,⟨(R u96 Z1607 96),(R (R (R Z2785 u86 86) u114 114) u126 126),(R Z5788 u126 126),Z7448⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z3184 u30 30),Z6284,Z7817⟩⟩,⟨⟨(R Z347 u67 67),Z2165,Z4154,Z6936⟩,⟨Z764,(R u48 Z2405 48),Z5067,(R (R Z7239 u74 74) u89 89)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u113 Z2936 113),(R Z5862 u126 126),(R Z7525 u18 18)⟩,⟨Z1950,Z3333,(R Z6363 u18 18),Z1950⟩⟩,⟨⟨Z472,Z2205,(R Z4398 u23 23),(R (R Z7039 u18 18) u74 74)⟩,⟨(R (R (R u20 (R (R Z1015 u4 4) u18 18) 20) u24 24) u28 28),(R u113 Z2517 113),(R Z5312 u126 126),(R Z7317 u18 18)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R u27 Z3018 27),Z6062,(R Z7546 u18 18)⟩,⟨(R u55 Z1980 55),Z3514,(R Z6512 u89 89),(R u55 Z1980 55)⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u84 84),(R u112 Z2058 112),Z3861,Z6628⟩,⟨(R u29 Z628 29),(R u112 Z2269 112),Z4650,(R Z7173 u74 74)⟩,⟨(R u27 (R u19 Z1375 19) 27),(R u113 Z2713 113),(R (R Z5579 u23 23) u126 126),(R Z7401 u18 18)⟩,⟨(R u68 Z1853 68),(R u29 Z3109 29),(R Z6172 u74 74),(R Z7716 u89 89)⟩⟩,⟨⟨(R Z295 u66 66),Z2122,Z4054,(R Z6887 u18 18)⟩,⟨(R Z695 u30 30),Z2338,(R Z4825 u23 23),(R Z7200 u74 74)⟩,⟨(R u96 Z1644 96),(R (R u55 (R (R (R Z2809 u23 23) u51 51) u53 53) 55) u183 183),(R Z5800 u126 126),Z7478⟩,⟨Z1906,(R (R Z3258 u111 111) u119 119),(R Z6295 u18 18),Z1906⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z2184 u74 74) u110 110),Z4178,(R Z6951 u18 18)⟩,⟨(R Z775 u111 111),(R u48 Z2411 48),Z5160,(R Z7256 u74 74)⟩,⟨(R u2 Z1727 2),Z2962,(R Z5868 u126 126),(R Z7530 u18 18)⟩,⟨Z1956,Z3393,(R Z6368 u18 18),Z1956⟩⟩,⟨⟨(R u27 Z518 27),Z2223,Z4430,(R Z7057 u89 89)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),(R u113 Z2603 113),(R Z5547 u23 23),(R Z7344 u89 89)⟩,⟨(R Z1814 u67 67),(R Z3047 u91 91),Z6080,(R Z7552 u18 18)⟩,⟨(R u55 Z1993 55),Z3618,(R Z6532 u89 89),(R u55 Z1993 55)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u112 Z2070 112),Z3875,Z6652⟩,⟨Z651,(R u112 Z2279 112),Z4682,(R Z7180 u74 74)⟩,⟨(R u96 Z1458 96),Z2748,(R Z5583 u23 23),(R Z7405 u18 18)⟩,⟨Z1858,(R (R Z3153 u93 93) u126 126),(R Z6224 u74 74),Z7733⟩⟩,⟨⟨Z300,Z2134,Z4082,(R (R Z6903 u18 18) u74 74)⟩,⟨(R Z721 u110 110),(R (R Z2342 u110 110) u111 111),Z4915,(R (R Z7206 u18 18) u74 74)⟩,⟨(R u96 Z1649 96),(R u55 Z2843 55),(R Z5812 u126 126),(R (R Z7515 u18 18) u89 89)⟩,⟨Z1922,Z3264,Z6320,Z1922⟩⟩,⟨⟨Z383,Z2191,Z4218,(R Z6957 u18 18)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2484 112),(R Z5185 u126 126),Z7305⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z2993 u114 114) u126 126),Z5946,(R Z7534 u18 18)⟩,⟨Z1963,Z3434,(R Z6384 u18 18),Z1963⟩⟩,⟨⟨Z545,Z2230,Z4458,(R Z7085 u18 18)⟩,⟨(R u96 Z1235 96),Z2628,(R (R Z5557 u23 23) u126 126),(R Z7351 u89 89)⟩,⟨Z1819,(R Z3051 u91 91),Z6108,(R Z7560 u18 18)⟩,⟨Z2010,Z3660,Z6564,Z2010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15042 ok15042)
