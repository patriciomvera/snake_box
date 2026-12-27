import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25434 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144006675268616232) (lf 90117) (lf 90117)) (node (lf 34638307680279) (lf 1144052856300486780) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777877) (lf 1107962482066145292) (lf 1777877) (lf 1777877)) (node (lf 3350935) (lf 1108016358136594470) (lf 3350935) (lf 3350935))) (node (node (lf 113261375897743) (lf 136351925428344) (lf 113261375897743) (lf 113261375897743)) (node (lf 12819292335) (lf 1062938032812687382) (lf 12819292335) (lf 12819292335)) (node (lf 1153042465383121056) (lf 1107963581577854990) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3277107) (lf 9224480053213180903534) (lf 3277107) (lf 3277107))) (node (node (lf 51129237069837) (lf 6420178589958019465240) (lf 51129237069837) (lf 51129237069837)) (node (lf 1044953874766020804) (lf 945863679390810145) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16443662547) (lf 891795194289471510) (lf 16443662547) (lf 16443662547)) (lf 3342701)) (node (node (lf 3288703013) (lf 1144016570537721886) (lf 3288703013) (lf 3288703013)) (node (lf 981902380739747986) (lf 675614713446580232) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204713140467) (lf 1126029657402867738) (lf 140204713140467) (lf 140204713140467)) (lf 981874338628845584))) (node (node (node (lf 1188972292932182020) (lf 1144008874291871788) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 3825639449) (lf 88519813152776) (lf 3825639449) (lf 3825639449)) (node (lf 16846119123) (lf 1107962482066341900) (lf 16846119123) (lf 16846119123)) (node (lf 3408145) (lf 1071972167417741362) (lf 3408145) (lf 3408145))) (node (node (lf 14295441555) (lf 1144027563506122819) (lf 14295441555) (lf 14295441555)) (node (lf 1564857) (lf 127554154201114) (lf 1564857) (lf 1564857)) (node (lf 62129722466349) (lf 1107963581577969678) (lf 62129722466349) (lf 62129722466349)) (lf 3293509)) (node (node (lf 86441664369572614550765582) (lf 981886983549435928) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027432133) (lf 1157562556476244038) (lf 14027432133) (lf 14027432133)) (node (lf 139104664330421) (lf 9002902903167637831702) (lf 139104664330421) (lf 139104664330421)) (lf 3211639)) (node (node (lf 7449468967) (lf 981886984891613228) (lf 7449468967) (lf 7449468967)) (node (lf 14295916741) (lf 1107960283042971656) (lf 14295916741) (lf 14295916741)) (node (lf 68727329366077) (lf 129749620244516) (lf 68727329366077) (lf 68727329366077)) (lf 927825091357073432))) (node (node (node (lf 24740957921293) (lf 1116988376039227438) (lf 24740957921293) (lf 24740957921293)) (node (lf 137451705696443) (lf 945844441829752844) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853149) (lf 9076743917160580661260) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 9002902928456405270596) (lf 3375389) (lf 3375389))) (node (node (lf 1252047979033116695) (lf 1135026963804553306) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 581699) (lf 141302814277668) (lf 581699) (lf 581699)) (node (lf 62129856700463) (lf 9076842997451894620174) (lf 62129856700463) (lf 62129856700463)) (lf 3277139)) (node (node (lf 29139809902597) (lf 927843788289327132) (lf 29139809902597) (lf 29139809902597)) (node (lf 16040730831) (lf 1126027460996972648) (lf 16040730831) (lf 16040730831)) (node (lf 136905775538359) (lf 115454224138266) (lf 136905775538359) (lf 136905775538359)) (lf 3416479)) (node (node (lf 7583703087) (lf 9371765743541136310324) (lf 7583703087) (lf 7583703087)) (node (lf 47834326425623) (lf 8781541966586139164680) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711704186634747966) (lf 1071972167417741348) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 963859940924637212))) (node (node (node (lf 1171471) (lf 1135007172595253302) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 1157540562485264398) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 78067875921934) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 8560235114981610897478) (lf 3211559) (lf 3211559))) (node (node (lf 14563877015) (lf 7526983229984559317008) (lf 14563877015) (lf 14563877015)) (node (lf 14027382981) (lf 137449758998566) (lf 14027382981) (lf 14027382981)) (node (lf 111225898279995991998988336) (lf 1044917583901655062) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3408225)) (node (node (lf 57727112224777) (lf 837765198806106142) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448465) (lf 5239505895649074839560) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950812216) (lf 129749620244506) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 117658683621443)) (node (node (lf 168228903354419) (lf 9372080996614564446262) (lf 168228903354419) (lf 168228903354419)) (node (lf 1108004270019068102) (lf 8707502790911056789516) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056881) (lf 137447141163046) (lf 1056881) (lf 1056881)) (lf 954849988058832926)))) (node (node (node (node (lf 1335443) (lf 102266125443116) (lf 1335443) (lf 1335443)) (node (lf 65424633159703) (lf 9298276018015710412876) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777817) (lf 891789696731217932) (lf 1777817) (lf 1777817)) (node (lf 3514795) (lf 1062957271447273522) (lf 3514795) (lf 3514795))) (node (node (lf 82209907429036952849072140) (lf 139650460311678) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 17114325167) (lf 1157559254720086038) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 891790796242862094) (lf 1908841) (lf 1908841)) (lf 3506485)) (node (node (lf 10478164998020239958028) (lf 6715371531134182948888) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1044953874766020744) (lf 1062957275004371012) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 2007157) (lf 1098960780235522070) (lf 2007157) (lf 2007157)) (lf 3285391)) (node (node (lf 7315234829) (lf 9371909846634584522782) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 8707538817509052563464) (lf 1744981) (lf 1744981)) (node (lf 140204578857179) (lf 108856349081636) (lf 140204578857179) (lf 140204578857179)) (lf 1116971880478695440))) (node (node (node (lf 11342651529) (lf 102266259660846) (lf 11342651529) (lf 11342651529)) (node (lf 8120639513) (lf 1157559253780561928) (lf 8120639513) (lf 8120639513)) (node (lf 6241869901) (lf 8560172032700990390284) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 1071984262045827122) (lf 3522833) (lf 3522833))) (node (node (lf 14295474329) (lf 1135023665269669972) (lf 14295474329) (lf 14295474329)) (node (lf 1548473) (lf 141303216979994) (lf 1548473) (lf 1548473)) (node (lf 1639378441399271468) (lf 8560172033800502018062) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3227975)) (node (node (lf 104464343359638) (lf 9371909843336049639448) (lf 104464343359638) (lf 104464343359638)) (node (lf 15906480325) (lf 1071972170840522834) (lf 15906480325) (lf 15906480325)) (node (lf 1135041812513849524) (lf 9076743922658138800150) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3449251)) (node (node (lf 131403519221903) (lf 9371864818334892130348) (lf 131403519221903) (lf 131403519221903)) (node (lf 134705007206597) (lf 1071931485487153160) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672121417788) (lf 137447141163044) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1116982327987077144))) (node (node (node (lf 42334217805837) (lf 819754099167117364) (lf 42334217805837) (lf 42334217805837)) (node (lf 16778772667) (lf 1107974028415385612) (lf 16778772667) (lf 16778772667)) (node (lf 14832738461) (lf 9076861010750892507148) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 8707809066472044118084) (lf 3490077) (lf 3490077))) (node (node (lf 118209782210711) (lf 1144046257687216240) (lf 118209782210711) (lf 118209782210711)) (node (lf 1459212463857246274) (lf 134151224066084) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 140203907735759) (lf 882787994900316182) (lf 140203907735759) (lf 140203907735759)) (lf 3391829)) (node (node (lf 1315079681179164676) (lf 1080966175620202524) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 13893165199) (lf 1108015261510713452) (lf 13893165199) (lf 13893165199)) (node (lf 140204310421719) (lf 135247849357338) (lf 140204310421719) (lf 140204310421719)) (lf 3539325)) (node (node (lf 7583703081) (lf 9150666023434607001652) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151126) (lf 8707809033486695284744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578889967) (lf 1071984262045827108) (lf 140204578889967) (lf 140204578889967)) (lf 1144000075715338268))) (node (node (node (lf 43433863667727) (lf 112162669617228) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091053) (lf 1098966829294845966) (lf 16980091053) (lf 16980091053)) (node (lf 729169) (lf 1071934784021938190) (lf 729169) (lf 729169)) (node (lf 3326247) (lf 9076743949046417866822) (lf 3326247) (lf 3326247))) (node (node (lf 14563877001) (lf 6715398548333900709904) (lf 14563877001) (lf 14563877001)) (node (lf 15638077639) (lf 108862456250418) (lf 15638077639) (lf 15638077639)) (node (lf 132507192107217) (lf 1107967979624366102) (lf 132507192107217) (lf 132507192107217)) (lf 3514795)) (node (node (lf 127555698294953) (lf 7600878300367170224158) (lf 127555698294953) (lf 127555698294953)) (node (lf 1974481) (lf 7748263089678137262088) (lf 1974481) (lf 1974481)) (node (lf 136905775554777) (lf 891820483057057818) (lf 136905775554777) (lf 136905775554777)) (lf 711647910458277904)) (node (node (lf 1482805) (lf 1144027567533047886) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 675616912335618060) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105585) (lf 1107993268392067110) (lf 2105585) (lf 2105585)) (lf 981871586225709086)))) (node (node (node (node (lf 4630585349) (lf 927836086473351212) (lf 4630585349) (lf 4630585349)) (node (lf 1107989974287310998) (lf 9298276037806919712880) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 67626206978075) (lf 1062926485121449996) (lf 67626206978075) (lf 67626206978075)) (node (lf 3178765) (lf 945864778902454322) (lf 3178765) (lf 3178765))) (node (node (lf 114910844559503) (lf 1135019264605519939) (lf 114910844559503) (lf 114910844559503)) (node (lf 516145) (lf 1125988427595989014) (lf 516145) (lf 516145)) (node (lf 16712081641) (lf 1098956382188912654) (lf 16712081641) (lf 16712081641)) (lf 3440961)) (node (node (lf 17044242358287) (lf 7895990173451506008088) (lf 17044242358287) (lf 17044242358287)) (node (lf 14631420108) (lf 1126007669787672644) (lf 14631420108) (lf 14631420108)) (node (lf 68727329169461) (lf 7748515298953851863062) (lf 68727329169461) (lf 68727329169461)) (lf 3441009)) (node (node (lf 129754184654988) (lf 9371864816135868874792) (lf 129754184654988) (lf 129754184654988)) (node (lf 12544200349672429731908) (lf 74770146344968) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144052860663316666) (lf 130849265991716) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 711652308504789016))) (node (node (node (lf 106507) (lf 927837185984978990) (lf 106507) (lf 106507)) (node (lf 16711622839) (lf 725162012774154252) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 7748524300655548481548) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 1126029657402867762) (lf 3408153) (lf 3408153))) (node (node (lf 116560313385106) (lf 1117010366271782998) (lf 116560313385106) (lf 116560313385106)) (node (lf 1515697) (lf 10804838436) (lf 1515697) (lf 1515697)) (node (lf 139104127393965) (lf 9224254820455253835790) (lf 139104127393965) (lf 139104127393965)) (lf 3457357)) (node (node (lf 270365) (lf 7526983236581629083676) (lf 270365) (lf 270365)) (node (lf 15906480269) (lf 1157560358258262098) (lf 15906480269) (lf 15906480269)) (node (lf 69827109511223) (lf 9076861016248450646038) (lf 69827109511223) (lf 69827109511223)) (lf 3187075)) (node (node (lf 130853696299150) (lf 7600878309163263246382) (lf 130853696299150) (lf 130853696299150)) (node (lf 1761367) (lf 945830694041829384) (lf 1761367) (lf 1761367)) (node (lf 139104664527069) (lf 1071964470836232228) (lf 139104664527069) (lf 139104664527069)) (lf 774704902311346204))) (node (node (node (lf 112710479126669) (lf 102266796531766) (lf 112710479126669) (lf 112710479126669)) (node (lf 8389107765) (lf 88520215789582) (lf 8389107765) (lf 8389107765)) (node (lf 6376087631) (lf 675618011847245838) (lf 6376087631) (lf 6376087631)) (node (lf 3440927) (lf 9224317900536851087428) (lf 3440927) (lf 3440927))) (node (node (lf 963870386419859607) (lf 1144052854756982908) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 14295867589) (lf 137449758998564) (lf 14295867589) (lf 14295867589)) (node (lf 139654084813006) (lf 1098960780235325462) (lf 139654084813006) (lf 139654084813006)) (lf 3424599)) (node (node (lf 161631296618535) (lf 8043744272225569259548) (lf 161631296618535) (lf 161631296618535)) (node (lf 7583965263) (lf 1157559260625666158) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371822262) (lf 108856349081626) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3441023)) (node (node (lf 11879702673) (lf 9371864823832450269238) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 8707908112678497615880) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118619886) (lf 1126034055449444388) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 783713201077731358))) (node (node (node (lf 96217938927759) (lf 116560716128340) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341879) (lf 88520752660502) (lf 8523341879) (lf 8523341879)) (node (lf 1810641) (lf 78068681310222) (lf 1810641) (lf 1810641)) (node (lf 3244331) (lf 8781695129655400267858) (lf 3244331) (lf 3244331))) (node (node (lf 50029725442059) (lf 954865385248292880) (lf 50029725442059) (lf 50029725442059)) (node (lf 15637995657) (lf 141303082745906) (lf 15637995657) (lf 15637995657)) (node (lf 132507057660081) (lf 945838390623125526) (lf 132507057660081) (lf 132507057660081)) (lf 3228003)) (node (node (lf 1044936280432255112) (lf 918836589168787486) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 50033618231379) (lf 9224002615577585745928) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854497302812229816) (lf 1107993268392067098) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 783705504496336912)) (node (node (lf 64324987412517) (lf 1117012566838542426) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401625) (lf 9002686724887965515788) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 1107994367903711270) (lf 3219847) (lf 3219847)) (lf 1134996726899245086)))) (node (node (node (node (lf 1122313) (lf 1080958476085649452) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 137449759055994) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844770185242) (lf 945832893065084940) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3211535) (lf 1107994367903711282) (lf 3211535) (lf 3211535))) (node (node (lf 7674638256168252833928) (lf 1080977171206242382) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 466993) (lf 107762944606234) (lf 466993) (lf 466993)) (node (lf 136355549880488) (lf 891790796242960398) (lf 136355549880488) (lf 136355549880488)) (lf 3547567)) (node (node (lf 52228882915343) (lf 9371765728147973521432) (lf 52228882915343) (lf 52228882915343)) (node (lf 1679437) (lf 1062958374515998790) (lf 1679437) (lf 1679437)) (node (lf 134706483601589) (lf 9224254824853300346902) (lf 134706483601589) (lf 134706483601589)) (lf 3539313)) (node (node (lf 1433647) (lf 9297969755648862617644) (lf 1433647) (lf 1433647)) (node (lf 14564368595) (lf 74770146426888) (lf 14564368595) (lf 14564368595)) (node (lf 68727732084845) (lf 107756703334436) (lf 68727732084845) (lf 68727732084845)) (lf 819744752580083736))) (node (node (node (lf 1155085) (lf 981880387217866798) (lf 1155085) (lf 1155085)) (node (lf 12416524441) (lf 88520081588236) (lf 12416524441) (lf 12416524441)) (node (lf 8389369885) (lf 8560235083095773691916) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 7748524331441874059332) (lf 3522841) (lf 3522841))) (node (node (lf 30238650343447) (lf 1080983768276009050) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105521) (lf 107762944606244) (lf 2105521) (lf 2105521)) (node (lf 138554371571884) (lf 8781596013080202592270) (lf 138554371571884) (lf 138554371571884)) (lf 3490127)) (node (node (lf 1319069) (lf 837768497206820892) (lf 1319069) (lf 1319069)) (node (lf 61028197523471) (lf 1071984265468428392) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684412239320891446) (lf 9224480004834669281302) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3309947)) (node (node (lf 1450033) (lf 1080966176828162094) (lf 1450033) (lf 1450033)) (node (lf 65426915254295) (lf 7748515291257270468616) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445872510601273245884) (lf 1098987168514752548) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 102265521405980))) (node (node (node (lf 112160656195725) (lf 963870386754863158) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685107381) (lf 882794047180668942) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 9002686725987477143566) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 9224434994127162933316) (lf 3227941) (lf 3227941))) (node (node (lf 10330573028833030774806) (lf 837755302261784592) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 179226167271490) (lf 115459526115366) (lf 179226167271490) (lf 179226167271490)) (node (lf 1974385) (lf 82466727821334) (lf 1974385) (lf 1974385)) (lf 3359067)) (node (node (lf 26940786663461) (lf 837764099294461982) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965201) (lf 1157562559160598638) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 107756703334426) (lf 2039929) (lf 2039929)) (lf 94568939282476)) (node (node (lf 16174686381) (lf 9150548930943806783542) (lf 16174686381) (lf 16174686381)) (node (lf 135804116164807) (lf 639588115450806284) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105473) (lf 127550328553510) (lf 2105473) (lf 2105473)) (lf 102265521422366))) (node (node (node (lf 95668115996815) (lf 119859251011674) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819325111) (lf 891801246972297238) (lf 12819325111) (lf 12819325111)) (node (lf 2105561) (lf 1044913185855143950) (lf 2105561) (lf 2105561)) (node (lf 3506479) (lf 9076897078030818508882) (lf 3506479) (lf 3506479))) (node (node (lf 1270064574820999178) (lf 1144016569598197776) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 14564237449) (lf 141303753916466) (lf 14564237449) (lf 14564237449)) (node (lf 9445818464106941382832) (lf 1098960780235423766) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3211625)) (node (node (lf 163830319906826) (lf 981886983952089118) (lf 163830319906826) (lf 163830319906826)) (node (lf 120410953392339) (lf 7748272096877392019464) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827377979483) (lf 1062964968028782618) (lf 69827377979483) (lf 69827377979483)) (lf 918823943845543952)) (node (node (lf 1499191) (lf 1135039059975962736) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 76969169600524) (lf 14564384981) (lf 14564384981)) (node (lf 3285391) (lf 1108000964973576230) (lf 3285391) (lf 3285391)) (lf 819747502097350696))))) (node (node (node (node (node (lf 548869) (lf 783720904101576748) (lf 548869) (lf 548869)) (node (lf 30239992635415) (lf 9371900864724097204300) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 76968364376076) (lf 16711885013) (lf 16711885013)) (node (lf 3416479) (lf 1108019656671526950) (lf 3416479) (lf 3416479))) (node (node (lf 1187857) (lf 136351925076035) (lf 1187857) (lf 1187857)) (node (lf 12819292319) (lf 1071945232067444758) (lf 12819292319) (lf 12819292319)) (node (lf 2900034) (lf 1125977980355772430) (lf 2900034) (lf 2900034)) (lf 3309875)) (node (node (lf 10478164982626875817996) (lf 837756402310299672) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 972891882010476680) (lf 945863684692525124) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16846348531) (lf 945838390623223830) (lf 16846348531) (lf 16846348531)) (lf 3162479)) (node (node (lf 4094009381) (lf 7896125284738862252062) (lf 4094009381) (lf 4094009381)) (node (lf 1089988771796639890) (lf 675614714251886600) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204713140443) (lf 1108016358136594458) (lf 140204713140443) (lf 140204713140443)) (lf 981863889644314640))) (node (node (node (lf 92919001391241) (lf 1144008871808360492) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639541) (lf 88519813251080) (lf 8120639541) (lf 8120639541)) (node (lf 137453719216338) (lf 1125976880844259340) (lf 137453719216338) (lf 137453719216338)) (node (lf 3440913) (lf 1108000964973576242) (lf 3440913) (lf 3440913))) (node (node (lf 14295474323) (lf 963886879429279828) (lf 14295474323) (lf 14295474323)) (node (lf 1564849) (lf 129753177489434) (lf 1564849) (lf 1564849)) (node (lf 68726792233005) (lf 1125977980355887118) (lf 68726792233005) (lf 68726792233005)) (lf 3342661)) (node (node (lf 105014031999119) (lf 1135009370880311320) (lf 105014031999119) (lf 105014031999119)) (node (lf 15906513101) (lf 1157552661676752978) (lf 15906513101) (lf 15906513101)) (node (lf 1135043461982863572) (lf 9076689879462610255894) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3252619)) (node (node (lf 7449468943) (lf 1135009372222488620) (lf 7449468943) (lf 7449468943)) (node (lf 16443416787) (lf 74770146443272) (lf 16443416787) (lf 16443416787)) (node (lf 114852675792889672658419804) (lf 130849266090020) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 954852741401444376))) (node (node (node (lf 42333143965709) (lf 1135002771931029550) (lf 42333143965709) (lf 42333143965709)) (node (lf 137451705696443) (lf 1157540562351046668) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832804045) (lf 8707908114877520871436) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 9076689904751377694788) (lf 3391773) (lf 3391773))) (node (node (lf 100615985504407) (lf 1144034160575987779) (lf 100615985504407) (lf 100615985504407)) (node (lf 680003) (lf 129753177489444) (lf 680003) (lf 680003)) (node (lf 69826438094895) (lf 82465788215318) (lf 69826438094895) (lf 69826438094895)) (lf 3293523)) (node (node (lf 29140078338053) (lf 954865386053599260) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027448463) (lf 1157562558757945448) (lf 14027448463) (lf 14027448463)) (node (lf 140204444672215) (lf 129749620129818) (lf 140204444672215) (lf 140204444672215)) (lf 3441021)) (node (node (lf 3288703017) (lf 981886985428484148) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003799) (lf 9002902895471056437256) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186634616894) (lf 1098993765584617508) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 963856087936163868))) (node (node (node (lf 25840603766799) (lf 1135007169977540662) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058205) (lf 1062938032275816462) (lf 12685058205) (lf 12685058205)) (node (lf 778321) (lf 78068681228302) (lf 778321) (lf 778321)) (node (lf 3227943) (lf 8707809067571555745862) (lf 3227943) (lf 3227943))) (node (node (lf 119307280507017) (lf 7895918111459421437968) (lf 119307280507017) (lf 119307280507017)) (node (lf 14564253893) (lf 141304022384678) (lf 14564253893) (lf 14564253893)) (node (lf 111225898279995991730552880) (lf 1062931982679572502) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3440993)) (node (node (lf 57727649128457) (lf 7895990176750040891422) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712333) (lf 630578717038575624) (lf 1712333) (lf 1712333)) (node (lf 113643749955258445145505848) (lf 130849266090010) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 734170311808974864)) (node (node (lf 168228903354419) (lf 981896881435787340) (lf 168228903354419) (lf 168228903354419)) (node (lf 972895731106496662) (lf 8781289767206029213708) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105599) (lf 891820483057057830) (lf 2105599) (lf 2105599)) (lf 963859941058854942)))) (node (node (node (node (lf 1327250) (lf 102266124656684) (lf 1327250) (lf 1327250)) (node (lf 135802102669463) (lf 9372062994310682837068) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711884953) (lf 945832893064970252) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 1071964470836232242) (lf 3547567) (lf 3547567))) (node (node (lf 82209907429036952849072136) (lf 139650460008515) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 17114325151) (lf 1107967979624341526) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642281) (lf 945833992576614414) (lf 66528037642281) (lf 66528037642281)) (lf 3350935)) (node (node (lf 14832345229) (lf 7895963151853741735960) (lf 14832345229) (lf 14832345229)) (node (lf 1044953874766004360) (lf 1157554859760517188) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 68727597867093) (lf 1107967979624480790) (lf 68727597867093) (lf 68727597867093)) (lf 3309935)) (node (node (lf 59926403915789) (lf 7896026211044618059816) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972369477) (lf 9002686722688942260232) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204578660539) (lf 115454224154660) (lf 140204578660539) (lf 140204578660539)) (lf 1134986279256612880))) (node (node (node (lf 92369178460297) (lf 102266258874414) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639157) (lf 1125988426656464904) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 8707745985290935238668) (lf 8389369947) (lf 8389369947)) (node (lf 3211543) (lf 1108013059601662002) (lf 3211543) (lf 3211543))) (node (node (lf 14295670937) (lf 981902377450422358) (lf 14295670937) (lf 14295670937)) (node (lf 1548465) (lf 134151224066074) (lf 1548465) (lf 1548465)) (node (lf 139104396091597) (lf 8781532962685419290638) (lf 139104396091597) (lf 139104396091597)) (lf 3293511)) (node (node (lf 104464343359630) (lf 6346391615862070296604) (lf 104464343359630) (lf 104464343359630)) (node (lf 13758931085) (lf 1157555960211685458) (lf 13758931085) (lf 13758931085)) (node (lf 1135043461982617780) (lf 8707908120375079010326) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3473785)) (node (node (lf 131404458745999) (lf 9150548925446248644652) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804037) (lf 1107960283042988040) (lf 14832804037) (lf 14832804037)) (node (lf 114852675792886373586534460) (lf 891820483057057828) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 734173611149213724))) (node (node (node (lf 81000834017446539126980612) (lf 102266662314036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1548349) (lf 1157562552583929868) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 9076897039547911536652) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 8781596042767016542276) (lf 3522845) (lf 3522845))) (node (node (lf 819742003801809042) (lf 1144046255204073539) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1459208065340948484) (lf 141303619682340) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 140203907735727) (lf 891795194289274902) (lf 140203907735727) (lf 140203907735727)) (lf 3424597)) (node (node (lf 1315079681447600132) (lf 1116994972639232028) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 16040714383) (lf 1157560360003092588) (lf 16040714383) (lf 16040714383)) (node (lf 140204310421687) (lf 137447141048346) (lf 140204310421687) (lf 140204310421687)) (lf 3359103)) (node (node (lf 7583703057) (lf 981886985562701878) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215052822) (lf 8781596009781667708936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578889919) (lf 1108015258624950308) (lf 140204578889919) (lf 140204578889919)) (lf 756694358199435294))) (node (node (node (lf 9961448981879765196810) (lf 112162668904515) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16980091037) (lf 1107974028549603342) (lf 16980091037) (lf 16980091037)) (node (lf 1056857) (lf 1098956382188814350) (lf 1056857) (lf 1056857)) (node (lf 3424553) (lf 8707908146763358076998) (lf 3424553) (lf 3424553))) (node (node (lf 7969822190145161576584) (lf 837768496401514512) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14027382921) (lf 115459526115378) (lf 14027382921) (lf 14027382921)) (node (lf 132507192107185) (lf 1125982378402283542) (lf 132507192107185) (lf 132507192107185)) (lf 3539297)) (node (node (lf 127555161366664) (lf 8855256897381701435422) (lf 127555161366664) (lf 127555161366664)) (node (lf 1712273) (lf 8559919828922833928200) (lf 1712273) (lf 1712273)) (node (lf 136905775456473) (lf 945863679390810138) (lf 136905775456473) (lf 136905775456473)) (lf 774708755769425936)) (node (node (lf 31339638579237) (lf 981901279482298452) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 675616913275142156) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 945864778902454310) (lf 3162371) (lf 3162371)) (lf 1080950779504255006)))) (node (node (node (node (lf 2483134469) (lf 954857689941966892) (lf 2483134469) (lf 2483134469)) (node (lf 135252279746710) (lf 10805583898) (lf 135252279746710) (lf 135252279746710)) (node (lf 67626341195803) (lf 1107962482066243596) (lf 67626341195803) (lf 67626341195803)) (node (lf 3244301) (lf 1062958370958917682) (lf 3244301) (lf 3244301))) (node (node (lf 7674566190327676371080) (lf 1144026463994478659) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1056831) (lf 10804822042) (lf 1056831) (lf 1056831)) (node (lf 136905372803241) (lf 1107963581577871374) (lf 136905372803241) (lf 136905372803241)) (lf 3473729)) (node (node (lf 34636696870935) (lf 7896026202248525037592) (lf 34636696870935) (lf 34636696870935)) (node (lf 1687756) (lf 1157562556342026308) (lf 1687756) (lf 1687756)) (node (lf 1675407238955171892) (lf 8781532967083465801750) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3457393)) (node (node (lf 1062952877965025420) (lf 7527082324569524437036) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12544308438262711230546) (lf 882780298318921736) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1135045111048782010) (lf 134148203528228) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 756694357796782104))) (node (node (node (lf 1812062219) (lf 954858784151855150) (lf 1812062219) (lf 1812062219)) (node (lf 12416622761) (lf 88520081489932) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 8560181039900245147660) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 1108016358136594482) (lf 3424537) (lf 3424537))) (node (node (lf 116560313417874) (lf 1135024764781297750) (lf 116560313417874) (lf 116560313417874)) (node (lf 1515681) (lf 17247289380) (lf 1515681) (lf 1515681)) (node (lf 138554573168844) (lf 7748524301755060109326) (lf 138554573168844) (lf 138554573168844)) (lf 3539277)) (node (node (lf 270361) (lf 837761900136955932) (lf 270361) (lf 270361)) (node (lf 130305886822541) (lf 1126015366369067090) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528440148023) (lf 9003083047152732979222) (lf 66528440148023) (lf 66528440148023)) (lf 3219847)) (node (node (lf 1071961176731410574) (lf 7896026214343152943150) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 48934106587207) (lf 1107960283043086344) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872513900345131228) (lf 1107993268392067108) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 783715955829489692))) (node (node (node (lf 112711552868493) (lf 102266795745334) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094009373) (lf 141296773922830) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 675618011981463566) (lf 8523604059) (lf 8523604059)) (node (lf 3490079) (lf 9224416979728653418564) (lf 3490079) (lf 3490079))) (node (node (lf 963870386419851410) (lf 1144052852273938499) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 14228750533) (lf 141304022384676) (lf 14228750533) (lf 14228750533)) (node (lf 139654084812974) (lf 1107967979624284182) (lf 139654084812974) (lf 139654084812974)) (lf 3473751)) (node (node (lf 161631833489447) (lf 837761900271173662) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436465169) (lf 1108016361022341230) (lf 5436465169) (lf 5436465169)) (node (lf 1117028513516011702) (lf 115454224154650) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3473791)) (node (node (lf 16174686383) (lf 9371873831031705026614) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 8781695088973470040072) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061709118619838) (lf 107756703334438) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 810737553727979550))) (node (node (node (lf 113810124972175) (lf 116560715481155) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228243487) (lf 88520752676886) (lf 4228243487) (lf 4228243487)) (node (lf 2105565) (lf 882783596853886990) (lf 2105565) (lf 2105565)) (node (lf 3260715) (lf 8781713144053909782610) (lf 3260715) (lf 3260715))) (node (node (lf 50029859659787) (lf 981886983012565008) (lf 50029859659787) (lf 50029859659787)) (node (lf 15638077637) (lf 130852689133618) (lf 15638077637) (lf 15638077637)) (node (lf 132506789224625) (lf 1044917583901671446) (lf 132506789224625) (lf 132506789224625)) (lf 3260771)) (node (node (lf 3154485259) (lf 927843788423544862) (lf 3154485259) (lf 3154485259)) (node (lf 1522263958689046594) (lf 639585916427550728) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445854497302006923448) (lf 1126007667169984538) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 819744752043212816)) (node (node (lf 11363716799950966136868) (lf 1135026965348057178) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8120901717) (lf 9076473701182937939980) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 1126008766681628710) (lf 3227907) (lf 3227907)) (lf 1134993975838007326)))) (node (node (node (node (lf 13745036271621) (lf 1116987276527599660) (lf 13745036271621) (lf 13745036271621)) (node (lf 3825655833) (lf 725156514947497992) (lf 3825655833) (lf 3825655833)) (node (lf 14832853203) (lf 1044912086343630860) (lf 14832853203) (lf 14832853203)) (node (lf 3244303) (lf 1126008766681628722) (lf 3244303) (lf 3244303))) (node (node (lf 1237139) (lf 1080977167783411779) (lf 1237139) (lf 1237139)) (node (lf 1056825) (lf 108862456250394) (lf 1056825) (lf 1056825)) (node (lf 1941613) (lf 945833992576712718) (lf 1941613) (lf 1941613)) (lf 3178821)) (node (node (lf 52231030431771) (lf 918836588766134296) (lf 52231030431771) (lf 52231030431771)) (node (lf 59928551661581) (lf 1157554859894734918) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028053) (lf 7748524306153106620438) (lf 139104933028053) (lf 139104933028053)) (lf 3178869)) (node (node (lf 3288719399) (lf 7896026213243641315372) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 891787497707962376) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727732084797) (lf 108856349179940) (lf 68727732084797) (lf 68727732084797)) (lf 102265521373208))) (node (node (node (lf 15944059559947) (lf 981880382318731310) (lf 15944059559947) (lf 15944059559947)) (node (lf 16711622825) (lf 88520081686540) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 8707809035685718540300) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 8560181070686570725444) (lf 3244315) (lf 3244315))) (node (node (lf 47830836387863) (lf 1080983764853276739) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105505) (lf 141300532297764) (lf 2105505) (lf 2105505)) (node (lf 1957999) (lf 9076743918260092289038) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 1319065) (lf 837769596718465052) (lf 1319065) (lf 1319065)) (node (lf 100949364644900102929432590) (lf 1157559260223012968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1684415537855774774) (lf 3355738138) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3342715)) (node (node (lf 3288719405) (lf 1116994973847191598) (lf 3288719405) (lf 3288719405)) (node (lf 52232641470535) (lf 8560172030501967134728) (lf 52232641470535) (lf 52232641470535)) (node (lf 2089087) (lf 1107994367903711268) (lf 2089087) (lf 2089087)) (lf 102265050914844))) (node (node (node (lf 112161729937549) (lf 981884785264377910) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685107373) (lf 891801246435426318) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 9076473702282449567758) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 9076870048736472842308) (lf 3309861) (lf 3309861))) (node (node (lf 84628054252200188107210760) (lf 6346391609265000529936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1468220762757849154) (lf 127554154201126) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129856946281) (lf 882787994900398102) (lf 62129856946281) (lf 62129856946281)) (lf 3391835)) (node (node (lf 22542605918217) (lf 7527046288075924013086) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448525) (lf 1157560360539963508) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393833) (lf 108856349179930) (lf 66528440393833) (lf 66528440393833)) (lf 95668450910254)) (node (node (lf 11879653521) (lf 9371909859828724056118) (lf 11879653521) (lf 11879653521)) (node (lf 118211661586583) (lf 639588116256112652) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056895) (lf 129749620244518) (lf 1056895) (lf 1056895)) (lf 102265185132574))) (node (node (node (lf 113260302041231) (lf 119859250413635) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819325103) (lf 945844442500841494) (lf 12819325103) (lf 12819325103)) (node (lf 1777825) (lf 1062927584633061390) (lf 1777825) (lf 1777825)) (node (lf 3162419) (lf 9003074085033454960744) (lf 3162419) (lf 3162419))) (node (node (lf 1270064574955216906) (lf 8043744265628499492880) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 15637979273) (lf 141304022384690) (lf 15637979273) (lf 15637979273)) (node (lf 9445818463007429755056) (lf 1107967979624382486) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3309929)) (node (node (lf 19998801930) (lf 1080966175754420254) (lf 19998801930) (lf 19998801930)) (node (lf 133605361361107) (lf 8559928836122088685576) (lf 133605361361107) (lf 133605361361107)) (node (lf 207816154382459) (lf 1071972167417741338) (lf 207816154382459) (lf 207816154382459)) (lf 918813493921603600)) (node (node (lf 31339772796967) (lf 1144046259230720112) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777879) (lf 891789696731136012) (lf 1777879) (lf 1777879)) (node (lf 3293443) (lf 1071984262045827110) (lf 3293443) (lf 3293443)) (lf 102265857007656))))) (node (node (node (node (node (lf 548875) (lf 783720897659125804) (lf 548875) (lf 548875)) (node (lf 65424633258023) (lf 9150666036628746534988) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368537) (lf 76969169682444) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 891820483057057842) (lf 3449251) (lf 3449251))) (node (node (lf 9346855575561) (lf 138550948683900) (lf 9346855575561) (lf 9346855575561)) (node (lf 17114325175) (lf 1098960780235382806) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 78068681326606) (lf 1990819) (lf 1990819)) (lf 3326259)) (node (node (lf 10478164998020239958042) (lf 7600770210677578252312) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1044949476048404616) (lf 945863682545041476) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16577880275) (lf 1062931982679687190) (lf 16577880275) (lf 16577880275)) (lf 3211631)) (node (node (lf 3020201997) (lf 7896134291938117009438) (lf 3020201997) (lf 3020201997)) (node (lf 1089990970819895442) (lf 7748308125674411048968) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204713140411) (lf 3355754532) (lf 140204713140411) (lf 140204713140411)) (lf 1080943082922860560))) (node (node (node (lf 10268844169) (lf 810743601377476654) (lf 10268844169) (lf 10268844169)) (node (lf 3825541145) (lf 141296371384328) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 7305793435686459179020) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 1126015363751493682) (lf 3457297) (lf 3457297))) (node (node (lf 14295670931) (lf 1117009266760155220) (lf 14295670931) (lf 14295670931)) (node (lf 1564833) (lf 141303082745882) (lf 1564833) (lf 1564833)) (node (lf 1639378441600868428) (lf 7305793436785970806798) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3162439)) (node (node (lf 855771900802154638) (lf 1144016570135068696) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14027432077) (lf 1062964971585765458) (lf 14027432077) (lf 14027432077)) (node (lf 1135043461982863540) (lf 9224263832052555104278) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3408249)) (node (node (lf 61026049777679) (lf 1144016571477245996) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771141) (lf 945830694041731080) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792889672658419772) (lf 134148203626532) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 963859940656201752))) (node (node (node (lf 42334217707533) (lf 1144009973803499566) (lf 42334217707533) (lf 42334217707533)) (node (lf 137451705696443) (lf 1157554856002420748) (lf 137451705696443) (lf 137451705696443)) (node (lf 16980353237) (lf 9076842996352382992396) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 9224263857341322543172) (lf 3440925) (lf 3440925))) (node (node (lf 118208171548823) (lf 1117024657037197379) (lf 118208171548823) (lf 118208171548823)) (node (lf 1613893) (lf 141303082745892) (lf 1613893) (lf 1613893)) (node (lf 1648379043718479918) (lf 82465922433046) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3342675)) (node (node (lf 1315079681447624741) (lf 963872585308356636) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 131405666967695) (lf 1157555961956515948) (lf 131405666967695) (lf 131405666967695)) (node (lf 140204444672183) (lf 130849265975322) (lf 140204444672183) (lf 140204444672183)) (lf 3473789)) (node (node (lf 3288702993) (lf 1144016572014116916) (lf 3288702993) (lf 3288702993)) (node (lf 65426780905495) (lf 9076689871766028861448) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186097745982) (lf 1108000964973576228) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 981874339434151964))) (node (node (node (lf 43432789811215) (lf 1144014371850010678) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091061) (lf 1157554856136638478) (lf 16980091061) (lf 16980091061)) (node (lf 761945) (lf 882783596853805070) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 8781596043866528170054) (lf 3260711) (lf 3260711))) (node (node (lf 119309428007063) (lf 6420241635954756255760) (lf 119309428007063) (lf 119309428007063)) (node (lf 15637995717) (lf 107762944606258) (lf 15637995717) (lf 15637995717)) (node (lf 111225898279994892218925104) (lf 1071939182068531222) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3473761)) (node (node (lf 89464347826477860678565896) (lf 837768497341038622) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16174948557) (lf 630578717978099720) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955257345633878072) (lf 135247849472026) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 734172510832263184)) (node (node (lf 20535738419) (lf 981897980947415118) (lf 20535738419) (lf 20535738419)) (node (lf 1108004270019068054) (lf 9076437672385918910476) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105597) (lf 945863679390810150) (lf 2105597) (lf 2105597)) (lf 963857187447791646)))) (node (node (node (node (lf 872488965) (lf 918828892922937388) (lf 872488965) (lf 872488965)) (node (lf 104465954168982) (lf 9372081008709192351820) (lf 104465954168982) (lf 104465954168982)) (node (lf 1794139) (lf 1107962482066227212) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1107993268392067122) (lf 3178761) (lf 3178761))) (node (node (lf 82209907429036952849055752) (lf 963882481382768716) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 516157) (lf 1107974029086474262) (lf 516157) (lf 516157)) (node (lf 197920146980969) (lf 1044913185855160334) (lf 197920146980969) (lf 197920146980969)) (lf 3375425)) (node (node (lf 990895282853224588) (lf 837764098891808792) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14698537165) (lf 1098986072023400516) (lf 14698537165) (lf 14698537165)) (node (lf 68727597867061) (lf 1125982378402398230) (lf 68727597867061) (lf 68727597867061)) (lf 3342703)) (node (node (lf 103365905588364) (lf 9371765736944066543656) (lf 103365905588364) (lf 103365905588364)) (node (lf 51132995625029) (lf 9076473698983914684424) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144052860663513306) (lf 127550328455204) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 1143993478645571600))) (node (node (node (lf 1006739467) (lf 918829986596020270) (lf 1006739467) (lf 1006739467)) (node (lf 12416639145) (lf 1157562552315494408) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 8781532961585907662860) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 1126027458379579442) (lf 3277079) (lf 3277079))) (node (node (lf 98966516727954) (lf 981902372551442499) (lf 98966516727954) (lf 98966516727954)) (node (lf 1548449) (lf 141303753916442) (lf 1548449) (lf 1548449)) (node (lf 139104396091565) (lf 9002893891570336563214) (lf 139104396091565) (lf 139104396091565)) (lf 3342663)) (node (node (lf 1318945) (lf 6420178592157042720796) (lf 1318945) (lf 1318945)) (node (lf 15906611405) (lf 1157559258746617938) (lf 15906611405) (lf 15906611405)) (node (lf 2023543) (lf 9003056025554968707094) (lf 2023543) (lf 2023543)) (lf 3506553)) (node (node (lf 104465417232526) (lf 9371909854331165917228) (lf 104465417232526) (lf 104465417232526)) (node (lf 16443416773) (lf 882780298319118344) (lf 16443416773) (lf 16443416773)) (node (lf 139105067245805) (lf 945863679390810148) (lf 139105067245805) (lf 139105067245805)) (lf 711654507528044572))) (node (node (node (lf 81000834017453136196747268) (lf 963869287243235380) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094074925) (lf 725162012908371982) (lf 4094074925) (lf 4094074925)) (node (lf 9298154428528259072156) (lf 9224470992137856385036) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3359007) (lf 9002956971651933814852) (lf 3359007) (lf 3359007))) (node (node (lf 963857191877664914) (lf 1135043453861691459) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1459212463387459588) (lf 135250735710244) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132507191861423) (lf 945838390623027222) (lf 132507191861423) (lf 132507191861423)) (lf 3359063)) (node (node (lf 30239724216359) (lf 1135009371148746780) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071971074416623758) (lf 1126029660020228204) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140204310192311) (lf 3355754522) (lf 140204310192311) (lf 140204310192311)) (lf 3383707)) (node (node (lf 11879702701) (lf 1135009372893577270) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 9002956938666584981512) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578824383) (lf 1126029657402867748) (lf 140204578824383) (lf 140204578824383)) (lf 774708756708950046))) (node (node (node (lf 9961593105863934074890) (lf 113262181245006) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1564735) (lf 1157560353694859278) (lf 1564735) (lf 1564735)) (node (lf 106390194915959185433296928) (lf 1107963581577773070) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162411) (lf 9076870049835984470086) (lf 3162411) (lf 3162411))) (node (node (lf 17044376608779) (lf 9371765723749927010320) (lf 17044376608779) (lf 17044376608779)) (node (lf 15638143175) (lf 141301337702450) (lf 15638143175) (lf 15638143175)) (node (lf 132507191877809) (lf 882787994900414486) (lf 132507191877809) (lf 132507191877809)) (lf 3162467)) (node (node (lf 127555698237576) (lf 9150404802561591132190) (lf 127555698237576) (lf 127555698237576)) (node (lf 16174948497) (lf 9002641686692668473352) (lf 16174948497) (lf 16174948497)) (node (lf 136905641238745) (lf 1062957271447273498) (lf 136905641238745) (lf 136905641238745)) (lf 774698305241579536)) (node (node (lf 33538661834789) (lf 981902378993926230) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973401685) (lf 7231799293808627335180) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 1062958370958917670) (lf 3187075) (lf 3187075)) (lf 1116982328389730334)))) (node (node (node (node (lf 4630618117) (lf 963864889196724268) (lf 4630618117) (lf 4630618117)) (node (lf 135252682399894) (lf 141303082745889) (lf 135252682399894) (lf 135252682399894)) (node (lf 67626072694811) (lf 882782497342373900) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293453) (lf 1071965570347876402) (lf 3293453) (lf 3293453))) (node (node (lf 7674638256168252850316) (lf 963883575726948419) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 499769) (lf 10804838426) (lf 499769) (lf 499769)) (node (lf 16175145129) (lf 1125977980355788814) (lf 16175145129) (lf 16175145129)) (lf 3506497)) (node (node (lf 52228882915351) (lf 8855256894083166552088) (lf 52228882915351) (lf 52228882915351)) (node (lf 1786060) (lf 945864784204152902) (lf 1786060) (lf 1786060)) (node (lf 139104664576213) (lf 9002893895968383074326) (lf 139104664576213) (lf 139104664576213)) (lf 3482023)) (node (node (lf 129754989961356) (lf 8855247897879028072492) (lf 129754989961356) (lf 129754989961356)) (node (lf 12544308438262711230532) (lf 945830694041632776) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1144052310303523002) (lf 135247849373732) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 783715955561054232))) (node (node (node (lf 122891) (lf 963865988708352046) (lf 122891) (lf 122891)) (node (lf 12416622745) (lf 88520081571852) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 8707754992490189996044) (lf 8389369933) (lf 8389369933)) (node (lf 3473689) (lf 1126030756914511922) (lf 3473689) (lf 3473689))) (node (node (lf 116560313417880) (lf 1135024762163740739) (lf 116560313417880) (lf 116560313417880)) (node (lf 2105529) (lf 10804936740) (lf 2105529) (lf 2105529)) (node (lf 138554573168812) (lf 8707754993589701623822) (lf 138554573168812) (lf 138554573168812)) (lf 3359055)) (node (node (lf 270353) (lf 837764099160244252) (lf 270353) (lf 270353)) (node (lf 8707854109071898083468) (lf 1157562557281550418) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826975031351) (lf 9076870023447705403414) (lf 69826975031351) (lf 69826975031351)) (lf 3244411)) (node (node (lf 1071961176731410574) (lf 927843789497286702) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 65426915254343) (lf 1125974681821003784) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345000124) (lf 945864778902454308) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 783712101566103580))) (node (node (node (lf 112711552966797) (lf 918834390481076278) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107757) (lf 88520215805966) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 675618012786769934) (lf 6376087583) (lf 6376087583)) (node (lf 3522847) (lf 8781713136357328388164) (lf 3522847) (lf 3522847))) (node (node (lf 1253401) (lf 837753103238496272) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 10804936742) (lf 1630279) (lf 1630279)) (node (lf 131957436039342) (lf 1125982378402201622) (lf 131957436039342) (lf 131957436039342)) (lf 3490135)) (node (node (lf 161631833538599) (lf 7895963155152276619294) (lf 161631833538599) (lf 161631833538599)) (node (lf 7583965261) (lf 1157560360137310318) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371592886) (lf 134148203528218) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3506559)) (node (node (lf 11879686313) (lf 9371900852629469298742) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 8781713103371979554824) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118554302) (lf 108856349179942) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 810734798842003486))) (node (node (node (lf 113811198713999) (lf 117660227756118) (lf 113811198713999) (lf 113811198713999)) (node (lf 8523341871) (lf 88520752775190) (lf 8523341871) (lf 8523341871)) (node (lf 1810593) (lf 891790796242845710) (lf 1810593) (lf 1810593)) (node (lf 3309867) (lf 9076861049233799479378) (lf 3309867) (lf 3309867))) (node (node (lf 1270031589472165898) (lf 1080966174814896144) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 14027366537) (lf 141303216980018) (lf 14027366537) (lf 14027366537)) (node (lf 9445818464107210014928) (lf 1062931982679588886) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3309923)) (node (node (lf 163830319906826) (lf 954865386187816990) (lf 163830319906826) (lf 163830319906826)) (node (lf 1522266157712302146) (lf 7231763262812585050120) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854496202495295672) (lf 945864778902454298) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 102265521307664)) (node (node (lf 16443220149) (lf 1144034164602814554) (lf 16443220149) (lf 16443220149)) (node (lf 5973385241) (lf 76968230076428) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 1062964968028782630) (lf 3252619) (lf 3252619)) (lf 1144003926154002462)))) (node (node (node (node (lf 22541666230281) (lf 1135001675037114412) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639543) (lf 725162012505718792) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139091) (lf 1062926485121548300) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293455) (lf 1044950569250865202) (lf 3293455) (lf 3293455))) (node (node (lf 1728659) (lf 1135020364117164099) (lf 1728659) (lf 1728659)) (node (lf 96718788214909369626001440) (lf 115459526115354) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 68727060930637) (lf 1044913185855258638) (lf 68727060930637) (lf 68727060930637)) (lf 3227973)) (node (node (lf 86441664369572614550798358) (lf 954865385785163800) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12249124504285802504260) (lf 1071965573770756166) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104933028021) (lf 8560181045397803286550) (lf 139104933028021) (lf 139104933028021)) (lf 3309941)) (node (node (lf 3288719375) (lf 9371765739143089799212) (lf 3288719375) (lf 3288719375)) (node (lf 14832804051) (lf 945830694041714696) (lf 14832804051) (lf 14832804051)) (node (lf 68727732019293) (lf 115454224252964) (lf 68727732019293) (lf 68727732019293)) (lf 102264782479384))) (node (node (node (lf 15944059559941) (lf 1080959579020197934) (lf 15944059559941) (lf 15944059559941)) (node (lf 16711622809) (lf 882794047046451212) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 8781596011980690964492) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 8707755023276515573828) (lf 3277083) (lf 3277083))) (node (node (lf 47832447000599) (lf 1117012565295038554) (lf 47832447000599) (lf 47832447000599)) (node (lf 9445588753034933305504) (lf 141301337702436) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 69826572574799) (lf 8707908115977032499214) (lf 69826572574799) (lf 69826572574799)) (lf 3195219)) (node (node (lf 1319057) (lf 9371765730346996776988) (lf 1319057) (lf 1319057)) (node (lf 12322920488879339913230) (lf 1108013062487457896) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140204444672243) (lf 107756703219738) (lf 140204444672243) (lf 140204444672243)) (lf 3375485)) (node (node (lf 3288719401) (lf 1135009372356706350) (lf 3288719401) (lf 3288719401)) (node (lf 65427317907539) (lf 7748524298456525225992) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827243729007) (lf 1126008766681628708) (lf 69827243729007) (lf 69827243729007)) (lf 918823944650850332))) (node (node (node (lf 112161730035853) (lf 1080963977066709046) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685107357) (lf 1157533965415399438) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 9224047654872394416142) (lf 8523604047) (lf 8523604047)) (node (lf 3326245) (lf 9224471022924181962820) (lf 3326245) (lf 3326245))) (node (node (lf 10330573028833030774792) (lf 6420178585559972954128) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 14430101703) (lf 141303082745894) (lf 14430101703) (lf 14430101703)) (node (lf 62129856913489) (lf 891795194289356822) (lf 62129856913489) (lf 62129856913489)) (lf 3318163)) (node (node (lf 57727112241189) (lf 7895981169550786134046) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712335) (lf 1157562559563251828) (lf 1712335) (lf 1712335)) (node (lf 66528440393817) (lf 115454224252954) (lf 66528440393817) (lf 66528440393817)) (lf 100066497421366)) (node (node (lf 16174686377) (lf 9372026953419035902006) (lf 16174686377) (lf 16174686377)) (node (lf 135804116164759) (lf 7231763265011608305676) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056893) (lf 130849266090022) (lf 1056893) (lf 1056893)) (lf 918821190502998046))) (node (node (node (lf 113261375783055) (lf 131953878917232) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819325087) (lf 1044923634303172630) (lf 12819325087) (lf 12819325087)) (node (lf 2105553) (lf 1071934784022020110) (lf 2105553) (lf 2105553)) (node (lf 3195187) (lf 9224471044914414518380) (lf 3195187) (lf 3195187))) (node (node (lf 1286173) (lf 837755302798655512) (lf 1286173) (lf 1286173)) (node (lf 15638077577) (lf 891820489163980868) (lf 15638077577) (lf 15638077577)) (node (lf 16577896691) (lf 1125982378402299926) (lf 16577896691) (lf 16577896691)) (lf 3178861)) (node (node (lf 19998818314) (lf 1116994972773449758) (lf 19998818314) (lf 19998818314)) (node (lf 133605361344659) (lf 8707502788712033533960) (lf 133605361344659) (lf 133605361344659)) (node (lf 207816020156506) (lf 1108000964973576218) (lf 207816020156506) (lf 207816020156506)) (lf 963859940119330832)) (node (node (lf 31339772796951) (lf 1135043458022473848) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711885015) (lf 945832893064888332) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 1071986461069115430) (lf 3318163) (lf 3318163)) (lf 963862690173468712))))) (node (node (node (node (node (lf 141841429250052) (lf 819749701120606252) (lf 141841429250052) (lf 141841429250052)) (node (lf 65424633258007) (lf 9372026965513663807564) (lf 65424633258007) (lf 65424633258007)) (node (lf 2040025) (lf 882782497342259212) (lf 2040025) (lf 2040025)) (node (lf 3482023) (lf 945863679390810162) (lf 3482023) (lf 3482023))) (node (node (lf 44533509398537) (lf 138550948364355) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819226783) (lf 1098966829831716886) (lf 12819226783) (lf 12819226783)) (node (lf 1982626) (lf 882783596853903374) (lf 1982626) (lf 1982626)) (lf 3424565)) (node (node (lf 85837127663781805736280076) (lf 8855148807692109463576) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1044953874094915720) (lf 1157540566109143108) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16846315731) (lf 1071939182068645910) (lf 16846315731) (lf 16846315731)) (lf 3244399)) (node (node (lf 7315234853) (lf 8855401012569777553438) (lf 7315234853) (lf 7315234853)) (node (lf 1089990970954113170) (lf 8559964864919107715080) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 139105067032763) (lf 107756703236132) (lf 139105067032763) (lf 139105067032763)) (lf 1116982327450206224))) (node (node (node (lf 11342585993) (lf 819750800632234030) (lf 11342585993) (lf 11342585993)) (node (lf 8120639529) (lf 1157554855733985288) (lf 8120639529) (lf 8120639529)) (node (lf 6241869909) (lf 7748515293456293724172) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 1062977062656868402) (lf 3490065) (lf 3490065))) (node (node (lf 12147990681) (lf 1117009263874179139) (lf 12147990681) (lf 12147990681)) (node (lf 2105535) (lf 130852689133594) (lf 2105535) (lf 2105535)) (node (lf 1639371844329504812) (lf 7748515294555805351950) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3211591)) (node (node (lf 87971601760398) (lf 8855401009271242670104) (lf 87971601760398) (lf 87971601760398)) (node (lf 14832738501) (lf 1157554860700041298) (lf 14832738501) (lf 14832738501)) (node (lf 1117027414004367540) (lf 8560235088593331830806) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3424633)) (node (node (lf 91277957943850287122137102) (lf 9150503889449974857772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564368581) (lf 1044909887320277000) (lf 14564368581) (lf 14564368581)) (node (lf 114852675792889672658288700) (lf 135247849472036) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 981874339165716504))) (node (node (node (lf 24740957888517) (lf 1144009971319988270) (lf 24740957888517) (lf 24740957888517)) (node (lf 16778756283) (lf 1098966829160628236) (lf 16778756283) (lf 16778756283)) (node (lf 16980353229) (lf 9003074034455920082956) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 8560235113882099269700) (lf 3473693) (lf 3473693))) (node (node (lf 118209782161559) (lf 1135039055815114819) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412128261) (lf 141303216980004) (lf 46734412128261) (lf 46734412128261)) (node (lf 1648386740299874350) (lf 82466727739414) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3375445)) (node (node (lf 1315075283132653572) (lf 981886983817871388) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 16040714439) (lf 1157559260491448428) (lf 16040714439) (lf 16040714439)) (node (lf 136905775308983) (lf 134148203511834) (lf 136905775308983) (lf 136905775308983)) (lf 3506557)) (node (node (lf 3288670225) (lf 9371864822732938641460) (lf 3288670225) (lf 3288670225)) (node (lf 103366625961301253300994070) (lf 8560235080896750436360) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 115457138711701987074490430) (lf 1126015363751493668) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1116978477548462108))) (node (node (node (lf 43433863553039) (lf 1144014369366499382) (lf 43433863553039) (lf 43433863553039)) (node (lf 12684992669) (lf 1071945231530573838) (lf 12684992669) (lf 12684992669)) (node (lf 761937) (lf 945833992576516110) (lf 761937) (lf 761937)) (node (lf 3309863) (lf 9002956972751445442630) (lf 3309863) (lf 3309863))) (node (node (lf 12416393353) (lf 837764098354937872) (lf 12416393353) (lf 12416393353)) (node (lf 13356277897) (lf 141300398063666) (lf 13356277897) (lf 13356277897)) (node (lf 132507192107241) (lf 1098960780235407382) (lf 132507192107241) (lf 132507192107241)) (lf 3490145)) (node (node (lf 101166882300040) (lf 837769596852682782) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027432081) (lf 7305541231908302716936) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554793) (lf 137447141163034) (lf 136905775554793) (lf 136905775554793)) (lf 702640711203520528)) (node (node (lf 20535754803) (lf 1135020368278290510) (lf 20535754803) (lf 20535754803)) (node (lf 1108004270018969750) (lf 675616911664529420) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2105593) (lf 1071964470836232230) (lf 2105593) (lf 2105593)) (lf 981874339568369694)))) (node (node (node (node (lf 2483101701) (lf 918828887084392492) (lf 2483101701) (lf 2483101701)) (node (lf 135252682408119) (lf 9150666041026793046100) (lf 135252682408119) (lf 135252682408119)) (node (lf 51133398278171) (lf 76969169698828) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211529) (lf 1126007667169984562) (lf 3211529) (lf 3211529))) (node (node (lf 79724190736521) (lf 1080976068271767619) (lf 79724190736521) (lf 79724190736521)) (node (lf 516153) (lf 1107967980363235350) (lf 516153) (lf 516153)) (node (lf 197920146923560) (lf 1071934784022036494) (lf 197920146923560) (lf 197920146923560)) (lf 3408193)) (node (node (lf 1302559) (lf 837765198403452952) (lf 1302559) (lf 1302559)) (node (lf 14631420108) (lf 1157559257807093828) (lf 14631420108) (lf 14631420108)) (node (lf 66528305913909) (lf 7305793441184017317910) (lf 66528305913909) (lf 66528305913909)) (lf 3408241)) (node (node (lf 129754989985965) (lf 981886984623177768) (lf 129754989985965) (lf 129754989985965)) (node (lf 64327135158341) (lf 74769206820872) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144052860663513274) (lf 129749620146212) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 734173610880778264))) (node (node (node (lf 1812045835) (lf 927837191689322542) (lf 1812045835) (lf 1812045835)) (node (lf 12416639129) (lf 725157614727577612) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 9076680866765797359628) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 1108015258624950322) (lf 3375385) (lf 3375385))) (node (node (lf 116558702772370) (lf 1080981569252753494) (lf 116558702772370) (lf 116558702772370)) (node (lf 2105533) (lf 137449758998554) (lf 2105533) (lf 2105533)) (node (lf 132507057627309) (lf 9076680867865308987406) (lf 132507057627309) (lf 132507057627309)) (lf 3391821)) (node (node (lf 270367) (lf 837756402578735132) (lf 270367) (lf 270367)) (node (lf 14832738445) (lf 1108000967859552338) (lf 14832738445) (lf 14832738445)) (node (lf 69827109511255) (lf 9076843001849941131286) (lf 69827109511255) (lf 69827109511255)) (lf 3539321)) (node (node (lf 130854635831471) (lf 9150666019036560490540) (lf 130854635831471) (lf 130854635831471)) (node (lf 9003002018649834406084) (lf 891787497708077064) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067245789) (lf 1062957271447273508) (lf 139105067245789) (lf 139105067245789)) (lf 774708756574732316))) (node (node (node (lf 95118293082253) (lf 1144013272338382900) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074909) (lf 88520215707662) (lf 4094074909) (lf 4094074909)) (node (lf 6376087639) (lf 675618011176157198) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 9076743947946906239044) (lf 3408159) (lf 3408159))) (node (node (lf 963870386017198226) (lf 1144050655733727352) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11953868503918561476612) (lf 141303753916452) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140203773255855) (lf 1071939182068449302) (lf 140203773255855) (lf 140203773255855)) (lf 3408215)) (node (node (lf 1324087980348211239) (lf 1144016570403504156) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1712209) (lf 1157562559026380908) (lf 1712209) (lf 1712209)) (node (lf 1144050661371822294) (lf 107756703236122) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3408255)) (node (node (lf 11879702697) (lf 1144016572148334646) (lf 11879702697) (lf 11879702697)) (node (lf 135804250415315) (lf 9076743914961557405704) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310388927) (lf 1108016358136594468) (lf 140204310388927) (lf 140204310388927)) (lf 783715955963707422))) (node (node (node (lf 9961593105864873598986) (lf 113262180548675) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4228309023) (lf 1125988427059118094) (lf 4228309023) (lf 4228309023)) (node (lf 1810649) (lf 78067876003854) (lf 1810649) (lf 1810649)) (node (lf 3195179) (lf 8707908153360427843666) (lf 3195179) (lf 3195179))) (node (node (lf 50029859676187) (lf 918836588229263376) (lf 50029859676187) (lf 50029859676187)) (node (lf 14564253833) (lf 141302814277682) (lf 14564253833) (lf 14564253833)) (node (lf 132507057856721) (lf 891795194289373206) (lf 132507057856721) (lf 132507057856721)) (lf 3195235)) (node (node (lf 1044936280432255112) (lf 9371765731446508404766) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1728595) (lf 9076428662987640897544) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360920) (lf 1071964470836232218) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 783715955024183312)) (node (node (lf 64325524299827) (lf 1080983769819512922) (lf 64325524299827) (lf 64325524299827)) (node (lf 8120901719) (lf 8707538819708075819020) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 1098987168514752550) (lf 3195139) (lf 3195139)) (lf 1116979577060089886)))) (node (node (node (node (lf 4630814725) (lf 1080958479508570156) (lf 4630814725) (lf 4630814725)) (node (lf 1515577) (lf 134151224172660) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770185298) (lf 891789696731332620) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3162383) (lf 1098987168514752562) (lf 3162383) (lf 3162383))) (node (node (lf 7674638256168252850312) (lf 981897974504865859) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 499761) (lf 10804936730) (lf 499761) (lf 499761)) (node (lf 16712016041) (lf 882783596854001678) (lf 16712016041) (lf 16712016041)) (lf 3522881)) (node (node (lf 34636696870927) (lf 9150404799263056248856) (lf 34636696870927) (lf 34636696870927)) (node (lf 1786062) (lf 1157540566243360838) (lf 1786062) (lf 1786062)) (node (lf 139104664576181) (lf 9076680872263355498518) (lf 139104664576181) (lf 139104664576181)) (lf 3506545)) (node (node (lf 1062952877965025420) (lf 9150395803058917769260) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 119311307530437) (lf 74769341120520) (lf 119311307530437) (lf 119311307530437)) (node (lf 2072701) (lf 137447141064740) (lf 2072701) (lf 2072701)) (lf 810737553325326360))) (node (node (node (lf 221195) (lf 963865983540813870) (lf 221195) (lf 221195)) (node (lf 16711622837) (lf 141296639705100) (lf 16711622837) (lf 16711622837)) (node (lf 6241755165) (lf 9002902897670079692812) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 1108019656671526962) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 1144031964036055126) (lf 1237015) (lf 1237015)) (node (lf 1450145) (lf 17247387684) (lf 1450145) (lf 1450145)) (node (lf 131957301805228) (lf 9002902898769591320590) (lf 131957301805228) (lf 131957301805228)) (lf 3457359)) (node (node (lf 1319071) (lf 837765198671888412) (lf 1319071) (lf 1319071)) (node (lf 1695823) (lf 1157554862176436328) (lf 1695823) (lf 1695823)) (node (lf 1684415537923154006) (lf 9076897045045469675542) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3277179)) (node (node (lf 130854635823246) (lf 981886985025830958) (lf 130854635823246) (lf 130854635823246)) (node (lf 48934106488855) (lf 7305793433487435923464) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513899808129212) (lf 1062958370958917668) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 819744752848519196))) (node (node (node (lf 94568470151309) (lf 954863187500105782) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107741) (lf 88520215904270) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 7231799294908138962958) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 9076861041537218084932) (lf 3178789) (lf 3178789))) (node (node (lf 10330428900450345598984) (lf 5829873768000938803216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 179225630400578) (lf 108862456250406) (lf 179225630400578) (lf 179225630400578)) (node (lf 139654017433774) (lf 82465922514966) (lf 139654017433774) (lf 139654017433774)) (lf 3539287)) (node (node (lf 1384489) (lf 6420241643651337650206) (lf 1384489) (lf 1384489)) (node (lf 5436448785) (lf 1126030759531855982) (lf 5436448785) (lf 5436448785)) (node (lf 1144050111280234678) (lf 135247849373722) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3539327)) (node (node (lf 11879686289) (lf 8855401025763917086774) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415255) (lf 639588115316588556) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061708850118846) (lf 115454224252966) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 819744752982736926))) (node (node (node (lf 113811198828687) (lf 117660227125315) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341855) (lf 882794047717539862) (lf 8523341855) (lf 8523341855)) (node (lf 1777873) (lf 945833992576598030) (lf 1777873) (lf 1777873)) (node (lf 3326251) (lf 9076870056433054236754) (lf 3326251) (lf 3326251))) (node (node (lf 1270064574955225115) (lf 1135009370343440400) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 15638143173) (lf 141303619682354) (lf 15638143173) (lf 15638143173)) (node (lf 9445818464107209818288) (lf 1071939182068547606) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3342691)) (node (node (lf 19998818348) (lf 963872585442574366) (lf 19998818348) (lf 19998818348)) (node (lf 1522266157846519874) (lf 7305550239107557474312) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2056315) (lf 1107994367903711258) (lf 2056315) (lf 2056315)) (lf 102264245608464)) (node (node (lf 134153036562613) (lf 1117024661466447984) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 76968364294156) (lf 8120901657) (lf 8120901657)) (node (lf 3260675) (lf 1098993765584617510) (lf 3260675) (lf 3260675)) (lf 774711505823563816)))) (node (node (node (node (lf 1188963496839159812) (lf 1135001672419401772) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 3825639465) (lf 88519813136392) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 1071933684510507020) (lf 16846135515) (lf 16846135515)) (node (lf 3326223) (lf 1062964968028782642) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 1144027565989544014) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 141301337702426) (lf 1564861) (lf 1564861)) (node (lf 68727060930605) (lf 1071934784022134798) (lf 68727060930605) (lf 68727060930605)) (lf 3260741)) (node (node (lf 86441664369572614550798350) (lf 963872585039921176) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12249124504285802504204) (lf 1107994370789785670) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136905641074869) (lf 8707754997987748134934) (lf 136905641074869) (lf 136905641074869)) (lf 3162487)) (node (node (lf 3154436111) (lf 918836590108311596) (lf 3154436111) (lf 3154436111)) (node (lf 134704470319301) (lf 1071931485487136776) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732019261) (lf 127550328553508) (lf 68727732019261) (lf 68727732019261)) (lf 927831143637172248))) (node (node (node (lf 24740152582149) (lf 1080959575597277230) (lf 24740152582149) (lf 24740152582149)) (node (lf 12752224443) (lf 891801246301208588) (lf 12752224443) (lf 12752224443)) (node (lf 16980353243) (lf 9002956940865608237068) (lf 16980353243) (lf 16980353243)) (node (lf 3293467) (lf 8781541999571487998020) (lf 3293467) (lf 3293467))) (node (node (lf 47832447049751) (lf 1117012562409111619) (lf 47832447049751) (lf 47832447049751)) (node (lf 565315) (lf 127554154201124) (lf 565315) (lf 565315)) (node (lf 69826572574767) (lf 9003056021156922195982) (lf 69826572574767) (lf 69826572574767)) (lf 3227987)) (node (node (lf 24741763391493) (lf 918836589034569756) (lf 24741763391493) (lf 24741763391493)) (node (lf 14027448519) (lf 1157560359734657128) (lf 14027448519) (lf 14027448519)) (node (lf 136905775538391) (lf 108856349065242) (lf 136905775538391) (lf 136905775538391)) (lf 3391869)) (node (node (lf 3288719377) (lf 1144016571611463726) (lf 3288719377) (lf 3288719377)) (node (lf 65426781003847) (lf 8707754990291166740488) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243663455) (lf 1062964968028782628) (lf 69827243663455) (lf 69827243663455)) (lf 918820090991370268))) (node (node (node (lf 918828892453732493) (lf 1116992774085738550) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16980091067) (lf 945844441963970574) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 78067741704206) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 9224480030123436720196) (lf 3162407) (lf 3162407))) (node (node (lf 10268893321) (lf 837756401773428752) (lf 10268893321) (lf 10268893321)) (node (lf 14362984647) (lf 130852689133606) (lf 14362984647) (lf 14362984647)) (node (lf 111225898279995991999184944) (lf 945838390623109142) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3375457)) (node (node (lf 57727112241161) (lf 6715398556030482104350) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 1157562559697469558) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393785) (lf 127550328553498) (lf 66528440393785) (lf 66528440393785)) (lf 12483584067)) (node (node (lf 16174686353) (lf 9372062982216054931510) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 7305550241306580729868) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056889) (lf 135247849472038) (lf 1056889) (lf 1056889)) (lf 954852741804097566))) (node (node (node (lf 927837191354318991) (lf 131953878499395) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325179) (lf 1157552657650221078) (lf 17114325179) (lf 17114325179)) (node (lf 1712289) (lf 1098956382188896270) (lf 1712289) (lf 1712289)) (node (lf 3227955) (lf 9076897093423981297774) (lf 3227955) (lf 3227955))) (node (node (lf 33537051025421) (lf 6198817661073102192664) (lf 33537051025421) (lf 33537051025421)) (node (lf 15638143113) (lf 891820487016497220) (lf 15638143113) (lf 15638143113)) (node (lf 16846332147) (lf 882787994900512790) (lf 16846332147) (lf 16846332147)) (lf 3244397)) (node (node (lf 1417261) (lf 1135009371282964510) (lf 1417261) (lf 1417261)) (node (lf 1089990970954121427) (lf 675614713312362504) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 207816154374234) (lf 1099008059235991578) (lf 207816154374234) (lf 207816154374234)) (lf 963849490866397200)) (node (node (lf 34638307680295) (lf 1144050657277231224) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384921) (lf 1062926485121351692) (lf 14564384921) (lf 14564384921)) (node (lf 3326211) (lf 1108015258624950310) (lf 3326211) (lf 3326211)) (lf 1116985077504344104))))))
set_option maxRecDepth 524288 in
private def p25434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5962f185e713be0ef451389d3166e0bc417d85e913ba1cfc26f87110c0a19ac5858b1b10ce0e2431c83ef07ee2464014898d02ca005c16c82cd0d4b3aa435249d3844e08a44c68029123118e61de8a27166e0bc417d85e30bd2277439f84df0e2218143938633142a179c4ef85e513c217642b285630a1a18e44e080db1ecd137e1de85e30bd227742ec847d08e6139426f835506a20d6425d89d113a623b419a808f06991cfe0e481cb131a009c4764639816e14b41de85e308f22cdc1788b1b07ce0f144ed4609877a178c2f489dd0bca278416889d1093a289c17d8b3688d30d6404643bd877a126c2f185e713be17a44ee85e513c2176423c8473096a12cc31c860908ca11a41f783f307ee276c4ea891905a20ebc28480a9015624f4292825709fa16ac1f2873f01be180c7b2870f11da072c27246098c7217a42f284b30bc6179c4ef89e108f211cc30485090a16275419483ae8c130ef424d85e30bce277c2f489dd0bca27842ec847d05760ae47b8893d026210e412b8f6f0b560a6411382290e7e1d1c4c689190c061824387864909ca04241ac803911da00a404c4f718bd2179425984b5077a126c2f185e713be27742ec8f710aca1c94393872d0c061814304873f0e2218dc7b989190266037400c8f6511da3dd60e5835909c93dce2f285e313c2176405480a713aa270421882510b553dc611482231232029c4e04f6f84ae10e42b285ab0e4a3db63a0873e9ecf02ac48c4f6588fa0aec15c805301313ade2f385e90931273e2808eb68d97196c350c6dd0d410ef61de86398bc621942438f65139d14663058638877b0ef42f185e90bce277c24d85e513c2176415a84b509663c844e0850d04a2146416282d113aa0fcc21885ab0e86181436583948a33178c2f389df0bd22774245898d091211f423c8473075e0c2c01480b500aa3d9a1dec5e30bd2126c43285e509660c647b684870bc6179c4ef85e913ba122c4c6847d091211e4185802912320fdc114802711da0d640e58135003214242f289e10bb211cc15d82af077a14644e0825101ba18c431986030c0a1cfc31185ab011a10e401c871f821a24f21dec5e30bce277c1fb82290bd227741ac81cb026a14242f289e110ce17644ea843101ba18c431986370c06181430486c90c461b8c3968395072602342368561002a0b2c1de853b0d361cc438f4f6d8bd217947674f6b89061a6c39886ec9ed329140c28ac49ecf11cc15d82af02193d9615782a70a0e090256ecb4503422b72360c377000e1b0438485f68c1b1cc43064ef18cc20552334c6691de20b627b1c2030be13d861ed82de9ebf178c2404f5d892615d27adc93504aa25327accf370d213d5e79a81089eab0a9c0954f53891205c27a8c46d0b861d2c36f4f4f8a0a121a7a6c28104193d2e27f84869e9307340c94f4784b208fa7a2c35d1e7e12041868f4388020b4a7a0c2071d6513ee2f484fa9e7f10ec21e82d28d1f1a3c14e4e8d89063a340bc4f3d89b61312798cf310539049e09b81269e77140c2a74f398c161baa79bc6050e4d3cd623686430e821b821c8c46d07221b84799c7410d911b9e30486e708d93cc6346874b8e9a1d2a315c7330c553cbe20385729e5b03ec35f863b8e4618ea795c3ad03ed3ca624b85749e4f28dc51a82bc9e4b2b4456982bc8d0f04240f986450e521a1a791c503090d3c8613081f691ff04dc09d88fe9e3f09e411f4f1d8c7a3c6e384867281d704ec0754125826e09f40924f1984ae3c4278bc7230c35171e2ed84590b8d3c562e4855688bb176c22e85c69e27176c2e34f118bba10e414e81090d1e3c3e3a086429e1b0a7438987150d253c2e1d083849e1314141c34f078d7e3c1639187348d9b1d3436646b58e9a1ad2781c66d0dfb1cc437e4f018cc20542377c6ef09053bfe332862d8e1218b2775c4151dd51aae36e86aa9dfb00dc77b8e9c8be717cc0034efb806a3be60cf817c9d1f3a3c74e46018c0219da77bc6750bfb001c2fdc5fd0bf53bd630086689de719a416d8ef18c021ab2774c2c31dd1186639986188be317c40aa4eef8d561b743334eeb85863baa776c5e90bc61342775c3bf1dd30b6c1bb86bd8d4e1ccc35e4ee7859e3b9634d85ed0bd717ac0034ee385860e3c766465d8c021972770ce8f02ed3b7e19582d286eb0b0c1ba4edd9d7a19b276dcea90d753a860038ea102953b66161850d0a16079476483749daf1b743614ed58e121b02769c1a102f1198624186610e661bba768c09b00153b3e19484b29d9b0dd42fcc6c10bf21bca74fc5e50bc63a7a765c2c306ee079c764c6c30dba1a0a763c1a502a93b162f285e30a0e3a7e74f858e9d870814759c4831d66079a2f8c6610be219f40f34ec19d0a19f24ccc20503cd1bce3798482932707c44c98995093a266275fc67b1d7b1cc432b4ebb9d723acc2414eb983e20792308c7310c213ade2f385e50746148a75ac48303ca3ace3798eb18e121a02757c7230be53ab6747817a9d570e841694ea98e621a6a753c5e70bc60f642a74ea5811e01f2751c0071d43195c39885ea9d3f0abc153823e9d3b00dc0be4e9b89060b6c74cc6ef1d2f1ccc3534e9589063a340be46718e4619c22fac5f51d271bc42414e919d063a3e2418e8d8ce21c8c3784e8b83423a0c744c1551d0f19bc742c7330cc13a0e01b81a102f9) (q (ReplayFast.packedGroup 6 0x17ee00385fb0ccd3bce24180070bf61bd275bc3c11d4d3abe2bf8f0706ed3ab60fc8eb28cef19dc2bf868b0e753a9e16082db0d4f001c35387330bdd3a662fc8376966f080c7594b0b8b7a131a522cef702f91c16399870493d33bcc0aa49cd8a6a15fa050c5e50142272c2bc89cc93cf17942f189e513d215e44f34a27806e3ab250ac99f126a010c473461b822201bc0038eaf0c351456098822501b90c1e28a848681cf039c0584305860a11dc1834a0d84d616da505c363087a1202271c5e109c5148629084450b69281e12b85a89407193431749fb87f60d7424046cb88da1b2c09049e187e202ec06c4109826a010c21b810893bf04c4129804102112776280809d07460e12312c22907ee11b431280d893ab17942f182af054e08fc50049d38a06163a334c66902a511a609a822907ee11a404546618cc2054a37bc6f7090527462828ea6938f0cac02c40a381463b7a4e0c7170c4f1ba431349a983960d64044499d8662063a335c4fd058619aa388c4390e2226442d5466b8cd60e2429149918e8e19263748648931b13f4243493d929e260407789f48cab0b4419a460b8c161952476cf0d09c9224e12b886788721cfe09881088e4f088c09883f701b11aee09986ba8e3f178c2f482af054e1c7a348c29d01b61a44319c7290c651c96348829c8e433d6414e44df8266137a311c6330e52188a38fc23f13f51c4e09880ef08aa3cd408346378dd218da388c25702111bb604e83828d97193436f46c988da189631987290dc5181e30386248c9b1d3432646bb81ba0aec084469b8cfa1a1e39987208cd7179c2f285e309fa153c2a88525076207e40f483730c873b240f145f78bee001a2f6c6570bda19ec0f24609882a3b2a0b2c3ad05a502962f185e5141a05942f48a070c12127c05289a88c13190c0ab8eb70c11190e0b28ac50bc6224c2f38a0b0bca28343218a030a162d1c29582d303d22c2c00b86390595190e0b28af1158a178c44985e71416179450683890cd62c2c00b82cf0c861a6c0f4850d0bda2d1c33d86bb0a4a0e8c27e8b2716960dcc29981e68cd705942f385e314161794506866b138e14341d68b468cd70ad41578f2a8c870b3c31cc6cb029118a630586288c1318240b280a48c1305942f185e71416179450685e9140e0ae415a89a9093e2cdc245899102e2009c02d8f688c0b3a64241460382621a1a2eccf6b059d0ef637684828577190c3a0863082df181c38941658bca17a425940a585720abc0c740a1877a178c2f389df0bd227742f289e108fa11e40b280190576274424e80a113aa142c5a382d306162c2c24c80110a56055c0f48af103c619ec2f68ac50cae0522050c47d02ca006423c80a501420c22052c0a5077a178c2f489dd0bca278415d89d1093a059400c85e713be0ae415a82e5166e122c0b7898c814b059400c847908fa0c2c050c4890bc617a44ee85e513c20aec4e8849d0bce277c432800b0142029428689c08577059400c85e90bce11f423c82bb0bb20b4424c830a8bb3178c2f489dd057626340b280190bca27844328479056a176424f899d1eca23b400e86388bb317942f189e10bce277c4ea850b0bd2277415d898d09160c641de8b370c0a2d1a15dc16500320ae415a8f5305760ef43018b4706322cdc2ec860582ca0ef42f188670bce179423c852b0a4607a427e850116962c9c57881e30cf617b434d860516160b9458d83e1077e276a302c0110595176615d86030143178c2f389df0bca278443285d90142002c05280a3138224f41118f6e8c07178c2f389df0bca2784432850b0a1a180c4ea42bb82ca00641de85e30bce277c2f489dd0bca2784432847d08f211cc24f866b133a3d944768609066a0c2c01c8055091224f430289d501420aec28686039382029400540a18bc6179c4ef886507ee2464050800a857717942f189e104ae10e42f489dd06b2072c09a85e713be176415d86028c0b17942f189e104ae10e42f489dd06b2072c09a85e713be176415d850b07e6180e2b287250e4e180c30286430c461b8c083808908da04640308f5512dd18262f185e513c219ac2f389df0bb20b1416889d50a160fcc21886090912159439286030d920e52304c16500320ae415a817082cb178c2f389df0bd2277415c82b502ca1224245898d0c1205c2310c6030d5e0c7a304c5e30bd227742f389df02ca122c4c6802711da00a448c89d30e7e11cc15d82af0c121884388899d00821c7a388c3bd05720abc0cb46218bca178c4f083bd0bd2277415c82af148a127c0cb899c8c13178c2f489dd06b2179c4ef83f7026600e426fc08d08d3188c302863301b905961de85e30bd227742f289e108fa11cc0b2849f093a26744e8866b09be182419a803900a60154476893d026a072c21c825708d218843018643021119ae2f185e713be219423c82b50452274c31cc9191da203aa26fc5e30bce277c4ea83f30bca278428585e913ba059424e89d1093e26741de85d905720abc2b287270c0a188c31c8f6511da072c26f46398bc6179c4ef89d507e617944f0850b0bb2159439386050c4617a44ee8165093a274424f899d077a0ae4157873f09bf065c234c03900a623b409a846882cb0ef42f185e713be17a44ee85e513c217645138b3705e20bec39f84df0e22181439389d302ca275428583f30ac9) (ReplayFast.packedGroup 6 0x5ea7dacfb51f2940161ef820e9e1700cc8024a09806a3a52502c09d1e15269e50285e70bca282424f89a6a063089c2b2502f802e0b2a816cf370dbd40ae3798eb103c53a6e19b8e9aa05300d40364f9b9696061c5674f558e3e12744ea468783d20e2429545379fc60b0c2f385e50b7a1bbc37b86f313aa1a1c3428ed50a6e0dcc2858389168e3e6c0f249f5806e0b0c2f18473055e0a9c2bb8415084609144fa8f55097e3a52813c0171ded409630e806e9f333e64037502392ee259c05e8902a04315e44c0501f86560c4a80ec3a30705406e0c78056a033168434b50178a5e3a6a80aceb315f5404e0c389ae8a73081c29c50119fc60ae415a82af054e2d3c0c38f249ed3140c1f24a379ed2061c0c48a36a01f16f45a84fa79f4e12a2806c017059d402e0ae81509db73b6c1b94fef9fde0792804c5e713e1401e2f485e305720a9c0d781ad069613424e9c2af054e08fc4e95005822201ba801c3491fd140062f485e3068e134233bc67702f93e2639b86728d3f3e2434f4fff834a054241ec845097a20f27fec1a102a13bc67b6869495c70684778496b95c62d7c1028afa922b245405d896a9ff708fc2c84ff9802e051a309c02d0c253fde59885bd16693fd60188f1a9fe70b3c3508ff1857e120a7f7cec906e93fb600685fc9d1b06847464feb8c6603727f4c33106253f9e01881789fcb061437b865d140d3f8e15785e90bca12d415c84b306620632352c6a505ad3f8626785d69fbf043413180b09fbb074c27b4fdb850e04aa7ecc4db1f4e129a353c6a705ad3f5e1408fd5845e083a7e9c1d1013129fe1df82da94fb29fc53e82bc9fa33db43474fcf9dee05ea7e6c3b107120dfa7e5c33705b52a7e10381e6948704a40404a419486290415e4a9d953e2a7415e4fc99dee05e27e3c36509f53f161f080cc9f87076427b4fc18b4210ac34b4fbf877e0b62798cf310b8931ae1c78c6a9f7b3ac42fb4fbb8b2a163412f85b89f7309942dc4fb7846215c27dacf910cb53ece338817a9f6305ec7d7c68103c908561bf83b105b1084e10a82a104253eae2838faa873b02741ce83849f5b08145c1441d883a12027d5c09d07093ea62c985b9053e175a7d3c6fd07793e9628384869f47141c1c34fa183123012772cee505953e7e1b284f69f3b0d7c27b4f9b83d214aa7ccc61d0ce93e5e1c483749f2b056c7884f93834605e27c8c00f0bf93e3e0cf8f8d84120552315c62b01813e2e10286f09f133b541bb4f878ca60a727c2c19f02a93e0e0078b929f03181416c4f7f881a0dda7bec18f10413dee1078f79845e03327bbc19f02f11d063a084829edf0b4c1c482d91ebb1af41b94f57881602c2371c581090d19ee371867a9e33061c78c4f4d96fe004466d4f29877e0f0c66e4f1982c23c4600781468c87190c1b945af89fe16bc2c94613810a00342f9861300953afe0f18eaf9d7e052a503c013028d14e637786870a7127861c783728e9b1b9c3aa47419dae0dca399c5ef0e633a5c16c472989c21c8e0b786e08e3710f4211471585863aba098c1311ead189609986248e2304c43884603849e180a389c5dd1edd1c2621687128dff08b47a646f982623c4237ac1311e3114561fa85148dd304cc4f046dd8bba281a36ac5e71eb91a662f38f2885930afc16442cf857e0b3a2b2c5df0ac9158e2ef8562820f04c4083410582620412081c1310205170e2ed85c28b8b176c2e245c18bb61702166c2bf05990b2e15f82ca8ac3177c2b045a58bba169216cc2c105b1023609a808c811304d404444e58bc2139206ec13301b9036609980d881af04cc06b40db8266036a2d3c5dd0b4d16ae2ee85aa8b4717742d145a98bba16a2270c5e109c1192e34c864a8d731ba436a468b8dd21ae2329c6e90ca5001e34580068d0b1a2c342463f8dba18fa30ac6dd0c291ade38a86b68d631c5435846d18e521b4236dc7410db51abe3a086ae8db31d3436c463d8e1218f2375c7230dfd184e39186128dcb1ccc37c460f8e66183a371c7310e35120e37a848288db1bac23646e18dca11b236fc6e308d91a56370846c8d271b7c236429d8d2a0a722ffc6930539001e2ff80068bdf17bc003437385860dca1bbc2c306ed0476097811c823f04bc08f408b826a022a16dc2c105b5048609781208a4317942904f2f8bce3cba506c5e514193dd612d8f48935304d44d44f738bc23dd279cc2331e41026609e8098812704f40494097827a025a04ac13d0129043609c810c825304dc09444f98bd213e227bc5e909ed13d62f484f48b7317942dc45758bce15d22ebc5e30bad15ce2f385728ae3179c2b8456f8bce15ba095c137025517562f185d48ba7178c2e945d18bc617422dbc5e50b6d16d62f285b48b6717942d94f1b83ce1a040bd4697853a11b479c8696939b195c32f468d8d1a0a7239ac29d0d321a5a378c1e702fa1a0678d86808d87120c75986f50de21b7439186c30e6a27341bb41b7811e01e20d8c1b1054606da30dc0330c3519a616086689ee30cac0cb45f58b7a17d24e9c5e50bc6274a7b5c1f10289187e345861e8c3b1b7430e4f6785820b0c58b47378e121cda7b2cb2116be0efc59a42d785820b5a7acc41513e93d562f489ee9ea71664241857d1e0a1bc24f4c2c113d11c1e39187068caf1cc432b81468beb15fc2fa87349e6b105474c4f0d82aa))) (q (ReplayFast.packedGroup 6 0x2845a884db0e3e2bdc5ad840d06ee14d475940a1891a041c029805509fe3b147f185e90bce179423c847305720ad4157818f03ee14dc050855b0b3a2b1c26d89af1392284451b84a30a22269c507832b075d16762ce85370142156c15a805300aa13fc15781f705723f8c0c7848d0bce061c0f889968b3b14dc050855b055e0ae47f1818f091a041c2f485e715ea2adc26d901281430294161848d077a3af42f485e701422adc57781870932055c7fc814715ce003c17d8a2481430294161859d1d66123405282c3077a3af42f385e90932055c0508537040a2aca2cec0a505861bcc7588eb9158114de15a805300aa13fc15781f705723f8c0c780a50586274c24683bd1d7a041c2f485e716aa2be47cd8acf1ed607c40ab89950932136c59f448d9fc62b140528fe315e2014c02a84ff168e0b0c75d410780a63bb419b834b2002029416189d30dde3a5c0838a5d14fe29b2083c0a505863a4c33885e90bc6134c0cc81e2814b014c76285e90bc6041c7498671014a3bb4269834b033229840f1c03502f902960298ec513a6015427f8b2d020e1bbc3728b31014a2c8c2ad8a2d0919041e0298ec513a62cc402a84ff165a0294591855b0bd2179c7b388c5200228b2052c0531d8a029415f8f6705ca2c1a052c5e70bd212640ab8fe300a63b14593805509fe2cb457686f70cba2af4050c1871ed5015674f805380aa17a42f1805309a60664776834b01423a4c338817702fa061c01a8a5281430abc15c8fe3031e014c80082a705822aec0c38241101501562f485e300a6134c0cc8eed069640047f18b1b14ca0b0450440539fc6178c15c82af054e17e438f89d50482014c4c98b4480a7078c7f180a1058617e44ea871f0a6e3a4c78289ab0b3a167c24f80a5055e0a9c12085e3057226942bf819300a6015420a81a3007223e4083894e8a6f1a1c33584fd01420b0c7f18b4b0dee1a1429b49ab8d0e19ac27e80a105863f8c74986f70ce21a144d58537169526ae2fc89d50e3e127c0bb4537855e0a9c12085f90142078c7f185e70bc62bc429b81e70a6627fa335c2af054e09142fc89d50e3e3f8c2f182b9055e19ac5a38993893e2712335c5f913aa02841b781e30b3226aa2fcc0a11fc61a1c2f385e5055e0a9c33584fd048217e45788b4713263f8c2fc81e30d0e19ac57880a109fa2d1c15782a704820dbc23985791db2108c80445f981420b0c2fc80a10d0e19ac27e81e3137a166457b85790586179c2f1837707623ab42aa49cf86320cdc18949bd939e0abc15382410bd2179415c89f9097e06bc4de49cf855e0a9c343866b048213f405081e31fc6179c2f28b4516a22bd42cc899393fa0b0c2f385e31d661bdc0fc86850aaa07941d8850f0e8119ae05081e30cd62d544e7899313a1273e2f385e5055e0a9c12089cf13f92746161852f1d31273e33580a103c615e44e749a3893e12fc770466b83c616f4050836f13ea2ab2050c68703c63f8c050866b0a0214144e889a3168a16f45a549d1a01e2d6a4d1c1e30b320abc15386870cd60904050850503c63f8c2f282b9031e268c0c38f9b0b7a2b1a335c0a103c63f8c34385e90bca0ae415782a7164e2cac4e884fd165a09042cc88870cd627e4241840d097e12f435589e7137a06cc1a482d7162d028634381e31fc6275405084fd0a0a2cb42cc8b268143275438f8fe30bc60ae415782a701422c9c24f8241138b063c4d240a193aa1a1c7f185e70bc60ad415782a70a0209040508b4713fe07dc28689c481431a1c28089d5090a078c2cc8b5b0142002a516cfe31eaa2c9a4e8cff71655273e1618b550d862bd21bec0ef1299028634381e3056a0abc153850106fa027c57b8a890422090c10380a0937f00b42fe46878bd2178c343900709a526ae7f18aa503c6178c2398b2708463d62343c687055e0a9c12089aa935b26f44df8579136d26ae7f182b9054e06bc56e8829090d264e20a8aa88e3b144c1ba8ed70e3925ae18c8fa68d0f3f8c2f485e505720abc1538487031e0904404887d093e2212335c5990bca221c7a9447d802e18e416641e38bd2179c3438b2105821bdc32e847d03c62d0c24c82fb02ae28b456990111e21078e15c82b5055e0a9c792866b1fc62d3c0f18b5d0bd2179415c82b5055e061c0c78afb03ee264a335c47d0d0e2c841608fe3169e1bdc30085e90bc60c641958a4b006206240bc8fd90332134c5ac447d8d0e2c8416086f70cba11f423c8301162617a42f3849902ae2b4c8088ff883c7273c15782b91fc6063c808868716420b042418ed70dee1a1457d8b350bce178c23c896b0cd6078c1f08b5f135614c44d6496b966a19ac7b246878d0e2d0c2f485e705e20ae415a816709311a1e15c82b5055e0a9c57d868713a22cd4161866b0dee2d74342896b03ca2bea4fbc349062d25ae0f88f248d0f2bec7f18b4f20022d6426d871f16be27dc4b5852f0a62273c59a82c30dee120c3428ed703c7179c2f283730d0e078a4b5cfe3169e40045ac84db0bd2179c462896b202927de5af82af054e09047f18b4f20022d6426d85e90bce2d742ad89f6934f17a42f389a6a07b06247f34f5188c209dc7a8503b84ee1712083c1071352181c3234f5589b62caa052cf55014940e611483f70ac640de271816f0e5519ae2f385e50cd540d610181e29f373f8c7cd50338c02) (q (ReplayFast.packedGroup 6 0xa942bb874d0ba60a3c2a28543010e04dc09d80d108ea0ab42bb85b7027a04b409c847f056e25e447989f3128e24844f689cb0bba10e412b80bf07e2116c10d826f15021664543856709f627bc0e583590d2d021e2bb82a50ba614b42ea8475055a16dc09b812d0276104420a841305260df42ee808701de23f4811897707e21b5e36f86d10791021e2ee81370276034409e812d027224bc46c893b128a02e410d826f07e20f2454086d70d9a167c28c868d0d26021c06d428f8e9a1cac2bb82a50ba614b42ea813d0272252c1478b4711fa03bc46c835906a625242648940968f0a4c1fb822908ea0ab42bb85b706fa17742098411027a04b409c847f056e2d1c37384890e5a13ec2b0859b0d2e2d3c07788d9039625225a7c13d026e237c0e5897a851f11d415685770b6e0df414982a50baa12ec2e9852d169e0a3a4a5c137027225f4077894a86fb04dc09c837c969f04f409c88fd01de09cc46c893706b2132c4a448fd827a04dc46f835906a625ec2648972852704dc09c813b11fa03bc481428f85220a3c1498413082204dc096813908fe0adc1fb8b470dce1224396871709f615842cc84e112f603bc4a4472b8aee0a943a685d50976174c2968475055a16dc09e8137025a11fc15b813b0e5613ec5a8897911e627cc49089f113de177412b822907ee072c1ac8b4f0a321cd408980d896a304e44a34b4f8e5e1c642b0859909c11cae2bb82a50e9a174c29685d508ea0ab42db84890e552d1e2ef822907ee40b42b1472b897604f409b812d027204ec4bc88f313e6251c49089f10bba10e411483f70ac61cac396816f149627bc26489e508be0d4c373474d88ea0ab42bb85b7027a04dc09c847f056e24f459f88f3168e1d340e581c713de263c24a84fa8e9b04e44a38475055a15dc2db89f30872095c09b897908c209dc2ed812d08fe0adc3a6829d0e6a1d5c3978f130a5a2d3c4f784fb09122d4424889f096a304e44a38475055a15dc2db89f3087204dc4bc84610276248409e88f310f6176c096852f07ee27b4373856506a6166480b89e505ba2c625a7c12d0e6a1c6409d8921027a23cc23d82b306b2292c34b848907ee15cc4f8474d826e25e423082770276248409e88f30bb611ec159812d044a086c1148221131e272c4f889c3169627bc1ac84970ae62c4c296854713d63c4c4f683ed0e992d2e23f82b7092613ea5a3c475055a15dc2db8137027224f459f847f056e12ec27b89ef097e26b45a2c2b7054a06ba5a1c0b904363e1c0904b3f826e04e42bc837d86fa25fa59dc1a11f1526f619589bd203d2cd620080a496630adc1568139027a406a2d7c43d0b5d2cb616182bf17712cae0c28146964f0b0c15f8e4696472be41854b21806a3dda58dc2c11f012c5e7a585d2962708dc28f8574961f075c04c43a98066001a1d2c3a507520292583c32906292ace0c38ab302f52bee01b800695f30d7416f4af79dba052a57ac269039a0632578c5030b292bbe7cc817c95db0c541ad831695cf13fc2d6859295bb0d7c27c4ad3871202ca15ac35b0a0e0ad42838fa30bf20e12567c3751e0e15f2565c2c31d99281e0c58a06958f06bc03c49db827a04e402c49d7856604dc152813b0196401406649898b9213424c3c0311461249e09b813b13ae261c05c8926925304dc09d89db131202e44944ac587863b2a4c2c3b10199241609b813b120a02f44c24a8d877e0f045464ac18782080c7654abd827a04dc03d4abb827a04dc1a4807a956f04f409b8139006a2adc01b803114660164186807a956f00dc5274ab380023abc0f24aad943a056c5384aa984062b5a552c5991f4d1c9609e813700f11906082811d0c9a190215dc0d90c661c92146c28d051e0aec39f4a8988c209dc08f4a7f84ae169a536cfbd03cd299619b807a94c30e240f480b480eb0d8403a4a5d857e17f20cac41506ed06460c882ab0329294e01583fb06d60292525c1cb06b2138a311c22907ee036c311808a946f0fec1f04a2d80c609cc0904a2986ae10bc36f4a2584521582508c41506e90abe18a833f055e11042114a0f86920c4a505c34b062515be1fe856e93f7026c06544f586be13d24fad0250e15279e145812a80eb074403a809493ab0a247f049d38b22165427f85b893a30a142e949c989a2135c4e2c1d309f526f61698315080210ec1ae80a4935f265416f49ab9de2169a4d3c36909f126961948f70932f10847d1499587f609224c9c32705c602924a7c1d504b60282462c035000d1c7e1e08ee88dcb04f409d802a8d330d7c26681d309f11a1e04e83a105a60e1417c82488cd70da427a45f987f202922f4c5c90a9d09f613e81288bcf3edc2a084868bcb027c1ee8505070508ee11d86988193032414181288bc70a142a685d28b3b0ca4189455584d212c42db453783be0262246c40b07fe1552240c3fb08f3102406744738b6e10767a585b885770aec06c42bd881615d215cc42106290ad621e844307090abe02e805903ae025a153cd03071e33fa029c053083909260298a0a848f014c4fd410780a63d12052c0530901028602982bc80ab091c14f824880a7179c2f4805300aa13fc05282c3091a02845658187077a041c75e8b3b0932055c0a38ff9001e2c3c17d8a28820f014c2f285e3055e0a9c7fd80a50586014c4e9848d09063b5c02a84ff020e) (ReplayFast.packedGroup 6 0x4f446f87db060e0f8600d8ef2860f146406e428f883a04dc08b87d9054a113c228897712e614541a38307051e174a183c5c908f60ab423a83e107ce141c04f8593060e0e1228ac1370fb20a94271c5d7051f152424341a788fe0adc26484f6832f0e5409b81170fb2107409c828f034e065c227845312ee2d7449e4395826e045c3ec8139055a11d42ed85dd127a2d444bf41a7826e045c3ec8139125e1074149847b05660fd41f8897512ee2d7449e81a7169e0e5427185730aea2c4c2a3851b12ca259c1be8251044209c437c44e3834e2d3c09b897b051e04f446f82b7054a122424b8953003a0234313871709c612ec25f81af12c10e5609b813d11be04e4497847f08ea00e4021865512e1069e23f82b7034d0a3e09b813d11be11fc15b8359051d065e20e81370272045c497842d025a11fc15b86e70d2a11b43a38f0f1e6614640cb828f92f6069e24884fa832f107409b8139022e24bc078842d0526021c1568475034e14242dc837d0dba127c4ac8137027224bc12b81970072219a0cbc2ad056e065a0d3c137027a237c09c892f0fb60ab423a8a7f12fe16e428d851d12ea2594110824f0729045e23a82ad022e16dc0d389d2822f157409e8139083a03bc46c851512920d640e58137034e24f42ed811708aa0a4c043812d06fa16442158b4d16ae136c5a0828f129608a41fb86970dce16843968564851f04f409c88d9051e28ac00e84971265157609e8139083a03bc46c851512920d640e58137034e24f42ed811708aa0a4c043847b056604b41568475097617143a9875502de138c244855f0b6e0df421586e707ee252c2ae85748abf0ab423a89d28abb14243a78f6d0eaa04b409c842b0b4e1b9c12883f51272147c4a14515826e04e40d3893d0bb6045c20e80ef0f721154149808708fe0adc27b84fb097612243a685c506fa16443a887550eae10ac5a68f370a2a12444a54515827a04e446c812d04520fdc2b286e70b420d4c39a8941037e133449b41a7822e04f409c841d01de23643dc8455010e11ec1598137025a11fc15b81a7129213dc5a384c90e9a24dc4a0807f0d1e0df40df806306a6298c53785dd0b923d2c535857114d2252c2ae855f2031069e08b8139083a03bc3dc8293010e11ec1598137054a04ec28a86cb034e252c5ac8b5d1276034405c8a910b922c5a0d3c4bb027a04e407788d9126e018c1ac81cb0bc21eec0798455052604b41fb868f0dce1a4c23686790e2e193431481a709c628b4045848b0172054c00d85fa8d9710740778117054a1b2a28ac117083a03bc15285150d97175c29686cb12961a3c20e829307ee08a409e813901de23641ac81cb0bc2045c22a812d055a11d415b86970dce1cb42b085090b72063c7ad46cb854a175c09e813901de23641ac81cb0bc21ee422a8293056604dc09682ad08ea0adc09d8b5916ba24ec06889450172086c54083f11506136c53e85670b722a1c7e0837c8a2b04f409c80ef11b20d642f087b908aa0a4c09684bb099e2504032868f0a2a252c5ac8b5d1276251405c83f10d9514561fb85148d1f04e43dc82ad08ea10ac213894d12860c1e18385b88a2b04f409c88d906b2072c2f0847b025a11fc373869308da1c5c35a862909c60cec0458489029f0b544f64117827a04e420e80ef11b21eec3dc80f30526021c09b829104ee045c089827304de24f449b893b168e2d644a4894b06b2188c00e801b0bfa199c0a78b4515c217245aa441d826e04e44bc868f13de107413b8273127a2d1c4db441d8272251c09b897910f211fc15b868f13de13dc3a689f304ae10e425d813b124214544f883f70452107409e88f3010e04b450c893d08c217143aa87570dce1cd41a981bf13ca13344db4a1988fe0adc27b813d11e604dc4bc812d168e13244db89e5037e117c1a986969357118481d474d855a11d4239468f8276248428a89f107ee08a420e8139128e04f4479813712f204b41568475056e0aec4f985b90d1e046c129818f13411a3e43c813712f204e413b874d1279046e08d835903961a5c14e81010c4e18dc4d4811101b1046e0e5811a8577072c1fb822904ae1a3c08dc11b022a0aea395c63701b11a3e12b843906b2072c1fb82290d2e044c3124515883a21e409d8921027204f4479813712f2021c23d8b5b0a2a089410d8221131e272c4e18b4b16b227bc49e835908c208ec09d89210272251c09685090a3e14744f589f308660fd44d5441d90f2021c15684750bba286420e89f28a2b3ab45ad8b5f0276248409c8947027a23cc043847b056604b41568475056e0a7434786270c6e3db4395898f003a14544f58e9f0b7215d44f9849108721b744f78359093e02344d08039032d1cae7568b5b16be04f4479808716961cac1ac89ee9d5b21e409b8979027209dc137893d16b2272a5adc139128e0ab423a824f04ae270c5ad89f28e5704ec4908139128e04dc4bc847b025a0a7434786371eda08ec74f89eb08660fd439586969d3f142428d89f30872169a5afc13d11e6071c0e5898f169627ba5aec47b05660a942a18b17962e15c25adc51d0b712d6623d82a50a8a2c5c7db4b5585660a941074b518e9a16e25a3c47f056e132c27b439581ba04241ca801b1dc902d628e851b016927b600c83088e9b0a944c68b168e57045406c428f827a04ec24b802a810f)))) (q (q (ReplayFast.packedGroup 6 0x291c02f84ab13e610e42d540ff8276248414689f107ee177c08a80ed027a23cc09b897900ae00f424d812d027207140df89a1136e03fc25784cb13e6278c49e84390b560d5c2308ef0852b177c24d87130aca27cc39784ad0e6a07144d0428d82620454076813d11e6015c01e849b08f60acc0968ead051a285c2ba84890b6e12444f7428d80ae3ab4098811501da04f4479813b124204dc4bc8879007a126c096813915ce145449e85db051a27bc0e5811b0e6a11941fa874913d616ac28d89f2851b21e42904131822a03b409e88f30276248409b897910f2015c01e849b025a04e414d821b0452088418f89f113862d6449e84610262147428f89f313d610e41fa85ab0e221d1c02080430dce26844f18359095e27ba098c13b124208a44f8821b063e21e423d85e6822b04ec490887908f6142408a821b04520c7c2f389f0822b04f4479811513420714076813b1242015c096813108d611941fb89df13e21924756829c82630ab423a8509026227cc2da887908f60a3421b843313c627ac1688fa5075d0a3609e88f30276248408a89a10082071428480ed026e25e402b847b025a277c35d86450c920074319898f01b208ec08989f10bbe0a72098c13d11e604544d08041038a04ec490813712f2015c21c813113e20fdc11486f502260a32098c509027a23cc08a89a1038a0a544f7847b056612442ba41158a1203b409e88f30276248409b897900ae00f423d82b301fe27cc2ee843902060a640e381cb131e27bc36a84af13e2278c1fb835700861cfc0988645022a18cc06c410381fe27cc21c813d11e600f424d829513de12bc4f183570086040c09e88f3007a03fc4f9829513de12bc4f180ed0c8e042214ac5dd027a23cc09d8921026e25e402b803d093611ec159812d05760d644f885751d5a12247b987170e32189c29d823b131d03fe076813d11e600f425684b113de278c021843701fe191c39f40ff827a23cc1ac803d0936040a076c057026e25e4076813d11e604ec490803d052a0a5c12980ff049e095c4d089c313e612b44f784df003a145c4c785091e71137e09e88f306b204ec490803d093611ec04684df0c4e0fd41fb871713d627c427284891625145e4e1813d11e604ec490887910f6007400d85fd0cb605142438517159116e62d583571de116de0e5835911d916862558b3e8b370d643918f7282df0d5c02186210d2902d602b803d15ce142424d8137027204ec3dc8515127a02d409b8139125e09dc22a813d11b211ec159837d167e10ac2d1873d0e8a1d2c0b785c30a5a15cc2448f730b0312444a4455f827604e405a4521931a148229dc01d044a023407f87348a4311ec15984910ae51456152859a863f015c09b81391396259c077893a80af00f418f8315007a015c5738aab06320ca454c82bf002a176415982ad056e0a941c4838f1f562a72269c19900fd065e273848709a6160425940578abe015c29d89b7026e04f44bc88f300c6065c527834b13c9015e156847500ae16d428a40578a76148415280570b3726342e945218b3620a228ac515152e2aac159813d055a2a4c0fb81f111d514562af853b026e2abc01e813d054a14542e9859b0a42293c1a5807e8a4320a4509849b090e14f425d8137025a04e409d8961121e24dc22a8065085a26d426485208b3704f409b8a9500f2067c527451589761454555803d142611ec15989ad0b3615d4269c4e709a5166e0df8137025a04ec4c08925140227fc22a806304e6047c2cd82291f0d145609b8aab08f60acc2dd84530af226b44bf827500c6047c32987551e2614b42b885148abf0a942ea80568abb0d2c18b451582722a9c509803d093604b409d89f3129a248c4fe842d0ab60fdc550851509ce27e229dc057056e0a940d682a50baa133c55e44e183961382290c9b913760fdc28ac1cb06b21ca2239c5bd0a75015e02b8473006205ec3388039055a0adc0c6880b1d2511ce01e831f9466021e198831480af015c18f808700790c7e0bf813d0272017c5198045008224fa043c331146606145494057955e11cc02b8087152e04f428a803d093604dc09c813b11be239c46a88d911f223ac22a84b1095a10b413b824f11de23d4320810506aa02e43238ff502071ac418f4087855a04dc09c8aaf027a11cc28a8057142600f409682b70276148446f88e711aa23644788455096212b421683f511de23d41aa8695031a3c3c01c810280af05fc09c803d027a2a4c0c28a330662017a01ec139010e04f401e817f00ad00f615682b7031e00f228ac8f70af223e2239c13d11e500f601e8472810f021c01e82b7055a064c5518a33031211ce09e88e6807b04e40438aa3027a00f40bf818900ae28ca01ec2b7055a063c09c8087072a28cc018880b02f624d433a803d0bf9107677b8fe6872b04f409c8056851f159c24c41a7a04225e20cbc199027a04dc19b807f00ce293a08bcfeb0dbd021e20e8087027a04dc0968139055a11fc23a82b70526045c49788df0fb20e540cb894b04520a3c231835906a625ec4b984f7034e133423984bb127a25841be8275037e095c798428f826e04f408b88df083a0a4c09c892f032e252c11483f7072a10b4096828f127a114c2368307003603c43ed8ef2851f0e5420e8293032e252c1fb81370272045c497842d025a0a3c236822901e2) (q (ReplayFast.packedGroup 6 0x4dc09c892f027a2364149808d003603cc3dd8ef2811b04dc09c8057007a00fc57387b90a2a24f4044892f08aa04f446c8509016a0a4c11483f70bbe126c096808d01ae25240768297038a24d425784ad127e16e41be40ed827204b4149813d11b204dc497845501ae252413b813106ae03b42d0893e81af072c1ac8130811b015c01e803f15ce0224208840f13ba2cca01fc0b500ae0224149822907ee177c01e813d025a04e406b845501de2364080894903960d6401f8935011a04c4215842906fa12c449f408d8272022402b80d701de04f446c87bb01e60f84149403f8272022402b80d701de03cc14982ad08ea044c2158429084e103c1be89430b6a053c02b808901ae03bc09c813d11b204044a4835903961eec07980b5052608a41fb811b0222036c31a8607011a00fc779414f827224fc3dc87bb027a236400d8ee5090e0b442838b02823704f409c88d906b2072c2344113827a04e4044805701ae03bc46c810112920d640e587bb08aa03cc05a829304520fdc2ef812d08da18a41f0811b0115040609c808900ae035c0778455016a0a4c1fb85df007a04b411d81011266044c2368519052608a41fb82b3056e037400c849502e1044e044805701ae03bc09c8101126604f446c80b5052608a42ef803d026e0d5c1a9893f128212bc24a8935034e071449e8277044a03b2080c03d00ae0224077823b027a04e446c8455016a0a4c11483f70bbe04dc09682a5029e0d5c1a9893f128212ac1be81130aee15e4080411381de04e409e88d9025a0a4c22a823b029e0d5c49f84ab06fa12bc7ad801d038e126c07685a902261d0c31980da847704e4215842906fa12ac49f414f803a071c098c11b08da18a404540ed827a04e446c849b025a119c1ab893f095e12ac7ad837d0e6a1d242d440d7816a015c044829304520fdc01e813d026e04e446f892f085a03b44a9801d01ae08ec1ab835912e225ec07fc4af12b2094c02086ba81af04dc0768953027a237c05a808900ae00f415280d706ae0d6447e897112f6175c2ea84ab01fd035e1498137027a237c00e8139125e10b43ec822907ee177c24d812d055a11d4183874908da104c06b40ed826e1f6409e88df007a11fc15b80ed169e07140df895912c212bc4b883570476053c26584f881db022409b8139125e10b409e88df016a015c149822907ee177c01e849b025a03b449e84530262089411d835706b20d4c4b8897b12e612bc255869912b20df44b082530b5209d47e8423b80ae022409b8139127a0894229892f085a02d414983f70bbe00f424d847b056604b41568475054a04ec37387470dba0df42da8af10b2a141c31280b704220f948114225855a11d42bb85b5167d04c609b813d11be04b42448495044903b60448137027224bc21687d9027a237c05a8057052608a41fb85df007a126c09680ed026212240a782258b3625ea0a7c2a509ce0a6a098c137027a237c23d812d08fe0adc098897b09f2069c25d88fd099625cc349846d12c21ad41838067029e0cea098c2b3025a0adc1ac846d060e00640b840ed826e1f6402b8089052602d401e849b054a118c228844f12e625dc09881a712f608942eb85d50a9203b2112c137027a237c11483f708f611fc25d834709c21c644f68306834f11fc15b84c909f104c609b844f12ee118c3ec849b054a122409884e512f6139c2714131826e104c09c892f085a1f6424d82ad08ea1c3c7b680d78dba0df437185b4816b022402b847b026e02d4077897d01ae08ec05a8057011203bc09b897d01ae04dc3ec847b0566125c4c6857281af022402b80b501de04dc4be813b12061f6409e88df007a04e44a9801d01ae2b9c28a855f127a2cfc3728a2a81af015c04480b5027604dc0778903027a237c00e81c712fa1f6401e849b08f60acc2b885750262035c0468041008625644b884b1090e0df429e85410a7e140c0d3902301a22a4206bc137027a237c159847b0aea04c424481c70c4e1c5c27280d682630d6406bc49112f502d60448057007a126c23d82b3027a04e44a580b50aea04c414988d901ae08941ac8580844b04f409c88d9126600740e3828d0115035e09e813911b224cc00e8225026e24bc159847b0aea122424d8111092225247b987170c6e035a146c13d0272236449981c7056611ec2ba84890c4e1c5c27285808263015c044894b08f602d411d4089827202244a3411b8222046436480da822b0fdc1148690820324f426485d481ff140c2c940ed8dc6164a044c057007a0acc09e8137025a04e4152813b10f225e449088f301da0454098828d13e2177c1fb80ff15ce145449e827708c2046c4f78295091202244f28699136e26340df80631686083c18f4089825a015c09b8979027a23cc09d8921051a27c42ef83f7026203b409c803d01fe21e45738515127a09dc08d89ef08c2045424d835300ca02240e289a1095a27cc21c86e70e8e16aa044c5ff0d2e181c080808881ff04ec490828d13e20fdc2ef813101da04f4479813712f221e402b812d02720ab423a80ff13de0aec08d89f304ee16d4371893c81ff04dc4bc887900ae04e415280ff04ee09cc49e89b709960a6e2ea81039e46175a07fc13b12420a344f883f70bbe04c408a80ed027a23cc01e849b025a04e423f82b7052a122427c80ff0e6a040c3a489a10082) (ReplayFast.packedGroup 6 0x342a270c2bf09c125ce04d8d068d2700543494949813633da370c09b19f5144e04d8cd285930b246c2809b19ae0afc2898f411b29144e16485130dc200242968f231b2e25244b984868c5b18b406045f5882a17d24d6c09b19d1254e14a838f1a8d144e162849b11de35142898c5f006a0b2415f89530ded144e37082bf06922aec16f83b107f63a64206831106320c945fa8015031200c428982ca9343068c0be49938012026c2df49739b2a13f46c945e789fa179a4a4c38f12e51c4678986b98242182e30587568c83026c68645e78ace149a18fcabb06920c7c50745bf868e119416f84870b0211ec7b442c99292167c164869c8b3f190404d8a7108c90b264a486a50dc20b5415f8e9309063c1476b82c91322105438885e71d6a3acc0ca86c30afe15f41c582190b7e167c0f983cb0d721a224c8c09b19d50b2615f84830d42002424384ff0c520e3c1648aca92930afc4a48d3b04062b8c4b549499292251c6d18ab508c9252637082bf1d26120c78b8ed712f626446d4819507620b7c19b834918e200cc08889489323002424384ff0a0636946d3838f052924fe2b3854e852f0d1c49f8297062523b62a988ed0a9d1b8604e82bf0dc21cba4c7c58d130309fc2eb497f99a6080c6ab497d8b2e07a4294497b84063a2a4bcc2031e1925de01b8ef71d0525d604d809d1a3525ce20a8599159d24f60ae893c92e30a2426785d492d72a4c2328d4492cb00dc4b249538c02254c0be4967806e1bdc4b2c60102fa3a0c4a9c1a318dd253619b84c4929729c42328ce4929306940374947857e2cda4a2c20314d9186e0cf861a8dc31b846ce49439e06129a4a0c18702f124fe2328347156e0c5a49ec5fb1ffd24ee151818e927300dc29d46d5806a17f436a42c9881a0c5418c82c8926f00dc49ac0170a7524ce0478058921f169c4c888928b37243c20f859a925f068c7e4492593ea3cf2491c2bf1dcd248631e80fa921f0c9418a4903850206b247ecf2d06e90aee15d82ce91cf2aec47342cd8d460b3214ac3c3052923e63508ed7201a0aee15d837491ef067c2f848f5834217c2479c2bf0d9523c60c3874c91df0d1c232831308ea11fc598833491db0a142ea48eb861a26ba473ca0f06920c7c16f47538136331a391c09d0e45022626d80888dc31d4c75946b18d621b8246fc09b013a344246cc09b1989235604e8e488c5718ac0f34867813a354a405c1870d031d343408eb88e8302743a047538406362a3a6c03702f51c6604e87188a430b04290472f813a1cba3a2c6ab0b6d1d0e0c4817a8e83026c693472f8136337a394c0311de51c8e04d8d028e33026c666416d82ba05b238bc15d139a402a31ac38f0c691c4e01780068e2310547a94693805e17f2208c4111d821a4a387c09d1c0d1be618a859712d51bae0cf8f628dcf0b0477946e383461b7e08882528dbb1ab435182d7139e40ba36ac67516411b2e0c38a268d93407c19b82c10dde3a5c16b44338866199a349c15d0d25104e3558ed70826178235ecec906ed18ae315867c8d77023c01546b5813634b2352c09b19b11a7604d8cc28d2f0f0458d46938406054a348c09b19a11a3e76d900c8cf700cc77946798d5a1b142144621878218842db46598136333a32acd9f02be3612320c09b19c918d604d8d088c53026c67345418a82129a313c3c11e69189620a8c5e8c431af41bb45ff8c0a17822f4c6a5205d022626280892015179e20a8aca8bc30f0416d408382fe020c02d44e189062b2c35084e08bbf023c752807b0bb30a1c09445b98782114680f832b066e114418a45b787820b622d4c0a108f60f8a2d0c15d02b62dea2cdc325014a0cfc1894581862e1c6c189456584c2063a131c1f704c602ba2afc25903ed15562cc857c8a93042c05745418dd6196229fc2bf1d3114f6085805c8a770afc7794537806e3bca290c0371f9d146612f8f1e86fb09e40504325864a0df228bcaed0149145614384d6815b04ec09c80ac812f074404b45139f661a72272c2890ba9138e33d851289c30aec16744df83423e32258c1a1201511b621d8443062911ae1a382de88d3027c1e8846787320e0a232c34708c70c5c4d7831288a3103477444338d563b5c214c2db08270cdc7bf8316856b108415c82b5062d10460f89034881f05ac37b43f5806e3ef475c43e1830e2bdc559437d865e02921abc42300350cee0f884151fdd0c7e4ca8316860f10041d742d1871e0a5215ec6c514210aee206829b86320c5214bc31905250a56161874085270afc772428d8bc2166a08ac1330229094e01a8aee847704bc7a84225806e2cea0e2c1351451069e00b8ff282e30b844c9416f84ae1c420b6c013165505ae1608006807b0fdc01e414f887229fa098c16d056205aa096c3f71449046e2818f14822f140c2f4411388721b72080c28b0ba503fe11e82bc81e30db429b40ed888e155206bc44b141902d61df8f5c811b0a8c158820c81131c1c3314057887e16d201fc1cd035900f611485628037022409b813900ae00f401f8ae7003603bc3ec8515127a114c09e88df085a02d414983f70bbe126c096816f0112015c00d80ef026e04e401e803f15ce1f6428a893d08a604f446f80f1085a02d4149822907ee177c4b8808d01fe04dc09e88df025a25ec1ac8116811b04dc3ed813d07c2237a00dc08900ae))) (q (q (ReplayFast.packedGroup 6 0x7cc59b8d5a83e7026c66540f7840203dc0f98017132107f61df837283e707f407b82c903e6080634b80f70592080400b8dbc840303dc1648e1b057e118c6f941f38136349207bc33b01ee07cc0fe80170d4907f601b82bf081d07ce15f862681ef0cec10081fd01ee0afc20a86c30d361b8207bc33b040207f449b8509082a0afc1c58ef315961bcc759867b005e0e3431e8eb11daa1cdc0fd81ff03ca06542be86030776094407b81f30242194c3444201867610540fe8ee3126e18a20fec037082a0afc1e083771d961b0435f81fd0402005431d86711e0a03e474e874d0afa06ec37a4691857e0054389433b86760b24371433b86761a7c04d82c919ba105416480090d221be401b82bf08c6080c00a80110de2079c0cc819f0d0618fc07d8c09173631d408781b68d3f10541648ee31b710cee15f82c9002e0cec34f809b0592002415f88ef19de3b0c4c68d2291df005c20a82c900120afc34884630df326346f8469f81361a7a371c9371b351a6e27e869b1595159e27e85670a451a7e69084631bdd1a6e1c486f30d273ac439b81e512fa15f2348c20715890b261b782c88c1316b425942c9851a0b2430486911272005c34981a3006e0afc74a469391ce0a3463846919272005c6d14609851a0afc4738c630dee182446242c98012252c1644609802e34ea164c69f051a0b222cfc2a30bad0b2600484870ea63fc416488f90d4914de15f8692852b25ec6e0428d8b3e005c29b82bf051a118c304428d8b3e182400b8537057e00dc2fa8295051a37e2304c295051a182437c459f8b3e18264e185368b3f0a541468dc48a6f0a5415f87190e5e005c29b42cd845a083a14ac2bf052a2cdc1664463806e2512166c295059a081423142cd859a005c14682bf0a6e144a239c8f718f90b3614a828d128e0b32231c2bf1d650b3634e89ad133219fc3388e830b3d0a5e04d8c52852b0a5414b8463002e0afc1668473040e0f0c304862d0d22239c64a469191ce1964648447388c60a5c00b828d132611cc4738e010cea324c0d18e9c859b005c1664473806e2972231c297052a1a4414689c31b9e2b3423188e7066e1b8c6404297852a0a342398297002e0afc4738f411b0631b40d1803514890a5e00b82968beb3ef454f44739a92081c1e185f51a8a254c32c8d4b08e61a6c54f465980123d2a2fac4bb12d50a5634f828d057e002432c89b512921b8401b85f51d263aec47384870ce20a540be84ff11dd196634f82bf0cb2239c74989b90ce2078e0d181e28d3f12ec1a3859f062e0c4c20683190d3d263e04d8cd492ef09fc11f493d8b5a263c57346b58b5a14a22dfc2051d8d0abe10288f6851b002449e898d1e460abc14680b7134200dc2df858100aa0cfc35a897705de23f438d8423087e12e40bf874d1e3619cc1018eb11b163ae46fb46b5806e0afc00886b5128a0fd46fb49a191ce0abc15f8c671a8200d400b82970bfa26ec33a89a092ef2e944b2c97b179524f60a582af164a1194739828d057a37d247ac11101f51ad66e089771b150abe35a893d0012121c27e8503051a02dc01b805511ea005400888e70b7e160419f82af05de23f438d8423087e12cc25c81d905e2269a47ec31500360cb405242af855e2d845b68b7102220e3c47e42cd871e3ae434282cc91fb105447e493d851a02dc0048939002e16fc49e494b816e16fa49ec14b127a0af46c7493d82960afc59b8dfc91eb24e435ac8f5002e0054004848709fa1ad45fa8087081a3b8c6a348f58012121c29d88e709fa138401a8c6a855f0cc415746b58296350a348c0b7001216fa15ec20311e90a36146801705790e2e00b801500020afc74986f31d663b8c565863b1d6207ec1c680f90c060792146c28d057e0e2a1d4c59709710e2e29b8718851b026c3488009090e13f428182bd057e0e2c1d4833b11ce16fc2c0833f18b234cc19b8033127a0a321d4c6910012121c28188e712950e2e3488009090e13f428182bd19fa33e419dc38f06750a3620a8ee302960afc35a8a87150a316469982ed00660ea40d280a50d8a1c342f986c1084a0dd426384c51e2e11641c5828d00d9252e15f867b18b91a46004848709fa0d5e4db8690857b25cc04d869d19be026c6758009131a0af2121c2a508ea0ab41218356857b239c4a58ce712ca0e3c15e497380123c8a479c1d70ac915062a0814691df068c64a4641840e25fa31ac203040e37e20a5c8f302950b2615f89730c6a13f427f89af0bea19020a5c14b1a9a052c1648017057e061c36a88ee936f0e3c27048ef91ce318a0a5c8f302960b2424d82c5057e23bc0c389bb136e219a4e1c2bf1e8126ee04e8d7a8df302746be462d8066044431685f68a73061c01b8f1a852b026c67c414b91e6052c15f8ec30592005c15f82950dee138446288e718d50a5616481870296005c15f88d9040e0f0c75f81e9052a120c29c83891dae15641bb852b081a1be24dcc09b189d052e16482bf0d96052c28982c9002e0afc4dc8203052e2b8c6c149b99aae052e16482bf0d960b240c3801709360b1415f814b136e1b5447788e718d1052e16481870012121c27e8017137223e432d814b03e235524dcc009090e13f41c78d54936f068477049218066044449085f691e723cc164469f85be0ec434f902e89bf1bbc74284de936b026c66b49af8136) (ReplayFast.packedGroup 6 0xc6c0c4899e828b019c00d8ab7026e04ec58481891e36256405c890c80cf02b40338319027a04dc15b82a506260514526834b158d051605689731462019c18c8313066e27c43098145150e069453c81b5131a121c28089e51d4d06d603080ad14620ab415b82a514e2063453981ad030a067c40141a580c2019c18c80ad12e628c4189813d02720adc15283471506261c2438a73036a06943d980430edd261e0568145150e140427f82428c27019c18c813d02720164056898680cf02b44b98987015a019c53b89bb13dd019e0568973146227bc0c280ad14e627bc4f68a4d00ce1cac53d4067815a25cc51889f105660ab415b82a505861be42f586130cce184450e804b05ce29e417d853f14fa019c80549ed815a04f409b8079033227b44b98a31148a27c6056801314e11cae04e872a93df02b453849ed815a0b0455d8a788bdb10344c84149827a04e44e34145815a29d453881f113da17b40a2814902fe004c1ca8a3093db02b409e813b02ae00ac5568a72922f245c05d89d893d702b454c8a59124229da4f2c0ad151a246453d49d782ba05124e6c501070526de16085fb8bf60542472c13d156a288c56a819f11c926764ce89b715b526760ad815f157d02b6056899291cb02140c288e491d304f409b88e8930b273477d40ad815a25ce09e8139072a267402c40ad815a2a5c4b98aeb081a04dc09d8a3b13d62b9407b86910d8a26141bb49c3855a0a9421089909373296c56b813d026e11fc15b82a5163a06d41a681a511d11cce1608732815b264c0568973813e04dc09c813b13851cc6398867c8e5704e409d83a1015d02b615982ad015a026c4dc447d871e11f22a6cf2304850a3e114856101971cac39640ad827604dc4fd80cb056604f415b813b015a00ac17d8168815b02b414789d70196090c27f8137055a11fc15b82a5027625cc066823f035a153400d858f0b5a13dc26b830d02c90a3e09e8137056e0a9455e8079099a06ba056c9d7015a0acc15b8167051d02b6056847f05aa11ec18449d7815a0b5404d89d6819702b416a809b13ae04ec09b809b019a0ec406581f9015a0b5423d82ad08fe0a9411f801b081a0c0c76589e493af11ec09b813b1f89190e0c48f1a815b275c09c813b013602bc056838903d204dc09d80cb019a07e41d8864293af275c58a49eb856604e4156813b013602b479580ae93af026c4eb49e5826e04ec06580cd03f20ec41ef8ad9162a04f409d802b02ae19a24f1c19f1e0124661e083c5165d244e48b89130a5e24624efcb21139b3a1c7c24901817a02fc48049b1881a264a474c9b111d201944af49cb840e3fd24b4ca5514ae293c4bd8a4c920b044409b890512d11c5e0cf8716938703341bc80ae934b0ab415b89a49377005c14949b983ee02b24dbc16102be2ac24daca31124228ca4d7c99d135b0adc156818c92c304444b049a180360ab41528244933b0ab415b899c93270ab41528991847e006a1d3c3a7075602924c7c4031ead25f6201838292d70ffc202838292cf0a0c067812692a709942da494b819e04a24a4c5530ba51b6e34a84198db610624a1c283127308bc061820c91f31e6c00548f583ae0632477c04f03191d4e133818c8e8b1f6400546a784ba08fa028c0510d4d1a261b686888a7b0e5405283250a790df6115837c8e273ebc3a646f9858617f237ac999006e3ef22f3c94302f1149e1d185010706179c29383e68dc700cc47a45f988da17e21afc35f099a3f72257c4af1f851b863828b0a8d87350c2cc8d468d83112c08646b58a6633a2353c44902191a8e10f868c8d3f01cc093469b81be0332344c1df012919ee27f85290a46101c11b8572888b12dc2598269088a16d22fcc3f90a2d10ee21d85f88c77002405845279eae149a31cc10b089918ae141820e8c532bb47af4627932a0c9c12383168c070b4c4ca8384859718e416542bb871e0aea2ffc2c30d8114fe16086a68477176c11d416f8bba05ba289c19f006a25e2239c6971272005c28982bf11ce259c2398ab108ca3642239c2030dd611cc52884648a2724e400b89471b11138612d823e885316b42c64413868e172423284d7054a0adc0d6440f866e0c3a1abc2030e8a1a0c0f340f38782080c4a2835701e618aa1c5c03702d60b4635686c5078210a215dc6c50d460aea100c34905bd07ce2d684b881ef03dc0f982010ea50b261028f8481ef08040f988d9040207cc07b8009057e3c8c761851284030b4416481f30402026c680420184020b461c5893703e603dc00482d11e9618a2168c3bf05a10e2e07b81f3126e002479189ac86e70a8c11f4201859207cc1c582c903e6005c07b82bf0dee1b2c2708ebb0d0a08041c4837303ca07a41c6c4ff0d690e2e04d8cdc86e7026c69042018136347a0f9c37301ee08044b982c903e5080610082bf0716103418b83370bfd0e2e10083c10a7d0d5e1e08eca84030b241008d9b040203dc164800906ae0e3c7a58e1686af005c2704201840224e400b82c9057e3d046dd420192e603de07b82010716263a100c0f70402005c34e8201002e03dc16486971a7d0cee1fc855284030afc07b82010716120c355875306ae0e3428983bf06761b0a1c6c00913190e2e100837387820afc209848286af03dc1ab433b881a3f2c18b41f383e6356c4e18d76840303dc16482bf1aa2)) (q (ReplayFast.packedGroup 6 0xec09c813d138e292409b807f0b3a066481e8b4881eb006c05689c300ce00ec09c813d138e090c0a4813701ea24645328ea681eb04ec4e1803b027204f44e3824300ce2c541e18b15007604e409e89c7147e05240d285ff0cea10345838743163102b609d803b027204f44e38243015a03d403381490e5606d207ac06702920a92056c067055a044401d8139027a271c121801b08f602b409d83e7029204dc58f8a49058203d4395891911c6010c0208983134a25720dacb15036a2ba2156c067007604e409e89c70486006c09d814914b629ac152c3c50e6509162108316848700dc12242418292019c48c873282770ab4152813b132106d616185f4827706d4056847b003610841f2846b15760a94159821100760b9c23f82b705ca13e4121816703660b1c15b82b302ce019c1208339027602fc05e88fe867305344ce8a208277019c09b813b121602e44aa42c788f60acc2b982a50bae019c1638929136627644c584bf09162ce2163c47b056615cc15285d7026e0b1c4af896f12da12fc2978b52858f11ec159857300ce04ec05d8917122624242458b3c8487019c09b813b04862454493424180ce04dc09d82410bd9090e03381370276249c05f80bd120d09060338137027624020dac2ad054a0d1c12041a5829217f437c82c11629046e3958242803700ec39580ad05660a94106814900ce11ec23f82b70486046c0d7801b05820b541f18725072a0d3423a890506722ca456f80f315e5046e05682b3055a0adc152811b0b522aec209401b80ce006c55d8ae9163a2b5c4bd8a9a80370adc15281af055a08fc00d8ab700ce00ec09c813d138e05240d28395036a134c173854d031a0ea44728111152a0b1c3ad897889a702b415982a5041a019c5748aa9137106d61ca803b027204f44e381a5055a0a9411f801b156e10340a482b7061a0ca40c9847509a62b5456c82c303690e56056839489a70adc15281af00ce04f409b81390222067c46e892d0082255a23ac2b7054a06bc05682b3041a019c5278a95152e0b1c10188e8834b0ab4152823f003610340a482b3056e06941618a40872b25a453343478e5600ea0a4c03b02920d1c01d83950026003417d8a1e872b00ec51a800f05f6286a1a3c3950026003c1a38a1a872b0acc15682b7054a3c9c0068a1f068f0acc15b81690dc9011e04e828c8077011c4d7847b08fe11d401d853d066900ee0238331068e0e5429d803a872b00ec00b801514690d1e01b85ef048b00c4519403b936200ec58189c31342091452c8abb068e2a641ca8ab70e4a17f40cc86751d3909161ca806700c2091454c4395808e134c51e839506622c240bf800300762c0c18c81390276027405783a3161a2a944e18b1089a718f454c806709a62bf455d8a59048b04444f5803b160604dc15682a50fd2108412287da89a70b0454c802f0bfa19d454c8047027a04dc15682a5047e006c4f5830d09a63a7201dc0470c260dbc056847b027a04dc39c8abb15fa0f8c31e807b00ce0f0409e8139061a17fc4a8803b11f51ce6309863d058627aa309ca3d0bdf011c1988b308bdb258c05c89108a430b0c77940478a42011c4ed8a3c808f0ab415285ed00ce14840238a990bde296408881370c260b0c3f484211605184e29086130c7b004c55c46138a4227ac2f7c521008e019c55d8abd062a0ae457e8337081a1c7c58140f580ce17dc31e80f48a43148400a801713b628d2290c067055a0adc30980390a4217bc088818d075117be02389c30a42184c01682b3055a0adc1528a9d0bde26c439c45ef857e00b403385ef0c320ec41e08a9b08d60b7c5538337034624bc149804500d91ce615282ad05660adc2ff8a9c8a43184c023806705660ab415b82a50e72293c55d831500620ae454d840d0a422a7239cc047027a04dc15b82a505721ce452f8a0b158d1ce603384730e722aec52b473980ce11cc39c83c115d11ce618a840d0c2600bc2ff4613808e276c519806705660ab415b82a5006e184c5178abb157a0ae451f83371d6e2902309c2bf015a264c20689b48753184c1d440f5822203d2309c13d026e04e4309893100822382309c13d026e04e4024804511ad14861e085fe8483091412043a9827a04dc09c895b1256010c46d434785820afc57e431b866e3a9a163c1a1154d090600d8475084506d609c813b000e17f4362868306ea29840f241a5815a26d45174145830a1a0202fc2bf0a6e120a023c243013a0ab41528241008e051402f89731465017e09e813900be016451e405f80ce006c09e8139034a05fc02f81b51d3a0664163868303ce080c51c42c7881a019c09e81370c7e1b8c03c8a2e836b019c00d8ab7081a04ec33a86730c7e3ac407d81e7017223e20d2c2bf00ce006c55b840d02761d3478d86750c7e03ec05c80bf0bfa246c48f82c706f224720a2c9731475011e15682a50482006c55b804715ca2a5c15f80150bfa19d43a681851569011e0238a9900ce006c55b82bf002a251454a404780362adc20681a5162206d40238145075215f2023c7390e7618fc30080f902f60124023886b0bf906d601c89ac834b00e415682b7034a063400d840d027a04e425c8597036a2b440c28a14836b15f429b8738834b006c2068015057e00e415682b7032606940da8185158506d6033892114c62aec2908b18834b) (ReplayFast.packedGroup 6 0x2bd425b408b94962704045463d8a020e8c376463984d60142314c0c5025115ae2b5807e8c4f15b403f461386920c4227bc4ab09ed182e28d857083af075c5fa81891a85181e11e840b01d51816221860386c601fa2ffc40b047a15c22fcc5350b85022e1ac808a8beb17d46db8189181117d60c38185186917be50185ed8176036a2d8ceb11daa1cdc0f283750a2215f22d7c4e709a116ae2ce80a5160d16a61cb807e8b370b043028fbe8b27004400a8b628acf2bb41ed83810acb11b412344ad895a158e012854d880e11922a4c40700fd11ee23d8fad1719150e4178899097e227a23dc47b04122eca256c4fb004a12b403f453d84a2221229dcdfb02c2364228bc4d106ca0c4a27dc3630625134e68083bf1a0512b60048237131d11fe6858ce903e234da23dc20704062eaa23acb8716fe05745c0446782c233ca232c35d00fd11361ae802500fd112e32a815b02c23762224c44910b202e43f14449817602f43eb444186d601fa21dccef19f60efc678404f900e013c3db4425823a182c2e1441d88b6118445b422387d61014205885710be143c1118560882709e47ea43a9890a00241d443f385d201fa1f3c4850012119a1f1c0e100fd0ea620083fb07050e9e00480cd1fae034a1d2c15b001e26da1cac18500261072185c009019e229445187a310ae02f435a412b92ce04aa0b7c889098620a202ec10105160f74094402580ba009201cc02302cd00a613484ad03b2063a012c025001211b40594025890a0c2c01483a5087a0f8c02e83a5087a0e9c02a802502de222401c8485061611b401485230f7201043ba83a9065a06241ca43a990f200e400480ef0e8a279c080828b00e201cc2a185450252175426a894b01be03c20b7c16f074a10f402a83a90af221e21d4c3a7004a0e940c48185065a37320b7c05506162212012c05506162214012805d00aa1ee2012c3e7074a10f402a83a700521424012847108de05bc24d88790fb203bc29e83a887cf0f9c1d380290a1207d40b7849b093e0e9421e8055090a0c2c23680290a4608dc238887910fa15e444489e702020a2c2b380670baa27140ef84c900f90f9e1d3825500521424212890e874f00941d3830b074a10f4242802907c716bc2c6825912ed0e9e02a8808874b00941d28809074a0c2c1d388848753075c5fa43a7884a00a4284805d074a21a412a84a30b561d1c32487b900921cfa1d2c05506fb0c2c236805d083e1132014c02900bb1124220831480530df42368009015e08d40fb825900523cfc43c402986fa11b400480af046a07dc12c8029087a21e2014c46d001202bc11a81f704b20c2c1d28029110a128c4344029874a009418584b900ba0e9c2368009015e08d40fb824b055611c4212880d103a204c24e881709f613dc24483a90e7e191479b802909221fdc40d83f30a1640c21d4c80d00861dac5058094874b00942368009015e08d40fb82591012009418584b900ba11b41d38009015e08d40fb8259053e11bc43488710092311c6158c1d18220e941c78571187617941068bef040621421d3c46d001202bc11a81f704b21ee21cac1d71a850df62368009015e08d40fb825908e211bc20688fd001211b4057823503ee09641ca87b910e208d40fb82590616221423782350ae207dc12c8485061610342c9846d00120e1414f802510120df40778745025204ac06280c30aae15742ea437d874e15e4361888906fa150c2cc887506e235e21cac00908da02bc11a81f7072a11b4185825907490e9e6c081871a950e9644288810a1621c21cac00908da02bc11a81f704b21034242830b0b26113412582ab053e009423781a50f722024442888110e217741f983a5111215e41ca43a5881a0c5c23885d50696132404a812b10fa1dd43ec835900821c221cace7d1ba2062c626437d830e35fa185c43f088e0c520ebc185030e2ffa014c02902cd042e0208043101900960858025088e112c2d883948217098423680091e420ac411a854903190096130846d004a103408586390749042e196832f032100960eb8025089210f43e2402584c21214236852300120b4c1d2810b06fa016401280ae83af0984242846d0a46142400480fd015e075c460843d1e7e0e941be8059004b12cc238846f004a124418543a5874a06420ebc0fd074e05bc449849b0c8e06442b2860706fa0a8c0eb81cd03b210f43c08839117226a4030806302561f9a1d3c261007206440c682b103b207dc2d8832d09650e9625981d903190e560c8837d80b223cc02e434787e21a52113c2270916158a045c1cb0115006e04e83a10035055657c807e8183055477f80c08673026c34d4325873e006e00d83828637054416dceef05b5006e00d8602858f006c1d342b7803617e215ac01b0c510ace00d8516855b006c21d42a580360df2124c01b0c4d091e00d8b348487006c47542418036166a0dac01b0569069600d832482e3006c232414980360e9209ec01b137904ee00d8a528273006c4ca413780361a1a08dc01b129d041e00d817080a7006c02940f580360922056c01b048d029600d81068143006c7af407f80360292033c01b014100ee19482d2803700ec08d8067003604ec54d803b027204f44e3824313860902033c03b027204f44e38243003604ec0a48067015a270c07a8b2f163e0f040d286750636))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac424804f1b2a07c470183a3075a37e42398de8809f046c08881eb0426219413b841d025e15dc01b897b0be206640cd82130eba079c4a2867d1d0a054c10f8141103a3204125824f049a01e4403804f11e9053620e821310ca170c3aa865304ee33ec0908061033e096441341058236107409781eb001207e413780d3020a22dc05f8cfb151e33a40fd8889029a20840c08255030611fc346829d109e193431b8159033e048212acce9030e060454785770a12097c46882551fa216920a6ccfb04b6138415082a304f60634422814d033e200462d81b702cd097e674825f0b5a08fc69882a3030e3df2082c389083a12142bb85c30e9e1d447878f37020a33ec674827903f6163c43a859709c634dc28d888107de1582082c389017202fc10187a51b2a02ac42681f103da380c1d183ad015218d46f487c108e61a3c21b810484f310742e187550ca61d4431987570bb609bc0978cfb19d20e3409081fb006e01840cf815904b21d6c412847f03da1cd41d681811a2e409c0ba425984f61c9411f415984b202ac11f827b106a1ba43ca411b83d615dc3f187f50826084c3eb82710bf21d44319811b0f1e0fc4395411b83d61fd413c87df082610942a187e30aee084c3eb82710bf21d5c29a85db080a02ac3e9811b040613bc0aa8df08237084c3eb8219151633ec67481ed0e6a066c0c081590f9e1f343e58239023513be3f182130fae14d410183c11b2a13e40f883a309dd150e3f182130fae14d40048d0b08921e3c20281551c320f044cb84f882ab00940aa441383d6002406980cd045e236c3a242798fea1f8c0f5848500120e241c1841304f216543f3837109f2084c28ccf7911b513e63f1800901a61f5c29a8e23092f37e41018d2888271fd43f181eb090a00242bb858f0fe2104c25688db01a61f5c13885350bf21d3c3a88f6d0c66125c28485110abe1f4a24bc8db0fae1fc41f68389090a13bc294814f0f56029c395878e88271fc41c487e3090a002429187ed0a1614bc24b84ef0826034a277ce371c06084c69b82030fad125e00480cd0f1e084c2248d3684f300242c3874484c30d041a181b083d707ac2b18f3a83d70984242855703d614642ca41eb9e76098424285570a5a00242bb858704f209b4151828101021d1425681eb092e05a20f5c41d09ae0994444812f0bb6170c3a5886d105201a42618c7d191e327c42587fb03da05640f5868c884b00243a24279801212142ab8f3b095a083405b82610b0e09e443a84590e8a14b42bb82770b861d5443686530caa048441480610e8e06c213cc2610b0e2222130cf3b095a12142ab80090b1e163413c820d019a102c07a8260871b107413b8424860b150c41e84c309822322130c4850b1a108479d84ad090a163c2ab827900120834066840b04c20b4c0b2857505e60b1a130cf3b090a163c2ab8279095a083400480cd0816098449f833916460c12130cf3b090a163c2ab8279095a083400480cd081600941d7823f04b209740594237868a01fa0fac4ff0b5a148c0fa8563090d07d61c681f504c213fc2d68523046e180c0ec806709de09fc33d849109ae269a277c5ad09fe163c2e585cd09f215b427788b889f313e423b85728cf70a2413d858e88bf019422f460389fe16b4291867b0ada121c2d684b3004a180a46dc279041d19ee2d688db0cf52376145808091b716b425984ff0a4615a446bc3230d730cb403f4627821e0ec422480bf0f3117060ec84f88b3f118435c85c089d710f403f4301880e0c0225ac3c3041221620fac1f30b5a12d41b284ff0a460e3411b8487004a07d42148ae704fe096403384eb00fe15a449e41f589fe121c01281f30b5a12d41b28523071a07d42c782590c4e167a460c3c51cca38446ba897b1bd5167e1b2823f061a0dcc13d84d683eb13fc0f985ad096a0d94291838d046e01fc2b685690b3e173427581f500cd167e2cf84f8917301fc012848686e70dcc27c40cb807a0fdc065483b802a0a4a3c1c421061d025641d878306ce025244fcbd7031231ea271c1f109c63ae244ccbfb186e305c61a880b1811224e1948f42895f0d9425746e183c6068c370866e90e30b4c1ae82c690d3005c66b4839839e0a040d7482f806a2502308c33f058e041c16945d980f6176403e42cf8c223aa402682cf01fa2b4a2e3c5350b8d14760388fda84cb099428e465584e619520eec1dd02d120762ed8f30847b102c11e85729037205c29d8ba8902f056c0ae8bd28b8f09c42e3451d846e14740fb45c384ee170a409c32100fd1fde03f81a50f6510a627f84288fb3140400d47c586ba0dac03d47b386860c4a3c0c5070035038e04f83d101c6033a3b7c48100fd1d1e4c484d703a6240a39dc0011f611ce60e1824d05391cae10d80bd01b1046e13d811a868f04cc1a342a584b20a9219dc40306751c9614f82ab03590e1628283850706106c1e7807e8e2306847f344ed8b9226244e484ed1f8d1c26015836b0601098e13180b085630aac15881f68597056c16546ed9fbe02ba15bc2b707091b961ff80ae81432be405046c38a02407235ac28b025117e622c85f88d370774116806680af015c4a9826b01651a1e02d810c8cab118403484c30e21117e137845f024106ce14f82ab036519267a481cd053e06ca04ac1d10129191e14485d287370e6c16946458966) (q (ReplayFast.packedGroup 6 0x2a41288257109a029c3e040a98bba04bc2d3873d0e92193439a811f037201840ce80a8807f17740978235047221343fe82510b4e1cf43a4864d0e6a047c0de81c300c220d401f8814811b161445985dd04fe04bc109808d041a08b429685c9054a06bc10b822f0ffa213441a87a504a209cc0de872102590476109808d0a8a0a94089c8b10a1a2132055c7e3009e09fc2c588ab0236161445980ab0226216208dc0ef047e09743e0411384de11542158577023a106432740ab8b1622ac2c288b3085609fc09784850aee084c046820d0a8a172415281af042e22c44268525106a1434128827319f217742d38d330e92068439a8835037206ba054c0670e4a20d2027c485001207ac02780ab015222dc089821310b208141038531116212b408d884d04ca163c2c6855f081a147c1c18cf10d7a079208dc21310b2081c1028cd70ec21214004887503e233e43618cf1023616342068e988237335c2cb85870b5a33d40c3829b1f4d044e05481eb0012066a054c0ab009e046c20e81eb0226084c11181550306063c29a81bb03d2060428480a90b0e146c42d885707da0dc4213814f0d8e0e4a0a7c5770db2105a054c213044605540c78535037607a40c0850904ee107424285770b1a14a4430814d080609440a7850900121b0c054414f8eba193c3298f6d0eaa053c2d285a70b8a1edc24d89a3086a12ec353885d10aa0a8c7cf40a98712103429a8277042615dc0548f6d159607841dc83b51a3502a6109814f0f6e02a4313843b130a04820f0c5350bb604bc31881e10d2a10e43db80a90f32088437441e1804a0d3c03f41bb8a6a09dc1118155095a107424280090aee21240f0855f04ca147c33f850910c20e0c42b8671029a06ec3a7864f0b8a12ec0f18121078623020ddc3ed08623db479985a307262acc794418f8426088c0aa84ad090a00244328205040e06ec427855f0a3e0e0c0c741bb99ae00240f88cf90d86063e0a6843a8307222402781eb0226084c29a8850830312b4004898f0ae1044e027811b083a07ac24280090aee02dc1d380d3019a08bc46d820f0b1e09b414f82a3022616b40c7823b030209944254181911204bc4148809037609340c089ab103a1d5410f86530ff628b40b380230ee9060641484bb02de12fc4368f9d10f9044e0f5800901a6033411788db009e17fc11d40ab801207ac02781130156060c06980cd045e083c14f88db0546060411dc8890a5e22020c0c4850b1e0efc004840b0bfe182c2d683831c3e063c0c08d9c83070efc1e284850012084c68182230706055420184ad0d8615c2055c113009e046c0f580250306084c05582df044615340aa42238a5e14cc4324155919e14d442f40ab842612140048d0102aa0f0c31388651c2214bc1c1885f015608f429385fe8307044c02781eb090a00241d380d3019a08bc46d820f0b1e0a7c15181831b36088c422852f108217fc2d68e13031e061c40142239baa00940d0819f1c2a326426b834507c5044e02781eb0012044c0cd88b7042621642988155029a22c20aacd01041237520a6c40702a9044e08d88b7009e07ac0048113029a066e06980cd045e236c43a414d916e009410988590a6222c42568573029a1e9407582fd00fd053605c8009132e166c6814113820a084c42c8531080e22c2082c00901c20332027c11b03d60024027810501a6342c2248113017e1e94204814d0222066c65041b786da13420cdc02502b31f1403f414d83d6013c6b24113809e07ac6b281eb0236013c082800901a6342c428841d0aee21942e187511e6e216431384850222328408987b701de216c2c3818310c2386421c83c1076e08ec711834f12d6014a089c02504ba029c086823f10920a8413d8223036e03aa082c1eb009e377c08d80090aee084c05b83a7019a08bc46d820f04da066a027c11b03d60024027810504aa05640048485070610742bb8213029a219442c86270b861d54329811315120e341e0818311ee37c21c6c8f71bf1044e20e8577042621942e1874f1e1e3db442c814d10ae002424283830222044c6fc8cbb12f617c473b829d8332097e1a584d6822700dc2bb837103ce216c341867f0b0e18fc338886101f210c412b81130e861cfa12ac009090a013c1c1811b03d600940fc80d3092e095405c80bf04061e9412f84731bd20b4c1b18279881201fa12fc1eb001207e4069897e84ab00242428383092e25fc674825504b300dc2904105801212140278383023607ac2bb810503f209bc0698497058625fc1278ce919f6066c01b8199148a0956009801717e63b7c68b424f817e21d20c1c40902a90416027811b03d615dc0c1875f0209060e0c188511112079c10982770cfe02dc1d3819b0ce2365447880171bfe16ac6f441839a92004c00b8c011dbe35c2082c11b03d615dc0828d570306144c0cf838d19a60e9c4224183890a16540f58009009e0e0c6be8d57081a046c2bb8c6d11ce35dc4448ac10719041601b8a6c809f04140278851090a013c2c78389023607ac0048577042602dc1d380cd045e083c136829f0546060c0cdc889105206840cf859e8307165c6ca84e31c0616b46ff818f0303061c404404f83d6002402781598a32034a027c105023610740f58577042621942e187550ca605340278a8911ee355a027c10503d6084c08d88590c4e) (ReplayFast.packedGroup 6 0x109c072c3c907263ccc36740cb8516102c2a2894a816300640318053004a01fc0148059090a00242ab8f3b018602be201818280b3002431584788053014c012807f0032121400486b5025209f42c78283050e155c09a899701ca02c40148e231bbe386468581a1078220d2014c01900a6009403f827d090a1ad42c78129053e0a8c1418595026a00244cb840d015e1a7c18680b101ca0cdc2ab80590d0e21c40bf80ff005218240658cd31aee1c7c6be40cb80321ad424281290506155c0658d950d02380a065c063003204a414f81f7090a1ad413e8595081a0a0c2ab858f0b2e25ec23f8d371a522124089871c80b301640c680cb18022fcc4bd8c1281631ad400480b081cb00244cb8135090a006435a827d0b2a103409482830aae163c029802500fe063c0cd80b181ca02c40aa40af8d6a121409482830aae0a1c1518127004a01fc2ec83130c7213dc182818f0336002407280af02a9066e7008e6d1a6a2b0473b418f9c66341c71084b51bb904d600c88e7024d02c62018265016104ce09a81330ec5060e2b4826282bf2fcc1018c20815f100c05740e58a5a102c0b3815480c7018c15080530032009403f80e50251018e00c82a10012252c1158053004a018c03f414f9036053c6c8815f1b9103fe14f893a819703fc065880c83030d04268416785063f520aac16702aa22c20b3c223116e14c442c416185060b3203cc28700f1053e5cf88171751042e1b5810a8263122c81c411d803a188a065c0ff01961eba08dc187181503fe08d804101fd046e3b280450f79042e1a1807c81ff1de4065c10b00921daa01cc1db007102ae0e981ae81430d1403e836d09a901e60e781ae80b712b424981dc80a70d7427d404f99f6067c62d403f80f20d84040401980322bb400c803f08ee03d201fc35d0625009e21d80271be20f046fc402787860f146f540198032009413c4019809e009400c802705da0282013c0ab009e016c00c8027007e024400480d3004a014c06585830b1601fc20082f705fe214424285230876041423d80ff0226229418588a90a66056c286847d1a2d044e08282a7071e081468b40ff9a12081469b40cb807e016c048804f0032009c00480d300a610ec0558489004a0ad418a840105ee0bfc18c80ff020a044c1b887a7019622f2089c8a50f46032e299821d019503fe21d885b10ae18ec1b881e919be344407f8b84820b34a41028d0281ff005c16540ab80320094055807e81b306bc0d881d100f502ae2568009080615b41314027804a12142b585528033016c0048025090a0064256802700fe15a419d8262804f12b47974019807e016c048800901a612142a980ff003204c43fc87cb0ffe1e4c13783ef0a6608745c68cfb19d2009c31780d8804f116c32686cd02420f2c01a819f07490066242805b0aa600fc04880ab090a016c2a9800901a600fc04881131a5e342c07f811b0032013c029811d1a52348c1d983bb004e1fe43e587ff0f2607ec0a785ec804f0eec1d98019004e04140fd81610fda1e3c06d86370e5a158428481f102ce1f4a0b0c1fb07760ecc0b0848f0f521e1c37d85ed0d5618bc16b864d08bd05860fd81ff029e17b43b181610ca23cdc2b0850903e21e5c0b3c233056205a20b0c121145a01943ca89d50f3d053e0fd81ff0c5e18dc326872d024215840cf81f102a23b040f241058fae1e6442f8105045217ba089c01901fe121402d8553007e024400480d3009e014c08e811309a5047601282ef0141014e0048fa30752014a08dc019090a154c01f80910012034c0278ce919b2044e10287d70f32217c3fc845b07e208a42f6862f0c9a009c082c7d70ee628b4413828913aa073c03d81ac81ff121402d8553007e024400480d3009e055c053802b015603fc6748cd919c2081442f848b10ba077c4d384c90996209c040819f18a103fe00480d30122029c242855302ba34bc08282ef075203fc68e4105814e055c012848501421c2468e801b01ff0efc69340ab8012016c069803f004a01fc17783a90875029e23a80ab014d024631384490f1d016e012805b045608bc048807e8157056c23340a788ea335c0af8ce081230024031c4010161016e0278285004a002410683e3019900fe012803f00b6041403f405b809e002401f80d3050a0334117820f0b9202ac142820f0a8a029c41a805b02ce1ff404889a701fe1f14031409186d2126202dc8350226016c3fe809100c613cc24c406380c6067c0d1853a80c7018c0af816118dd0246048807880c731e40ad8c8c80b70aac41a87e30d36076c0ea88af0efa01e440a836300c6223425b805b094201145f04113906a2be40fc87e30226055c0ed877d00f2018c5b9866916ed044e41a80ff09e613c433540ff8ffa22c4457849909162f4c0d08ba6815303fc0548c8481ff067c0d18ddc81570ce401fc03f10e902a60d08c9e814f1f140d8408d998a0814669403f809e161445980ab007e047422487a5011a12b411a8112811b02ac0278585116600fc08e84490f4a14242c58009090a0e1c012855f109a144428688a31162100c1d780ff05f6181a01fc7e3009e09fc2c588ab023611542c288b3085615dc01f88b1095a083442c826f1e8e21341288219015100fe05587e3009e09fc2c588ab023611542c288b3085615dc0468859089209bc10e87a5007e))) (q (q (ReplayFast.packedGroup 6 0x174414f82a307a63e7c0d2819310310c1612482b305d60c6415f82c1094e1c04300874d1ad1090e0c782eb104603b446982b304920afc16182c10486391471c85991c8204e44ee424384860b7418b42b3857e00ec0c782491cb20b0c1608e3d02e2395472483d91cae16f42e882eb104612bc46583cd034a0b7418f88a10c920aca175c2c3057e09241dd81871b5a0bac12482bf07760f340d2830487770b0c15f82eb049200ec72483cd034a30ac0c28dae85d7092415f82c100760bac71e43b991a612f444e43b78af212f444b42b3897a0aca1dac49d1031046e08d8c3b030a36fa08dc18902350e360c784bd0982208c2728804855b0ab4169436d8e9a35d2183c2bf0586392c1ed8d1285eb0b0415f8337069632946b4819f0dbd0bae0c38daa856713044234255822617620f9c315088e015444588870af221ea0c7c25503d600ec0b881f3031e141c1ec84211f7626047d4418f84aa07cc15982e1031d0ace1618019057e0acc174cf231c9d0ace12a88e7056614b416182bf1ad6329c1748d11024e04443f783fd07c90ba6159852d0586095415f81f307aa090403f8c2704aa07ac15f82c302260bac1748bb90ade02143c442b385860afc6b581eb1c9a07cc12a855b1c8e239c1838ca7056634441ea83f2856700ec05b8111024e1f84287850b0faa3ee43f941f384aa0b0c01d82bf03e6141c28182b31c9e0746703846f04820afc1618c2706da329c0b88e4b1c9206240e8866f1d0a16fc6f242b3883e0c9c1c6428985ea01fa12ac21f072a28da0f9c019090d02662ec80991fa60a8c52140c1841203020a2c327102500ee1fd82b304aa090401d814509fe16b40fa84290b1e0ab446b81f30966096c278818c807709541fd88d705720fec15988d7141e279c0b8803b057e0b0c7258d6b194e068c14483df1a2206c408887d085130fec15988d700760afc16181711c96283c65381a30bae2604144882a828b0fec46b82b307f6095401d82bf05860ae46b582bf05860ae47268241184e381c0a28dac84ab0fec159825507690ebe15f8e5f1cba3464658855b02221fba12ac8d704aa0ebc18943b580760afc1618e51056605c472583b50b7a14b42e8805511150ed6161803b057e0acc0b88e4b07f6393c46b83df141e344465381a31ad604441d98253081a103a1d9ce9d1e3a1b8a1d7c33f03f50e7670785bd1c150e6e02a882a872b00647d2438f8d620c7201dc03b056501061c780410086203a1c7c7bf008a1ec201dc03b06520b84156838d85ba0c3a191c32910e23fa2159c2b305820b0c15f85ab1c710ace15f82c1071a0acc19187b3071e32921c9c86b0eee010c3dd438f857e0e34160838f1a1e0e3415f82c107ba390c1598aed05820e3415f82b31ad210342108e4507260cdc1a086e11c7d0e4e15f82c11fd230941c986730e6e15fc2dd85bd1c7e13a42684393857e0b043a681851b550e3e03082bf071a0b041598d69064602dc08881270fb60cb43c18054865b0afc16083370682094c0d18e3e85670fec0fd838f065a0aca1c7c3fb03f60c521c6c3fb06520e341cd807e871b0ca423882d306f202b418b4095857e0b0c18a89f7194e392c0d1809486db283c21e89f68037141400d422995f208a21b0c2c31df906be2a589d082e73c041de81730cad065620a81950e2a1afc2dd8671035e135a1a2c9c90c8e174c26a82a31f8d0c2e01a803718bd0c160c48187180d08a6176807e839f0d2c26a416383423a2438840db8452036a06ec1cf02d100f61fb8f370c6600f40b180dc85971aa42db42b182863ad2155ca0b0e361572060c111033e0302153c03317b10a961ce807e853705744f142938d0a266213fc26b0d8109ee1578c1a847f0efc33c421f80323c8a0f8c1f1043d06ce13d81b3047d09f61ff84ea84730ff4075c36709d5008e11c802301d501ae030803300d63c5c2f987691fb61dc2137c3311415099601a819f0bf5095657686b9062909462b28ede849b0b8c083807f1e7e0c4211ec74d1f1215ea11bc03700622fea11ac32b141508ce007801316c9088e26d81110fd502260d0808884430b0c37b421f830e1cec1f0421d813a38e210cc40d0ab9045e0ff8117190d07fe0cf81a31bcd07ee20d807e83d700647a54057887e015a0f1c0310729076e04f8566811b076c04641e1843e1ce20efc0110525077601b867681e70b0407941db816e19020eac2c11fd904d613b813483a713f449f41d1806a3e4a0e1c0170b2506ee2008604836f1bdc3008f92835f066474e41ad83163e520cec89f030a061c5f0419b868a06dc058418f87f601fa09ac4610241045e0d08caa82270fec22040ff87f21b92072c025015902c611b807a80c70094056831280330064029c025015a0fec014c4fb00fd006601280090032014c031807f0052102c20180b10506060c10740298052018c00c81170c560392058c0290032002409580cf016103960148053004a01fc00c80090812120409580b186961ad428a812880b30f9c03f402980a6009403f80b101fe100400c828b090a018c029802500fe00a402c80090196154c49c852d016e0fac13185090a46160c14788bd114a109c458844f06e2039207fc019051612140318053004a01fc01480590012032c2a989390a5a02dc1f587a50802098c3d185090a46160c3d3844f06e2) (ReplayFast.packedGroup 6 0xd040fd406580ca184416f406580ca0b74010831080cb008417082ac809b0e8401082d28097110c2d44021809a00840c0806b048a012c032809700aa0afc16087db105621bc03482df1949025e032804d004201ac122804b012e01544f382bf0582222c415886f09863d8426b8e3e812f049c032c04d004201f4026802106ce0204030804d00420604035824500ca02dc091810707d6015416182c1105621bc43b8457078e1b4c35b833d0976130c2ea888a80cb0b0435a80551056222c437887704ea130c22b833d0d161d5478985c70a5a14bc4298883050608c4108404d80420604035804b057e0b04059804d012e01c47028065021a21dc3af87db017e002c04f8d0e812f01340258021057e0b040598d690332001403d810f1d3a19d431f80fb081a0c5a032c24500a90136025818100d60afc16080b31ad2038c652809706c60c0c2048fdb009a1da40888d0f013e0332026c1810042038c04b804b057e02cc1608ca51fb60134702836306061024032810d057e0b040fc80bd01a2343a032c79100ca1e8204bc367012d038e010818105be0d8c010806b00960afc1608d69024a0514237840907520c5c70281031fd2043407781f9194a3f6c0718d0f022202f43c841458042041c035412580420604035824500aa21da086c199000a1bc2083c1fb062d040e035836303f606ec204809d0dd903f602a887e81df10f419a800b013e177a059c02103020b7a035c2bf00960b0c010818105820b7c71c404b8302008416f804a809b1dfc44a80650fc9012e025832906560274077404b86520cac16182c11cc630c40c482c105860ca4731832106323844026866d0dfa12a40258e67028a35d438985110a1a101c16388a6809b0b0c160836c80970cac16082c318620eb470883190b2e35d400282c30582000c3a687130cea19cc0f486151d6214a402684fd01fa39a40598a9f12e90086010830d03020afc16182c1009638e408388d7020601aa083c2bf0582008402582c31c72027401082bf00960b0471e82c31c720c341ad8181132e3c241c383811c8a390c28084431c8216cc03f8599080622d446685330a5e218c0d788d282070afc16082c3043903be160800b0bea06443ac404b828a0bdc0108181061a0cac194814501de0b041618c311cc60c6400280031cc2040c6da818b0a82281c26d865b1cca18541a5804b1966021417c8bbc82070b0c1608db505860b040ae8dea81df0e5c0c940958a0a024e2a688ec80d70e641c04021861a00840c081bb03250086035834905860afc0b8830d0632041c7258ca703460254593802105de235c0778e48804306040838095164e0b0c15f81711c960d2465381a300d60c341ad8337000a000c5918b2d080e040c1988c27012602143b8806d0f121a6430b87850c1a122c010409585860afc0b88181020e392c1a48ca7034601ac2bb830d06b60bc41148b2d065e111c6138093010a02543b8878b09ca15e43c64103857e0b0c72583191c9203bc1768e4681df15dc19b84891e7a136c27a8703117620fc37e84e5094a15e4465406b820e0d2415f830d0302074403581db072a0bb420384011ca60dfc28285011ae6049c1d7406b83a20d2416182bf02e2392c7288ca700d6068c23780ef0b760afc16181711c960cdc263870d0c023a746b540ef80320d24186835b0302040c00582bf058635ac65381711c9608a40778b2682071644135810d010e274a077c2bf05860974086809b010e237c46a8373024a088a035c0ef0302074415f82c31ca200641a48ca702e235ac4f3806b0222344420480d1050a040a035c30d00d61fa2077c1d1080e090c0c0830d057e0b0c7288f3b03e6393c035823d01de35aa035c06b0f59090e0c0830d03a211bc15f82c31ca2043c2a68f3b03e6393c035823d8f861f2429787c683e7230c45682bf058622fc79d852f1c9d01ae15f83490586329c5828b0102e2392c0e883eb06b60cdc0028003085a068c17682ef00de2c9c596861d124a1c2c72484c7098a0cc422984dd184e024c36d808500d5074615f82c303020c341ad807f0886064c72888d7057e0b0c01282e9057e0b0c0e84193813a0e020c0c18105ba0b0c15f818102e2064c1758249031e07cc1838e4b07b20f340d28e5b185a272c1ce41f386c60b0c15f818102e2064c2dd82eb0492063c0f984d904860a9472885bd1c9e0f4c07684eb047a0ee2152c19303e612f425f883105d606040b884d9048600ec1e681a51eea21ba0f9c18102e2064c17581f309862044257889a83e70bac1598319000a179a0c0c1930492063c15f82c30582391471c81811c7e16f47218505079e0d8c0f9424390320e34408423d8af20edc45d41f3857e0b041618e3909d60a920c0c249057e0b0415982eb06320fec0c084d906ca129c27587010aba18046528b211bc506060c985bb0302092415f82c107f613ac0c78e45032616ec0f9807e832709241218193063e0afc16082c31c72063c722830509b20acc17583bb0ba60f746878de305ea13546b48199047a07742cc840d13ba39021ddc2bf058200142e78e431c0a3c6c1028de2863f0afc16082c31c72063c71f85d107ba343c70282bd1bc5064e0c782eb049200ec15f82c302e2175427285d1053e0a8c1e983d9034a392c6f2819303422012182c2eb031e00ec18281710baa)) (q (ReplayFast.packedGroup 6 0x369c189831902a2402c817815b1c563834024c2fb1765010e1ae85648083006402a887900320154020804300920c5418c831710ea01ac0cc8971111215e444280ed101201b46ae8d3b06e206140c381a717f235841998d5880db000c747406b80920c5c020801900aa20a403584151bae06840cf8e210696326a035c01900aa20a40248d4d033e068463182ab1ac5019620185690816098a021c01900aa01ac03288e702e2010a035c003062e0ec474d40658092010400c80551ab6384402bc41510f101262428009056e0e1a021c0a9036220a2020c0191b5201040098017184604f47074041803201240218e310082308c0128423010d013609580cc8093000c00c80411846010c7188fe9066e37846b380491946186c686802500ae013403f405786ba3fa2026c48508d1010e00c80411846010c7128003003236a40c38de100921b546514049875200943fb4045834a0c4a021c003003236a40c380411846359c01b8de10daa3ed46518bb5011e000c00c8de11b52061c36a8ca3006e1be433a8ed302f238d40cc834b00f9010600c8d670086383c0018019008200dc6f08da91f6a2ed417d8e2d1d4605b2021c0191ace010c18c8003003236a40208037001217ac75081e9059d010e00180191bc236a40208d67006e3ed45da8025062a108c29b8019008237846d4865b0cea05b43888e2d1c6a0bfc0344041830a36a2010c0f702960a3470f4005800616c4379400380060b041618005008601040e6817f009a30c40328fe70cde1c1401080570319008600182bf05820b0c0028e39008a012476784d900ca00845058e65129a167202bc04104ce096c00182c30582001402482bf1c720114767804d186200843448392809301040268190808b0104021804d15e90106001800505820b0c0268c31008a010413f8003000a0b041618043004212e4731804906be0c4a020c021008101160108043009a01d418940438006001416082c3009a30c415f8e3900ca0084416805705f6010c40280450ee2062407884b71cc5010e00182bf05820b0c0028e3900ae0bec032804d00d61dc42d5802100060afc16082c3000a38e4026805700ca30c441680430f6a099c17982fb177a02146598a0b1cc63f0c41f849d0d82210a035c36b161d015e00182bf05820b0c0028e3900ae398c010806b096e3b3c1348065105a013461886c111ea1dc402187b480d7000c00282c1058601346188db5030a001400182c305820da40108065105a013461888050b82076450586890ee2010c3a987b480af000c00282c1058601346188065093636d40c5819110090136010831500060afc16082c3000a38e4052901e800b0084507800480772e945e3815d17390016035818f05be00ec01082d3066e00ec0c782c3057e05c40018e4b00ae0afc1618d6b194e2c145808e4b00ca00840028095023202cc0be866f0c321c1403684c506b206cc419883707da013441640b3857e0b0c6538d6b012a046405b8b0500ca008400282c110e621dc435817d07da19bc1e386190da207140364095857e0b0c653806504a5015e15f82c31ad6329c5828b0100ca008400281271a22044478587dd0fca1f8430c861d085e0fb4337870b02f213142638355094211641c7403b80420c4c236833f048d000e01080030076015c15c809480af08041a48056812b000c035c171036201941cd405786f20c4201dc02100760c4a026c2bf058610bc1c8403b80420ae4059800302e2106c19f81fb079a02542e880d1079a0fac032802105860154439882b10d621dc445842f1fb611642ed87db05da101c09786991106102407e852f0f3a0d5405d86d68007000c010831280070084755804d066e00ec035806500420afc1608e451ad23a7433786190e0a000c6878f0b194a282c71f8b0b1c8602741c2400380d60afc1608e4500ca35a474e86730e6e000c71e804d0076027c059840d03f615541e889cd1c81013619b803b00d60afc1608341068601347228d691c7e3294370832d1c8604442f28d0e80770e8416082bf000638f40358e4500ca00140be86730e6e02cc20685550746390200fc30f068201fa001c06b00ca008415f82c1009a35a474e866f0e0a015c05f80ef1056000c1bd8445061e1364266833701c5000e16082bf009a01ac72280211ad203bc435803b10ee019441580571d3a19cc39b86750c7e19bc3078aff09360014001809d07320e1c0fd840d069e1ecc0ee80f90afa32947ed84590872095c1d9831d1a1e1acc35783390c960d1c5db8109003d03be035805481c7131471f4057857e0b0472280651ad23a74339803b00aa381402b850106fe10343494057857e0b040328e9d0ce63ac470281e510e639042888887013a015c1c040bf807618f2024c021009202fc24f84a3111d02fe01088910942231a04bc34300fd019603280968093008440f83b5101d0106020877b0ece01243b64097812e12ec15f8117012e008415f82c1141e06846f1409780ca0afc16182c1012e38fc72580bf083603440ff8caa81a30d241008f6104a902fe15f80650582025c71f8021017e184c65540bf80ca025c15f81fe8167008418a409780420afc0b882c1141632940cf8de280cb019401082d30b560eb416182c1012e0e84733409787420b0c1608e631c2207c46da406b80420ae2034c313062a) (ReplayFast.packedGroup 6 0x10a00ec0270086006400e810104be00741438023016e04a2011c01900aa0074021807710da01c43ba835300c2002401181670c56058447c84ad0ff622040e3811c80470074021807700e2009400485d90ede006400e8101008601dc28b8026803b006402a801d1112191c0138023008500760138043003a008e1a58080803b002400c80550e8a010c0308023009a214410980b7026a1944319865304ee176c097802705020e9c0d4820f059a031c15484ad04561fec47c888110960fdc06d81e10e4e007440487b911de1dd2026c01900aa16ec0138043004a14d4298887511020ff401fc19b00fd008e0018009003201543a2827708c2009c25d804300c201040128f130eaa194c09a811f016e084c42880b90406093c3cd8d9507fe00dc02980b10332008c52287fb027e050438940278086010400c80550012014443a8027007e21b402b85d11112013402c808110a2034c29a808d19d234d401b84bd126a21f468b83690b3a3f72026c01900aa015c2e8888900a221d4026823b0a6a12b43158850809b000c08780570032174401f805510da010c0208065024601a46c18e811b9e00dc49a84831d76396c31f8e7f009a03ec20a8e7680d322240b784bd015621f2032c0570032174402a803f10da009c69a8129050e05ba02bc01900aa00fc436805100860184242800900ae22242ab854f00b20a0c03180c311f2019428e883901561dd43fd802b00d10196021803f004a01f41b5854880af00642ea84e511b900fe028804300320094242806500ae23b42ab89710baa0a2c01f807f0816021202bc01900aa014443a806510a21744444853500d6010c012809700320154428802700a2010401284850012102c20180cf0706023469c8d290846015a035c01900aa0194440806b0f36010c012807301c2025a039c00300320154028887500ca214429980270082023467d8e911a6901ae001801900aa014443a88510a660fbc0138041001203540678ce91d760a3a032c02700320154028887500860104004806500ee01cc141806310521dd42ea80c3037e222447c85db04ea01ac10782cd095a08ac3fd802b110208ec425801d022a07b45d0406b8032014401284850125019600c805100860094242800900ca01ac47684ad041a0334205809680d700247bd821280cb006402a805110ea00243a2845b004e010c030826d053e0a84151828505020484414864d0ca61d540328213019a038422640659112176c43a845b025e006401284850a5a23b478984bf10fa2b7402d81d30ff607dc2da81bd109614f435140638426121435a82830a9e12b4106405980c60202013c019004a01640138423062d018e14080d8804f02dc00c80550082009c1018851042601440218025090a025c47684ad08160834141804e80b302dc00c80550082009c1018851042601440218025090a00241c18059012e100c47640598086009402c4027816e01440218025004e018c02cc31300b21762031c0510012121405b80270706006402a88750086009404b896b080623e447680bd04262142013c04300a2006402a88750012239c0128485004e018c03f88ed095a0192028c02507f601fc1b5801900aa0394436805110521394444804300c2009400485d900f61dd40918079018a02ac09d87fb11f201a643e801d097a022c244814e80a7009401f807e80a30664021802507f6042c03f404d890a0024192404380a200940568051090a002402680430705013600480690256006402a804d009f002403588f8809b01340288069009e0094031807f00a6021400c834d00aa002424280870a9e13242e7820d045608b43fd8499014e010c0734087801212b40574085890a002419d8553095a060a029c0250032108c027800900d204ac026804100aa084c029887910a221d40468027020a081420a8d3880a7112404887a4809f0024034812b009a014400c8055004a121423581b10a9a23b42e8821302aa23e44148449009d0136034800900a60132036c2db02a501ae43a80bb0e8901a60288025090a0024034896b08c901a6012827900c70064012842315d9014600c8025062e108c18b8313075203d2020c019004a0104035819900a2018c0548069062613541b2807f07ce108a034c06b00c602a4028804100320094186842307ce01a2031c0510082009400c842300c60f9c04b406380a20104012801900d60664211831300fa01661b3805880a301ac0cc804100320094004842300c60c34036808100fa03ac1e88129053e014407f406d8082018c186806b004a0064211806d06f2066424280090152135426b836504fa13ac1c285d3053e0a8431d81f70a4603fc25580d680db00941fe807f00da01a43d980a880db00941fe807f03320c3411c836500fa1354054406b808201ac0368139062501b6072806b803201544148041004a1214004806b00da0984211897d00fd01b600c805500da2224020806b029a0c4c436840706c607ec0428301092221f426884bd1c16358c7108da3002e0d82042c32b0652064440480751f42368203ac187030a3072036c041003201544148025090a0024036406b803201544148041004a1214004806b00db25c4211831303760e0a035c01900aa21d44148041004a12142a7823b1aca3a7433786751d0a1a84035826108460ea403f406b9bbe)))) (q (q (ReplayFast.packedGroup 6 0x3f661081eb1d72312a07dc0ad183502860cf8013030a028433a817481b3036461c40f184f6311206cc421140901fe49b80f101f6087c06c8bdb17ca0814112853917c601fc5f040d9926e03c407d821f002603f43c080d881fb004c12c40fb97ba325c0098095010a32bc01f8cac81e303c410f819f006e020c1d2808d05f62d941578b6e81e324dc0468c15055e087c617407f865201fa012c32108860ca42108024808304fc02040e186320cdc4918fcd1d4d021e1e2808681b3326c04a8cba818b327404a8cc08107031447380c5010609040788017001e036417782e3177602c45ba40d985da0902041c0c502e2020c47380f1002e004c00780fb01b20b9c5b08b6b033e038207dc8e702e20b94009801717ba30b407580f9827e02fa078c2590105036608b80d901c3402c77a822081b330a40468ca8818b038c0078013002e000404180f101f203645db85ab046a2efc0628bc081b3014427f80e101b2039619587b304a1036602c80d881c30bec0728e051c820384405826f1c7903e661281eb0b562262078c0e3002e03c409e8ca500b2343c3758e0481eb061c05f40f181c6003c009801717be30945b382fb016230ca077c0f7001500e601c855c81db081429c407f89ce191403f40eb83420072073c1870cae01b2072ce0512f6016468740e3806e0182070c00b05f603dc71f408d8026061404640dd802e1c3a011ce1d1832008c64d40db84920dfa06cce3b1c0a39042088d0e8107020c06ac0370175020e041839501aa05c44738cb9043e39dc1578e2081ab399406a8cb30aba0d2c0f58e6700a2162470885af1016398a06ac21f1cd20abc708408381aa03640b888e7072a32e40ae819f0046402c61e86670cbe198c30e8ebd0ce220bc73983311fd216ac19b8e4b2052020c7fc40878412021a06cc0d5072a002c32c8e671c2210444ba40d782ba02e206ac0d5072a398205fc0bf164103560b883951ce1034e032867481a3005c7c14043840e010a067c01300c102b602b80610c0202b40bd40cd80ca1a0a03cc07900ad032e04e800a8193055c35d40c78292148a062c1870081030e0c3903300ad02fe3008056817b3b547cb8692817706840534003800605ca05cc0031fc902ce00187288163000c14d40af80063ed2056c003056102ae00182648153000c0db400980123d3a053c0031d29029600181e28143000c4df409580061bd2049c00308c5024600184de811b000c36a408b80061b2a043c0030c59021600183f48103000c57d407f8012065a03ec003154901ee0018fa680f3000c462407780063f62039c0031f2101c600185f680db000c1de406b80063a4a034c0030905019e00186ee80cb000c2fe40078006001a031c0031d8501860018ef280bb12c47438ed280b7000c75d405980123b4202bc0030ded014e001866080a30024243404f80062cda026c0032055010e0018eb28083000c746403f80122632005c009001500f600186f28073107c014c2f90511009e0d18003141100962838335073e0e5c15a8fba804706140098716803b000c7804019840601b2004c0430032015401284850012009c00e80390046173c01480a100fe00f443e84c901021ad41eb80cb129100f60138043005213640e74029803a009c01185cf003200e401284850012133c01e8949007e032c014403f8032009c011803d003a121401c85cf1292010c012840702b100f60138023099e010c012803d022601ea01ec0190046009c267805d0b01008e00c80550072214400e852d004e12ec0218485001222242ab85510bb6008c13884ad105206a40d58067049600f4038862900ee1dd447c886d09a2117402d87fb0266086c3ab81c70e6900f601c8485003a15442ab83fd004e010c012803e8073007429680270976010c030801900aa002401c82910532013444080410bc603244448745004611844148f1303561d443aa8653026a02dc10686ff045e1fec01e88f8809b007400c80550a8a0134444404180720074013801900aa12142ac854f008225c42648829038221f2020c01d004e12142ac854f0b9e00e4021801900aa0104031820d010208b426587fb039221f2020c01900aa007401384850ab2153c01c8043004a0024105804f008203343e28278809f06e441484d5037a1fec24a81688083009c021801900aa132c038887d03961dd201cc01d0a5a009c25d801900aa002402088890a8a220401c89430d6a23e4105804f099e132c436887d06a240e4244848b01ba1fea027c0270086006401280a100fe0ea415540398032015400e80411112151444085e310ea0fbc02180270b9e0094004804f041a033401c80a107c500e600e852d004e12ec021801900aa133c265886d00f621f401c83510ff6089c2459036809f002400c80550e8a007402088890a8a22042f188750a5a009c25d804300c2085c117822d11f2013c3fd805104e620a426784cb10da21f41a8813080a3116c09086510c661ba2020c01d0a5a009c25d804300c2010400c8055090a00242dd85db004620a40d5804d1102153c0648745025e118413b8f130ea21d543a58f370ca604d405b820d042e08bc115868d11f2212c0f7812c809b00742a385bb004e010c0128485001201341c383830806025c18981fb06ca1342026c043004e006401284230ab9008e2dd8027053a) (q (ReplayFast.packedGroup 6 0x17846b786a90d5a06843838ef5063627a42638f8d02ae07e42dd8d71091a00aa03ac053003203bc4738d6880a700e400c8053002e03446328059199201d41e084331f1e087c6b840759ad20bbc1204053803201e40778c64807301fc029801917ea01d469e8091011200345c7800b0b561a740eb820302c600e46a240918032014c69d408980a600640598bf480eb00640298bf5006201d203fc07f00a6006462f8d3b0b5601640eb8cc30406277a03fc053003234f45fa830b002a1482029c01900b201bc5fc804f17cd0136026814100a501be01880ce80330dbc011807f005201bc02280910112024c02c801906ae3d3200cc5df00160cdc07b8cdb01d20f04064801881270164050409186de01fc037804508ee0942044c36f00fe00a4011805911ce024407980ef19b501be1b780290046024c071808900de016404b835717d1025e2d580010046087c6748dcb0406190a044c0e301260dbc014802300de087c044409386de00a403f80230126000406088e7012e16ac10185f51e350306011836f00fe016401480a191ce0242049c07f0052008c049805911ce3372048cdab08e6337203fc07f0052024405040ab833a3fd2050c02300b20d5c6284091805223dc10182af0046087c02c8ce8811336cc00a8c0c80ff00a4011809100fe0224000808500ba31d2044c023006e1be433a8e831df20222042c2e3048101fe011807f0112008c1578084812f016466e40918052008c0778dab00b2336c0b8897b1b6102160428171043e373a044cc7502e231f2042c21f1b7501fe01180bb005e00cc5eb4029804602146ce802901de3664195901f062a0cdc02c840d0e3e3362014c0231b3a02140128c050052366403f8b99001616ac6d0818901121c4401c8da2811319c416586a480ff008c017800d02d608fc03f4087812220ea042c0250046239c6cd4083801a018203ac01500c100460088096804b00940118d9d027a017e0778d98804b008c6ce805f004a008c6388c051b3201d403fc21f1b4d01d61df80751b420ca47b74075831202fa014c691047e369c01f80291b49017e01280231b3a31c4602819f0d2214dc3628675207a368410f8da7077e07f44f0838903ea3692012c05f004a008c03a8c71180a3664041800d00fd01de0c48076810702ac225807f85ce2e6203ac0231b35017e011805f180900a600a86910575009601180251b360b946cc4025806e008c6cd806105e2070a011c395010e008c03a8045004a020c03f8017001e01640148bb9170a08d44b24029804601d40418025008a021c03f801700b2002c01485df11be0d2c4bd8e4a80ff11dc03f80d904a2038203fc07f05ee021404a8e4d007e393a03fc2ff0142021404a807e810f0e540118075004a020c0608017001e021c06e8bb9178e407c11a8323066e2f2c0448bc881bb002c01480dc8183030406c80e1203e0cdc01b853e81c3391c01b815d00ca26dc32d81a1028e392c0c3826f1c91036604086dc8183030401b804505fe2ec40ad80650cce3ff471082351c0d030604380a1806e025e0ef8091939e14fa043c04505fe2ec2022c045012e06941be407f979a00fc5e74075872a008c0128075027a021c00b8ca70dd601fa043c21f010a02540f58e7880530cac1be802880ff01646884075804a008c09e80750e1e06d47034075804a020c00b800b013a1c8c10f8c9b010e388a037c293047d00960128049806e02b2012c023010601242dc80830092008c01280590716005c0078bad0bbe087c1a58e0d0122382a024c023004a039402c80ef19fd0096011813d0046020c012838b00920e2c00b82d1043e180430f8037195e04440cf806f105e0cdc7f48e568093005c1e080c1192d00960128017009101760cf80a68093016467f4025810208fc10f80591a15008e0508025004616ac10f8781188230640768c3a804700940508023010600dc02485ab00b2064403f80c5015a01d460d805d183d01fe03f82d506de0fa4109823f077e1a144cc807517d608244cd404981060284012821f0b560164024807f984231240af8538809308fc342808113320bec11940258142020c009802f009201fc012802f002616ac032865b0cea05b44788e6e80ff020c0508049005e004c10f80250b5600bc00980650cb619d417d807f012a23c473a4025804a05ac35640a583420292024c0a10046020c0248013005e1be433a81850e22196c0b6816b047e16ac02c80d901e623c469540d99c5603147144049802600bc0b5823f043e004c01786f90cea196c2d58059009203cc4788d30818b282c1a584ec8143008c05080d9018a30546138421036a157404f8c2d12f62fb2062c0a101b2020c01b8017018a30640428095187e00fc62040d98142020c0778c1500b20d5c5f640c58842141c15c80e1062d02860418013005e1b9a03fce1f035a2ec2012c4210a0e0ae40128214809316ac71781ad0091008e01b807f004602840568bda814300dc00980650026196c0b68c9d018a021401f8cbe804701fc01b8937010603ec07e819f014203640ae900b0cc619943388eb1033e00dc1d280ab01fe2d940118507026d0366078850301b103f601b80a1182a309c1578421185e23dc04e8f0904060f745f640fb80fe00dc041819f011a03ec80586651dea3ac411f821f01f903fe0ba814303c9) (ReplayFast.packedGroup 6 0x4c03b807d007202b400d4015801a00fc0078065003a00541d68edf00b2008c014c0d7007630d2011cbd1188600c40144015802a016402b80691dea1a1403980910072035c25880230d2e08d45f7402380522f5200ac0770162025a007c03f001a003c02b868500c2387400581e704061d02007c00d003a00fc0078015075a3b7c011869700b201bc0458be680c300e40614023846e030a00ac0570d0a03d400a802300b21a5c037801317e23ae45f5402381ea016434b8092802b0234033801380160cac0518932801f018c00a806101ce003c0098023046a2f2a031c18700ae19747ca805901120eb40b2836306320c2403d84070b2e14ac04281e900c6275c34b8b8680bb00d402e403f85f600fa029c0570c02014c60e805b188d00fe01f801d001a020c5e4806d1d7a0252041c06d1d7a020c34b805900562e2204bc02b16f900fe00e800d05f600fa049cc5503e23162033c06f113100fe049818700ae019c32e8e971f2a022401f80630b6e166c02c8b8c8113022434b8059170607c45c540959f2a04f408d4093830e015c32e86011f2a1d345ca4083827a020a032ce6f00ca387a048ce271d7239ea039ce6b177e00e4039408d996e07c464c4089978607c45d74063975e018c5e2407d80fa32d2041c5f51f2a2efa00ec00d05ca04f401382e7003901de03e8cbc80cb00e4056401d803a01942d080b917c1019605f80b1012100760368ebd030e03d47ca801c80c303d4073800f16f1017600c806080771a5c5f7401b9c3e1a5c682400d803e00342d5802700fe36fc02c8db719c6006c10c8ac0801b00ec02c8065001a36d401f805d1b89003600f80590936003403f8083003600fc1a58096801b007c02c83ad1dbe00fc17d800d003615742068621198633ac0498ce8801b30240068b9a80cb00ec03b80648107013c66e4065803e370c6e3808d046a282c605831900c901de01d801f00b201dc041801b046a282c18c869719ce01945f4408380b233740278d9a80ef36f434b8cea80bb337c04a8d9c8077007c013c05905c20222009c01300750086170824c8007032c01040018002000a00fc01f18e2015c342801f004e31dc637800913323202013c01f004e31cc6378c71128e01646284027803e31bc008801f18de009c63a805d007e320463883bf0106081422880ab17ad017600f8c7f190631c400f803d0c4a16c2013c01f18de05c463e806b0ce23a0c62f401f80fa007c6c48171004e364200fc05d00ee007c03e80ef1b0d007e02e801f00ef01f46c5401f80fa007c3648c02803f006c03480571dae180400f807680bb002401a805d1b0a365402b8685153e335c04f800a812f0c4c1908344812b0f143988a9e81273bac1df83370329007e449832905a60e2400f405f8196017c6ce401f86ea0eac206801e8027004c0078b6880f7061c03d4091830a310a047c0c31c11023600d8db480a700c4029408986920b9c09e809880ef01dc6c740878af202f2042c4fd0ad2031a00dc00b013a002c00d80851b6203dc6e040858016021407b8d9d0e5e0af46c540858036002c04d8cdb1b320af46c3400d806201dc00680d281070efc194808480ef00c43a140758062020a00dc0750036021c03b81650fb20cac17d8d8b18062e5c018800d0e660efc01f8d9480ef006c04480871b1a006c6c783ad05a63b7c18c8077180502261948164810f068400d83ad05a60ca476f8057014e180401b81d702ed006e00d80759b2202346d1401b80ea364c044801b1b2e1e0410f8d8b0b36365200dc03d0e6e16642bd85bd00b2365466b801b0d2e362a03ac08700e90236027805919c902262d58d8e810f0af40d080a7001600dc34e408585a60e2405a82d880ff366c03f800b0d2e1a9203fc0cb1b3901f603586711df501d606a8d3a80e3356407b8d5c80a706140bd404b8096014a032c18900f9014e0668998809b21a4676404b840a013201cc0010071011601a80a880831a4c038403b973a0034605403982ba000a014c00f0a41008e0008022804b0efc1e08d16804701040754019833e006200ec5a101722d8200cc0f9003900560ad803a80230e5401180191a82008c00c80250052004400a800b0072370413780c500c6371201cc97b0e5d004600a8025008a008c00c82f71b5a350400c8023002a009402282ff173a00dc47380111b69005600c80231a82008c00c8c0b002a2e7400680390051005600c80231a820064011804b004a00a4605803111ce36d400a8dad001616ac0318dc5018a0a543974015802a021a025c01900463504011801900960bec6d6404b8052008c00c8c0b002a00e604a80388053008c00c80291a8100960128023003231dc1578039843e3712012c023003200946a040238072008c00c800b009e1c6201cc0390046014c210850705720c5c57689f700ca356402580da80cb356c19b83190bd1014e01180191ab900e61ca80230032319c00c80230072357401a8053002e014403285030cce0b246be4053827a35aa01cc02300320e54633808d17f900ae0ad800f0006018200cc039003200ac0298d3f01de34f4195901f062a0cdc02c840d0e3e330a029c019005600e404280ef1a7900ae01c813d003200e4029807501de011402c802b01a22e4c0ad80eb1ade09bc6b68187000602ba015ccc90782023c2ef83370696))) (q (q (ReplayFast.packedGroup 4 0x15c3428999126e337c0048ce8800b03dc67f8ced002234640358069007a10547828ed7000a004c2bf857d1a2a13f4043401f97463c646ec401d9bae03dc6e9401b8002375200bc0450007000c00e8c868007008c64480171916007c64a869718a600f476a806918c228441c482971dbe0b4c5ec8003064e075400d86ec803f0074643821f003e008c644401f85aa007a011c2e7027a2f6403a8b72803f324c64480170b36322a00ec01701de322a00bc017003d006e06f8b72802f01442808c8500b6324200acded01163542001c00318c200b45fb4003805e0a9a000c01501de006c00a80170002032c0b88e21014a3064005800300f2400c64d401b801a017a000c01501de00040658e108003005403f800100ae005c162808100e2002a000c01500fe000400e89348003005403f80230056015c0348017126a020401c800102ae357c5c886bb08120bf40fd801a8047005403f8057002e01bc0408bf8803b00d401b8c6280371aac16b8337062d005600a801f001a017464b4015802a003400d80371ab1006e037808f182a09bc05d8e0a802b00346cc4007800e1b14508841507120102009c02506ed003e07b8718801b004406585ab001e00fc00e800d00ca004c1d68edf00b200a40378c4280270054006803f001e0074005809b00a6) (ReplayFast.packedGroup 3 0x2400982e50d2e006a009c00906de000400e400f801203dc0098d990012003c0008dd50b5604f40b88ddb181e37740c48027002d004e00080111baa00241b78001003a12240368ebd0b56376c173801e80230024007c6970009002604e80110012003c02488668023362c007c009001b013c00240098002375a002c09b0009001e3088020800b001c66b8007000a16ac67a808b11b1001e0068005800e00146644007801e0016002800701ee00240238974800f001468788e719fe33b40088d1919b6016c68a80cb1a22315c019804b1a2e13f400c80068013032c6814005800a015c0268080800b0014391800511be)) (q (ReplayFast.packedGroup 1 0x45c0d8812712c1001e003800f801e00340088d890b560052007c00d0022002407b8de2800300040218004801b0034000c0010026003c6ec4013800a) (ReplayFast.packedGroup 0 0x2c003800d001203dc6a7800f000237a400280b702e2087c47380550006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25434 : (runProg 6 (evenMask 217) (s25434,get4 s25434 0) p25434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h50 h51 h53 h57 h66 h67 h69 h74 h77 h82 h83 h85 h89 h100 h101 h111 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s25434 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4310,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1372,(R Z5752 u29 29),Z1372,Z1372⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z6944 u77 77),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3328,(R Z7628 u83 83),Z3328,Z3328⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z4542 u29 29),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1603 96),Z6274,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R Z7093 u82 82),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3559,Z7851,Z3559,Z3559⟩⟩,⟨⟨Z680,Z4923,Z680,Z680⟩,⟨(R u100 Z1865 100),Z6541,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2927 113),(R Z7344 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3817⟩,⟨⟨(R u21 Z1096 21),(R Z5267 u29 29),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2131 u97 97),(R Z6766 u83 83),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3132,(R Z7482 u77 77),Z3132,Z3132⟩,Z4030⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4366,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R u32 Z1425 32),(R Z5978 u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u101 Z2338 101),(R Z6990 u89 89),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3393,(R Z7714 u89 89),Z3393,Z3393⟩⟩,⟨⟨(R u74 Z489 74),Z4647,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1644 96),(R Z6326 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2750,(R Z7126 u89 89),Z2750,Z2750⟩,Z3639⟩,⟨⟨Z749,(R Z5007 u29 29),Z749,Z749⟩,⟨(R u101 Z1951 101),Z6600,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2991,Z7367,Z2991,Z2991⟩,Z3852⟩,⟨⟨(R u21 Z1161 21),(R Z5459 u29 29),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u74 Z2171 74),(R Z6804 u82 82),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3176,(R (R Z7517 u82 82) u89 89),Z3176,Z3176⟩,Z4091⟩⟩,⟨⟨⟨Z261,Z4410,Z261,Z261⟩,⟨(R (R Z1514 u85 85) u89 89),Z6074,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2378 112),Z7020,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3451,Z7738,Z3451,Z3451⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4702,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6380 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2797,Z7161,Z2797,Z2797⟩,Z3703⟩,⟨⟨Z897,(R Z5140 u29 29),Z897,Z897⟩,⟨(R u101 Z2006 101),Z6670,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z3029,(R (R Z7404 u77 77) u82 82),Z3029,Z3029⟩,Z3875⟩,⟨⟨(R u32 Z1210 32),Z5597,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2204,Z6852,Z2204,Z2204⟩,⟨Z3233,(R Z7548 u82 82),Z3233,Z3233⟩,Z4166⟩⟩,⟨⟨⟨Z300,Z4506,Z300,Z300⟩,⟨(R u96 Z1556 96),Z6144,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R (R Z7069 u77 77) u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,Z7776,Z3500,Z3500⟩⟩,⟨⟨(R u74 Z595 74),Z4775,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u100 Z1845 100),(R Z6446 u83 83),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2864,(R Z7314 u82 82),Z2864,Z2864⟩,Z3759⟩,⟨⟨Z1005,(R Z5224 u29 29),Z1005,Z1005⟩,⟨(R u112 Z2065 112),Z6713,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3075,(R (R Z7439 u77 77) u89 89),Z3075,Z3075⟩,Z3951⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z5707,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨(R Z2236 u111 111),Z6896,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7587 u83 83) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4326 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1380,Z5814,Z1380,Z1380⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z6950 u82 82),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3337,(R Z7692 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z377,(R Z4550 u29 29),Z377,Z377⟩,⟨(R u96 Z1607 96),Z6284,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2628,(R Z7098 u83 83),Z2628,Z2628⟩,Z3569⟩,⟨⟨(R Z697 u10 10),Z4940,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u100 Z1869 100),Z6550,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2946,(R Z7350 u89 89),Z2946,Z2946⟩,Z3823⟩,⟨⟨(R u21 Z1105 21),Z5302,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2136,Z6774,Z2136,Z2136⟩,⟨Z3143,(R (R Z7492 u82 82) u83 83),Z3143,Z3143⟩,Z4039⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4378 u29 29),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u32 Z1432 32),Z6020,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2350 48),Z6995,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,(R Z7719 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u74 Z498 74),Z4666,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1648 96),(R Z6336 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7131,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3645⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z5046,(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨(R u101 Z1956 101),Z6638,(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨(R Z2997 u114 114),Z7381,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3861⟩,⟨⟨Z1184,Z5480,Z1184,Z1184⟩,⟨Z2179,(R Z6814 u83 83),Z2179,Z2179⟩,⟨Z3182,(R (R Z7521 u82 82) u89 89),Z3182,Z3182⟩,Z4110⟩⟩,⟨⟨⟨Z267,Z4422,Z267,Z267⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6094,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2389 112),Z7029,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,Z7749,Z3456,Z3456⟩⟩,⟨⟨Z557,Z4718,Z557,Z557⟩,⟨(R (R Z1733 u36 36) u50 50),(R Z6390 u82 82),(R (R Z1733 u36 36) u50 50),(R (R Z1733 u36 36) u50 50)⟩,⟨Z2821,(R Z7297 u77 77),Z2821,Z2821⟩,Z3708⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z5144 u29 29),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u101 Z2016 101),Z6682,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3037,(R (R Z7409 u77 77) u82 82),Z3037,Z3037⟩,Z3879⟩,⟨⟨(R u32 Z1219 32),Z5647,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2212,Z6864,Z2212,Z2212⟩,⟨Z3248,(R Z7553 u82 82),Z3248,Z3248⟩,Z4187⟩⟩,⟨⟨⟨Z320,(R Z4518 u29 29),Z320,Z320⟩,⟨(R u96 Z1560 96),Z6158,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2465 48),(R Z7078 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3506,Z7780,Z3506,Z3506⟩⟩,⟨⟨(R u74 Z606 74),Z4814,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u100 Z1850 100),(R Z6498 u89 89),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2869,(R Z7318 u82 82),Z2869,Z2869⟩,Z3763⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5250,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z6724,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3081,(R Z7444 u77 77),Z3081,Z3081⟩,Z3983⟩,⟨⟨Z1307,(R Z5731 u29 29),Z1307,Z1307⟩,⟨(R Z2241 u111 111),(R Z6918 u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7595 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4339,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1409 u89 89),Z5869,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2305,(R Z6966 u83 83),Z2305,Z2305⟩,⟨Z3372,(R Z7698 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z389,Z4615,Z389,Z389⟩,⟨(R u32 Z1629 32),Z6290,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u100 Z2671 100),(R Z7104 u83 83),(R u100 Z2671 100),(R u100 Z2671 100)⟩,Z3616⟩,⟨⟨Z735,Z4973,Z735,Z735⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6566,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2965,Z7355,Z2965,Z2965⟩,Z3828⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5389,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2158 u10 10),(R (R Z6782 u77 77) u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3155 u117 117),(R (R Z7497 u82 82) u83 83),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4055⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4391,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1446 96),Z6038,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2360 48),Z7002,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3433,(R Z7726 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4682,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1652 96),(R (R Z6350 u82 82) u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2780,Z7136,Z2780,Z2780⟩,Z3675⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5064,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u101 Z1960 101),Z6648,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z3006,Z7390,Z3006,Z3006⟩,Z3866⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5524,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2189,(R Z6832 u89 89),Z2189,Z2189⟩,⟨Z3201,(R Z7527 u82 82),Z3201,Z3201⟩,Z4131⟩⟩,⟨⟨⟨Z288,(R Z4470 u29 29),Z288,Z288⟩,⟨(R u32 Z1532 32),(R Z6114 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2403 48),(R Z7054 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3463,Z7753,Z3463,Z3463⟩⟩,⟨⟨(R Z563 u67 67),Z4730,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u100 Z1749 100),(R Z6398 u82 82),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7304 u77 77),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3719⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5178,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2038 48),Z6692,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3047 u115 115),(R (R Z7414 u77 77) u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3883⟩,⟨⟨(R u96 Z1235 96),Z5679,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2219,Z6869,Z2219,Z2219⟩,⟨(R Z3258 u111 111),(R Z7565 u82 82),(R Z3258 u111 111),(R Z3258 u111 111)⟩,Z4199⟩⟩,⟨⟨⟨Z334,(R Z4526 u29 29),Z334,Z334⟩,⟨(R u32 Z1579 32),(R Z6238 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2478 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3521,Z7819,Z3521,Z3521⟩⟩,⟨⟨Z627,(R Z4852 u29 29),Z627,Z627⟩,⟨(R u100 Z1854 100),(R Z6516 u89 89),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2882,(R Z7325 u83 83),Z2882,Z2882⟩,Z3769⟩,⟨⟨(R Z1041 u82 82),(R Z5259 u29 29),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2084,Z6730,Z2084,Z2084⟩,⟨Z3101,(R Z7451 u77 77),Z3101,Z3101⟩,Z3995⟩,⟨⟨Z1316,(R Z5744 u29 29),Z1316,Z1316⟩,⟨(R u48 Z2249 48),Z6929,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3320,(R Z7603 u83 83),Z3320,Z3320⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨Z141,Z4355,Z141,Z141⟩,⟨(R u32 Z1414 32),Z5951,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2319 u37 37),(R Z6985 u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3384,(R Z7703 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z405,Z4634,Z405,Z405⟩,⟨(R u32 Z1636 32),(R Z6310 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7119 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3620⟩,⟨⟨Z739,Z5001,Z739,Z739⟩,⟨Z1924,Z6582,Z1924,Z1924⟩,⟨Z2982,Z7361,Z2982,Z2982⟩,Z3832⟩,⟨⟨Z1148,Z5441,Z1148,Z1148⟩,⟨(R u74 Z2166 74),(R (R Z6795 u82 82) u89 89),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3163,(R (R Z7512 u82 82) u89 89),Z3163,Z3163⟩,Z4074⟩⟩,⟨⟨⟨Z247,Z4402,Z247,Z247⟩,⟨(R u96 Z1456 96),(R Z6050 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2364 48),Z7016,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3439,Z7734,Z3439,Z3439⟩⟩,⟨⟨Z518,Z4694,Z518,Z518⟩,⟨(R u96 Z1656 96),(R Z6362 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7154,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3686⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5116 u29 29),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1996,Z6658,Z1996,Z1996⟩,⟨(R (R Z3023 u51 51) u57 57),Z7397,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3871⟩,⟨⟨Z1201,(R Z5538 u29 29),Z1201,Z1201⟩,⟨Z2199,Z6841,Z2199,Z2199⟩,⟨Z3210,(R Z7536 u82 82),Z3210,Z3210⟩,(R Z4146 u29 29)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4490,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),Z6130,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),Z7065,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3491,Z7762,Z3491,Z3491⟩⟩,⟨⟨(R Z588 u10 10),(R Z4757 u29 29),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),(R Z6422 u83 83),(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2840,(R (R Z7309 u82 82) u89 89),Z2840,Z2840⟩,Z3733⟩,⟨⟨Z990,(R Z5211 u29 29),Z990,Z990⟩,⟨(R u48 Z2050 48),Z6700,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,(R (R Z7434 u77 77) u89 89),Z3052,Z3052⟩,Z3915⟩,⟨⟨(R u96 Z1242 96),Z5695,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2229,(R Z6888 u83 83),Z2229,Z2229⟩,⟨Z3264,(R (R Z7582 u83 83) u89 89),Z3264,Z3264⟩,(R Z4210 u29 29)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z4534 u29 29),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1599 96),Z6258,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2482 112),(R Z7089 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3542,Z7830,Z3542,Z3542⟩⟩,⟨⟨(R (R Z643 u9 9) u29 29),(R Z4858 u29 29),(R (R Z643 u9 9) u29 29),(R (R Z643 u9 9) u29 29)⟩,⟨(R u100 Z1859 100),(R Z6528 u89 89),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2891,(R Z7329 u83 83),Z2891,Z2891⟩,Z3794⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z5263 u29 29),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2110,Z6741,Z2110,Z2110⟩,⟨Z3108,(R Z7469 u77 77),Z3108,Z3108⟩,Z4014⟩,⟨⟨Z1360,(R Z5748 u29 29),Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R (R Z6935 u77 77) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3324,(R Z7616 u83 83),Z3324,Z3324⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4314,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1374,Z5801,Z1374,Z1374⟩,⟨(R u112 Z2280 112),(R (R Z6946 u82 82) u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3331,(R Z7630 u83 83),Z3331,Z3331⟩⟩,⟨⟨Z353,(R Z4543 u29 29),Z353,Z353⟩,⟨(R u96 Z1604 96),Z6278,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z7094 u82 82),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3560⟩,⟨⟨(R Z693 u10 10),(R Z4926 u29 29),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u100 Z1866 100),Z6542,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2930 113),(R Z7346 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3818⟩,⟨⟨(R u21 Z1100 21),Z5279,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2133 u97 97),(R Z6768 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3134,(R Z7484 u77 77),Z3134,Z3134⟩,Z4031⟩⟩,⟨⟨⟨Z184,Z4367,Z184,Z184⟩,⟨(R u32 Z1426 32),(R Z5986 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z6991 u89 89),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3394,(R Z7716 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u74 Z492 74),Z4650,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1645 96),(R Z6330 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2754,(R Z7127 u89 89),Z2754,Z2754⟩,Z3641⟩,⟨⟨Z767,(R Z5010 u29 29),Z767,Z767⟩,⟨(R u101 Z1953 101),Z6632,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨(R Z2993 u114 114),Z7368,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3854⟩,⟨⟨(R u21 Z1164 21),(R Z5462 u29 29),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u74 Z2172 74),(R (R Z6807 u83 83) u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3179,(R (R Z7518 u82 82) u89 89),Z3179,Z3179⟩,Z4094⟩⟩,⟨⟨⟨Z262,Z4415,Z262,Z262⟩,⟨(R (R Z1515 u77 77) u89 89),Z6076,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2385 112),Z7022,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3452,Z7739,Z3452,Z3452⟩⟩,⟨⟨Z544,Z4707,Z544,Z544⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6382 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2807,(R (R Z7293 u77 77) u82 82),Z2807,Z2807⟩,Z3704⟩,⟨⟨Z900,(R Z5141 u29 29),Z900,Z900⟩,⟨(R u101 Z2007 101),Z6672,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3031,(R (R Z7406 u77 77) u82 82),Z3031,Z3031⟩,Z3876⟩,⟨⟨(R u32 Z1212 32),(R Z5603 u29 29),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2205,Z6853,Z2205,Z2205⟩,⟨Z3234,(R Z7549 u82 82),Z3234,Z3234⟩,Z4167⟩⟩,⟨⟨⟨Z308,Z4507,Z308,Z308⟩,⟨(R u96 Z1557 96),Z6150,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2458 48),(R (R Z7071 u77 77) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3501,Z7777,Z3501,Z3501⟩⟩,⟨⟨Z600,Z4778,Z600,Z600⟩,⟨(R u100 Z1846 100),(R Z6448 u83 83),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2865,(R Z7315 u82 82),Z2865,Z2865⟩,Z3760⟩,⟨⟨Z1008,Z5229,Z1008,Z1008⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z6717 u82 82),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3077,(R (R Z7440 u77 77) u89 89),Z3077,Z3077⟩,Z3974⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z5720 u29 29),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2237 u111 111),Z6897,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7588 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z4327 u29 29),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z1396,Z5815,Z1396,Z1396⟩,⟨(R u112 Z2287 112),(R Z6952 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3339,(R Z7693 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z378,(R Z4551 u29 29),Z378,Z378⟩,⟨(R u96 Z1608 96),Z6285,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2646,(R Z7100 u83 83),Z2646,Z2646⟩,Z3613⟩,⟨⟨(R u74 Z715 74),Z4946,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u100 Z1870 100),Z6552,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2958,(R Z7351 u89 89),Z2958,Z2958⟩,Z3824⟩,⟨⟨Z1114,Z5357,Z1114,Z1114⟩,⟨Z2138,Z6776,Z2138,Z2138⟩,⟨Z3147,(R (R Z7494 u82 82) u83 83),Z3147,Z3147⟩,Z4043⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4379 u29 29),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1440 96),Z6026,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2351 48),Z6996,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3424,(R Z7721 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R u74 Z501 74),Z4674,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1649 96),(R Z6338 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2774,Z7133,Z2774,Z2774⟩,Z3649⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z5058,(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨(R u101 Z1957 101),Z6640,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R Z2998 u114 114),Z7383,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3862⟩,⟨⟨Z1194,Z5496,Z1194,Z1194⟩,⟨(R u74 Z2180 74),(R Z6816 u83 83),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3184,(R Z7522 u82 82),Z3184,Z3184⟩,Z4122⟩⟩,⟨⟨⟨Z270,(R Z4426 u29 29),Z270,Z270⟩,⟨Z1519,Z6100,Z1519,Z1519⟩,⟨(R u112 Z2390 112),Z7034,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3458,Z7750,Z3458,Z3458⟩⟩,⟨⟨(R Z559 u67 67),Z4719,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z6392 u82 82),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2822,(R Z7298 u77 77),Z2822,Z2822⟩,Z3710⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z5145 u29 29),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u101 Z2019 101),Z6684,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z3038,(R (R Z7410 u77 77) u82 82),Z3038,Z3038⟩,Z3880⟩,⟨⟨(R u32 Z1221 32),(R Z5658 u29 29),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2214,Z6865,Z2214,Z2214⟩,⟨Z3250,(R Z7559 u82 82),Z3250,Z3250⟩,Z4190⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z4519 u29 29),(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1561 96),Z6162,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2466 48),(R Z7079 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3510,Z7782,Z3510,Z3510⟩⟩,⟨⟨Z616,(R Z4827 u29 29),Z616,Z616⟩,⟨(R u100 Z1851 100),(R Z6506 u89 89),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2870,(R Z7319 u82 82),Z2870,Z2870⟩,Z3764⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z5254,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6725,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3086,(R Z7446 u77 77),Z3086,Z3086⟩,Z3990⟩,⟨⟨Z1309,(R Z5733 u29 29),Z1309,Z1309⟩,⟨Z2242,(R Z6921 u89 89),Z2242,Z2242⟩,⟨Z3317,(R Z7598 u83 83),Z3317,Z3317⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4342,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z5895 u77 77),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2311,(R Z6969 u83 83),Z2311,Z2311⟩,⟨Z3375,(R Z7700 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z401,Z4619,Z401,Z401⟩,⟨(R u32 Z1631 32),(R (R Z6294 u77 77) u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2672,(R Z7105 u83 83),Z2672,Z2672⟩,Z3617⟩,⟨⟨Z736,Z4996,Z736,Z736⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6568,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7358,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3829⟩,⟨⟨(R Z1145 u85 85),Z5434,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2159 u10 10),(R Z6783 u77 77),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3156 u117 117),(R (R Z7498 u82 82) u83 83),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4395,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1450 96),(R Z6042 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2361 48),Z7003,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,(R Z7728 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4686,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1653 96),(R (R Z6352 u82 82) u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2781 u114 114) u117 117),Z7138,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3679⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5077 u29 29),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1969,Z6650,Z1969,Z1969⟩,⟨Z3009,Z7392,Z3009,Z3009⟩,Z3868⟩,⟨⟨(R Z1198 u85 85),Z5526,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2191,(R Z6837 u89 89),Z2191,Z2191⟩,⟨Z3205,(R Z7529 u82 82),Z3205,Z3205⟩,Z4134⟩⟩,⟨⟨⟨Z289,(R Z4471 u29 29),Z289,Z289⟩,⟨(R u32 Z1533 32),(R Z6116 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),(R Z7055 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3465,Z7758,Z3465,Z3465⟩⟩,⟨⟨(R Z564 u67 67),Z4731,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6400 u82 82),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7305 u77 77),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3721⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5197 u29 29),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2039 48),Z6694,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3049 u115 115),(R (R Z7416 u77 77) u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3884⟩,⟨⟨(R u96 Z1236 96),Z5686,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2223,Z6870,Z2223,Z2223⟩,⟨(R Z3260 u111 111),(R (R Z7578 u83 83) u89 89),(R Z3260 u111 111),(R Z3260 u111 111)⟩,Z4202⟩⟩,⟨⟨⟨Z335,(R Z4527 u29 29),Z335,Z335⟩,⟨(R u32 Z1580 32),(R Z6242 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2479 112),(R Z7085 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3522,Z7823,Z3522,Z3522⟩⟩,⟨⟨Z633,(R Z4854 u29 29),Z633,Z633⟩,⟨(R u100 Z1856 100),(R Z6518 u89 89),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2885,(R Z7326 u83 83),Z2885,Z2885⟩,Z3771⟩,⟨⟨(R u21 Z1045 21),(R Z5260 u29 29),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6735 u83 83),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3103,(R Z7452 u77 77),Z3103,Z3103⟩,Z4002⟩,⟨⟨(R Z1333 u10 10),(R Z5745 u29 29),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2254 48),Z6930,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3321,(R Z7604 u83 83),Z3321,Z3321⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨Z152,Z4358,Z152,Z152⟩,⟨(R u32 Z1419 32),Z5954,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u101 Z2326 101),(R Z6986 u89 89),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3385,(R Z7704 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4635,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1638 32),(R Z6314 u77 77),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2734,(R Z7121 u89 89),Z2734,Z2734⟩,Z3632⟩,⟨⟨Z740,(R Z5003 u29 29),Z740,Z740⟩,⟨Z1943,Z6584,Z1943,Z1943⟩,⟨Z2984,Z7363,Z2984,Z2984⟩,Z3842⟩,⟨⟨(R u21 Z1149 21),Z5448,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2167,(R Z6797 u82 82),Z2167,Z2167⟩,⟨Z3165,(R (R Z7513 u82 82) u89 89),Z3165,Z3165⟩,(R Z4078 u29 29)⟩⟩,⟨⟨⟨Z249,Z4403,Z249,Z249⟩,⟨(R u96 Z1457 96),(R Z6058 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2375 112),Z7017,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3445,Z7735,Z3445,Z3445⟩⟩,⟨⟨Z519,Z4695,Z519,Z519⟩,⟨(R u96 Z1657 96),(R Z6368 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2787,Z7156,Z2787,Z2787⟩,Z3697⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5127 u29 29),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2002,Z6664,Z2002,Z2002⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7400 u77 77) u82 82) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3872⟩,⟨⟨(R u32 Z1203 32),(R Z5539 u29 29),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2200,Z6842,Z2200,Z2200⟩,⟨Z3211,(R Z7537 u82 82),Z3211,Z3211⟩,(R Z4147 u29 29)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4494,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1547 96),Z6134,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),Z7066,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3495,Z7764,Z3495,Z3495⟩⟩,⟨⟨Z590,Z4769,Z590,Z590⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6426 u83 83),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2841,(R Z7310 u82 82),Z2841,Z2841⟩,Z3735⟩,⟨⟨Z992,Z5213,Z992,Z992⟩,⟨(R u112 Z2058 112),Z6704,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3054,(R (R Z7435 u77 77) u89 89),Z3054,Z3054⟩,Z3919⟩,⟨⟨(R u96 Z1244 96),Z5697,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2230,(R Z6890 u89 89),Z2230,Z2230⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7583 u83 83) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,(R Z4211 u29 29)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z4535 u29 29),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1600 96),Z6266,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2483 112),(R Z7090 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3553,Z7834,Z3553,Z3553⟩⟩,⟨⟨(R (R Z644 u9 9) u29 29),Z4889,(R (R Z644 u9 9) u29 29),(R (R Z644 u9 9) u29 29)⟩,⟨(R u100 Z1860 100),(R Z6532 u89 89),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2892,(R Z7330 u83 83),Z2892,Z2892⟩,Z3799⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R Z5264 u29 29),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53)⟩,⟨Z2115,Z6742,Z2115,Z2115⟩,⟨(R (R (R Z3127 u29 29) u53 53) u57 57),(R Z7470 u77 77),(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z3127 u29 29) u53 53) u57 57)⟩,Z4015⟩,⟨⟨Z1362,(R Z5749 u29 29),Z1362,Z1362⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z6937 u77 77),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3325,(R Z7619 u83 83),Z3325,Z3325⟩,(R Z4270 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4315,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1375,Z5811,Z1375,Z1375⟩,⟨(R u112 Z2281 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3333,(R Z7688 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z354,(R Z4546 u29 29),Z354,Z354⟩,⟨(R u96 Z1605 96),Z6281,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2519 113),(R (R Z7096 u83 83) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3561⟩,⟨⟨(R Z694 u10 10),Z4929,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u100 Z1867 100),Z6543,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2933 113),(R Z7348 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3820⟩,⟨⟨(R u21 Z1101 21),Z5286,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2134 u97 97),Z6772,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3135,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3135,Z3135⟩,Z4035⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4370,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u32 Z1430 32),(R Z5988 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2348,Z6992,Z2348,Z2348⟩,⟨Z3395,(R Z7717 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u74 Z495 74),Z4662,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1646 96),(R Z6332 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7128,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3642⟩,⟨⟨(R Z771 u77 77),(R Z5011 u29 29),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u101 Z1954 101),Z6634,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R Z2994 u114 114),Z7369,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3859⟩,⟨⟨Z1167,(R Z5463 u29 29),Z1167,Z1167⟩,⟨Z2176,(R Z6811 u83 83),Z2176,Z2176⟩,⟨Z3180,(R (R Z7519 u82 82) u89 89),Z3180,Z3180⟩,Z4098⟩⟩,⟨⟨⟨Z263,Z4418,Z263,Z263⟩,⟨(R (R Z1516 u77 77) u85 85),Z6084,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2386 112),Z7025,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3454,Z7740,Z3454,Z3454⟩⟩,⟨⟨Z545,Z4711,Z545,Z545⟩,⟨Z1712,(R Z6384 u82 82),Z1712,Z1712⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7294 u77 77) u83 83),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3706⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z5142 u29 29),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2013,Z6676,Z2013,Z2013⟩,⟨Z3032,(R (R Z7407 u77 77) u82 82),Z3032,Z3032⟩,Z3877⟩,⟨⟨(R u32 Z1215 32),(R Z5607 u29 29),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2209,Z6854,Z2209,Z2209⟩,⟨Z3235,(R Z7550 u82 82),Z3235,Z3235⟩,Z4170⟩⟩,⟨⟨⟨Z309,Z4510,Z309,Z309⟩,⟨(R u96 Z1558 96),Z6152,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2461 48),(R Z7072 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,Z7778,Z3503,Z3503⟩⟩,⟨⟨Z601,Z4799,Z601,Z601⟩,⟨(R u100 Z1847 100),(R Z6494 u89 89),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2866,(R Z7316 u82 82),Z2866,Z2866⟩,Z3761⟩,⟨⟨Z1015,(R Z5236 u29 29),Z1015,Z1015⟩,⟨(R u112 Z2070 112),(R Z6720 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3078,(R (R Z7442 u77 77) u89 89),Z3078,Z3078⟩,Z3978⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R Z5727 u29 29),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R Z2238 u111 111),Z6899,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7590 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4334,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5816,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2295,(R Z6957 u82 82),Z2295,Z2295⟩,⟨Z3351,(R Z7695 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z379,Z4598,Z379,Z379⟩,⟨(R u32 Z1627 32),Z6286,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),(R Z7101 u83 83),(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,Z3614⟩,⟨⟨(R Z721 u77 77),(R Z4955 u29 29),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u101 Z1899 101),Z6558,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2959,(R Z7352 u89 89),Z2959,Z2959⟩,Z3825⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5362,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2141,Z6777,Z2141,Z2141⟩,⟨(R Z3152 u117 117),(R (R Z7495 u82 82) u83 83),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4047⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4387,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1444 96),Z6028,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2352 48),Z6997,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3427,(R Z7722 u89 89),Z3427,Z3427⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4675,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1650 96),(R Z6344 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2775,Z7134,Z2775,Z2775⟩,Z3651⟩,⟨⟨Z777,Z5059,Z777,Z777⟩,⟨(R u101 Z1958 101),Z6644,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z2999,Z7385,Z2999,Z2999⟩,Z3863⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5498,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u74 Z2182 74),(R Z6829 u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3189,(R Z7524 u82 82),Z3189,Z3189⟩,Z4123⟩⟩,⟨⟨⟨Z272,Z4446,Z272,Z272⟩,⟨(R u32 Z1530 32),Z6106,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2399,Z7035,Z2399,Z2399⟩,⟨Z3460,Z7751,Z3460,Z3460⟩⟩,⟨⟨(R Z560 u67 67),Z4723,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z6394 u82 82),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨Z2823,(R Z7300 u77 77),Z2823,Z2823⟩,Z3716⟩,⟨⟨Z941,(R Z5146 u29 29),Z941,Z941⟩,⟨(R Z2028 u111 111),Z6686,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3044,(R (R (R Z7412 u77 77) u83 83) u89 89),Z3044,Z3044⟩,Z3881⟩,⟨⟨(R u96 Z1229 96),(R Z5661 u29 29),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2217,Z6866,Z2217,Z2217⟩,⟨Z3252,(R Z7560 u82 82),Z3252,Z3252⟩,Z4194⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z4522 u29 29),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1572,Z6164,Z1572,Z1572⟩,⟨(R u48 Z2471 48),(R Z7080 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3517,Z7792,Z3517,Z3517⟩⟩,⟨⟨Z620,Z4848,Z620,Z620⟩,⟨(R u100 Z1852 100),(R Z6508 u89 89),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2876,(R Z7322 u83 83),Z2876,Z2876⟩,Z3765⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z5255,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u112 Z2076 112),Z6728,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3092,(R Z7448 u77 77),Z3092,Z3092⟩,Z3991⟩,⟨⟨Z1312,(R Z5738 u29 29),Z1312,Z1312⟩,⟨(R u48 Z2243 48),Z6922,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3318,(R Z7600 u83 83),Z3318,Z3318⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4346,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5934,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2314,(R Z6982 u89 89),Z2314,Z2314⟩,⟨Z3378,(R Z7701 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z403,Z4627,Z403,Z403⟩,⟨(R u32 Z1632 32),(R (R Z6298 u77 77) u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u100 Z2673 100),(R Z7106 u83 83),(R u100 Z2673 100),(R u100 Z2673 100)⟩,Z3618⟩,⟨⟨Z737,Z4998,Z737,Z737⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6574,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2978,Z7359,Z2978,Z2978⟩,Z3830⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5439,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z2162 u10 10),(R Z6786 u77 77),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3157 u117 117),(R (R Z7499 u82 82) u83 83),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4066⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4398,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1451 96),(R Z6046 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2362 48),Z7004,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3436,(R Z7729 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4687,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1654 96),(R (R Z6358 u82 82) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7140,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5091 u29 29),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1976,Z6652,Z1976,Z1976⟩,⟨Z3018,Z7393,Z3018,Z3018⟩,Z3869⟩,⟨⟨(R Z1199 u83 83),(R Z5534 u29 29),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2197,(R Z6838 u89 89),Z2197,Z2197⟩,⟨Z3207,(R Z7532 u82 82),Z3207,Z3207⟩,Z4135⟩⟩,⟨⟨⟨Z293,Z4478,Z293,Z293⟩,⟨(R u32 Z1534 32),(R Z6118 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),(R Z7057 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3467,Z7759,Z3467,Z3467⟩⟩,⟨⟨Z565,(R Z4740 u29 29),Z565,Z565⟩,⟨Z1765,(R (R Z6406 u83 83) u89 89),Z1765,Z1765⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7306 u77 77),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3722⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5202,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2044 48),Z6696,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3050 u115 115),(R (R Z7420 u77 77) u83 83),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3885⟩,⟨⟨(R u96 Z1238 96),Z5692,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2224,Z6874,Z2224,Z2224⟩,⟨(R Z3261 u111 111),(R (R Z7579 u83 83) u89 89),(R Z3261 u111 111),(R Z3261 u111 111)⟩,Z4203⟩⟩,⟨⟨⟨Z336,(R Z4530 u29 29),Z336,Z336⟩,⟨(R u32 Z1581 32),(R Z6250 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2480 112),(R Z7086 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3524,Z7825,Z3524,Z3524⟩⟩,⟨⟨(R (R Z639 u9 9) u29 29),(R Z4855 u29 29),(R (R Z639 u9 9) u29 29),(R (R Z639 u9 9) u29 29)⟩,⟨(R u100 Z1857 100),(R Z6520 u89 89),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2887,(R Z7327 u83 83),Z2887,Z2887⟩,Z3773⟩,⟨⟨(R (R u21 (R Z1063 u17 17) 21) u29 29),(R Z5261 u29 29),(R (R u21 (R Z1063 u17 17) 21) u29 29),(R (R u21 (R Z1063 u17 17) 21) u29 29)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6738,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3104,(R Z7454 u77 77),Z3104,Z3104⟩,(R Z4006 u29 29)⟩,⟨⟨(R u74 Z1352 74),(R Z5746 u29 29),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2255 48),(R (R Z6932 u77 77) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3322,(R Z7613 u83 83),Z3322,Z3322⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨Z158,Z4362,Z158,Z158⟩,⟨(R u32 Z1420 32),Z5966,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2327,(R Z6987 u89 89),Z2327,Z2327⟩,⟨Z3388,(R Z7712 u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4643,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1642 32),(R Z6322 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2748,(R Z7122 u89 89),Z2748,Z2748⟩,Z3635⟩,⟨⟨Z747,(R Z5005 u29 29),Z747,Z747⟩,⟨(R Z1945 u37 37),Z6586,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2985,Z7364,Z2985,Z2985⟩,Z3848⟩,⟨⟨(R u21 Z1151 21),Z5453,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u74 Z2169 74),(R Z6799 u82 82),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3166,(R (R Z7515 u82 82) u89 89),Z3166,Z3166⟩,(R Z4079 u29 29)⟩⟩,⟨⟨⟨Z258,Z4406,Z258,Z258⟩,⟨(R u96 Z1458 96),Z6062,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2376 112),Z7018,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3446,Z7736,Z3446,Z3446⟩⟩,⟨⟨Z522,Z4698,Z522,Z522⟩,⟨(R u96 Z1658 96),(R Z6376 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2795,Z7158,Z2795,Z2795⟩,Z3699⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5137,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z2003 u37 37),Z6666,(R Z2003 u37 37),(R Z2003 u37 37)⟩,⟨Z3026,(R (R Z7401 u77 77) u82 82),Z3026,Z3026⟩,Z3873⟩,⟨⟨(R u32 Z1206 32),(R Z5540 u29 29),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2201,Z6849,Z2201,Z2201⟩,⟨Z3222,(R Z7538 u82 82),Z3222,Z3222⟩,Z4154⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4498,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1548 96),Z6136,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),Z7067,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3496,Z7767,Z3496,Z3496⟩⟩,⟨⟨(R Z591 u10 10),Z4770,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u100 Z1796 100),(R Z6432 u83 83),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2846,(R Z7311 u82 82),Z2846,Z2846⟩,Z3756⟩,⟨⟨Z993,Z5216,Z993,Z993⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6708,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3055,(R (R Z7437 u77 77) u89 89),Z3055,Z3055⟩,Z3927⟩,⟨⟨(R u96 Z1245 96),Z5704,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2231,Z6891,Z2231,Z2231⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7584 u83 83) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4219⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z4538 u29 29),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1601 96),Z6270,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2484 112),(R Z7091 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3555,Z7847,Z3555,Z3555⟩⟩,⟨⟨Z671,(R Z4910 u29 29),Z671,Z671⟩,⟨(R u100 Z1863 100),Z6534,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2921 113),(R Z7331 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3810⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R Z5265 u29 29),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53)⟩,⟨Z2128,Z6743,Z2128,Z2128⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),(R Z7472 u77 77),(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩,Z4026⟩,⟨⟨Z1363,(R Z5750 u29 29),Z1363,Z1363⟩,⟨(R u112 Z2274 112),(R Z6939 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3326,(R Z7623 u83 83),Z3326,Z3326⟩,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z4322,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1376,Z5813,Z1376,Z1376⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6949 u82 82),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3335,(R Z7690 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z372,(R Z4547 u29 29),Z372,Z372⟩,⟨(R u96 Z1606 96),Z6282,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R Z7097 u83 83),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,Z3566⟩,⟨⟨Z695,Z4933,Z695,Z695⟩,⟨(R u100 Z1868 100),Z6544,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2936 113),(R Z7349 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3821⟩,⟨⟨(R u21 Z1102 21),Z5299,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2135 u97 97),Z6773,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3141,(R (R Z7491 u82 82) u83 83),Z3141,Z3141⟩,Z4038⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4374,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u32 Z1431 32),Z6012,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2349 48),Z6994,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,(R Z7718 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u74 Z497 74),Z4663,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1647 96),(R Z6334 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7130,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3644⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z5043,(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨(R u101 Z1955 101),Z6636,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R Z2996 u114 114),Z7377,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3860⟩,⟨⟨Z1173,Z5478,Z1173,Z1173⟩,⟨(R u74 Z2177 74),(R Z6812 u83 83),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3181,(R (R Z7520 u82 82) u89 89),Z3181,Z3181⟩,Z4102⟩⟩,⟨⟨⟨Z264,Z4419,Z264,Z264⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z6090,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2388 112),Z7028,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,Z7748,Z3455,Z3455⟩⟩,⟨⟨Z548,Z4715,Z548,Z548⟩,⟨Z1730,(R Z6388 u82 82),Z1730,Z1730⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7296 u77 77) u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3707⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z5143 u29 29),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u101 Z2015 101),Z6680,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z3035,(R (R Z7408 u77 77) u82 82),Z3035,Z3035⟩,Z3878⟩,⟨⟨(R u32 Z1218 32),Z5624,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2211,Z6863,Z2211,Z2211⟩,⟨Z3236,(R Z7551 u82 82),Z3236,Z3236⟩,Z4179⟩⟩,⟨⟨⟨Z310,Z4511,Z310,Z310⟩,⟨(R u96 Z1559 96),Z6154,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2462 48),(R Z7075 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3505,Z7779,Z3505,Z3505⟩⟩,⟨⟨(R u74 Z605 74),(R Z4802 u29 29),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u100 Z1848 100),(R Z6496 u89 89),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2867,(R Z7317 u82 82),Z2867,Z2867⟩,Z3762⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z5247 u29 29),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u112 Z2071 112),Z6722,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3080,(R (R Z7443 u77 77) u89 89),Z3080,Z3080⟩,Z3979⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R Z5730 u29 29),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R Z2240 u111 111),(R Z6917 u77 77),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7593 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4335,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5847,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2302,(R (R Z6960 u83 83) u89 89),Z2302,Z2302⟩,⟨Z3352,(R Z7696 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z380,Z4607,Z380,Z380⟩,⟨(R u32 Z1628 32),Z6287,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R Z7103 u83 83),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,Z3615⟩,⟨⟨Z724,(R Z4968 u29 29),Z724,Z724⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6560,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2962,Z7353,Z2962,Z2962⟩,Z3827⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5368 u29 29),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2144,(R (R Z6779 u77 77) u82 82),Z2144,Z2144⟩,⟨(R Z3153 u117 117),(R (R Z7496 u82 82) u83 83),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4054⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4390,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1445 96),Z6030,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2359 48),Z6999,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3432,(R Z7725 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4678,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1651 96),(R Z6346 u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2776,Z7135,Z2776,Z2776⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5062 u29 29),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u101 Z1959 101),Z6646,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z3005,Z7386,Z3005,Z3005⟩,Z3864⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5503,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2183,(R Z6830 u89 89),Z2183,Z2183⟩,⟨Z3190,(R Z7526 u82 82),Z3190,Z3190⟩,Z4130⟩⟩,⟨⟨⟨Z287,Z4466,Z287,Z287⟩,⟨(R u32 Z1531 32),(R Z6110 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2402 48),(R Z7053 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3462,Z7752,Z3462,Z3462⟩⟩,⟨⟨(R Z562 u67 67),Z4726,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1737 u50 50),(R Z6396 u82 82),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2833,(R Z7303 u77 77),Z2833,Z2833⟩,Z3718⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z5147 u29 29),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z2030,Z6688,Z2030,Z2030⟩,⟨(R Z3046 u115 115),(R (R Z7413 u77 77) u83 83),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3882⟩,⟨⟨(R u96 Z1232 96),(R Z5662 u29 29),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2218,Z6867,Z2218,Z2218⟩,⟨Z3255,(R Z7562 u82 82),Z3255,Z3255⟩,Z4198⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z4523 u29 29),(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1578 32),Z6166,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2477 112),(R (R Z7082 u82 82) u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3519,Z7818,Z3519,Z3519⟩⟩,⟨⟨Z622,(R Z4850 u29 29),Z622,Z622⟩,⟨(R u100 Z1853 100),(R Z6512 u89 89),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2878,(R Z7323 u83 83),Z2878,Z2878⟩,Z3767⟩,⟨⟨(R Z1040 u83 83),Z5257,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2083,Z6729,Z2083,Z2083⟩,⟨Z3099,(R Z7449 u77 77),Z3099,Z3099⟩,Z3994⟩,⟨⟨Z1314,(R Z5743 u29 29),Z1314,Z1314⟩,⟨(R u48 Z2248 48),Z6927,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3319,(R Z7602 u83 83),Z3319,Z3319⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4354,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1413,Z5943,Z1413,Z1413⟩,⟨(R Z2316 u37 37),(R Z6983 u89 89),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3382,(R Z7702 u89 89),Z3382,Z3382⟩⟩,⟨⟨Z404,Z4631,Z404,Z404⟩,⟨(R u32 Z1633 32),(R (R Z6306 u77 77) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u100 Z2674 100),(R Z7118 u89 89),(R u100 Z2674 100),(R u100 Z2674 100)⟩,Z3619⟩,⟨⟨Z738,Z4999,Z738,Z738⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6576,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2979,Z7360,Z2979,Z2979⟩,Z3831⟩,⟨⟨(R Z1147 u82 82),Z5440,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2164,(R (R Z6793 u82 82) u83 83),Z2164,Z2164⟩,⟨Z3158,(R (R Z7500 u82 82) u83 83),Z3158,Z3158⟩,Z4070⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4399,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1452 96),(R Z6048 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2363 48),Z7006,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3437,(R Z7730 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z512,Z4690,Z512,Z512⟩,⟨(R u96 Z1655 96),(R (R Z6360 u82 82) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7142,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3684⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5104 u29 29),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1977,Z6656,Z1977,Z1977⟩,⟨(R (R Z3020 u51 51) u57 57),Z7395,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3870⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z5537 u29 29),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2198,Z6839,Z2198,Z2198⟩,⟨Z3208,(R Z7534 u82 82),Z3208,Z3208⟩,Z4142⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4486,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1535 32),(R Z6126 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),Z7058,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3488,Z7761,Z3488,Z3488⟩⟩,⟨⟨(R Z586 u10 10),Z4751,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),(R Z6414 u83 83),(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7307 u82 82) u83 83),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3724⟩,⟨⟨Z989,Z5208,Z989,Z989⟩,⟨(R u48 Z2045 48),Z6698,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3051 u115 115),(R (R Z7421 u77 77) u83 83),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3886⟩,⟨⟨(R u96 Z1241 96),Z5694,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2225,(R Z6887 u82 82),Z2225,Z2225⟩,⟨(R Z3262 u111 111),(R (R Z7581 u83 83) u89 89),(R Z3262 u111 111),(R Z3262 u111 111)⟩,Z4206⟩⟩,⟨⟨⟨Z346,(R Z4531 u29 29),Z346,Z346⟩,⟨(R u32 Z1582 32),Z6254,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2481 112),(R Z7088 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3525,Z7828,Z3525,Z3525⟩⟩,⟨⟨(R (R Z641 u9 9) u29 29),(R Z4857 u29 29),(R (R Z641 u9 9) u29 29),(R (R Z641 u9 9) u29 29)⟩,⟨(R u100 Z1858 100),(R Z6524 u89 89),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2890,(R Z7328 u83 83),Z2890,Z2890⟩,Z3774⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R Z5262 u29 29),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6739,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3105,(R Z7459 u77 77),Z3105,Z3105⟩,(R Z4007 u29 29)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z5747 u29 29),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z6933 u77 77) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3323,(R Z7615 u83 83),Z3323,Z3323⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4363,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R u32 Z1424 32),(R Z5974 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u101 Z2329 101),(R Z6988 u89 89),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3390,(R Z7713 u89 89),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z447 65),Z4646,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1643 96),(R Z6324 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2749,(R Z7124 u89 89),Z2749,Z2749⟩,Z3637⟩,⟨⟨Z748,(R Z5006 u29 29),Z748,Z748⟩,⟨(R Z1948 u37 37),Z6594,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2988,Z7365,Z2988,Z2988⟩,Z3850⟩,⟨⟨(R u21 Z1160 21),(R Z5455 u29 29),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2170,(R Z6802 u82 82),Z2170,Z2170⟩,⟨Z3167,(R (R Z7516 u82 82) u89 89),Z3167,Z3167⟩,Z4090⟩⟩,⟨⟨⟨Z259,Z4407,Z259,Z259⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6066,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2377 112),Z7019,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3447,Z7737,Z3447,Z3447⟩⟩,⟨⟨Z531,Z4699,Z531,Z531⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6378 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2796,Z7160,Z2796,Z2796⟩,Z3701⟩,⟨⟨Z895,(R Z5139 u29 29),Z895,Z895⟩,⟨(R u101 Z2004 101),Z6668,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3028,(R (R Z7402 u77 77) u82 82),Z3028,Z3028⟩,Z3874⟩,⟨⟨(R u32 Z1209 32),(R Z5541 u29 29),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2203,Z6851,Z2203,Z2203⟩,⟨Z3225,(R Z7547 u82 82),Z3225,Z3225⟩,Z4155⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4502,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1549 96),Z6142,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),(R (R Z7068 u77 77) u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3498,Z7768,Z3498,Z3498⟩⟩,⟨⟨(R u74 Z593 74),(R Z4773 u29 29),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6434 u83 83),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2862,(R Z7313 u82 82),Z2862,Z2862⟩,Z3758⟩,⟨⟨Z999,Z5223,Z999,Z999⟩,⟨(R u112 Z2064 112),Z6712,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3056,(R (R Z7438 u77 77) u89 89),Z3056,Z3056⟩,(R Z3931 u29 29)⟩,⟨⟨(R u96 Z1247 96),Z5706,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2235,Z6892,Z2235,Z2235⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7586 u83 83) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4226⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z4539 u29 29),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1602 96),Z6272,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2485 112),(R Z7092 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3557,Z7849,Z3557,Z3557⟩⟩,⟨⟨Z679,Z4921,Z679,Z679⟩,⟨(R u100 Z1864 100),Z6535,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2924 113),(R Z7343 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3813⟩,⟨⟨Z1095,(R Z5266 u29 29),Z1095,Z1095⟩,⟨(R Z2130 u97 97),(R Z6765 u82 82),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),(R Z7480 u77 77),(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩,Z4027⟩,⟨⟨Z1371,(R Z5751 u29 29),Z1371,Z1371⟩,⟨(R u112 Z2275 112),(R Z6941 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3327,(R Z7625 u83 83),Z3327,Z3327⟩,Z4302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25434 ok25434)
