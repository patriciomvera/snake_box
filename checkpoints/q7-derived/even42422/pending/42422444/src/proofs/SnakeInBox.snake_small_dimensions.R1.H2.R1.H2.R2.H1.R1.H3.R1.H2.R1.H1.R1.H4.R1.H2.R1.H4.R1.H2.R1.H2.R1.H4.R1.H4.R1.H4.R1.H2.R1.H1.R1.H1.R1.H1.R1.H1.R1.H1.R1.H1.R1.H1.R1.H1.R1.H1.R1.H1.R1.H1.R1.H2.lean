import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32339 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 963859940656201752) (lf 141841429446666) (lf 141841429446666)) (node (lf 34638307680295) (lf 8043681221830785957916) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 7453160220494521352200) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606975724) (lf 9076870023447705403414) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9961593105864873598986) (lf 963864889196724268) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9298010295745849426076) (lf 9297996778346138517550) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 761945) (lf 7453376395475658784780) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 111056177938468) (lf 3277077) (lf 3277077))) (node (node (lf 17044376608779) (lf 109962102161480) (lf 17044376608779) (lf 17044376608779)) (node (lf 48933166964805) (lf 9396297740) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135037413527748780) (lf 1071934784022396942) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3342661) (lf 15838576722) (lf 3342661) (lf 3342661))) (node (node (lf 1384489) (lf 7379481334988652527632) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 13557309514) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672215) (lf 129749620506644) (lf 140204444672215) (lf 140204444672215)) (node (lf 3342709) (lf 9076897092324469669996) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1188989886728962057) (lf 963859940924637212) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825655833) (lf 981879282806915102) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 111059801817096) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578693311) (lf 1125984577425555482) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 114908697059469) (lf 981880387217866798) (lf 114908697059469) (lf 114908697059469)) (node (lf 17114325175) (lf 1135023666410520660) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 9076473702282449567758) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 111055641018406) (lf 3359007) (lf 3359007))) (node (node (lf 119857237680274) (lf 1144026466477916236) (lf 119857237680274) (lf 119857237680274)) (node (lf 50032947060747) (lf 1125988427059118094) (lf 50032947060747) (lf 50032947060747)) (node (lf 17047609518) (lf 1062931982679457812) (lf 17047609518) (lf 17047609518)) (node (lf 3490125) (lf 129749620391986) (lf 3490125) (lf 3490125))) (node (node (lf 129754989985965) (lf 783709903281045528) (lf 129754989985965) (lf 129754989985965)) (node (lf 1522263958689046594) (lf 10805084210) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 13872528070710259286072) (lf 82467935780886) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 3309947))) (node (node (node (lf 1812062219) (lf 10939383838) (lf 1812062219) (lf 1812062219)) (node (lf 1531963) (lf 1116994970222805022) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 639588116256112652) (lf 122060489179290) (lf 122060489179290)) (node (lf 2105593) (lf 909811792090791962) (lf 2105593) (lf 2105593))) (node (node (lf 1243039678521868309) (lf 119859855130714) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 2105535) (lf 9298239979323086733370) (lf 2105535) (lf 2105535)) (node (lf 136355549839560) (lf 78070828810254) (lf 136355549839560) (lf 136355549839560)) (node (lf 3309863) (lf 1126030756914511910) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413228684) (lf 981902377450422358) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 42336231399437) (lf 1098966829831716886) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846348531) (lf 5503221780) (lf 16846348531) (lf 16846348531)) (node (lf 3359067) (lf 1099008059235991602) (lf 3359067) (lf 3359067))) (node (node (lf 3288719401) (lf 1080949679992324124) (lf 3288719401) (lf 3288719401)) (node (lf 1999061) (lf 1098989370558283850) (lf 1999061) (lf 1999061)) (node (lf 68727731871803) (lf 111060741341206) (lf 68727731871803) (lf 68727731871803)) (lf 95668450910254))) (node (node (node (lf 112711552835717) (lf 837761900606865448) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094124077) (lf 8855355982071061905448) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 9395552268) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 671780) (lf 3514795) (lf 3514795))) (node (node (lf 117659959222418) (lf 1080963977066709046) (lf 117659959222418) (lf 117659959222418)) (node (lf 1663171) (lf 134151224172660) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 78070828908558) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473723) (lf 16375513156) (lf 3473723) (lf 3473723))) (node (node (lf 270353) (lf 1144052854756982908) (lf 270353) (lf 270353)) (node (lf 129756131049612) (lf 1056806) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298276040563618382004) (lf 15972810772) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3342691) (lf 9076707920249398837318) (lf 3342691) (lf 3342691))) (node (node (lf 11879653521) (lf 837768497206870044) (lf 11879653521) (lf 11879653521)) (node (lf 135804653068487) (lf 78074452492296) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135045111048782010) (lf 909809593067536406) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 963877532305375248)))) (node (node (node (node (lf 1335443) (lf 85766403506204) (lf 1335443) (lf 1335443)) (node (lf 65424633258007) (lf 981870486714171420) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901657) (lf 693629111956094984) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 84665751076890) (lf 2089087) (lf 2089087))) (node (node (lf 11678122127) (lf 1144008874291871788) (lf 11678122127) (lf 11678122127)) (node (lf 4228341791) (lf 1135002771931119662) (lf 4228341791) (lf 4228341791)) (node (lf 1827033) (lf 78068681179150) (lf 1827033) (lf 1827033)) (node (lf 3277079) (lf 134148203888676) (lf 3277079) (lf 3277079))) (node (node (lf 50029725442059) (lf 1080973872671359048) (lf 50029725442059) (lf 50029725442059)) (node (lf 14027399367) (lf 88520215658510) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574799) (lf 9003074035555431710734) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342663) (lf 16778215506) (lf 3342663) (lf 3342663))) (node (node (lf 10920724719606218145800) (lf 8043681215233716191248) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7583965257) (lf 1318994) (lf 7583965257) (lf 7583965257)) (node (lf 135805995245751) (lf 1099008059235991572) (lf 135805995245751) (lf 135805995245751)) (lf 3309943))) (node (node (node (lf 92919001391241) (lf 1134996726765027356) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639513) (lf 102266661453854) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195803) (lf 134149546344456) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445881521099734106334) (lf 111061009776666) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 97316510998665) (lf 1144009973803499566) (lf 97316510998665) (lf 97316510998665)) (node (lf 516153) (lf 7896161326730020814902) (lf 516153) (lf 516153)) (node (lf 1990819) (lf 7453178238191565750286) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 909835981346619430) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 119857706909774) (lf 1286173) (lf 1286173)) (node (lf 58829174300683) (lf 1056788) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132188794928) (lf 84664811470868) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3162451) (lf 108857154650162) (lf 3162451) (lf 3162451))) (node (node (lf 1433647) (lf 756690501989810204) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 111061479538756) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775554745) (lf 1071939182068531222) (lf 136905775554745) (lf 136905775554745)) (lf 3416479))) (node (node (node (lf 1155085) (lf 117660831105054) (lf 1155085) (lf 1155085)) (node (lf 34638576115739) (lf 981894675969933342) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869909) (lf 9076437672385918910476) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 9076689881661633511450) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 138550546030716) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105533) (lf 9298113888429124780108) (lf 2105533) (lf 2105533)) (node (lf 136355549610152) (lf 9530015758) (lf 136355549610152) (lf 136355549610152)) (node (lf 3457325) (lf 13556596786) (lf 3457325) (lf 3457325))) (node (node (lf 52228882915351) (lf 1144031964036055126) (lf 52228882915351) (lf 52228882915351)) (node (lf 51132458639373) (lf 10805788698) (lf 51132458639373) (lf 51132458639373)) (node (lf 204517216788564) (lf 311316) (lf 204517216788564) (lf 204517216788564)) (node (lf 3375457) (lf 1071965570347876420) (lf 3375457) (lf 3375457))) (node (node (lf 3288702993) (lf 6862945485923151052828) (lf 3288702993) (lf 3288702993)) (node (lf 65426915254343) (lf 137449758998610) (lf 65426915254343) (lf 65426915254343)) (node (lf 67627146502203) (lf 134150485868566) (lf 67627146502203) (lf 67627146502203)) (lf 734172510832263184))) (node (node (node (lf 918828891648401540) (lf 963862690173468712) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8389107757) (lf 954862088592457772) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 9395650572) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 16509747236) (lf 3326217) (lf 3326217))) (node (node (lf 84628054252200188107210772) (lf 900822190994817082) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1459212463588810818) (lf 88519813152776) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139104396091621) (lf 1062927584633323534) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375425) (lf 13288226886) (lf 3375425) (lf 3375425))) (node (node (lf 1335331) (lf 7526956208386795044880) (lf 1335331) (lf 1335331)) (node (lf 43435743043599) (lf 137449758998566) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 111055640870932) (lf 2023543) (lf 2023543)) (node (lf 3285391) (lf 9224434995226674561094) (lf 3285391) (lf 3285391))) (node (node (lf 168228903346210) (lf 7896026204447548293148) (lf 168228903346210) (lf 168228903346210)) (node (lf 1108007568621101254) (lf 639585919380340744) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732019293) (lf 1107967979624628246) (lf 68727732019293) (lf 68727732019293)) (lf 756694357796782104)))) (node (node (node (node (lf 9396355205) (lf 98966986522652) (lf 9396355205) (lf 9396355205)) (node (lf 135802505322647) (lf 8855419025868775440412) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384921) (lf 74770146443272) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 1098962979258662938) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 44533509398537) (lf 837765199141748782) (lf 44533509398537) (lf 44533509398537)) (node (lf 8523341879) (lf 9372080992216517935150) (lf 8523341879) (lf 8523341879)) (node (lf 1777873) (lf 1098956382188765198) (lf 1777873) (lf 1777873)) (node (lf 3408153) (lf 13288128550) (lf 3408153) (lf 3408153))) (node (node (lf 50031738740763) (lf 112161125417036) (lf 50031738740763) (lf 50031738740763)) (node (lf 14027399305) (lf 17248141326) (lf 14027399305) (lf 14027399305)) (node (lf 61030076637231) (lf 82465788182548) (lf 61030076637231) (lf 61030076637231)) (node (lf 3539273) (lf 137454792163436) (lf 3539273) (lf 3539273))) (node (node (lf 1417261) (lf 8043483061248158040088) (lf 1417261) (lf 1417261)) (node (lf 16174948557) (lf 17248911468) (lf 16174948557) (lf 16174948557)) (node (lf 1117028513516011702) (lf 1126035154961088532) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3424633))) (node (node (node (lf 756688309946753156) (lf 95668450738206) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16711622839) (lf 981884780365135902) (lf 16711622839) (lf 16711622839)) (node (lf 67626072629275) (lf 891787497708224520) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881518900173848766) (lf 134150754304026) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7674566190327676371080) (lf 109963243708488) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 466993) (lf 1080966172667134010) (lf 466993) (lf 466993)) (node (lf 16443613413) (lf 909805195020763150) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 1098987168514752550) (lf 3227941) (lf 3227941))) (node (node (lf 33537051025421) (lf 139648916504654) (lf 33537051025421) (lf 33537051025421)) (node (lf 99740291179273090748661770) (lf 111061479538708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194321) (lf 909811792090447892) (lf 16175194321) (lf 16175194321)) (node (lf 3293523) (lf 111056177938482) (lf 3293523) (lf 3293523))) (node (node (lf 131404458745999) (lf 819740897712521244) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135158293) (lf 1157536168196784198) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114361) (lf 891795194289373206) (lf 16712114361) (lf 16712114361)) (lf 3539325))) (node (node (node (lf 42334217707533) (lf 131952334995486) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001394393243) (lf 981902372551442462) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241820749) (lf 82472767504396) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 311332) (lf 3260675) (lf 3260675))) (node (node (lf 1252047977422454807) (lf 837769597188259894) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1450145) (lf 1144052852273938510) (lf 1450145) (lf 1450145)) (node (lf 8255299691) (lf 129751902421006) (lf 8255299691) (lf 8255299691)) (node (lf 3195187) (lf 16375513138) (lf 3195187) (lf 3195187))) (node (node (lf 86440483642843358226989070) (lf 1144034163059310682) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 100344827939109294114897932) (lf 1318948) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 134706483601589) (lf 135247849373716) (lf 134706483601589) (lf 134706483601589)) (node (lf 3490145) (lf 135247849734212) (lf 3490145) (lf 3490145))) (node (node (lf 7583703057) (lf 6862963500321660567580) (lf 7583703057) (lf 7583703057)) (node (lf 47834326425623) (lf 1126035157578367094) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140443) (lf 891795194289471510) (lf 140204713140443) (lf 140204713140443)) (lf 783715955024183312))) (node (node (node (lf 17043571204107) (lf 1144006675268616232) (lf 17043571204107) (lf 17043571204107)) (node (lf 12685107357) (lf 9298077842039919706156) (lf 12685107357) (lf 12685107357)) (node (lf 8523603999) (lf 9395912716) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 5503336484) (lf 3211535) (lf 3211535))) (node (node (lf 119307280507017) (lf 963872585778118714) (lf 119307280507017) (lf 119307280507017)) (node (lf 1468216364308684866) (lf 88519813513224) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 139104127590605) (lf 8781541969884674048014) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506497) (lf 135253218738246) (lf 3506497) (lf 3506497))) (node (node (lf 1315075283132653602) (lf 7379400270195359711248) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 61028197523471) (lf 2105394) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975031351) (lf 137447141163028) (lf 69826975031351) (lf 69826975031351)) (node (lf 3441009) (lf 1098989367538106442) (lf 3441009) (lf 3441009))) (node (node (lf 134153036562613) (lf 837755297832845340) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076798002144061472918) (lf 9126969352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419804) (lf 9002902903167637831702) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 107214464548888)))) (node (node (node (node (lf 40134926016521) (lf 878304192388087836) (lf 40134926016521) (lf 40134926016521)) (node (lf 135252279746710) (lf 837761893560287262) (lf 135252279746710) (lf 135252279746710)) (node (lf 16711885001) (lf 1071931485487153160) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889951) (lf 909811792090546202) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 82209907429036952849072136) (lf 107214061289518) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325111) (lf 954875283268862028) (lf 12819325111) (lf 12819325111)) (node (lf 1712289) (lf 7305586271203111387150) (lf 1712289) (lf 1712289)) (node (lf 3244315) (lf 15972810790) (lf 3244315) (lf 3244315))) (node (node (lf 10404369013426501148682) (lf 1080976068271767587) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 50033081294923) (lf 1062938032275816462) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203907735727) (lf 82467935666196) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293515) (lf 135256305746036) (lf 3293515) (lf 3293515))) (node (node (lf 11068532865974057410572) (lf 981868287690522648) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948497) (lf 16510099574) (lf 16174948497) (lf 16174948497)) (node (lf 66528440393817) (lf 9076491721079005593622) (lf 66528440393817) (lf 66528440393817)) (lf 3539321))) (node (node (node (lf 900812294652559497) (lf 102265520603166) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416524441) (lf 954865381221548062) (lf 12416524441) (lf 12416524441)) (node (lf 122610245001371) (lf 9003074032256896827400) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056889) (lf 1062934181702942746) (lf 1056889) (lf 1056889))) (node (node (lf 10403111059) (lf 116561320247380) (lf 10403111059) (lf 10403111059)) (node (lf 1564861) (lf 8855419042361449857082) (lf 1564861) (lf 1564861)) (node (lf 16712081609) (lf 78068681326606) (lf 16712081609) (lf 16712081609)) (node (lf 3162407) (lf 1098989367538040870) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736230924) (lf 1080980469741125716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119860459299010) (lf 137449758998548) (lf 119860459299010) (lf 119860459299010)) (node (lf 16174948529) (lf 294932) (lf 16174948529) (lf 16174948529)) (node (lf 3359063) (lf 1107996566926999602) (lf 3359063) (lf 3359063))) (node (node (lf 1071961176731410574) (lf 85767141703708) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 102762974726248130400518164) (lf 111061479604298) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827377979483) (lf 1107967979624382486) (lf 69827377979483) (lf 69827377979483)) (lf 3441023))) (node (node (node (lf 86321394720901) (lf 774711505823563816) (lf 86321394720901) (lf 86321394720901)) (node (lf 1126004373065261210) (lf 1144034160575987742) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241755165) (lf 76969169682444) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 409636) (lf 3326211) (lf 3326211))) (node (node (lf 100065759912082) (lf 954863187500105782) (lf 100065759912082) (lf 100065759912082)) (node (lf 581699) (lf 88520216551438) (lf 581699) (lf 581699)) (node (lf 68726792478797) (lf 137448483930126) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326259) (lf 13556596804) (lf 3326259) (lf 3326259))) (node (node (lf 1318945) (lf 1135039055815114819) (lf 1318945) (lf 1318945)) (node (lf 130306155323533) (lf 141300800765988) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664461525) (lf 13288128532) (lf 139104664461525) (lf 139104664461525)) (node (lf 3195235) (lf 1126035154961088580) (lf 3195235) (lf 3195235))) (node (node (lf 16174686383) (lf 9297933718055750565916) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215052822) (lf 8707493781512778776584) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138005018534075) (lf 1098960780235522070) (lf 138005018534075) (lf 138005018534075)) (lf 918823943845543952))) (node (node (node (lf 43433863553039) (lf 900814494413422636) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091061) (lf 819750794927980590) (lf 16980091061) (lf 16980091061)) (node (lf 139652943790294) (lf 135249326424076) (lf 139652943790294) (lf 139652943790294)) (node (lf 3457297) (lf 134148203773988) (lf 3457297) (lf 3457297))) (node (node (lf 972878685320454294) (lf 1080966176089964602) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 13423403202) (lf 1125988426656464904) (lf 13423403202) (lf 13423403202)) (node (lf 1135039063399366860) (lf 8707773007988211138574) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3195205) (lf 130855440597066) (lf 3195205) (lf 3195205))) (node (node (lf 10846928735012546469922) (lf 837748699420672016) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 100949364644900102929432590) (lf 2105412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1684415537855774774) (lf 111056177938452) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3539313) (lf 9003083075740035301450) (lf 3539313) (lf 3539313))) (node (node (lf 134153036562613) (lf 8855274910680699322396) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401673) (lf 82472499068936) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792886373586534460) (lf 9076707893861119770646) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 900809545872900120))))) (node (node (node (node (node (lf 1204357) (lf 1116982327987077144) (lf 1204357) (lf 1204357)) (node (lf 34638307680279) (lf 7822338307344378200092) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385241) (lf 675614716399370248) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606975676) (lf 9076897045045469675542) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11678122127) (lf 981879287706239020) (lf 11678122127) (lf 11678122127)) (node (lf 1564735) (lf 9371783754641110941742) (lf 1564735) (lf 1564735)) (node (lf 761937) (lf 909804096046317580) (lf 761937) (lf 761937)) (node (lf 3293461) (lf 1098989367538040868) (lf 3293461) (lf 3293461))) (node (node (lf 32437673631771) (lf 954873083104755784) (lf 32437673631771) (lf 32437673631771)) (node (lf 40136939708425) (lf 88520081833996) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 1098956382189273102) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 15972810834) (lf 3162439) (lf 3162439))) (node (node (lf 26940786663461) (lf 8043618164838932889616) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465169) (lf 13557047370) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 130849266352148) (lf 140204444672183) (lf 140204444672183)) (lf 3211639))) (node (node (node (lf 84122371432581) (lf 981874339434151964) (lf 84122371432581) (lf 84122371432581)) (node (lf 8120639543) (lf 837765192095219742) (lf 8120639543) (lf 8120639543)) (node (lf 51133398212635) (lf 9127477256) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388959) (lf 10335174682) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 97316511015049) (lf 1080959579020197934) (lf 97316511015049) (lf 97316511015049)) (node (lf 17114325167) (lf 1144046258828066928) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 693632410490978318) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 5503483942) (lf 3408159) (lf 3408159))) (node (node (lf 119859250954395) (lf 116559171977294) (lf 119859250954395) (lf 119859250954395)) (node (lf 58829040082955) (lf 10804838420) (lf 58829040082955) (lf 58829040082955)) (node (lf 1974385) (lf 1071939182068416532) (lf 1974385) (lf 1974385)) (node (lf 3359055) (lf 130849266237490) (lf 3359055) (lf 3359055))) (node (node (lf 129754184654988) (lf 900818891721736216) (lf 129754184654988) (lf 129754184654988)) (node (lf 1522266157712302146) (lf 10805198898) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 13872528070710125068344) (lf 891795194289356822) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 3342715))) (node (node (node (lf 5033287691) (lf 116559171977246) (lf 5033287691) (lf 5033287691)) (node (lf 33539064487963) (lf 1135009369000722462) (lf 33539064487963) (lf 33539064487963)) (node (lf 137453853434010) (lf 7305550241306580729868) (lf 137453853434010) (lf 137453853434010)) (node (lf 2105585) (lf 1062934181703090202) (lf 2105585) (lf 2105585))) (node (node (lf 151738241974293) (lf 131953476264048) (lf 151738241974293) (lf 151738241974293)) (node (lf 1548473) (lf 1080976068271784012) (lf 1548473) (lf 1548473)) (node (lf 136355549839528) (lf 1062927584633077774) (lf 136355549839528) (lf 136355549839528)) (node (lf 3326247) (lf 1108019656671526950) (lf 3326247) (lf 3326247))) (node (node (lf 103364831715468) (lf 1080981569252753494) (lf 103364831715468) (lf 103364831715468)) (node (lf 59928551710733) (lf 1125988427595989014) (lf 59928551710733) (lf 59928551710733)) (node (lf 137455464251635) (lf 129749620129812) (lf 137455464251635) (lf 137455464251635)) (node (lf 3391835) (lf 1108019656671526962) (lf 3391835) (lf 3391835))) (node (node (lf 3288719377) (lf 1116978477548159004) (lf 3288719377) (lf 3288719377)) (node (lf 16376332501) (lf 1157559258209747018) (lf 16376332501) (lf 16376332501)) (node (lf 69827243630683) (lf 10067001366) (lf 69827243630683) (lf 69827243630683)) (lf 100066497421366))) (node (node (node (lf 112711552966797) (lf 900812295390167080) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094124061) (lf 8855220876281263800364) (lf 4094124061) (lf 4094124061)) (node (lf 8523604059) (lf 76970377658380) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 15838576676) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 1116992774085738550) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 137449759055994) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722466349) (lf 1071934784022134798) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506491) (lf 16509747268) (lf 3506491) (lf 3506491))) (node (node (lf 1319069) (lf 684626310210977808) (lf 1319069) (lf 1319069)) (node (lf 129756332400780) (lf 2105382) (lf 129756332400780) (lf 129756332400780)) (node (lf 9150688575524852891828) (lf 16375513108) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3178861) (lf 1098987168514850886) (lf 3178861) (lf 3178861))) (node (node (lf 16174686377) (lf 954862087518715932) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 639585917232857096) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144052310303523002) (lf 82468875567126) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 981874338628845584)))) (node (node (node (node (lf 1597587) (lf 107212852936732) (lf 1597587) (lf 1597587)) (node (lf 65424633159703) (lf 8043735265026314502172) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 84671522357256) (lf 14564384981) (lf 14564384981)) (node (lf 69827243729007) (lf 84666959036442) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1425551) (lf 98967724777518) (lf 1425551) (lf 1425551)) (node (lf 8523341883) (lf 1144009971320078382) (lf 8523341883) (lf 8523341883)) (node (lf 1827025) (lf 891790796242714638) (lf 1827025) (lf 1827025)) (node (lf 3293463) (lf 135247849734180) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 1117002669690388552) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912455614601) (lf 88520215805966) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574767) (lf 9076861011850404134926) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424585) (lf 130857722298476) (lf 3424585) (lf 3424585))) (node (node (lf 11879653513) (lf 702645106767003672) (lf 11879653513) (lf 11879653513)) (node (lf 5436416017) (lf 1056850) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 1099009158747635732) (lf 140204310192311) (lf 140204310192311)) (lf 3342711))) (node (node (node (lf 110511187435657) (lf 1144003926019784732) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639157) (lf 119858847760414) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694859) (lf 135249057988616) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099734106302) (lf 10335436826) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 114908697043081) (lf 100067639058486) (lf 114908697043081) (lf 114908697043081)) (node (lf 516145) (lf 8043681238323460374586) (lf 516145) (lf 516145)) (node (lf 133056209371298) (lf 8781343811501069385742) (lf 133056209371298) (lf 133056209371298)) (node (lf 3522847) (lf 108857154650150) (lf 3522847) (lf 3522847))) (node (node (lf 15944730714125) (lf 131952334995534) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979607051) (lf 2105364) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194349) (lf 10334978068) (lf 16175194349) (lf 16175194349)) (node (lf 3195219) (lf 1071965570347876402) (lf 3195219) (lf 3195219))) (node (node (lf 61026049777679) (lf 774704900767727644) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995625029) (lf 141300800766020) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130777) (lf 1107967979624366102) (lf 16712130777) (lf 16712130777)) (lf 3441021))) (node (node (node (lf 24740957888523) (lf 119857706909726) (lf 24740957888523) (lf 24740957888523)) (node (lf 67624193450011) (lf 981896874993221662) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869901) (lf 76968230027276) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 8781559990880253329434) (lf 3219847) (lf 3219847))) (node (node (lf 47830836387863) (lf 138551552802940) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515697) (lf 9150666036628746534988) (lf 1515697) (lf 1515697)) (node (lf 7449976939) (lf 108861181181966) (lf 7449976939) (lf 7449976939)) (node (lf 3522861) (lf 671794) (lf 3522861) (lf 3522861))) (node (node (lf 34636696870927) (lf 1080983768276009050) (lf 34636696870927) (lf 34636696870927)) (node (lf 59928551661581) (lf 17248239642) (lf 59928551661581) (lf 59928551661581)) (node (lf 204517485224020) (lf 4563714068) (lf 204517485224020) (lf 204517485224020)) (node (lf 3408225) (lf 1107994367903711300) (lf 3408225) (lf 3408225))) (node (node (lf 7583703085) (lf 7379454319987958022172) (lf 7583703085) (lf 7583703085)) (node (lf 52232641470535) (lf 141304022384722) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946306041455445885018) (lf 135249997512726) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 89619861585936))) (node (node (node (lf 918828892453732493) (lf 981877088682983464) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107741) (lf 8043618180232095678508) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 9395798028) (lf 6376054815) (lf 6376054815)) (node (lf 3457291) (lf 16778215460) (lf 3457291) (lf 3457291))) (node (node (lf 84628054252200188107210760) (lf 918836589504331834) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459212463857246274) (lf 10805641224) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 139104396091597) (lf 1071934784022282254) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408193) (lf 129755660517446) (lf 3408193) (lf 3408193))) (node (node (lf 303139) (lf 684626313432203280) (lf 303139) (lf 303139)) (node (lf 61029271330891) (lf 141304022384678) (lf 61029271330891) (lf 61029271330891)) (node (lf 69827109511255) (lf 129749620244500) (lf 69827109511255) (lf 69827109511255)) (node (lf 3342703) (lf 9003083073541012045894) (lf 3342703) (lf 3342703))) (node (node (lf 168229171781666) (lf 8043600157037493141532) (lf 168229171781666) (lf 168229171781666)) (node (lf 999917878962077846) (lf 8707502788712033533960) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 68727732019261) (lf 7453376400973216923670) (lf 68727732019261) (lf 68727732019261)) (lf 774708756306296856)))) (node (node (node (node (lf 1122313) (lf 819744752848519196) (lf 1122313) (lf 1122313)) (node (lf 104465954168982) (lf 9150566931048665137180) (lf 104465954168982) (lf 104465954168982)) (node (lf 14564368585) (lf 74771354402824) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186097745982) (lf 10335076378) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 82208726765350394861289480) (lf 900815593925050414) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228243487) (lf 1144014372990861366) (lf 4228243487) (lf 4228243487)) (node (lf 2105561) (lf 675618011981463566) (lf 2105561) (lf 2105561)) (node (lf 3424537) (lf 13556596774) (lf 3424537) (lf 3424537))) (node (node (lf 50031738707979) (lf 954875282128011340) (lf 50031738707979) (lf 50031738707979)) (node (lf 14564270217) (lf 909805195020738574) (lf 14564270217) (lf 14564270217)) (node (lf 69826438094895) (lf 82465922400276) (lf 69826438094895) (lf 69826438094895)) (node (lf 3162443) (lf 134156391448686) (lf 3162443) (lf 3162443))) (node (node (lf 33538124849165) (lf 783709901133430808) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432081) (lf 17248927854) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371592886) (lf 693636808537489430) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3449251))) (node (node (node (lf 900803498022609028) (lf 12080930846) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416622761) (lf 900822184887795742) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 74772294172680) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 135250265948186) (lf 2105473) (lf 2105473))) (node (node (lf 7674638256168252850316) (lf 112162266964044) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1056825) (lf 1144016568389845050) (lf 1056825) (lf 1056825)) (node (lf 16712081637) (lf 78070828793870) (lf 16712081637) (lf 16712081637)) (node (lf 3260709) (lf 1107994367903711270) (lf 3260709) (lf 3260709))) (node (node (lf 51129237069837) (lf 963886879429279828) (lf 51129237069837) (lf 51129237069837)) (node (lf 99740291233316286277107722) (lf 141300800765972) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194289) (lf 1062934181702746132) (lf 16175194289) (lf 16175194289)) (node (lf 3342675) (lf 1062960569982206002) (lf 3342675) (lf 3342675))) (node (node (lf 104465417232526) (lf 837755296490438684) (lf 104465417232526) (lf 104465417232526)) (node (lf 48933972254741) (lf 108862456348742) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 909809593067290646) (lf 16711884985) (lf 16711884985)) (lf 3359103))) (node (node (node (lf 42334217805837) (lf 136350381572126) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001528610971) (lf 1080983764853276702) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369941) (lf 693631310845132812) (lf 8389369941) (lf 8389369941)) (node (lf 3285391) (lf 4563714084) (lf 3285391) (lf 3285391))) (node (node (lf 1252047979033067543) (lf 900819991971561526) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 2105521) (lf 9298239993616737894484) (lf 2105521) (lf 2105521)) (node (lf 7449960523) (lf 130851414065166) (lf 7449960523) (lf 7449960523)) (node (lf 3227955) (lf 16509747250) (lf 3227955) (lf 3227955))) (node (node (lf 86441664369572614550798358) (lf 1117024659922944112) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 130306155323595) (lf 2105380) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104933028053) (lf 137447141064724) (lf 139104933028053) (lf 139104933028053)) (node (lf 3514795) (lf 137447141425220) (lf 3514795) (lf 3514795))) (node (node (lf 11879702701) (lf 7527046286976412385308) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003799) (lf 1157562559697469558) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140411) (lf 909809593067388950) (lf 140204713140411) (lf 140204713140411)) (lf 98966986424336))) (node (node (node (lf 25839664226315) (lf 783720904101576748) (lf 25839664226315) (lf 25839664226315)) (node (lf 16980091067) (lf 1080958476085739564) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 129751768203276) (lf 14967070935) (lf 14967070935)) (node (lf 3244303) (lf 129749620244516) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007049) (lf 981886984287633466) (lf 119309428007049) (lf 119309428007049)) (node (lf 1468220762355195970) (lf 1071945231127920648) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 139104127590573) (lf 9002902898769591320590) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522881) (lf 137452242026566) (lf 3522881) (lf 3522881))) (node (node (lf 160531382312994) (lf 7822122127965194256400) (lf 160531382312994) (lf 160531382312994)) (node (lf 61029271330831) (lf 557089) (lf 61029271330831) (lf 61029271330831)) (node (lf 1684415537923154006) (lf 130849266237460) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3457393) (lf 1107996566927065162) (lf 3457393) (lf 3457393))) (node (node (lf 134153036562613) (lf 7822257242551085383708) (lf 134153036562613) (lf 134153036562613)) (node (lf 1108007568553853078) (lf 1098953083653881864) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419772) (lf 9076689879462610255894) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 819744752580083736)))) (node (node (node (node (lf 40134926082057) (lf 900809546141335580) (lf 40134926082057) (lf 40134926082057)) (node (lf 135252682399894) (lf 981877083783626782) (lf 135252682399894) (lf 135252682399894)) (node (lf 14564270233) (lf 1107960283042988040) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889919) (lf 84667898576922) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 82209907429036952849055752) (lf 954858789453594670) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325103) (lf 1080976072835465292) (lf 12819325103) (lf 12819325103)) (node (lf 1153043564894748832) (lf 7453160223793056235534) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3277083) (lf 16375513126) (lf 3277083) (lf 3277083))) (node (node (lf 120409073885339) (lf 1080976071694614604) (lf 120409073885339) (lf 120409073885339)) (node (lf 58829174317131) (lf 1071945231530573838) (lf 58829174317131) (lf 58829174317131)) (node (lf 17047617775) (lf 891795194289242132) (lf 17047617775) (lf 17047617775)) (node (lf 3342667) (lf 137455329034356) (lf 3342667) (lf 3342667))) (node (node (lf 130304007577741) (lf 7379454317788934766616) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823225868432) (lf 17248993398) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 66528440393785) (lf 82465922514966) (lf 66528440393785) (lf 66528440393785)) (lf 3187075))) (node (node (node (lf 1006739467) (lf 107214866432030) (lf 1006739467) (lf 1006739467)) (node (lf 16711622825) (lf 963872580610506782) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356763) (lf 9003083039456151584776) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056881) (lf 1098962979258777626) (lf 1056881) (lf 1056881))) (node (node (lf 10335994003) (lf 117659825102934) (lf 10335994003) (lf 10335994003)) (node (lf 1564857) (lf 9150566947541339553850) (lf 1564857) (lf 1564857)) (node (lf 16712081577) (lf 78069889286158) (lf 16712081577) (lf 16712081577)) (node (lf 3211559) (lf 1126010965704917030) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186381) (lf 1117009266760155220) (lf 103914386186381) (lf 103914386186381)) (node (lf 14631395522) (lf 10805755926) (lf 14631395522) (lf 14631395522)) (node (lf 9445818464107209818288) (lf 3355738132) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3424599) (lf 1126010965704917042) (lf 3424599) (lf 3424599))) (node (node (lf 130854635823246) (lf 954848888546902044) (lf 130854635823246) (lf 130854635823246)) (node (lf 16376332501) (lf 1062960573539254346) (lf 16376332501) (lf 16376332501)) (node (lf 69827377979451) (lf 10066739222) (lf 69827377979451) (lf 69827377979451)) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 783718705078321192) (lf 95118293082253) (lf 95118293082253)) (node (lf 137451571470490) (lf 900818892795478056) (lf 137451571470490) (lf 137451571470490)) (node (lf 8389369885) (lf 909804095509135372) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 557092) (lf 3350935) (lf 3350935))) (node (node (lf 117657945956498) (lf 963870386754863158) (lf 117657945956498) (lf 117657945956498)) (node (lf 614467) (lf 1319041) (lf 614467) (lf 614467)) (node (lf 68726792478765) (lf 78069889384462) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359031) (lf 671812) (lf 3359031) (lf 3359031))) (node (node (lf 270367) (lf 1144046257687216240) (lf 270367) (lf 270367)) (node (lf 129756332400842) (lf 134151224066084) (lf 129756332400842) (lf 129756332400842)) (node (lf 139104664330421) (lf 13556596756) (lf 139104664330421) (lf 139104664330421)) (node (lf 3228003) (lf 909835981883523142) (lf 3228003) (lf 3228003))) (node (node (lf 11879686313) (lf 6862972507520915324956) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415303) (lf 5534662808028219293704) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513306) (lf 1107967979624480790) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 89619861979152))) (node (node (node (lf 25840603750411) (lf 918828892922937388) (lf 25840603750411) (lf 25840603750411)) (node (lf 12684992669) (lf 837765193437495342) (lf 12684992669) (lf 12684992669)) (node (lf 778333) (lf 137448349712396) (lf 778333) (lf 778333)) (node (lf 3490065) (lf 137447141310500) (lf 3490065) (lf 3490065))) (node (node (lf 7969822190145161576584) (lf 1116994973108994106) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 14362927298) (lf 88520081440780) (lf 14362927298) (lf 14362927298)) (node (lf 1135039063399366828) (lf 8781559984283183562766) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3227973) (lf 134153975529546) (lf 3227973) (lf 3227973))) (node (node (lf 1324083581899038754) (lf 900799095143383056) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1712209) (lf 13288874054) (lf 1712209) (lf 1712209)) (node (lf 140204444672243) (lf 1071967769371164692) (lf 140204444672243) (lf 140204444672243)) (node (lf 3178869) (lf 9076870052035007725642) (lf 3178869) (lf 3178869))) (node (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 675614714251886600) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245805) (lf 1098960780235784214) (lf 139105067245805) (lf 139105067245805)) (lf 918823944382414872))))) (node (node (node (node (node (lf 1335429) (lf 1144003925751349272) (lf 1335429) (lf 1335429)) (node (lf 30239992635415) (lf 8043699236229295472668) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 8781325793804024987656) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606910140) (lf 9224480004834669281302) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1179791) (lf 1080958479508570156) (lf 1179791) (lf 1179791)) (node (lf 4228341815) (lf 900815588220796974) (lf 4228341815) (lf 4228341815)) (node (lf 1056857) (lf 1098955282677645324) (lf 1056857) (lf 1056857)) (node (lf 3326229) (lf 1107996566926999588) (lf 3326229) (lf 3326229))) (node (node (lf 50029859676187) (lf 963880282359513160) (lf 50029859676187) (lf 50029859676187)) (node (lf 12101460473106039095304) (lf 88520081948684) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826572574827) (lf 1107963581578231822) (lf 69826572574827) (lf 69826572574827)) (node (lf 3211591) (lf 16375513170) (lf 3211591) (lf 3211591))) (node (node (lf 31338833174565) (lf 900799095546380304) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436448841) (lf 17248632906) (lf 5436448841) (lf 5436448841)) (node (lf 136905775308983) (lf 134148203888660) (lf 136905775308983) (lf 136905775308983)) (lf 3252619))) (node (node (node (lf 110510650499205) (lf 981870486714081308) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825541145) (lf 900815587817930782) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978075) (lf 129751499767816) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204310388927) (lf 10335322138) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 114908697059465) (lf 1116988376039227438) (lf 114908697059465) (lf 114908697059465)) (node (lf 1144019321196298414) (lf 1144052855897833596) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876131) (lf 84671925010446) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 134148203773990) (lf 3440927) (lf 3440927))) (node (node (lf 981886983818403986) (lf 117658683621454) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 58829979639883) (lf 270356) (lf 58829979639883) (lf 58829979639883)) (node (lf 111225898279995991998988336) (lf 1098960780235292692) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3408207) (lf 134148203774002) (lf 3408207) (lf 3408207))) (node (node (lf 129754989961356) (lf 7896026202248525037592) (lf 129754989961356) (lf 129754989961356)) (node (lf 1522266157846519874) (lf 141303619682354) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16712130805) (lf 909809593067274262) (lf 16712130805) (lf 16712130805)) (lf 3375485))) (node (node (node (lf 5033385995) (lf 116561319460894) (lf 5033385995) (lf 5033385995)) (node (lf 67624059232307) (lf 1144016568389681182) (lf 67624059232307) (lf 67624059232307)) (node (lf 1126021967331803290) (lf 8707502790911056789516) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162371) (lf 1098962979258925082) (lf 3162371) (lf 3162371))) (node (node (lf 151738242007061) (lf 136351522775160) (lf 151738242007061) (lf 151738242007061)) (node (lf 1548465) (lf 1135019264605536332) (lf 1548465) (lf 1548465)) (node (lf 131956697792680) (lf 1071934784022036494) (lf 131956697792680) (lf 131956697792680)) (node (lf 3424553) (lf 557106) (lf 3424553) (lf 3424553))) (node (node (lf 17044242358287) (lf 1117010366271782998) (lf 17044242358287) (lf 17044242358287)) (node (lf 44535388872717) (lf 1157562553255018518) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 134148203511828) (lf 2007157) (lf 2007157)) (node (lf 3539291) (lf 1126035154961088562) (lf 3539291) (lf 3539291))) (node (node (lf 7583703087) (lf 1134992876326076444) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 134151224066130) (lf 1761367) (lf 1761367)) (node (lf 69827243630651) (lf 129752439291926) (lf 69827243630651) (lf 69827243630651)) (lf 102265520676922))) (node (node (node (lf 774704907479523460) (lf 918826693899681832) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8389107771) (lf 9297942734051098345516) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 909804095509151756) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 15972810788) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1135007172595253302) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953868503918762827842) (lf 88519813005320) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 68726792233005) (lf 1107963581577969678) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522875) (lf 16778215492) (lf 3522875) (lf 3522875))) (node (node (lf 1319065) (lf 6420151563962208682000) (lf 1319065) (lf 1319065)) (node (lf 61028331806795) (lf 10805084198) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298262528114529304756) (lf 16509747220) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3244397) (lf 1107994367903809606) (lf 3244397) (lf 3244397))) (node (node (lf 16174686353) (lf 981883685282988060) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068439) (lf 7305550239107557474312) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 1062931982679834646) (lf 2072701) (lf 2072701)) (lf 1080953530431176720)))) (node (node (node (node (lf 106663500726404) (lf 774708756574732316) (lf 106663500726404) (lf 106663500726404)) (node (lf 93696104730989123407757334) (lf 9298113862040845713436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384969) (lf 9127100424) (lf 14564384969) (lf 14564384969)) (node (lf 69826975227999) (lf 909811792090529818) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1187857) (lf 107214464729134) (lf 1187857) (lf 1187857)) (node (lf 4228309039) (lf 9371927869829187059758) (lf 4228309039) (lf 4228309039)) (node (lf 2105567) (lf 909805195020632078) (lf 2105567) (lf 2105567)) (node (lf 3326231) (lf 409638) (lf 3326231) (lf 3326231))) (node (node (lf 32437673615371) (lf 1135017068199903304) (lf 32437673615371) (lf 32437673615371)) (node (lf 14564270279) (lf 10805690382) (lf 14564270279) (lf 14564270279)) (node (lf 62129856700463) (lf 9003083042754686468110) (lf 62129856700463) (lf 62129856700463)) (node (lf 3457353) (lf 134156257230956) (lf 3457353) (lf 3457353))) (node (node (lf 12416524425) (lf 6862891440528599253016) (lf 12416524425) (lf 12416524425)) (node (lf 7583965201) (lf 2105426) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371822294) (lf 1108019656671526932) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3375481))) (node (node (node (lf 110512261177481) (lf 92369915805726) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639145) (lf 837769590141796382) (lf 12416639145) (lf 12416639145)) (node (lf 50033349713947) (lf 137448081276936) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881521099733975230) (lf 129752707727386) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 114910844559497) (lf 107214598996022) (lf 114910844559497) (lf 114910844559497)) (node (lf 1056831) (lf 8043699252721969889338) (lf 1056831) (lf 1056831)) (node (lf 1941733) (lf 9529753614) (lf 1941733) (lf 1941733)) (node (lf 3178789) (lf 1062958370958917670) (lf 3178789) (lf 3178789))) (node (node (lf 33537051025429) (lf 136350381572174) (lf 33537051025429) (lf 33537051025429)) (node (lf 99740291233317385855918146) (lf 10805084180) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132507192107217) (lf 84665750994964) (lf 132507192107217) (lf 132507192107217)) (node (lf 3227987) (lf 1107994367903711282) (lf 3227987) (lf 3227987))) (node (node (lf 11142328850567662002190) (lf 783712100156686364) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 64327135158341) (lf 141303619682372) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130745) (lf 10066640918) (lf 16712130745) (lf 16712130745)) (lf 3473789))) (node (node (node (lf 24740957921293) (lf 119852807774238) (lf 24740957921293) (lf 24740957921293)) (node (lf 67623924949019) (lf 119852807864350) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369947) (lf 9395404812) (lf 8389369947) (lf 8389369947)) (node (lf 3227907) (lf 9076707896060143026202) (lf 3227907) (lf 3227907))) (node (node (lf 47832447000599) (lf 139650057658494) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515681) (lf 9298239989218691383372) (lf 1515681) (lf 1515681)) (node (lf 8255283307) (lf 111060204470286) (lf 8255283307) (lf 8255283307)) (node (lf 3457327) (lf 15838576690) (lf 3457327) (lf 3457327))) (node (node (lf 52228882915343) (lf 1117012565295038554) (lf 52228882915343) (lf 52228882915343)) (node (lf 100344827939109294114947140) (lf 891797397272313882) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104664576213) (lf 5503238164) (lf 139104664576213) (lf 139104664576213)) (node (lf 3440993) (lf 111056177938500) (lf 3440993) (lf 3440993))) (node (node (lf 3288670225) (lf 8043537106642709839900) (lf 3288670225) (lf 3288670225)) (node (lf 52232641470487) (lf 1157555961956515948) (lf 52232641470487) (lf 52232641470487)) (node (lf 13946297033705294348346) (lf 137449020801046) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 756694357259911184))) (node (node (node (lf 918828892453707908) (lf 1080956280485314600) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685107381) (lf 918828887218683948) (lf 12685107381) (lf 12685107381)) (node (lf 8523604047) (lf 108861046964236) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 4563812388) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107194376) (lf 102265520767034) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1630279) (lf 88519813251080) (lf 1630279) (lf 1630279)) (node (lf 139104396091565) (lf 1107963581578117134) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440961) (lf 130855172161606) (lf 3440961) (lf 3440961))) (node (node (lf 319523) (lf 702640708720492560) (lf 319523) (lf 319523)) (node (lf 52232104534031) (lf 409633) (lf 52232104534031) (lf 52232104534031)) (node (lf 69827109511223) (lf 130849266090004) (lf 69827109511223) (lf 69827109511223)) (node (lf 3375473) (lf 9224471024023693590598) (lf 3375473) (lf 3375473))) (node (node (lf 1378133375436873762) (lf 7379535384781250838556) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1108007568621101206) (lf 8781289765007005958152) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727329366109) (lf 891795195094941718) (lf 68727329366109) (lf 68727329366109)) (lf 783715955561054232)))) (node (node (node (node (lf 22541666230281) (lf 837759151358033948) (lf 22541666230281) (lf 22541666230281)) (node (lf 135252682408119) (lf 9298140883638609985564) (lf 135252682408119) (lf 135252682408119)) (node (lf 16711885013) (lf 891787497707978760) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711701987074490430) (lf 84665751093274) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 82209907356971112272592904) (lf 918829992434565166) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8523341871) (lf 954865387664212026) (lf 8523341871) (lf 8523341871)) (node (lf 1777825) (lf 82472901722126) (lf 1777825) (lf 1777825)) (node (lf 3490073) (lf 671782) (lf 3490073) (lf 3490073))) (node (node (lf 10404224882845128286218) (lf 963882481382768716) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 972891882211819656) (lf 909805198712061966) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13503521126143666798638) (lf 10066509844) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3195211) (lf 135255903092846) (lf 3195211) (lf 3195211))) (node (node (lf 59926403915789) (lf 837753097467183128) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948553) (lf 16375881844) (lf 16174948553) (lf 16174948553)) (node (lf 1144050111280234678) (lf 84672461881366) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3473785))) (node (node (node (lf 900812294115631236) (lf 13087703070) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416622745) (lf 918836583665713182) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357895706) (lf 1107960283043233800) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056895) (lf 137449289236506) (lf 1056895) (lf 1056895))) (node (node (lf 7674638256168252850312) (lf 12080930894) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1056817) (lf 8043735281518988918842) (lf 1056817) (lf 1056817)) (node (lf 16711983305) (lf 1071934784022020110) (lf 16711983305) (lf 16711983305)) (node (lf 3309861) (lf 111056177938470) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736280084) (lf 981901277938794580) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385788735498) (lf 10805198868) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177937) (lf 1071941381091704852) (lf 16175177937) (lf 16175177937)) (node (lf 3391829) (lf 1071967769371164722) (lf 3391829) (lf 3391829))) (node (node (lf 130854635831471) (lf 900805692213149724) (lf 130854635831471) (lf 130854635831471)) (node (lf 51132995510293) (lf 1071965573770756166) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445854497302812229816) (lf 82468875321366) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 3383707))) (node (node (node (lf 9887797112474236461066) (lf 138549404860446) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 104466222637210) (lf 1117012562409111582) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241820701) (lf 84671790792716) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 111055640772644) (lf 3293443) (lf 3293443))) (node (node (lf 1252047979033116695) (lf 918834390481076278) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9445588753034933305504) (lf 88519813898248) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255266891) (lf 134149948997646) (lf 8255266891) (lf 8255266891)) (node (lf 3277107) (lf 16778215474) (lf 3277107) (lf 3277107))) (node (node (lf 86441664369572614550798350) (lf 1135039055815114787) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 114912724082829) (lf 10805084196) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028021) (lf 409620) (lf 139104933028021) (lf 139104933028021)) (node (lf 3539297) (lf 1071986461069115460) (lf 3539297) (lf 3539297))) (node (node (lf 11879702697) (lf 7822194192156302082076) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 5534653800828964536328) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067032763) (lf 82468875419670) (lf 139105067032763) (lf 139105067032763)) (lf 819744752043212816))) (node (node (node (lf 25840603766799) (lf 98967590559788) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058221) (lf 1135001672419491884) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 130851279847436) (lf 17114587355) (lf 17114587355)) (node (lf 3375377) (lf 5503483940) (lf 3375377) (lf 3375377))) (node (node (lf 828750302635278472) (lf 981886979388497978) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1468220762757849154) (lf 1098966828892192776) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 130307497500845) (lf 9076689875064563744782) (lf 130307497500845) (lf 130307497500845)) (node (lf 3547567) (lf 13556662346) (lf 3547567) (lf 3547567))) (node (node (lf 160531650748450) (lf 8043483056850111528976) (lf 160531650748450) (lf 160531650748450)) (node (lf 100948774286038799349235726) (lf 1318980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1684415537923153974) (lf 909835981346619412) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3482023) (lf 8781713139655863271498) (lf 3482023) (lf 3482023))) (node (node (lf 16376070325) (lf 7896044218846057807900) (lf 16376070325) (lf 16376070325)) (node (lf 1777753) (lf 1107960283042840584) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658288700) (lf 9224263832052555104278) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 837759151089598488)))) (node (node (node (node (lf 1188972293469110281) (lf 918823944650850332) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1515577) (lf 837764092583575582) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 9127215112) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824415) (lf 1071941381091803162) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 79724190736521) (lf 963865988708352046) (lf 79724190736521) (lf 79724190736521)) (node (lf 17114325179) (lf 1144026467618766924) (lf 17114325179) (lf 17114325179)) (node (lf 876579) (lf 675618014934253582) (lf 876579) (lf 876579)) (node (lf 3391773) (lf 16509747238) (lf 3391773) (lf 3391773))) (node (node (lf 120409073868947) (lf 1117004868713644108) (lf 120409073868947) (lf 120409073868947)) (node (lf 43435877294091) (lf 1098966829294845966) (lf 43435877294091) (lf 43435877294091)) (node (lf 139654084812974) (lf 909809593067159572) (lf 139654084812974) (lf 139654084812974)) (node (lf 3391821) (lf 137455463252086) (lf 3391821) (lf 3391821))) (node (node (lf 130304812884109) (lf 810742501127585816) (lf 130304812884109) (lf 130304812884109)) (node (lf 50033618231379) (lf 16778535034) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259515448) (lf 10066624534) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 3219847))) (node (node (node (lf 1812045835) (lf 109962102112286) (lf 1812045835) (lf 1812045835)) (node (lf 16711622809) (lf 981886979388424222) (lf 16711622809) (lf 16711622809)) (node (lf 138003407790235) (lf 639588115450806284) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105599) (lf 1107970178647736346) (lf 2105599) (lf 2105599))) (node (node (lf 46731190542357) (lf 117660831875158) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564849) (lf 9298140900131284402234) (lf 1564849) (lf 1564849)) (node (lf 16174882985) (lf 891790796242862094) (lf 16174882985) (lf 16174882985)) (node (lf 3227943) (lf 135247849734182) (lf 3227943) (lf 3227943))) (node (node (lf 87971467575436) (lf 1135023665269669972) (lf 87971467575436) (lf 87971467575436)) (node (lf 1679437) (lf 10067386390) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 4563697684) (lf 16577896691) (lf 16577896691)) (node (lf 3473751) (lf 129749620506674) (lf 3473751) (lf 3473751))) (node (node (lf 1450033) (lf 963856087935860764) (lf 1450033) (lf 1450033)) (node (lf 1769685) (lf 1157554860163170378) (lf 1769685) (lf 1769685)) (node (lf 68727732002907) (lf 10066886678) (lf 68727732002907) (lf 68727732002907)) (lf 3506559))) (node (node (node (lf 112710479126669) (lf 98967322124328) (lf 112710479126669) (lf 112710479126669)) (node (lf 137451705688218) (lf 8043618178033072422952) (lf 137451705688218) (lf 137451705688218)) (node (lf 1826911) (lf 76971317166092) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 13288128548) (lf 3449251) (lf 3449251))) (node (node (lf 963870386017198226) (lf 963877534855512118) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 680003) (lf 111061479989322) (lf 680003) (lf 680003)) (node (lf 59930564993069) (lf 891790796242960398) (lf 59930564993069) (lf 59930564993069)) (node (lf 3359035) (lf 15838576708) (lf 3359035) (lf 3359035))) (node (node (lf 270365) (lf 1135043456478969976) (lf 270365) (lf 270365)) (node (lf 114362968260748) (lf 311329) (lf 114362968260748) (lf 114362968260748)) (node (lf 9298276040563618513108) (lf 671764) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3260771) (lf 8707773038774536716358) (lf 3260771) (lf 3260771))) (node (node (lf 11879686289) (lf 8043564128240474112028) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 5682236760618164142088) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663513274) (lf 1125982378402398230) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 954852740864573456))) (node (node (node (lf 43432789794827) (lf 94568939372588) (lf 43432789794827) (lf 43432789794827)) (node (lf 16980091053) (lf 8043618181331607306286) (lf 16980091053) (lf 16980091053)) (node (lf 778329) (lf 1062926485121548300) (lf 778329) (lf 778329)) (node (lf 3522833) (lf 1107994367903711268) (lf 3522833) (lf 3522833))) (node (node (lf 972878685320454280) (lf 1135009371618508858) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1646665) (lf 9395511308) (lf 1646665) (lf 1646665)) (node (lf 1080994217999302828) (lf 9076707889463073259534) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3260741) (lf 135253487173706) (lf 3260741) (lf 3260741))) (node (node (lf 1324087979945549858) (lf 918813493921300496) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5436465229) (lf 17248600134) (lf 5436465229) (lf 5436465229)) (node (lf 136905775538391) (lf 1098989367538040852) (lf 136905775538391) (lf 136905775538391)) (node (lf 3277173) (lf 9224471026222716846154) (lf 3277173) (lf 3277173))) (node (node (lf 31339772796967) (lf 9297996768450533867548) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 675614715459846152) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245757) (lf 1107967979624742934) (lf 139105067245757) (lf 139105067245757)) (lf 89620398850072))))) (node (node (node (node (node (lf 1597573) (lf 89620666892316) (lf 1597573) (lf 1597573)) (node (lf 65424633258023) (lf 9298077833243826683932) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973286937) (lf 9076473698983914684424) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609204256956) (lf 10335059994) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 11678122127) (lf 1135001675037114412) (lf 11678122127) (lf 11678122127)) (node (lf 4228341807) (lf 9298077843139431333934) (lf 4228341807) (lf 4228341807)) (node (lf 106390194915959185433296928) (lf 9529622542) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211543) (lf 1126010965704917028) (lf 3211543) (lf 3211543))) (node (node (lf 32437539397643) (lf 981894680869027912) (lf 32437539397643) (lf 32437539397643)) (node (lf 12101460473106039078920) (lf 141296640081932) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129856929839) (lf 8781713106670514438158) (lf 62129856929839) (lf 62129856929839)) (node (lf 3293511) (lf 16509747282) (lf 3293511) (lf 3293511))) (node (node (lf 22542605918217) (lf 7822320286348798918672) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448785) (lf 671777) (lf 5436448785) (lf 5436448785)) (node (lf 140204310421719) (lf 1071986461069115412) (lf 140204310421719) (lf 140204310421719)) (lf 3277175))) (node (node (node (lf 110512261111941) (lf 981891931620196380) (lf 110512261111941) (lf 110512261111941)) (node (lf 8120639529) (lf 981880382318559262) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905947) (lf 130851011411976) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310257855) (lf 108861986488346) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 114910844559503) (lf 1135002774548742190) (lf 114910844559503) (lf 114910844559503)) (node (lf 516157) (lf 8043618185729653817398) (lf 516157) (lf 516157)) (node (lf 1990851) (lf 7305604285601620901902) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 135247849619494) (lf 3473695) (lf 3473695))) (node (node (lf 119859250946194) (lf 117660831105102) (lf 119859250946194) (lf 119859250946194)) (node (lf 50033081278475) (lf 1318932) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323012656) (lf 1107967979624251412) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3457359) (lf 909835981346619442) (lf 3457359) (lf 3457359))) (node (node (lf 1062952877965025420) (lf 8043618169236979400728) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1744981) (lf 141304022384690) (lf 1744981) (lf 1744981)) (node (lf 136905775554777) (lf 82468875304982) (lf 136905775554777) (lf 136905775554777)) (lf 3391869))) (node (node (node (lf 9814001127880497659915) (lf 117658683621406) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 67624059232283) (lf 109956397858846) (lf 67624059232283) (lf 67624059232283)) (node (lf 137453651968154) (lf 8781289767206029213708) (lf 137453651968154) (lf 137453651968154)) (node (lf 3187075) (lf 1107970178647883802) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 136352529547384) (lf 1237015) (lf 1237015)) (node (lf 1548449) (lf 8855392030659290234956) (lf 1548449) (lf 1548449)) (node (lf 136354744303784) (lf 9529868302) (lf 136354744303784) (lf 136354744303784)) (node (lf 3391789) (lf 13288128562) (lf 3391789) (lf 3391789))) (node (node (lf 34636696870935) (lf 1135024764781297750) (lf 34636696870935) (lf 34636696870935)) (node (lf 59929625468997) (lf 88521021112346) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727597867093) (lf 137447141048340) (lf 68727597867093) (lf 68727597867093)) (node (lf 3318163) (lf 909835981346619460) (lf 3318163) (lf 3318163))) (node (node (lf 3288703017) (lf 1144000075715035164) (lf 3288703017) (lf 3288703017)) (node (lf 48934106587159) (lf 135250735710290) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827243499579) (lf 130851950936086) (lf 69827243499579) (lf 69827243499579)) (lf 734170311808974864))) (node (node (node (lf 918820095555379332) (lf 92369916117032) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4094009373) (lf 837768498280611884) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1062926485121449996) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 16375513124) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301653) (lf 1144014371850010678) (lf 31337759301653) (lf 31337759301653)) (node (lf 1459208065542299714) (lf 88519813136392) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 13429788193594314408012) (lf 909805195021025294) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3350935) (lf 111063962566726) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 7379382255796850196496) (lf 1319057) (lf 1319057)) (node (lf 61028197556295) (lf 108862456250406) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298276040562678857908) (lf 16778215444) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3244399) (lf 8781713137456840015942) (lf 3244399) (lf 3244399))) (node (node (lf 8855234388183685070992) (lf 6863008536317934354460) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804116066455) (lf 7453124191697502322696) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084845) (lf 1098960780235669526) (lf 68727732084845) (lf 68727732084845)) (lf 89620398456856)))) (node (node (node (node (lf 9463472261) (lf 783715955829489692) (lf 9463472261) (lf 9463472261)) (node (lf 135802102669463) (lf 8043744272225569259548) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885015) (lf 9127116808) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634747966) (lf 84667898560538) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 9346855575561) (lf 819750800632234030) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228309023) (lf 9298239972726016966702) (lf 4228309023) (lf 4228309023)) (node (lf 1826977) (lf 1062927584632930318) (lf 1826977) (lf 1826977)) (node (lf 3375385) (lf 557094) (lf 3375385) (lf 3375385))) (node (node (lf 50029859659787) (lf 1144024267454660680) (lf 50029859659787) (lf 50029859659787)) (node (lf 13490512009) (lf 9530515470) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324303) (lf 9076870019049658892302) (lf 69826438324303) (lf 69826438324303)) (node (lf 3490121) (lf 135255768875116) (lf 3490121) (lf 3490121))) (node (node (lf 101166882300040) (lf 7526974227183351070744) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027432137) (lf 15839010924) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371822262) (lf 1126034055449444372) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 94568939094046) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639129) (lf 963870381587218462) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694811) (lf 1107960283043086344) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099197104318) (lf 130852219371546) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6493974569610265067656) (lf 102266662314042) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 499761) (lf 981886979388588090) (lf 499761) (lf 499761)) (node (lf 2007269) (lf 78068681310222) (lf 2007269) (lf 2007269)) (node (lf 3195173) (lf 1071965570347876390) (lf 3195173) (lf 3195173))) (node (node (lf 51129237069845) (lf 138549404860494) (lf 51129237069845) (lf 51129237069845)) (node (lf 99739700883462732043010058) (lf 108862456250388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192107185) (lf 84666958954516) (lf 132507192107185) (lf 132507192107185)) (node (lf 3277139) (lf 1126008766681628722) (lf 3277139) (lf 3277139))) (node (node (lf 131403519221903) (lf 98966515728412) (lf 131403519221903) (lf 131403519221903)) (node (lf 46734814781461) (lf 137449758998596) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114393) (lf 82467935797270) (lf 16712114393) (lf 16712114393)) (lf 3506557))) (node (node (node (lf 42333143965709) (lf 119859854393374) (lf 42333143965709) (lf 42333143965709)) (node (lf 11585104751533025091610) (lf 981901273039798302) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869853) (lf 1098955282677137420) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 9224281848650087874586) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 139651064430718) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105529) (lf 1135039055815114830) (lf 2105529) (lf 2105529)) (node (lf 7315742795) (lf 9530130446) (lf 7315742795) (lf 7315742795)) (node (lf 3162419) (lf 15972810802) (lf 3162419) (lf 3162419))) (node (node (lf 52231030431771) (lf 1135026963804553306) (lf 52231030431771) (lf 52231030431771)) (node (lf 100344827939109294114947084) (lf 1157562553523453978) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664576181) (lf 134148203528212) (lf 139104664576181) (lf 139104664576181)) (node (lf 3473761) (lf 1126010965704917060) (lf 3473761) (lf 3473761))) (node (node (lf 7583703081) (lf 810742501396021276) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003847) (lf 1126029660020228204) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140467) (lf 82467935895574) (lf 140204713140467) (lf 140204713140467)) (lf 774708755769425936))) (node (node (node (lf 1171471) (lf 1116985077504344104) (lf 1171471) (lf 1171471)) (node (lf 12685107373) (lf 9150503889449974857772) (lf 12685107373) (lf 12685107373)) (node (lf 6375989279) (lf 111060070252556) (lf 6375989279) (lf 6375989279)) (node (lf 3244301) (lf 111055640870948) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 954865386523361338) (lf 101715094462601) (lf 101715094462601)) (node (lf 47834058006599) (lf 88519813398536) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507057627309) (lf 891790797048430606) (lf 132507057627309) (lf 132507057627309)) (node (lf 3473729) (lf 134153707094086) (lf 3473729) (lf 3473729))) (node (node (lf 417827) (lf 6862891436130552741904) (lf 417827) (lf 417827)) (node (lf 61028197556239) (lf 1318962) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528440148023) (lf 134148203626516) (lf 66528440148023) (lf 66528440148023)) (node (lf 3408241) (lf 9224480031222948347974) (lf 3408241) (lf 3408241))) (node (node (lf 12617973941) (lf 7527109337371195686940) (lf 12617973941) (lf 12617973941)) (node (lf 1108004270018969750) (lf 9224011622776840503304) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727329366077) (lf 8707754997987748134934) (lf 68727329366077) (lf 68727329366077)) (lf 98966986489880)))) (node (node (node (node (lf 40133852274697) (lf 837755297094647836) (lf 40133852274697) (lf 40133852274697)) (node (lf 1107989974287310998) (lf 9371927859933582409756) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564368537) (lf 74772293926920) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889967) (lf 84666959052826) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 82209907429036952849072140) (lf 95668451000366) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341855) (lf 981886985428484154) (lf 8523341855) (lf 8523341855)) (node (lf 2105553) (lf 675618012786769934) (lf 2105553) (lf 2105553)) (node (lf 3522841) (lf 15838576678) (lf 3522841) (lf 3522841))) (node (node (lf 10404368998033204142090) (lf 981896879892283468) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1663051) (lf 88520216166414) (lf 1663051) (lf 1663051)) (node (lf 13503584176538449985582) (lf 82466727706644) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3244363) (lf 137454926381166) (lf 3244363) (lf 3244363))) (node (node (lf 59927477723149) (lf 83568118448152) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027399313) (lf 17248977012) (lf 14027399313) (lf 14027399313)) (node (lf 2039929) (lf 693636809342795798) (lf 2039929) (lf 2039929)) (lf 3506553))) (node (node (node (lf 900812294652502148) (lf 100066497314846) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16711622837) (lf 102259816349726) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356811) (lf 1098953083654389768) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056893) (lf 84666959151130) (lf 1056893) (lf 1056893))) (node (node (lf 7674638256168252833928) (lf 116560313475156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96718788214909369626001440) (lf 8043744288718243676218) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15369576617) (lf 9529769998) (lf 15369576617) (lf 15369576617)) (node (lf 3326245) (lf 1071967769371164710) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663781805736280076) (lf 981901280086278228) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13691871426) (lf 134151224066068) (lf 13691871426) (lf 13691871426)) (node (lf 16175177905) (lf 1098962979258581012) (lf 16175177905) (lf 16175177905)) (node (lf 3539285) (lf 1098989367538040882) (lf 3539285) (lf 3539285))) (node (node (lf 130853696299150) (lf 918820090991067164) (lf 130853696299150) (lf 130853696299150)) (node (lf 64327135043605) (lf 1157562556476244038) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 1071939182068547606) (lf 2056315) (lf 2056315)) (lf 3408255))) (node (node (node (lf 9887797121271134789642) (lf 139648916504606) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 137451705696443) (lf 1135026961187029022) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369933) (lf 9395535884) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 5503238180) (lf 3318163) (lf 3318163))) (node (node (lf 118207768879251) (lf 100066497511478) (lf 118207768879251) (lf 118207768879251)) (node (lf 565315) (lf 88520082333708) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 135249460641806) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 13288128580) (lf 3309875) (lf 3309875))) (node (node (lf 86441664369572614550765582) (lf 1135039058432458864) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 130305886871693) (lf 17247535140) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641074869) (lf 557076) (lf 136905641074869) (lf 136905641074869)) (node (lf 3162467) (lf 1108015258624950340) (lf 3162467) (lf 3162467))) (node (node (lf 11879702673) (lf 8043555121041219354652) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151126) (lf 76974940848136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578660539) (lf 1062931982679687190) (lf 140204578660539) (lf 140204578660539)) (lf 900809545336029200))) (node (node (node (lf 43432789811215) (lf 819749701120606252) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058205) (lf 8855392013067104190508) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 134149814779916) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 130849266237476) (lf 3440913) (lf 3440913))) (node (node (lf 972865490711134344) (lf 981891933633462330) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 117661167575234) (lf 1107974028146950152) (lf 117661167575234) (lf 117661167575234)) (node (lf 139104127393965) (lf 909805195557945358) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178821) (lf 129755928952906) (lf 3178821) (lf 3178821))) (node (node (lf 30239724216359) (lf 774698303697960976) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465358) (lf 1056836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1684412239320891446) (lf 1098987168514752532) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3506545) (lf 9224434997425697816650) (lf 3506545) (lf 3506545))) (node (node (lf 16376103093) (lf 8043618171436002656284) (lf 16376103093) (lf 16376103093)) (node (lf 5973401685) (lf 675614713446580232) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672121417788) (lf 909809593604456470) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 878304192119652376)))) (node (node (node (node (lf 1188989886728896521) (lf 89620667285532) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3825655849) (lf 918828887084204062) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 9127362568) (lf 1794139) (lf 1794139)) (node (lf 140204578824383) (lf 1107970178647638042) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 97316511015053) (lf 963877534318641198) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292335) (lf 1080980470881976404) (lf 12819292335) (lf 12819292335)) (node (lf 194620672196642) (lf 8781325797102559870990) (lf 194620672196642) (lf 194620672196642)) (node (lf 3490077) (lf 16778215462) (lf 3490077) (lf 3490077))) (node (node (lf 102265051635858) (lf 1135019267223158860) (lf 102265051635858) (lf 102265051635858)) (node (lf 58829979623499) (lf 1107974028549603342) (lf 58829979623499) (lf 58829979623499)) (node (lf 16108085422) (lf 82468875190292) (lf 16108085422) (lf 16108085422)) (node (lf 3457357) (lf 111055641018418) (lf 3457357) (lf 3457357))) (node (node (lf 103365905588364) (lf 7527046284777389129752) (lf 103365905588364) (lf 103365905588364)) (node (lf 12470404365078758056002) (lf 17249026170) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 113643749955258445950812216) (lf 82466727821334) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3244411))) (node (node (node (lf 5033271307) (lf 112161125400606) (lf 5033271307) (lf 5033271307)) (node (lf 9150418326558640242840) (lf 1080966172666970142) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 137453853434058) (lf 78074720927756) (lf 137453853434058) (lf 137453853434058)) (node (lf 2105597) (lf 891797393312874522) (lf 2105597) (lf 2105597))) (node (node (lf 151734483877909) (lf 119858848358490) (lf 151734483877909) (lf 151734483877909)) (node (lf 1564833) (lf 9371927876426256826426) (lf 1564833) (lf 1564833)) (node (lf 16711753897) (lf 909805195020779534) (lf 16711753897) (lf 16711753897)) (node (lf 3260711) (lf 137447141425190) (lf 3260711) (lf 3260711))) (node (node (lf 103364831715482) (lf 1144030864524427348) (lf 103364831715482) (lf 103364831715482)) (node (lf 59928551710789) (lf 1062938032812687382) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 111055640756244) (lf 16846332147) (lf 16846332147)) (node (lf 3539287) (lf 135247849734194) (lf 3539287) (lf 3539287))) (node (node (lf 3288719405) (lf 981870486713778204) (lf 3288719405) (lf 3288719405)) (node (lf 16376332501) (lf 1071967769371164705) (lf 16376332501) (lf 16376332501)) (node (lf 68727732002875) (lf 108861718052886) (lf 68727732002875) (lf 68727732002875)) (lf 3539327))) (node (node (node (lf 112711552868493) (lf 819747502097350696) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548349) (lf 7822320299542938452008) (lf 1548349) (lf 1548349)) (node (lf 6376087639) (lf 1062926485121433612) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 13556596772) (lf 3482023) (lf 3482023))) (node (node (lf 117659959230615) (lf 981884785264377910) (lf 117659959230615) (lf 117659959230615)) (node (lf 1630403) (lf 141303619682337) (lf 1630403) (lf 1630403)) (node (lf 68727060930637) (lf 909805195020877838) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 15972810820) (lf 3391803) (lf 3391803))) (node (node (lf 270361) (lf 1144050655733727352) (lf 270361) (lf 270361)) (node (lf 1062963875027697804) (lf 1318950) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9298276040563618513076) (lf 15838576660) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3309923) (lf 9002920943954426413126) (lf 3309923) (lf 3309923))) (node (node (lf 16174686381) (lf 9371729701549977747484) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 639585916427550728) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052860663316666) (lf 891795194289618966) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 963859940119330832))) (node (node (node (lf 43433863667727) (lf 954857689941966892) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091037) (lf 8855274920576303972398) (lf 16980091037) (lf 16980091037)) (node (lf 778321) (lf 1098955282677383180) (lf 778321) (lf 778321)) (node (lf 3178773) (lf 1126008766681628708) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1144016570873266234) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 10805673996) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135039063399170220) (lf 1062927584633438222) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3293509) (lf 137452510462026) (lf 3293509) (lf 3293509))) (node (node (lf 1324087980348203042) (lf 981863889644011536) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 5436465225) (lf 13556596769) (lf 5436465225) (lf 5436465225)) (node (lf 136905775538359) (lf 1107996566926999572) (lf 136905775538359) (lf 136905775538359)) (node (lf 3309941) (lf 1099008059235991634) (lf 3309941) (lf 3309941))) (node (node (lf 31339772796951) (lf 9371783744745506291740) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973385289) (lf 7305586267904576503816) (lf 5973385289) (lf 5973385289)) (node (lf 139104664527037) (lf 9003083047152732979222) (lf 139104664527037) (lf 139104664527037)) (lf 954852741401444376))))))
set_option maxRecDepth 524288 in
private def p32339 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2edc8318bd2a0cb179c5525063879e2f2a0f6c16f03d90bc616c82f0a01b05d4356c49f201a1ab2813c16b204d41862658fb4a0bf011432847678f0a1d9a82ec4df1539416e0b78fa882ff0b640b6817e968b2e9c1028b44956702e40704ab19586190c31e8ab10a162aca7cbc2d91f2d41663ae83a48e631cc41d25057805a021235dc6bb02f92a4e5cd82d305820b3c1648b6315263fc23b0c761093d3e4e2e385c115492b0e289850d154529b603b8079144d261624f8f9305e11c4654e86430c7e2b0c2848a6d09c22b12339ca25130919360a2808100021934339469782ba02f411280ec8ab31c4434b454d8a9a1564255505588ee0fa2829c39903ca02d2828c27f0c09413e1c7849a8a4f18ec293504d872e02ca825c55b0c05412631f82370aaa16d20a1c1630285411e13585f6a08b1a843475043897212ec01a435185c60e141a85031890e40c40ab413982c2013c22c81388cf308a420484870cf203a2820c41101f13f6e2a085dc8d871b0c0be46ab9fb61aaa27fc19f06ba13fa388c6f50e2140b605e8455205940fe3bb867b8ea619ea819c1d1071a025a552c63f0c7a1a74552500f832201b27f2c53d16e312bc2554abf88b640cc2fc8a178f5e1a7e3a9869e93ff0b5c80749df8a7a12aa4e3c9df142e27fc08889c693bf277c5228105157d0b960b582e4969f0b7c19d4b4b96962e7c1268b708d5718fc31e85de8cc7198c3554a91896213ea546cfe50a51277e085810314b11a4631e89df0c7e18f45488a8d169e2a0a09ac40102ba08a405e80ed0d2204d281ec19f09f540b60af902c8d271e4c3494aa38c8618f416782c903de2a8a81dc6ed056d40e634e85608ea31d4415b50378d261e4c33b46db8f6a1b6a81ac7970d2b1d4c34a503384d604e2818c6a10e9140be24386798d261e4c3a6465f8cbe19e23b6c76d0d431ed4350502d81da1a4409c502b8af21b443c1c79d0f0540a624385a30cba1d3254ec63d0d3a2a72813c2eb202605ca33ec6630cf940967c9849e8ac3190431f8493077a1582811c6410c86130a549c215040e2a4a810c6f705d51d5e3ab849e9f1b127c7c683308d3b0b3c16481ee8d231a743d486908ee7197c3b9501f801e069a80ec6410c7a163a386c7950acf1dd438645618ace12842b04771801e0032385c70b0f261dc2549c63d059e0b240f78a92a03702e400650199f3e1c0a80bc1d1071a14a280ac26b08b6168c2fc878f0f4f1ea43d342e585ca1c0435b8174a0271ad437fc7470dfd40463318696804f009c0064b4f821617045a7500f85ce1bde24f86f7201b1e6c3ab500b85b6010c198500984ae049a397c3a50ca3000439787690ca11c1600f86b90ccb1e6c332417f8d7605fa361c6c30e0a0bca803c1db031d2766803826504c22762803c9d104d227f217dc2df05f5401613b813f82c604fa39ac4870e6a0ee2800c48720021842801c4871fd240063d987489fff058c138829905a92a161658a47857606ca4c9c07900ee264a4d0c53f0955265e4cb807513411bae37582b6944b291c03c80771449291e523807515093ff616f800c9aa308146a84ffb8a8216323c8c6630ea9197632e87908ea31bac363c7a90d8d1cd63a587a90e6919863308751090d1c863a987208f671ed43d946878f3a1a1a7fcc1190e5a1a663c2869896af2d5c5aa82d49fef15042554ff584ea07c27f9c4ad095503d60b280f49fe32dc45b782d496c72d7c5b182d49fdf0a6412a4b2b964e2cac16a40fb82ca03ea7f6c7170e593fae30b85948dbb1ed436e42f785be0bda30ac63508da18527f4c6350c293f9e31d85271fcb0adc3b987750ddd1e7e3c2879e9fc7121c3a087b50e911ce63da87388e471ed439146578e62152c32b877e8ec71e6c3b147598eb2127a568c6bf0d131da43444a878c8618fc31e8ad10a162b3a531c63f14c62a1a588c1ab16213f8600783628e0f1d1c383465b8cb61b0a382c65b0e11192e32582d90e0a0bd27efc2dd1fad19c63ce86708dab1c1c3a386c08ca71b543298fdd8ca200027edc48d08813f66321863d0a353f5e17a83a51fab1c143ce872a8e2f1e1438b4fd3807a3f4617586478dee191c322c64500013f3e37b879b0d9d3ede0b68fb68d6f196c35b43a385ba0e8a7e6cf9f0e513e660008f9902e919fe3cd867e9f7b05b47de4fcb840e0f3c7e04fc98e8e1cc23aec75d093d3f1e24f83a30ebb1d747e2c7690e5d1aee24f86bb0f3a1d627e1c2550bb93f0616e83a503da3efe39887470dad3ef60d5817e9f53127c7d481ec9f77124c1e14fb9825603127dbc20703d93ed63ae849e9f671b3c7d8c79b0d593ebe0f7855e8cdb1e6c3364fad85b6133c3274f8d9f1a1c5a7d5c49f03d63ea63ae8fa78ed21b52326c7850c993e7604e80869f1f3e3c19a4a638c8618fc7ce8a628e331d1c38c4fa585b60cfc199464f86661c5c3278fa38c9a00027c7cf8f0e2d3e867c887149f3f1e6c37b4f9d8c8618fc27184e5151d3e560bf8a659f2a1aea531ca6509be298a7cdc49f0ebe195632b865500013e66356879b0c89015e09580569f2f0bd43828f958c96192632480009f271d647c8c79d0e093e2e7c58b7c9f1f193c3adc75b093d3e363c2875a9f170d9c5c24f898f3a1aea5d8c2d905b62ec27c3c16d16c53e162658b909f0705b40bf41e982de07a21cfc2dd073d) (ReplayFast.packedGroup 6 0xd7427d8063221e123416482c10a86150421f82570d560bec091858916962ac453c86910a1229fa355c3e705f5150e4c284a10c7e190c27c849706ba13ec03082df0952003481c82c90582150c5be80b904aa1aaa5bec985092612341f68b7d05ed1416282849ea2173efc1d1502382e22ec63578f8902f92df625082d3059e408c187818e930b440c4c28b9294cb29940be4985895a190c32084c105fa442c5d8911316fa0d9c2698b5302d62612889d10b17094446321863f207b0b4c164903ca21f440c5c950af878a42ba27fc6430c7e125c16982c909fd44361ab8336a217190c31f82d3059212b427d84f906ae067a884c3d120d5441e80c82f0a20b0bc485b8702a207190c31e851ca20312b481150ff82c21d24378865f0d26026415880eca1fb076429d50fb85fa131287cc29f21ef08bc10a50f581160214879c1d7016d15de2cb8576a1e33f241d250ef879e0bd2876c20702f943ae0fd905aa1d3082c0be4c978416325a873c20903d9431e16d90c6960f2c1c58282d4a1cb0cfc83550e38a7e156c2f050e1875a152a86fc20703d143760c0817aa1b7105c07c50d983be14ea86bc7870d7d43562f7844d0de5429e1e990a6a1a70f3c17950d18e2e0cca867d0790f09433628f81e5010d191e16d864720f9432e1d090c985fa0f1417b50c7a0da42d27e7cfcf03d543162f185db04e6181a861c44905d543060078036a17f08c42da50bda17a019a184c30905f1086e173901302e1086610d82bb04310f2618083c905e542f613d81a0a1770f1417950b98416081c64b4bfb840e2fea85bcf9f05cd42d632382e6a1670da438382f4a1630e4429d50af8e0e0bca856c12102c6126a855c3b107412dc629f8b70a15308240f450a784160352852c2290de5428e0c38170a04b40941b382f4a1431a1c06a509f9f8a0e9284ec6a9056d1b8e35486e2a1371c9c3a44f8d85b60cfc7c65099881e16d284bc41f074942567e28784a1270854848c22f01b5423e04e8034932f265c24f4fa186d20cc47d082f4a11b3f541d0508b8caa422636b81e884a7094412950878a7e178c2f0861f0bfa0b52129c25305a942162e784aaa107187428d478f8f1e1e9c2fa508186d23e5a69ec3ad076234f283fce79075e351283ec33f075e0baa83dc18102e141e61e282faa0ef3f2435a507584fa181a839c3b120e30e84837cfbf03d141b617e82f8a0d70ebc3da506983d2419e7d98174a0a71d64823c7830aed40b633087bca02b179429184e69f970b740004abf867e0baa4cbcfc90741264e7f683328f6b0e843d4cfcd05d51e761a183308f370cfc17347938c1215ca3c2c42d07491df61b482f48ef714943bac7730e911da60b78faa8cf3057c33c476582ba2afa3afc63720291d560b68fca8ea7100c816413588aa04d23a3c993132d1a5e201869686a311441a8470f8c6e411a37ac22d04250bae16b82ea8b4718e42d145a18c7216822cec6390b3904de0ae81368c2318d430846138c6a184a307c6350c1d024e0b08092812b058404a42e985ae0ba2173c2d705cd167e31c859e8be718dc2f942f385b20bca0b9c16b02e505c60b581708137058404d409782c2025a294c63b0a5103b60af80ec81d3057c07440eb82be03aa2fac6370be917e631b85f88be318dc2f845f78c6e17da198c2db06610cce16d8332865f0b6c197432d85b60cb219ac2db0669149631d85248dcb1bd437246cb8dea1b2a373c7530e1d1aa63a986a880031b9c00046d98dce1b62346c6e70d191a1637386848cd31b9c334468b8e8e1a2a341c7470d05011e3ba80468e4f1dd4393471f8eea1c7a366c7750d991b263ba86c88e771e4c39d47438f521d0a38ec7a90e391b7e3d486de8e831ed43a0474f8ed21df234dc7690d351a063b486808e9b1e143b2466f8f0a19ba333c79d0ccd1d2e3cd877a893f1d7c24f44878eaa121a3a4c74f090d1bc63a684868ddf1d2c243466b8e92121a15bc6f1056d196637782b6808f19ac02340018cb200021d0c2dd07410e9616e83a482a7056c0a9415582b605520a8c15b02a102660b0809883d705bc0f5417d82da05f20bcc16d02f105ee0b6817a85eb0b6417a415782b6055a825c63f2095414631f9050a09b059c826504182ca4102819c1612065405e31d9016958708cc8034a8784663fd2376cac3150d02de0b380b68163059c05840af82ce02ba05ac167016902ce0b380b2827b058c09e414182c6050219bc2e1066d14ee321853a85f30b7c17c433b85c20cea07ec16501f903de0b280f681f3059407c433985c20ce2303c63f0c0d18c631e86308b6b19042da462f8c7a18ba316c63d0c5918ae31e862a8c5318f431446058c7e1812301c63f0c05180631f86008d8b059c829418983120adc37687930d891e462f285e08de70adc24387910de51ba637482b6a0c70adc37a86f29fb702740344fd78172049a5e6c4d5099a3bda0ddc2d9079e2f320dbc1b7057a06ea7e0c0451f5b0cfc7d64bbd89a6132c5de46c385b205b43614fa982de3f025e6c42b1fad1cc60b786410c7a163c0fd849f0ebe3ea43a38f930e612dae31f863d1fb52d1626684d117992a2e31f863d087a15042ed4a7b82d6403253cc63f0c7a29ec5458a8914f216ec5a28b6a8c9b0104326473d8e4e1dd439e47878ed21e1a0bac16b02e92f4e21e85da976f)) (q (ReplayFast.packedGroup 6 0xb5629584fc85a737541d68dce804f009c84342cf804e42b2129c02704a50b26013904e8583009c7ff425d804e126a12dc02705a907de12d82b904b907d60fb82c303e9018e00780f114c5009e24982e500c6009c1b2853f172e2e3416082c9059e0b4c7c382dd1fb22e4c7c2849f1f920e8c1d88b2a86cb124c013863f0c7a0b2416085db0bba10f412a40279fb23e1c5c682dd173e018c5a287610d6e443c0138aa5154613841b286430c822d4c83d84c285cb107c19d402780c62e447c38b8d05ba2e7c0318b450eba2e3417285430a7a2e7c01384e70bce2e942dc85bb05ba018c5a286410c7a0e941e290eb0b25009e7c38b93171a0b745cf89551502009c7c9875b0a09255617285430a7a44845cf475b878a43c2273c493171a0b745cf8063168a190c31f89550eb61d342738aa1867a0cda013c5430c7a19042c9849305ca2a045a582c109520b841b2864305a60b3c26184c1042602e4013818e95032e4c16482c104ae190c31f82d31582142c0da8a80953f123452b4a9d820a27f254dc03b0ca90b9603182e517212a0e5408a830b7229f2545c6ff0efd29fe2a583a314f33f243bf46ed82ea41dc1d142e5a2022e7c53c86ed0bce16e45518a8b09c20d9432186410c7e2e5c2ae84c1074e0bf45bc82d705ca2d4a376c50305a60b040da86ed14fd29e62818b9f0c8218f416982cf05920b0453c85e7154a150c7f8858d15360f140b78b9f099a127c7e483a517192a6e16e8b8c94f30b241b286410c7e0b3c7d78b9694ef0ba434ed01302e5158616b8f9a8927445424983bd221e190c31f869d0ac229e454c8a9f09be2a8253ac471052e4002539c2970c2529c61d687b493ff27fc1754a6f85be12aa510ca051496040c5564a1d935628840858a1c94c702740194a6186423e6a073c0e70de527fe0b586f692b3149c3b987948d7705b435d491985b63f1a398c527207e0262356c20503d1132616b8760891b2af40818a1486cb18f4321851b091a0d945c24497801e3f6a1b2cb93221e12bc5bc8b97067e0b2416980630342125c246835b05b60d940c086410c7e13245388a6f0d5a2d4a264c497091a018c1ad8a9d05920b4c0d082c10992142c27081b514c5132624b848d00c60d6c25782cf059207e426447119f6205ca356c547204d18ce0b586ad02e513263218a9a880310b41d14365a21e0d94885910f0c660d942718bca86cb10041b2863f09922b12319c40106ca190c31f8ace8993123488a440186ca1c421b5c04506690d9624b848d00c60d6c4ac910f1726190c32084af09920bf45398bd3092e1234031835b06ca0dac5de864305a60b3c16482c108022d5c19f891913fd100624b848d00c60d6c16d8bbd0c863eec2008a61067e29d2200c0630c860b4c1648401158e13940d08a7688030b6c32186410c66114c53a833f15961cc4113840115be40a2566c65d0de129d60b58bad0e6213948064a738c8618fc552850922162b324accb9314e61234321863f14ea2a94284895905f20bf45d584af17862d6456983b716652d662468b59175605ac0318b93177a44625e9c50920b929d62468b591756018c0b5910f17262ef4321864109920bf44ff84e514e92f2e2468bab16b2018c5c98bbd14eb0b5c53d4a73891a2e4c7c582c905a6018c0d0848d092e443c321863f0e2229d456784e306b62b12388c2c905a6018c0d0848d092e443c5c98a7309ca1c42539c2c905a6018c0d0848d092e443c5c9864314e6137c388c35b0e212ede17e82e8974f0eb41744b6b9f6a2a267d381e88e63190c3208acb0a8e2b1a246c6430c7a12345b5851c891b2e4c5c6848d221e132c25086410c7a0b4c16782c905820b74398848d0b6e140c83247318b1a0f143984a7f954a190c31f8a7f15111cc63988ff095172a8c26f8aa4891b128431e863f091a176c5cf448d894218fc31e848d05920b045458fc308852a2e545841f221e132c5e98bcb174e0b740b78fb51f8a0e941e282fb176d2a2e20f910f09961284320863d0b1a0f145458bcb05ba2e9c0b7905897a7128431f863d17a544967d88174a247017404151218bce2e5a88fca3b145a03344ca4a458b722912832c063172212bc5cf854320ca2e5a88ec1a100c9446e2f786f2a2330e9c08e5117874e0ba2829c20920a54456031849706b5444e0a1811ea223054c3318486a21f018c5c8510b867e2de2881d10b03d544067ec8b92a07b0b6c3275039896212aa2a1c5431725018e5b5806294f329e45bc4b6b8c8618f416982c10a3606d2545c2c905822dac545825495270cf41734063895a018c321863f09f20d5c8884985835605ea2c4c0410ca913fe7e486ff075a13fc86482e889ff0eb41cf411d8dee0ba2031c2d3059e018c0c7910080c718f431f8063152617742ed848d088213fc887898505be190c007811d094a13e427d805f0106162444b901d91521424451411d823a0032549cb9f22062a4c5c94025804a02da5cdc7a70ddd2df680b903f20652a4e2db8b7d0a862a4a5bec2c105920b3c1698ff1170a018c320863d203a16345c681fb078a10ac83783a496231b640f44ab182de127a547c42b074929fe2848a8e94f32e5c1d68b8c8d23081482d4063894218fc32184f900c60d5c81e458985a60b3c16482c116222d8a2a1cb9f0c162e6a031c985094218fc32184f9092e) (ReplayFast.packedGroup 6 0x2adc55380cf167e179c2d28b40812316dc24782bf0c5a15a4163860502b20594212842f08521e544c68a9d0c6e0244082913d223e28ec1fe85eb8de21cec1eb40918c6e059406f816702b2058c4d9896f13ce27d40648221051e0ff41eb8b3f0e7e1ce42f590110dd219ac04880ea8f2b058c8a34247812a0b1c2db860502c6091c3ca91478222042c2e089c48f2b16dc24782bf0c5a15a40b3816322821e5489e810512de45161c189f08f2b1e544c6514382ce25e40e88a3ea283058c520810513f52a760b18a9ca27b059c4bc8a83870628da4c6c16302ca263408289948f2b10a42128159159917a6819812b01d1091e2db848f057e025431685690c5e0b1c30281631506091c12585e90f2a44ee509810314a91e564cc856902b2058c31c8229081216843ca87990ee6418c89d8acd227a040c89fc46f141144f6281816712fe3eec0e18a530a32289a89dc1672276040c4bf8383149944ee0b38163226f25d489ac383141117a616385b70c0a058c87f8a150bd22e3a87fc10308b6295a4ccc16302ca26640818990959b18e41148409159a1682541c16702b2058c0b28a3d13062af44fb89a7157618dc22d8229081216843cb8aaf08de0e0c3304095858e16dc302816702b2058c0b289c70c6a44bc8968a3d13062af44fb89a708e2116c541913503a2073455c8a5d097612f455d8aab155e102400b838b00ee1d2487f865f0256025289ac16313ee0b1c2db8605157a116c1358a3d08e20a5c0b289a702ce260c31a8159226a0adc89b8ab922762aec25c8aab0716101c379513b82c627dc16385b70c0a2af422d8a3d08e205944d38167130618d40ac8409227319841c18aaea26f0564831877902ce3eec4c15135947a11c40b289a702ce260c31a8159044a08a452e8abb09762ae41c684bf0a4e2aac3bb84070cc12a0e16385b70c0a058c4e3912f225a126416885030a762ae42858a8322670b4415f81b4a263026432f8658a13b0324110909d02ad44be0b185c70b762a7a896c1630b722a7654e8a42a2570f3c8555129a20a1c24178511d85a20b1c0b181672239449e17c82fb05fa0f1479a507f9a7a41fa890c6510745446623983eaa22b057c0ad83d101a1444e34c8116a21f2dc431650c18166430405a510b80820002882c16d000144060b58175093e43ae26d854aa15b09d40f750398a7a40e2843c27d03a6067a83dc5410bc5419e29f85fb0bc141967ee86811f4e031482ec10b03d50cd638d8334a09f068c43d503785ce0c6c178500d875e0e8a7e3c6810d6527fe16b89fe93370b747e346e38512093c37181548ddb107c2478b89201a11044cd816702c61bb40328003023e09045ba8b6f206e2c9a376c19116ea2d443768b26a097000c033464b8c961caa4e7c19502e126760b18165133a02f44e746ed875e1bb281bc3af2205404e30b851aa01b404c806800502ce058c16382d1221a4472809c2e1202640345b8848f0886058c88682c7057e2ab40b38163058e0b44001911ca04f0b1c15f8256a01b059c042900d15fd404e19b833d1712107c5ba8bab1729403601d8b0ca0030f4410290729fff0f441028fa89fe30bf40c084c696cb126425584ad06c52d560b38084965b061c10d4b07a0ce07aa4b3c30312cd2c0e5c0804516912bbe2d2855e93372bfc4c3c03f170125c616682c705a20afc58383af1605259e0b3816302ca266c4b88967164e02f452f898694b71a4c81d49cb88e20a5c0aa499b93362c9a4d1c26b0be9266e4cd82cd058e05940f789a29337272c57f800f1335272e57f800f1396005457549cb94b60b340b182d115de272a573c0c91675272e0c789ca94b72b9c00a82cd05a22cb40c78a5a965b0b3416381ee8ca7194c0f64aef817a29da52fc4950779266e24a82cd02c60b440b28b6515de2d540c78b2d030e272c4cd80bd077a297a7edc0b92225069618782f88347068c16281a49fb300dc018840d072e09727e1c1e103aa021a7ddc1d1071a149a1f9c229081203ac81b809887df0fcc24483ee9f5f10341f44f9382d605cc35a8fb10dfe19543ab832305cd3e3e114859e9e8f0b5c16d8f469f1710bc1d14f878826102c17b4f85875a3cd61d08f2b9f9a0ba25e9c27920951996332801e97970f441d04bad975a2f2c1b783711e4d2f2e79a83691e552f0e1819104977b18142b24bad99c633741b38cde97570eb45624ba588ea175c3164b9f8bbe2e5e2f1853f0c0d2e4e150862c97230be417d8b4788e62d1a5c6cb9b0be92e1634280c496a72d4c00f4b79876e3552370c3e701b91b2636486e096b309dc0364b5782d605bc72c4b538cd21c025a2c42b16892d2e19b82f9168f10341644b45866a3fb41d24b3386ba13f2595c271023604fa591c1db04de096a56fc3b705d12b4e3428732959f05bc5b74acb968e04ac5914ac5958a0baa563c33d05d52b167e683a295830f447ef4aad84ae047a552c6170b1900860018f910cce3e24179802102fa0f14551c0e303f60372540c2db1f1d29960b6820514c9285e04e800f092e019c13d813e92ab42fc2bf8ff28ebb161485f475b8d8e0662321c45b00a6139409b8a170bed190623b82a10b1618b231fc41d047a03f231ec40d083603722c9c41d01f112de25b84aa8a871814282cb710c0d139e25284c2893714ac1b284938546146a1b2c52b0a3d))) (q (q (ReplayFast.packedGroup 6 0x206440a8465131a05641638165173e2b644f380df13ea03241108b3f07fa16943038b4121aa2a720a5c16702c604144b7838d0c76206440a8465131a056428189f100ee053c0a59141173e2b644f389f501920ff4818414b8812052a0a7c16310322054163844d089227f44f9854d0c0d052e0b3816312de0e340e8863b02b219843bb85268273059c0b18095020a25bc40c8817102a043c4c68091159e0aac14b814b028e0a4c14789c713b6279c39b8b9f13f245041c683f3002a1954360817922662da430b902c812b058c04a8a3d029e2ae409c82970526271c39b8a7c8273058c04a89f7147a23dc479849905a2053c55c853b044a1234135845b0a0605944d381391576102411481a702ce260c04881590a86271c238861322721ef22a1c167130628f40ac873714fa2abc0e1846f07061bca282c47114e512163c785a2844b0b1c2a1414f82ca02544d381391576102411481a702c627dc0b38983147a056416382d1044a1234303814f025e099c0d08a6a829f23cc47b8a3d02c60a5c21489c6825f053c1c681d10de60adc09781330cf61a54819814501d1053e0e8814e844b0744204822904d608940a7c14f029a052415b867b0d2a17a2112c26b08b60e340e8840904521bcc243814b028e19f4819812b0cf104e60d3809511e623dc0b289a702c627dc0b38983147a024424a82cd02b20b1c5e88139044a088452e8aa7152e12ec5cf8ab9138e0e3423884850c0e16d425f848d0ad22aac22d840714e912160b289a702c627dc51e81590a8a155c2aa8ab5091a11542018b8c834f025447988f7147a02440b182c70c6e2b8c282848c827302548878bd1027205944d3816313ee059c4c18a3d0122056416382d1056e1bac33d869514aa1e9c5558fe114ba005434b8ab5090a181c24684b908b61c3c55c838d09c2026c5358049034d3f8604a910f17a204e47f0510f91e623dc51e8163052e0a3c4e38b9f154d2f460b1809513ee28f4163826b152e2f442464fe182ca269c0b189f702ce260c0ac82b714aa12fc5554a558d2a19ec2038fe0890b15142a9848d08b617d209cc167130607340e88a5d09762ae204ac09102ce05640b18999012a040c131884f12fe212c09c847d090a120420183fd080e10245278a51149229545368ad9138e0ee45739063039a074450d84bd14a52b9e11284bf14350ee624a82cd0f7e1ec430885690b6a15142a983b895b3125424782cd057e160488785b494db212c4278163050a0a2c5188a15973e271a09cc0950206212c0b3897f109e098c4cc8091059a05640b182c70272286c00a81cd044a28544e38a6d14a618ec1c689dd050a28c45cf8a5515b2026c33b8a2b0cba168c2a281f895b3058c16382d1009201340d38a1c93bb08940e68015056e277433d8ae694db059c4bf81590e6e29340448a27070629b41438ad9226128564cc822502ce040c4bf81cd002a098c0ac849905a218d414589dd20c60adc09587bf0cf6026c23f838d0c26294c281853a82730254081884b02ce25fc4278999012205640b182c7142a04e41548221045228c452a8a2b0976294c1c68b9f138e18342b4858514a211a430887bd0cc243fc5e8c5550c0d18360b18103109e212c5cf89c702ce25fc1c68263092a056482490bf21fe295c2ef854517a217d43d687af0ee619843068fba973f125424782bf0b06443c85f4139812a040c048816302720a1c142828b144e28c44e39133173e40b616682bf04292e7e30b8b9c8e6f126416885190a7504e604a8103142a059c4bf809102b2058c163849905a204e40e181d1144e294c29d84bd0a0614645248a4d138e2e7c1c5846d0c0a184c87f902c877317d452b4139812a040c515899902ce25fc0ac8a1504c640ec34982b70cf63f8452484bd14a61a7c83187370f6221340838acf058e44d430385450ab6293c22a80bd027242d41dc5135812a040c0488163058e0b4487f8a570e1e407e27081a114393f8600b838b172f03b4573c12b0135285631d863914a612ec52a49dd802a073452d80ec812b058c04a89dd1429284e5cb860493bb058c16386050c0e209c4118b708853123c15f8fe5221d02560b189bf0512059c4ba8999093217941328095142608a420484290bbe2b9c0e481c303a2275c4ee8a110a324362573c409045218dc0b182cd02b20b1c83187990b4615140f989e48bdb15042f0442982c6024424782bf179e10a431689c702c626fc238863702ce25d40ac8ae7142207441c690630de61e642f685a295cf058c4df84710c6e059c4ba815909320b4429d85030c261ee43de865d0b4617b489a8660885318dc0b1816712ea02440ac84990ad216843c687990f66418c0e481c303a2275c4ee8a1121b21464281860f138d02562f28999012a177c2144ab78aae282a214c091179e058c0b389750852284426f84e11442275c39f8af9002e005450084bf13991cfe0b3849902ca1cfc25f8fe100611cfe0b382c705a2059480f80328853058c0b3897502ca12ec25c89cd048f00e400a8af8812b179424a848f059a0afc04a862d0b6a14fc2f0409582c626fc4cc81650b0616044f580df15cd02462478163057e05942db80950c5a091c2c1858101be024421489990e7e040c50789eb019e2cea39fc16501be28c452880cd167510a60b280df058e16dc3028a3d157a) (ReplayFast.packedGroup 6 0x4bc55c8471048e135c1c180770266072453584ed13fa116c33087af0bf104ce32c86f30cbe04cc04b47658c5e18c42a08ff28a9f0acc123810102ce260c0b289a70122022426b8159221e153c5708a23157212ec25c8a5d0072005457a454f8122443c15982470202059c4c18165134e28f447988f70112135c0ac81630962419c4d789c70c6a153c55c81d1025e418c24084030f622ad42fc85531579153e0b18091011212c447988f720ce26bc51689c68567091c0808167130605944d38a3d11e623dc048808909ae05640b182b3044208a44d889db152e2e7c4e384710a9e15542ab89fd156a116c20180bd0bf21d943d7804d009e19845358a21071a13bc55c454f82ca269c11489db044226c447988f7011212544aa42478a8a04c61238a968203024451e810102ce260c0b289a701120abc133813104d629ac54b8abd09da2ae447a80150a9e29742a28a8691eb059c4c1838d0112135c04d867b0eee14a22a7ca9702ce260c0b289a711e623dc47a8acf002a005c52e8aab0caa1ad40b884b70a9e2d6a51bc5f9070e2e6a511c1d1071a2a32508c16302ce25d44fb8091011207240e889d709da26224d7c48f057e277c31649a989d644b23bac38d0eea405a2f9c387009e1bbc38e834e827302442f985f1020a04e22f8c0910be60224833854509ae058c40a88191426271c2f8855513c117c60b189b3052e11940b3896f131a059454e912d089a17c43d287ad0f661dcc30886130ad2140c80b89f9097612e451189c88be7022483385450122135c0b3816302ca042c088896d100e202c4c58a13138e171c231828b135e271413285f30f4a1eb43d987730c22184c2b48503202e270425d84b9144626a24d7c1630aaa26ba4c4c1631422040c529460b82c6024424782bf0c5a271c4cc808902ce059429584bb097200e451b860b002a006c4c44a3782c627340818a1a945b277c0b3898302ca269c044852b097612e452e8a2380720054305caf915ee182c5794a13891e0afc81c862c93b702444ed8aba93fb02440b18a9e93eb125416682c7017a07cc1df8a9493cf3ee433f864493b7058c89d49b18122058c5538a2d020a279a32bc657074113c627890848f1f13ac28d46e58dca1ec23bdc52b0a391cfe0e885248e6f07441c6877a8bdf1024852459f8c1615e225ac3570671089625785a50981048e25785a50985025604a85c10b76296204aca45147902460b18123169102260b181231692167c0b18095011204440b3810b12da08944e0838d03a218ec40581651316201c0488495059a0b1c2f78607138a11341328737138e0a2c39f83fd080e10244de89b5138616d425a857d09551cfe0b28163131612540ac866b0de61ecc11082290c2226c44e18569217d1cde0b180950112044408582c70c0e2714132844d0b3e059c4b6822513820e3431d809102b20b4439b86ef0f4e407c2fb473782c6202c0b2898b100e0ff420489bd15b2270a2f7c59f02c60254044811102ce042c4b6822513820e3431d8165131602440ac85450bde271422682650bea1ebc3308403081226ec4e18557135d17be2a2859f02c60254044811102ce042c4b6822513820e3431d8165131605642f785550ab6270c4dd82290812112481446958cba168a2f7c095011204440858163135d167e04480950222042c0b1859a844b0254044810b0222058c112859b88c226e2112c09501120444085859f0b36058c4058807044a2714132844d0c6e02440ac86610f5e17d42a28163059a0b1c2f4c1f9135d167e0b281631316101c20489b50972270a2cdc089012a0444085816302ce25b42ccc383137112362678f9a8853404433e8b968297118451b4089811202544c6814b2282102411481631366113c41c883b0122089454e826b091a12120a5c429011220e441d809502c616642cd814b08be118c51d8ad9138d10a604488391076058c16386350c6e271c52184290c0d166e044883902c620ec04a898d07fa101c51d8a3315b2271c2cd84b9228628fc2cc816712f20b4415f84bf1432005404d867b0eee149c281850b036a288a2cdc16712f2058c4d984990092013c1b18a348b33059c4bc8543871a0e2c51f84b91465052e04a8163011226cc22781590cc21ebc04a8163011226cc2278091029612362a28a29048f0b3416381f88297058c4d982c71346290c30381398aaa28a2044c2c70112284c0b38163012a04144b7814b13f20e340e88089138e18d409c8465131a02440ac8a9d0bbe11345e784e109be27444f78247228208a420486f30cc217bc3cb85a2848f059c0b1896f0e7e2be400b801513da12fc4e441a78c26053e3dd87730a4d052e0b18089138e18d409c8167012a04144b78819102a11944c6809109320b440b2853b0a0608943098a9d0bbe1ef4226814b228212ec25c82471391052e0b3816312de056420491450cc1022609c816702c60254082896f103220542328091092a0b340ac849905a2052c4fc853b0e6e08944ed89f10112053c54e81c300ea0e0c58c8b210c6e185c5b88b1f0b6a2c748a085990b36446a0a5c139012a041424782bf029618c42b481a72282053c04a898d081208a40b38163020a25bc1c681d10c7604e42328159058e0b4437986610f2e167c2a28607034227620d3c48f057e18c40b38163020a25bc1c681d10c76)) (q (ReplayFast.packedGroup 6 0x286400a80950a8a04e454e826b0bf21eac34986971472155c51440958122024c080810b02ca04144ca816712f200540e68a41107620e40448495059a058c2da8543025e026c024804d009e287451a84f716ca2a742bd857f0afa150404a911f01be2d0a097c16712f212540b28995002a19dc3498697078628e2080c0930122022426b816702c604bc2f88101048e26344b782b104960e341c589f9097227b2125c16702c625bc4e48015039a092c04c42b182ce058c4b789b300ee27c20fcc1f913c10aa61f382f68497059c0b1896f139200540e689b308ca12540ac81650cf619f43bb852913f212e401c89ed15aa101c2438449078627ca123c2cd012617c40488163058e04442f441018122024c097808909ae058c08084bf04960444403880b048d092e567816702b2058c4c6896f102e26cc4fc89ed021e119431d838d202e101c00b87770dce1984183844b08923f42123c0930122022426b8acf02ce05640b18165022604444b68809131627044da863b071a405c20380170eee1dcc373830700021c0412387490896430a123c0930122058c231845f138e2b644de412f82c6450408889c28203058c08084bb13f50406049809102c6044425d89c2812702440b38163012627dc4ba8101039a07444e68989025e12ec4ed412f81260404048816313ee059c4ba81d1131204bc0e689cd056226fc0b28991057e102412380eb018e032437a89ea848f024c0808a1113fa058c0b389750392275c044809113ee07444c484ef140a115c1c382b5137e0564349913f0de105360a2814d205e03aa097c16302ce25d40e689cd02ca264400b84bd140104060b18093137e059c4ba810100ee2822080c12f02c6024c4fb8091137e04344128823104e022456782c7020216dc30184b1135e271c2e28f9a8203058c04989f7012226fc08681651322059c4ba8825159e040400a86550d6a091c130817116a1091e0b2816301262644097816712ea040400a89cd002e280425f89db045218e44fb89bf0512208c4138159056e40ec354865d0496091c2e784b6848f058c04989f7137e0a240b2899101220b340ac82bf138e41ec2388157213a031c123424b82ca058c0498991139a280425f89db045210241638603026315142d14101825e058c0498495026204044ed904913c904060b18167012625d408089bf02ca264416682bf07e6031c0648247842e27aa098c16302ce024c4ba8101013219d43d9867b13ee26fc1448165132202442b4813113b60fcc06480cb029227ac50786110b16271a098c12f02c6024c4fb89bf0512208c413808902b2091c12582b704c2275c4f284f3026215ec255424b82c6024c4fb8823104e0244044863b0c6a2b8c4c489c70b9e13a4255424782ca058c04989911046209c11089eb13ca2e7c0984133a16a2eba097c163025e024c4fe845314be282a097c163012627dc4fe82650c6e04044df828902ca26440b389751046209c0488159025e16ec4e38a0900ee11bc84e85ef13d62e7c4ed412f82c6024c4fb82650c6e04044df828902ca264441188270122022426b8495059a05642fb87a50f5e1ec43d99063044208a44f589db13ca2e7c4e384710c2219842b48403156e16d2080c1630126059c89b40938122022426b8acf02ce04044cc810312fe21340998247025e0aa4125828714da276c20482b313fa43fc38787ab0f5a1ec4349865f069e03b421480eb02560e0c3268092869f0244080810302ce25fc4cc8133048e04bc154808909ae092c15990ff13fa1c3c3d78a5514921eb43b98015143612f480b8988856702440808999020604cc123812f14da276c2048163050e289c0b3897f04c6022426b8159056626241c68373143a13dc525804f08b211f43bb867b0e42198404b834f06da293223ec16712fe0e3416882bf0e7e0ee628181b486e70e3402681990d8e1dbc29442b382ce25fc0b184eb09da292c035804f15fd091e0b380910202040c4bf808902c618ec31b898914ae13ac2768a4b00d6013c56b413382ce0244080810312fe02242478163057e07240e181d1143a289c4c484ed0266146431785ed0c6104ce0b380910202040c4bf81d1131202240b181c9143a13b44fe85df012a2e72097c0910202040c425884f04c626640ac8163058e04bc23e848107fa100c204840714a2293c4ed8a4915b22b9c4e39063077216dc89785530c0504be04881010206212c42789990112135c0b1812f044208a451889db14562e7c4e3813113fa43fc2ef912f0e1e1ebc3d287b3026611a452885850c1618344c4413382ce0244080810312fe0564330838d0c2226242b4860a8263125416390490aaa41ec301412f82ce0244080810312fe098c4cc808909ae05640b186590dd60adc3b98a55025e277409881330de643fc22c8a2109d6288c4c44133812204040818a1b1492022426b81330a4a12f44c44133812204040818373149904c60ac810104c61bac09790630f6219643b9865f02ce0244081897f0112135c2478163057e04cc04b847b009a013c50e8a2109ee13bc4fe89890bee1cfc2db80950a0618ba097c16701220404081897f04c6022426b8163070e0e34510898909de2874026875a82032abc0ac8091147a059c4c18165134e153c4ed863908120acc0808163011204c425888f311ee419c4d789c7052e) (ReplayFast.packedGroup 6 0x107c562457f866e15fc19d45ed933627fc2f4c41f067a0ce22efc3b705ae3ed43b089ff0d021adc19e80c502ea04a480745cf867a0bf4294459b875a0ebc648459987421ca47cf859395420baa2bfc41f067a2eaa2bec15f213915460b78b6a8a9f2d2c17d454d82de414a2a1c2dd132d14a616b90b48a4b05bc397450f80864202279c16b1f5513c60ad8a74843f133c7c640df843e037a274c15f159912de0b7910a890705ac830448185ae3e8a23ec16b0ca911960218fa0804f022401341f983a207e2099c1c50265113e16c9104885309a43214425801e298a048c4090121101e1c6873e87e7116c4d143b988123e3a1c3c5411fd50dce2a08aa486db0a7c37a4095853a02521a7c2d91e8d0ad6207875c856708f42c942b1853a2e92157d0d3079e4232143c23901f1092e13e8604848f14ac261420d857a0b2c10941f9871a025c81f873e829b0ec44cd414b880a168209cc1d3036504ce2868526825f0a7c0d9410185960b140f740df852a0ff4066857102ee026e075820d0db61a3a04ac5d7012711d4317409184521682044c16301120244049809b0216044408089c701be166c04a40df82c6042c088880710160b1c2db87951426180a04ac163012204044e380950126026c08581650222262c204816712da18e404484d702b204bc153814b01be27142fb87af0b32198206fc089012a18e404880930136042c088816502c6262c204812f054e04044e38287135a052c09c86cb0556059c4b684d702b20b4415f80df0e921dcc09989b7029a287427689c107721cda0a6c051033104ce06f84d702c613ac09989c08297058c403880b058e11342258449138a26dc4dd84f10a9a180a099c2d1057e0ee4292412f82c6024408089c7012a024c04d810b02ca04444c58409100e059c4b6880b0c72022426b848f057e04bc3bc8133143a09840e481390906113422589c5136e13ac4e085250a0613c431741398f62135c0ac8163090e17dc06f89c48267058c0b3896d02b204cc2438387071a26dc27789c08267058c09c412f812a0244049809b021605940b18111131608a40b3896d0c7202240ac8133143a04bc09cc44d0896271427b89b6825f02440b18093013604440ac80950c72042c0b3896d02ca262c1148133143a04044e38409100e202c04484d7091e0afc09789c509da13cc4e087370a064214317413384c20724831412f812a0244049809b021605940b18111131608a4204816712da18e404484d702b209942fb90630f5e07440e48661138228741c384ef136d040604a80910126026c085816502c604444c582290812059c4b686390112135c0ac85c708c60a2c08089c5089a09942fb87af0f6219848318387071a07244db89c109de2872080c09b0516024c23185c7012a0244085816502c604444c5822902ce25b431c808902b2040422589b709d613dc4e08a1d03a2098483187bf0c2614244dc410181120244049809b0216044406f828b08c6171c04a816502c6262c20481130c72056433587b30c26058c4048acf1372143c7cd40df82c6059c4b68387071a26dc27589c08137025431c80930122022426b816702b2058c4c684090452026c2a284b120ce04cc082844f12f220e441d89af138e118c0808017071604bc06f8661055e07243d785f9143a13b454e41018126058c0488089013612c48338133020a20e441d89af138e118c0b38979089e02544c684090c72135c0ac81010be610c42168bc88203024c0488133020a058c044809b0962419c41c883b135e271c231816712f2113c04a898d0452102431c84d7146a040406f84ef143a099c0268a290ea612ac2a88a3881bf059c4bc8159147e450c1c680de820328cc0b38979081218e400a8101143104ce044809b20ce0244049898d159e059c0b1896f102e26cc0878139002e052c22584250265052e049809102c626cc0b3896f131a022404d84b120ce205440c89af138e0a5c2328545012a08a4204863902b2052c0a687970f3219848318387071a27bc4fc84ef09d627620a6c2290812168a0a5c16302ce25bc0488093131a04e400b89ed002a27240e884bd13f104e60b180910112026c2589067102a20644d789c7012626cc232816712de151404a898d0452102431c84d702b205340fc89f902720abc0e489d109de13b44f78a37153904e60b18159131a059c4b789b308ca07e44fc829702960e1c09c89a913dd07e60e8838d0295053604880890136419c04984251739026e0498091013604140b182cd058e07e20a5c14d090e19f404c413982ce058c4b784d702b2120c1c389ef09de13ac4ec8a9d20c61ec42fb409b82ce25e404d8a830122024c0b189c70272118c4d9844f012a263420486390112135c24a848f059a056416382bf02ca19843d7870f153a180c83d89f50cf2031c10b83ed223d04e616385b70c0644b2080c16712f2056425e8100825f005c1c580df8852121a04dc09302c626cc227883b1072059c4bc80950122263420486390112135c0ac809b01be04063ba8a3e81bf123c15f852b0ec9026e0a58092812b024c048808909ae059c0ac816302ca0404082844f021625e441c89951076290404a84bf097628cc2a18a3f2286101c31d90170eee2954330822108c628544d84095812602440808105021629040b2899502ce25e4227808909ae)))) (q (q (q (ReplayFast.packedGroup 6 0x2e46944a6387a2031c4fc84af0d8e2d5c1ab8d45075a150c19d80bb1a8610f42668d4694a7107c7d446c796ae0d5c19e82d90d8e294c1d782eb0e021bf437f86b700021d3c0208a63017238c48808e2c94c737248808dc494a71b1c5ab8357067a0b64531804100021c0417583ad05b22d5c02080010e660d5c7cd873f078a0f3c6c484cb099a294c6c54a6394ba297c05c8a618e4234ca52fc7211a41297669280b91a6d1b1e19e83d1141e1b1a076c0c70175034606880d5044203b252cc7330e7d295e0208fd0949b29347044a55840e1b0a528c3df06e528ee1e88a3b13f927e62578a4f066e0d5c19e82d916ae27e4528833b0afe107c52a8a5705ce1bfc504849f1b16132c6c44a5785b20c0c1778c391876427c2414a55978630943908c3b099627fc1d78bf28e430eb43904a5186ae0cf416c8b570afe294418182e70df21bfc7c882f3078a0f3c504849f1b121334529cd8d1b1e12ce80984b306e529462bf8a0917e5293e5048d38949b02e46cf4a4b89963b7a524c3ad1ac529161d68d6e91eb0eb447a421b806600c417e81810435290e3958fa90d0e290608680d4947f09342668faa947b0ebc8068ad3018928ee7ea83a49473132c3ba4a37876228aa4fcca0b13f11e8e36c87a289b70e8c4cd8a7f0e52136c8924a358002419439983a294670cfc37d907c946311f43d24a2da0ee05ca515c0c31f8e05ca514c30315bd289e1d68d1894470c0c500c3af1401288618182f0943b0eb450dc42d008a448250cc42d008a0ec48904287850e00d24fac9f5006128560eb825a942710bc268899a85eb0f4417a4a11875a0ebc6bb410982120312325c3d10c962f2a507c3ad075e358a505c09d010928261d785ee940b0cf456246518ca22f2a37dd0d10df52806174901913fb0f4417949fb83ba06824fcc3c9199127de1d7864293eb03d407c841b006927ce20583bc93e3011465249ef8dfe3f244f6d0cb05d127ae1aa83368def133c37b49e5867e431a4f0ca8b0a9127760ef81e500d1276e19d89d988e6110a4ebc003061e00da4e8c4d320491cde39b8ccc939b058c0b380649393102c1e149c784da07c24e2cbcb06063caa3aecccd099e33422f3c5e70b991d6e25089748e431d6c390875c93873efc1d049c1860629da4dfc2d720b126f638482f293770c4401a49b98546163a4dac35b00d926ce14c825a86ab0d5412e49b1841232524d7c271027d26b666684d319a526a60f480cd0185269e1508520934712441e149998c2e176a4cbcca919560d9c6534995999a332c1b38cd2932314bc28d498d80ce09ec034498b82e62a243594989854618ba4c1c6630f310676094806c833706740cd825a92ff07a436b89798dfe3f242f4c2eb0bd20e8a4bac6170b1d2466216833291eb0e8432b87291f623e7c0ba84e505d5213614281888f2b3e7c3ca82ea90172d5c3bbc2d7099e1bdc83e468f8c2e1a3a1e4c7ad079117b618182e887930f2465b85ed109a202c6808d0319ee134c3bb480985fa202417b480b923223d44058ccc92df0f3c2a1491982da33ec37a84ad1a0d23d62698ccc909b05b416b8cb5196632c42698823893e1d8437f891905d60c847e54819861a0f7417b47a58d6a05ca2f6ccb7195a17b466747778eb620622f6c16d079217b466984cb095a33421e4c7ad195a208c1e48ccb0eee21341e287a50ef212b416b87ab17d60bdc0c382fd1f251e963d282f6909b32fc256877919851dde66a877719ee1de440cc4ad19fd1dde256816b0a861ddc40c884c90470f2441188f506760cdc5c88955963a0edc58448f599e60edc64548238792208c1e282fb1995209623a851a904716646778b170c152066390906a873f1ea41cf460b86762e4419b43c9995a182c3d683c88eef1ddc64647659f921cfe84b833a879312b41e444d9a20e0ba21e4ccd50a060f2439f84d90eca33fa26cc16b05ae206424f43c989b2208c1e783c9104a213667c87b182d60b5c3d883a0904b1de466643c9879e05ac16b8fb5093e27fc7e28707073e0f2486982f508960bfc18c846106ee2c54589909a904733f43bc8d0a89b3208c26c46c785d61bf47e282e5073d136616b8d0b0d8e209437f84d905d5209635a877f2201208e1e7859890331bfc2c9460b895a182a40bc41905ed205637f8bb6901705ac16b89ff14c2266a404c3c50a851ec63948f9f0e5e0baa305c60b195a1cfc3d6cc87076e33523d5c30f05ed193e21680450c9d1e9617e830f14ee061c5f347959f621d2c0ba84e521c11de6267833f13fd1dde2678c8e8eeb08142a8476f8eb61d9626c875d85d61c0437e86b70e9e43ac0ba44d989ba13640ba870f8e1e152a3adc16b05ae3ed43b089ff0e9e1adc2a584e502e91d4e22787608e7f05ac66686f519a11cde26a8cd88e5f0c7c19191208e43137426c817521c21c3e3a786b28deb0b5c379c4cf0dd70cfc81046e7885613544cd460b8c16333a36dc3c503f6165c2c846cb8b561632363cb570bd9182e305859b0c2e1a3c20f8cc70b320e8c1e28733070e1b6434bc1fb03d11a3e25a868e8c17166c656860b066d1a3e25090c48cfb0c0c0c38a768cf709342178fa88cf3110c044467794f21522321c3d10b311836126842f2205182e19e835713fe33642668cd08bf3104417b45f383b206ca2f8c489088517be19b833b067a) (ReplayFast.packedGroup 6 0x2e471c8a450bbe042479982d91431295e2ef84ad1ad51bae3758a709467177c56a47b1a0be2c62375c32714ae0f440b585df148a1bac1d687b1073d1bae2568f208c8f0ec41d14327864e177c0848e6f099e191c5268d3b008a39c42168a331cd9193e0f281e30069191e2ef83271ce2042419385df1cde0f4469d90e51cd9123619f86ea866b01141b48a6b06690c9e08485df064e191c78f848d1b9e02e471b464794ae0cfc267864f0bbe191c765464f8bbe2b82323c16b05b2193a193c3270bbe3b12193c5df14ae0c9c19f86471d950c9e1938a718bbe3b2a52bc5df02123b22246c16b0919191e1e88a70873f0f445894327867e05ac2ef83d116b60ebc83e8647073e1be41938a5696b712bc6b74b4b895e3de25a1ce0f0172369a5a0c49113692cfe19e849696270b6424f87071f920bd41d28b09864e3e6a54bcda10172382a543c66b0e460dda2efca9716122a1c0b782d9162628642ef49f99b8202e4714476593f234522efc7650bbe2c866de80b91c492c7e07f80ba94fb29f40f64b1987a21e123b2ca8716121d9454bc5df1db51d962ef87651f922a5a58bc4cb1df103b607f80ec950f177c5434b138bbe042476c4b098bbe355a08ec16f075e0472573c3af0a852a660ae815f017d0246048903501d5177e2568a990bbe3c02566c6850db22a96062810703d52a662568acd1532177c0b782d915ce2c246e280b914322a92584d0011d2d2b9e2ef84af1e192b362ef810914bd2a9e2568ae69533177c2568d5e94bf12b477b49939a6202e468e46f5895e399a379c3d121291bae022842d132610061d684008bbf05bc2ef86eb091b011424644b785b212dc1b4871b20151bae37981091cbe29b46ad45df82de042416c85df0dd61bd47068c53099e297a37ac4d702120d840b782d901721bd419f8aa70a8a0f0454c8d4118ba0edc01f8fd0953315140fa8d3d15312a9e584810901721bd4267816f0eee0b646258a5f807e3e6a37acc5b1d0234fc6d2834b22111bae2ef84d702120d843758545078207d437a833f15321de61d68b188deb15141e084d702120d8437a83b715320d2c3908c828deb04243908d788dd71bac379816f162600fc3bb8ae28de7042426d46eb8dd62c4c01f84af189d1bae08484af1af9177e0b7810905b2177c3798e0d099e12bc7088d29076e1baa379c5df02de042416c80b90ef21bd41db86f31d0236948008e548deb042469f8d411a7a1bd23bcc5df02de04245848acd0dea12bc74145df8ef2297c3bc816f0212000c71484cf0bbe34aa3bcc0b90ef22c5c36b8a6d154d2c5e37f8721162e2c7655f8b19876e357258bc10914da35e258ac4af1ee11de608484db0ef212bc5078f04962705bc084848d09b712bc77d448d85b21232084c10909b63982584c4af1d112a366c284b11b01291625684af1e81136e546810909b629142a28edb095a3c040d183c103ea35740ca83b714d11ae638886b895f31b5c57ac1e9040a3a52573c4af1efd2b8e2578c8495ab12b479e4a8d8212136c6384a45895e0424782476f8c2e178a084c76f02123b123b7c10905b212b42578a8d148a1dbc56a49e7807a05ac4f3476f875e2d5c3b7803d13cd1dbe1d78a4d15c61dbc71c80b91bad2b8e6ec80b91c752b5616c8b571ade0eb46b58d17069602e456a8fd0948b27dc5228642951b136c5468c5918fa1dbc63f4ae19b7602e47114ad986963f4a56bc03d00012b5601e8d2c8ca305bc16c865095a727f47ea8bca959f19fc3674acd895e41fa084c4af02122af6733857f1cb52a361d783ad189d28f67d981ea8ecb0ec45e541098eca28f47e4868302de136c16c8a8d0caa00f463583af02124032546c16f05b22aec6264a3d8dae0b6455e81eb151a05bc1d78a35020e044c51e4abd9aae12b42578d5f0e42358a55dc03d0ca92ae674b8a61832a318252fc4af1c611d9625684db095e07d41e08a5f0eca02e471283af18aa068c55c8e2c8ecb136c5308dbd0eca2a5a530c3af0c86068c6288ab91b89297e2578a5f1a6e29846974a5f9aae02e452f8a490c85297e52f8d24957306545344ab78826105c2124aaf8dae07aa54bc6d7155d136e54b84db1db52abe3568e8e955711d42214aa79a921ab468a4aa5895a38b254bc4db1cc2136c2578f051aba0edc3b78a8b895a3c02326c1ab0c9929e62658f9a94db0edc3b74a3f887a0cea3c8c2050ed3061c363cbb102e51a3e11581ee89b71a3c25784db14f22d5c36382d9094228fc545907f1cee39b473c8a6d099641843b4814d1cf61d3c120841f0f22152a545ca3f095e135c26d8a7916ae1b1c16c8a97153a3b8454583b109e60534341810b01892a5e5ab8f231e4a132c172814c947f2a5c05c86c71c49136e26d868f8d8e0cdc1ab8edc8b130b642c444db8d8e396c2578a79152e2d5c05c86c705b22a1c51f8a8b07623f2426d912b083e1a3c7714a9f899a3e6a51fcb571d8a3b9451f8e2495070f3c5414a9d94963b7254bc6c71b7a29e4363876505b22a3654584ad1db92a2e3bf86b51cb62a1c1d89100950f12bc770476587a21d92541d0df0eca1b5a53ed0a10da129e63638d5694eb2b448534a73813a00c2535c2d92215298e04e806494af3e4417a49f9817234aa363c337141227e42578b570d8e298c83f82d9067a295c5354a6d885e13344cd4a6b9a22)) (q (ReplayFast.packedGroup 6 0x14f458f4b8d875a362a58fca0f224d27b61d689ec8e731ce41ec460d875a1832355c3af0c19173e35585ce932702e471a45cf9b862c7c33c816f0792002c00484ab0a7a173c4c94a5d82de173a4c9c16f1b9a264c5c684d513f1264e4c98a5d09aa10ac57cc3ad133519e61e4800b00123fda12cc2bf058e096433c4777885a3aea389cc7d0e2631740b5877715f23b22632cdad04123a7250cc2051d3d1c4e63e8c650eee31740b5871315f23bd2389c77714321c4c5e78efd1d2632c636c90de98cb1ddc07f86ab0175202610488088eef31f43bb4c39840a082475e477798ca1ddc7654af5877a2e12539c00314e51dde6328ef518ca1ddc19f8c390db22bd261cc701187131966298a189517000c34286b70db203140ba81e902520644102806d18c91dde5458c5d143205ac3bb89f8946728cc8534caf883e43c2647c041028a323c7ee4ca981fe2d0a61dc2070aa1286661d84d71431329e1d285c70af1286650c8d5a987731740b582d7099e30ec24f4b5b808205145ad8fdc97a30be417d82fd078a2f42648c55d04f207ba647c68901a91e1e7da87870b3d32362d2858e991736b405c8e12990b010c65b4c83875e26a263fc043007e30f262ecd3918a63982625ce070172367261bc53d17092fe6593860a97933fa45cdc1570f7f198c3df45878c160bec25582bf05a2123c24a8b5503660fb42c38520970b16942b14b6b840a2c465888bce9687276c17d4b1d8b4a1632553c30f154e275a2e7cc3705f2173c19b424b8496157a58ac3bd0ac52a9e15984c6951b0a841094a8b9c5602e46e14a6d8086333a526c0450ac127962678efe901336641028e1e8ea30bf4549470d849a39aa37dc2051f290f2608486fb0792356237dc3c902121bec2568eea8df70f2408486fb0e1a1c8448c470d879204245368c4a8df704241e48e5c8dd70b5c50d43c98dd6355437d86eb0792010458e43c987921bac76543c9875e2f243758d550dd60f2452686eb1ce20ebc5ab82d70e1a286c737470d8dd639c41d78b5716262dac65746fb8dd60f2457046eb87921bac3b286eb0df61c341d78bcf0d0a1adc06180e30ea202e40b981811c26061c5cd47518df61c345e786b702e60ebc34280c301c60f240c08dad13ae061c5fc470d8dd61c341e48dc28e1b02e471544a189420f9c2c846fb98a61bac1e48b428dd705bc3a880450e1a1bac37d8d5c8e1b1bec3a8804502de1c3458a8713899e0cfc389470d93ca2a3237dc4ad0ea21bec5458c53154d1bee37d88091e011bee1db8045099e0cfc3868abf0df61c040858b8495171d44022816f13c91d46256875118ba357a3a8c809151509260cc824916c21d42404c3af02de0b5c4044a8b9516317662e8c7d89ae286262ecc5d1ab51bae1d686ea98bb3bd4629c3af224d2f461d28fcd05cd2a9612081ec901328d44048bcf0dae1a145524bcf875e2b5256cc2d715b12cfe102908a8ca70814329470d876e3f3c55f454f8b421c3418243c98792153c730435986b2097259cc191167d2c766298c588793153c76583c90a9e2a2a571c4d30ec10f265718545179e2ce45e882050d5a41a436b81950dfe0f24589854f163a3bd259ccbcf0a9e2ce45c4860b1de9316e07280c298b301147644c539626331a628c0451df52ede5db8ef6989f0b0c07c4b17899e2c5a61dc33f187530de30586ed0675067619e819c962b357c2588d6295f30cfc02290c695c7153c765854f17a22a9c571833f0212312c102854f000607a457c86cf0d161bfc7d882e702e60bf40c0818705ee0f1406980e3006e12bc61b4ae397a2153c0848ae31e522e8c3058f3095c7153c0848003040a312c8348191032a2c5457189cd0c15312e2578f6298771bfc61cd06d05cd2fae5898ef4896b10f425a4b3982d60cfc59c4bcf8a9e2f3a5e8c54f1d292f3e0848ee88a9f12b42a74bc982d61bae16b86ea973b0af40d046fb8df60baa2a7c54f224e2e725dbc4d31e152ec60b585608a9f153c1d78d5e975f2d5c00043e187c20bea5d2c4d3093d2e7e21e8338963325e436b8b18973b153c0848eea96d30814756454f96d20ebc893854e9737275c6054b9796ae2e322a7c54f02123b1a1e4c3c9187d2e3616b8809093d2dae16b910b15a92cde1d68b370c1527ae19d843713d52da62a78d548dd7000456a454f82de153c3bb86ea96cb0b5c7e84a57885a3f02375c54f067e1bac1d68abf0f6a34e437f83d314ad046608c80cf03d92d6e34d81188e270c9c17c871305fa42da59cc043218d26a683582eb0e021a1436c89a894e306cc28f4795828a3fe41d1454f8a9e29c43ca88090dae07a410482051ca2295e1d688f5078a295a3cac1091cba0eb408487950d9e2c663568e9096272d543054ad58e661c044f6454f8a9e282426d4809875e27ba08ec3af02de0b5c404811c94e329c469c4a9f87a6150a538c3ad021223d41e283d314ae1bfc4bc82e905fa0bdc6ba4a5789421b5c3bf86ad03d215240fd85970b223a72522c24d1de528ce08783a49433000c3058337093244741b14919895e3bba2a7cd5b018e02ec5ab82d712320cec21e84390a9e1bb454f8b38923304246ac46eb895e358a1edc30d07b60bda246c4cf0919177e022842d099e3e92193c0451231042608483270bbe12b47394109864e28cc375832702d612b452b85df1bae) (ReplayFast.packedGroup 6 0x2c0048b711af903b632586510652356a068c16b029a002c0048643075a2dc46b1407d82de05ac1e88ae702de05ac1e880ed029a16dc16b839f0a863ed424f8f9b07560ea43448fc50e0e44541d282f513fa11841bf8303086a1d143a090110cc619ac06882ad00fa05520b5c6d102d63b1a34fc2d7104505ae0a686d10792002c00486791a323bc41e9820920e6268477741378efe1adc342816b075e03b40a685b705ae05d488090e1018a09a422d85f70f5e1a7c09b804b000127e60c6823e93871a2408880d493270ebc6b247a987a2290c1d246dd9fee3bc233cc679029915361d7854c8d571b74127454d86560c8c3d4414d8d5605344c9814d0a9a37323aac3d109d115360a6854d1ae20ebc3688f2f07a22d5c16b87b50a86190c3978f3a8a9b2d5c2a683d10eaa0ebc3288bcb1f8a2b4c17e83030e5219fc7d889790c96053416b8fb50c860ca47434979875e2a7c3da4755829a359a2a6c755029b1aac0a6854d15c103060ae815f018117261e789c31f6d15362e4814d0a9a0ebc3558b570dce27e22e4c5c90d56053462545c9994e15341d78b5705ae34c44bc86850d6e1b640f5849f0b9240343948f9f05d60ba417e8303153d329e0a686ab19071b4471380b91b7d1e1e205859089d32d5c2a1414d829a15341d78b5705ae13a45e58fc9093e190c2e2c4d51d9113a63688ec6829b2d5c2a684e905ae0f441d78bcb1f8a1cac3c187330db217143c3814d1d39171610490e70af217147da414d96ae053400580091fca3a6a0a6c3af17961ca439986d90e96152c0f585c10b7e053254fc33d000605cc0ba80c3018a06040c8805301c604a4036803717ad1e1e2a683af09d22f2c3958f891f8a2d5c16b82050c863ed47c18bcd09aa06a41b28c5c89d315341d78b570da213a4778820907a62a7c6b583a089d3153427486d11d2113a610285690da2002c00483cd1fca3bba1e6c3af20e6320c0f483cd0dae1b3c34186ff0e96031406182e90a9211641c284e88b870e4469d454d9aaa1aac3b2854d1a322d5c16b83d10b86357c6b28209099a127c3ac905b1f921e0c65345c38792002c00484ab0a7a170a2a6cd551a321aac3b283d105ae34f42a6876516ae350c3c34d3d8016002481c85c39a320f4469e84d51a7d15366b282090b860f445ab83c905ae153424f85970e0e14ac6a34d6b8e561ccc3c186d90af21714873478787a20e7c24f8fc9074a107c19d8d7b1afe08243c34d4789820bf44fe45c38b861cac39987830db215e42e281ec9a7f358c69f8d5a9a8713446b04d3f875a190a69ecb571492150a69dc1e30a75170e1e983a50b92170c81581ec9a6f0f3c1d046ab8d56359c1d78ed516ae0b5c50d8eff159b0ebc16b8d31159a28d2699c2e305de0cba698c7010e6617a268ec045085a14923aac6d11de51aae3aa84d50d5635545048ec88eab1aac2178b571a623552355c7550d5635223aacd1d085e09343aa8d33001600243558d37099a359481c8d5e9a6f09345ab82d71f552b5e16b8ad69a671aac3068d629a630ebc4cd4d1d8da234746ac4d2f8a7a16942ae45e7899a179a5b4cb691bdd34b67d381ea9a5320942214d21899a3baa68ec42f201a3f145ab86d105ae28246588fb49a331b446ac4d0b885a3bfa658cef309aa3b9a61dcef317a3134477645f18be20ef25e7c5fb09f1161e2c3865496d70ebc16b87330e021d84806831f05d50dae216836a95eb078405a4aa79d922dbc30546d181ae314c6aa411d89aa3732083c52b0989035e57a811d020e035c61c80c7079239840f486d11f1205f40c08187154e308a06bcaf5020e04747838dc3040e39840f486cf1f6205cc0c0818701ae308a57ac1071d2929a60c090fa933b26745344abb85ae2aea27fc4d31e0504b66fc80b91c99041e27f812d023a2dac0834a33874232c43994107875e05bc16b8bcf0d0a1b6406290df03d600040838dcb017238ca2c3c3d30b0d1a2e11682148b0f1a2c7e48a3289ff13fc57a8d0b07a604b410280c702de0f2416b800b00122f446b18d5b0e26161c6b387871ac12f466b18c3b0e2613546b344ff825a2bd427f8bd11ab513fe3b2816f07920b5c2168a5d09aa359c3898d6309fe345e36b90de9a232b1c2804d0b87a60eb44e190a895330f4c104816f1fba14943448fa701aa0444873412d823a04b46a480c718ca2c423c3c4d10f0d1c4e00580091341035e06b87aa849314fc7f9412d9a920ebc3898c8b1ca22f3c34286b70db23ee454c80c5018605cc0ba81eb03d204b411081c70491340e50d8e5e97a30cec19b841f067a2f4267fc5fb0ac92c7e1038fbc95eb04746b24a8b875e356a3d4c7a92019034e07280d293af386405c8db281af035c4eb4a5d893e3f2486749a982263e6a3bac4410111047652e811c8b9f3a7c2688e98823b04741e4800b001226a408e85cf05ae1dd474a4a198a7a2bd24d4c4ab0a8232ca08ecb1f0b9e0f240058009023a12ac2a08a1913522dac72a4a19979e1b6426a8a1903d126a61d78bcf13521a1435b833d018a05d40298a8a959f2b3c0f4411d823a2c7a679cf0909a23c0a661c045008233da659cef509aa3c2258fcb1f1ab931f61d686eb82de1baa62eceff09a23be234ccbcd1e21194e0b7865289030934788411982de0b5c2408fdd0a4a1a647d38118963f00241e4800b0956))) (q (q (ReplayFast.packedGroup 6 0xb5c013812d021e2d745b083d10026394452c868d0d6e1b640b98175023207ac0e381ff0406090c0c4412d87a20b94292410f87a2081409687a90226043c53e412d840a0f440b78fdd0a4a270c3294119948207b2013c119004e0b5c09b83cd07a604b426d8d1d1d25136e096816f07a608246478b13196d04b61e9816f0b0e2a6436b90e7025a044c343872b07490f3606382191d3a0b5c1e68efd008a0eaa1e6c20505be136c78e8b711626335c0a28836826f046401380c704320fbc77883d30412237433d88db16e23bca08cc119075a009c16b86eb079a04dc1e9820920e6356a1e6c3ad079a0f4c2cc413782de04da1e6ce9d040a0f346b2412da14e043454c4119804e3bbc16b8f190232314454c411982de0f4c1048c8f16263352013c119004e031c16b812d0b4a12bc2a0816f1a3a286c1e283a71ff616445c2861b0b9b08ac109412d804e05bc16b812d0b9a287473345cd82de0b5c50e82d71a3a0f143d58c291d36011416b85f0825b009c0b782d71422286a08cc027085a011416b8c7d023204b41d383af0b9a0eac6a9411985ae04b408c83af1b1d17c60c38a64823310b402281188b9b1354257824d0b9904661268118875705bc59f412d82de286a013c12d004e0eac72f8e93040a07a43678fb102e6061c0d28c20875704b40138ee685eb0eb42a483a10db607a20cec5a506e5009e01382f5095e067217ac02707b62c4c0ce82f5075515365a8860a87570eac72842f596260f6c17a83a71a5e17ec0b782d7075632dc5af8e97008227ac5308f98875705bc16b820503d21b5c32a8abb008230fc58689ea85eb05bc16b8ad522162c344f58ad7187d0676589819d075e2cda0cec16f05ae2b5436c910b0d5a32da013c54101fe031c0ce85a505ea185c1b9858f041a009c20591190675009e2a085a50c2e163c0fd8373078a12bc5c28d2f04f208ac0f48fef004e32bc36b42f59cba067425782d705ea0e9c69785fb1dda3a4451c8eea85eb067406382d707563bb47488eeb040a132c17a43ab8b4a12bc2a085fb1a5e0eac0fd858f0b22186420583ea875707a483486d703221bfc688419d9dde0eb458c412d825a3bfc07f8b431de504b609684af0a9a12b42578ca9049a10bc1d58f8b075a2462096c24d085e04b407f819d088e153429e85f105be12ac0fb88f28c1b051442745f18b4a14f412680c71d52081433d81ed078a1b5c2c8858d1f9218947c58213074e08ac5c2454d8a9a449c1d68eb909b7081426d419d849a10bc07f819d16860b844ef81f711e617c42e68d210bcf14ac694419d9952067226dd0790cf50eae063872d0e661e7c36c81ed040a2da42f38eb0833b0934321820503da1b5c7e48a111f1504b60ce812d095a12bc1d58f7d1d0e1c847bb43ab895a12bc07f8b431eda39fc3908f68833b04b40ce83ab0c1a2d2a1d5c4af1dda2c4c1d583ad1e250eae1d58cd2833b04b425780ff033a111c0fb864b075a136a325c24d085e0f0455a454d8c1a3d7a0cec4af0c962c4c126842f02de0b5c2a6819c8c9728440ce46438c1a3ac2096c12d1e2e04b4126842f0c863adc10281ed0dae3f248068d7a8c87093421780ff05c2190c1d383ad0c9607dc7898fe511e6276417d464b9ed62f442e64643849a3e2c39986d903da081474c43ab849a10bc0208794825b04b41d78d67075604b22e6cd2f0bca07ac3d185cc8b370b84006454d96b6166a1d5c2d7049a134434883a7018e0eac1e2854d0a7a16945c285910b1a08ac546454d875a0bec75843ab89a210bc0b789be825b067409683c505f63bca096c19d1dfe06740b7812d0a850bd60b7899b1352416a0cec16f142504b61d0873302de0b5c61d8b1322163362068c53d15dd01f6068807d15c206740b7807d01a20eac17a8679075e04b42a68c8a825b04b44eb83cf146517a616b89d08a9b2dac1d7869f0a9a113a24ec5fb0a01118629584c0875728240ce42f581a201f4641419d81a201f43b240d181a235545ab819d075e0b5c50d8ec8833b03440a6ca091aa904de50d8efc81a304dc0a680d1075e05bc16b8d02829b067406882f5075e05341e4800b00120eac23083cf20d60e8479a872905fa0c0c33f8a9e88c33fdc74e43ab81a20bd40ba8191026e0ebc0b7814d0792002c00482d70cfa286c51a8041007a30846668c6f1fee125c77e833d079e41aa0cec14d0da20f2400580091d22067436e42f5875e1ad435986831f923e9c062905d2019067609b80d1075e05bc3688003040e437c83486d70db2064434186ff16d63ee406282eb033a320209bc0d102de2b32068cd19026e0f3c06882d71a3a356a068c0d11a7105ae7c88f8905e229a40bd40d1829a0f24005800901a226846b140d19a3204dc1e780d111ea357a068c14d07921c4c5248d19026e0f3c1e48d310f6a1adc19e8d630cae05d42f280d0826f05341e4800b00123fdc6b240ed8e661c041d685e881a30644280407d85ae03441d782f5093a05ac1e8906b0e5e01f4076814d17963f2439983ab026e39ba1d5c00b00122dc479b42f582d603441d7875481db05ac4fb80d19aaa01f60b583d105ae01f433c83a901a20ebc5118a011796190c17e87290e6619fc7d886d912f242a474240d185ae05ac03e83a9029a034407683ad05e90ea61e883a906520cac56043a982de3e5c192852485eb) (ReplayFast.packedGroup 6 0x42c20f8361078a3a541d287291f3e3ec45af8e51094a0bf45a38395066e3a3c2b98e930f363a5a2b9c17502e606440c084fd168e13121b0c3611d2a05a417d8e910ae636b41e888bb0da203e22b9ce950216107c2b98e8d00121ccc36c81e903f603822b9c3a30ae63a522a1c91f209e138448d43619d2a16a42a1816916be00142528d4903de42b415c827704f2172c2e0825d07220e4c74784fb00ca28241b045c18b823a3c1d7887e8b97042c254800908ea036c3a282130b2916a645b85739a920ebc7474543801212a474a86b3094a150c2b185a9046215ca2a1c4a9001208ac11b85ca82d31acc2548009094a05a42ae856304f207bc11582351d2a150c2e5c5910ae703743a245438952129435981690ac6157413c832d83de103434841698d66002420785a70b961d1474a410b9a9205a474f8573065a0ce474986b302160904871906711663a5c19f8e8e8217042c34186d703d63a32085ce8d0ae60e9c062810b147a1acc2b98e5102520cb42a1855b02ea17067288005094a064403685011571150e0b48e9f1ca2150c19683391d261acc2548005094a157c45985fb1d2e0d0c34e410b82521704004824102161bda0b4ce8d0ae60e9c0b486811f4e031436181ea82d30cb419c8e9309aa0b6c0b48fb48b833a3c2e08e9f0d6615cc7288d49117e156c1968917074e0ce474984a5067e3a5c280819104ea42b40ba82bb0d6a095c34188f3018a1b0e09486fa8b831acc2b98e8d117e0e9c871824122063a522b9c543065a0ce474986b3095212942ae8e8f1d2a1b0c19f8e970bf63a7c21587408a870cb43598e8d0a860bf474785730aaa1b7448b891f05ce17047e746dd8ae608dc3598555065a129474783391d260cfc74b90ad0a0115ce25485731d2a0cb42528e8f06723a4c35985650dba0cfc74b85fb1d3e10ac45f46dd8ae61b0e74a832d1d1e1c4c4894573865a1acc2ab88b30d66155c2a98d49074e0cb419c8e931d1a394445f88c90b823a54215842d03d61b5c36786831f62031421481748a873a542a183c51d1e15cc38983a08ae70cb419c8e930dba10ac74f86c31d3a150c1e2859705b61acc25481690e563f143c18fb50ae6133c30481371d2d1b761968e8f0d66245c48382e3126a155c45f46c38b4a1aca2a1c32d1d1e0ce474986b305ee3a5474885430b4a3a722a1c169079e2504482891505c60c7c2a1432d82d21b7474a82dd065a3a7419d8e9305f63a441e789410d862492369c4c70b9b13040f1818e8b97107406d432d8f2a1acc25486dd065a16540fd8e8d1d2a0b742e585e30bb617ec1208e97099e416a2e5c6b309521b74196858d0b9a3a5474f842b129e155445f432d8b9a1b7474a833d16be1824369833b1d261d5474f85cb085613543d089410e320cb417d8e9106ce0bbc74c89070c460b223aac6b316be186412e838f072208922e5c42b09aa172a369c7551d1a12a436e8e9505ba1acc2d3859103f607a47d387a91d3e1b4c3d189408da71b7425486b30b4e164474a82dd1d1a1d540fd81e91f4e1ea474f86090b9a1b5c36986ff0f3e1d942e584d50f291d9674a833d073a1d923d4c6b31ca217ec30b8e9709063a623aac5cd09521b743598b5f094a1ea447e87551d3e1864411825d0b4e157c2c8868f84da1a3a411c947071e0bec4868823125d1ea62e6894f09523a5412085e10f51173674684a9001217942e682410bc23a7c12681271c25208e1778e908f63157c2c882770d1d17362f284a91d2a17342f088f30f533a7c3d1c42b0f2b0cec74945cd8bca12a43aa8e9f0bb60a742e685e50eaa3a7c25485db053a1b7435984a50f2a1e8c10a822b0462157a3d1c00901c11e562f287551d3e12a42ed8e8d02d2185c74c833b1d26192c36c81ea8ecb0bac74745cd8952176c36e8e950d6612946d687450c2e18643b2855f0b9a16423b2ce990dba3a543598b5f02d2169c12e833b07260bec74980851d22190c65b83d121651d166d68e8d1d3a086463287448eab12a400486dd1d2a3a342db81f7024209c412b829d053216540708e9d18ca36b43a2c3d311b51d0649a8713875e352237dce8d0012090412686f7824a384a375c26d03dd1b76747833d1d2a0f148358d48864f1e147f683268db711dc2f145c1848212a42f285c10bc23a7a368ce8d095200241158237046a236c06e859118c91b0e1928b088d673a3c0fa8687078222da34ec175201e3182343c6871d351a462528233046e131a346c8b1116a0bbc45d46898dee1e6a343c3b71a9119f634e82e68cf33b7c0d58e8e82df228c43984e1114d05b60d58ece800308140b783d105ae05b433c8a590d1a196c00080d51f0606a403d808b190d19ee01d8c5682df081433c8d590c160cec376816e8cf30ebc4bf4657860628ea329c303030e1b0a2bec28f0af9192e16d8ae28c870b6c5d245f985b21952292c2dd0a4917c616c912889e318d4278459985c23fda068c4af01a1161e2578d2e8a9b010c4f84133870204ca123c4ad048d136e007908e82df0cec19b841f067a05ba1e6c41b0bf105be0b782d70a4a432429442e5846a07c2121c54d1cb9080e32985250482107c0938d2a83ff10e419d418984de095209bc5fb0bb504b60b786fa8233014400f410f808232da013c02702de0b5c3d8810f1d260b5c013810f0232303c5118d488233)) (q (ReplayFast.packedGroup 6 0x2d240208b0881cf039c376812b1605039e5ba80e700aa0cf44ea40e7972a126402a835d02b2039c0b1811f058e0afc0a4825682b31d3c5ca8149893201545ba897f06ba2ba45778aea828f2dd44d080548257015424a848f02ce058c24c835d04360b3c0018064822b132c24f40e782ce058c0018ae281132b844e8869b022901565ba8337143e01544c382d714a616dc570815901120d041a5834506922b745988bbb0436039c24e8baf17821ccc1db8bb90742403423583c70ddd0226570821b0256039c06580c905ae2e240448b6e81cf039c4bb412b82c605944c7816702ca267c0268968822b051408a84f51619039e0b3816301ce26dc026897c81cf059c0b1805300a225b202aca1f14a6086c4b9849d04362b8416b803d0c8a19b451e871b02b2058c0b28adb17022c9c5c783410256286c26789d3136e01544c783b3076a0cc40e481970292051c1c180e692e7086c50f803d12e60d045ca89d594922c9a4b9c495078600f40b3816316622f0452e812b076e27544b9449d8962127250fc16702c629f457f49ab85ae2eba4bbc16702c6287c4d5804f12ed2c360a2911313ad298626a8b4494a7294c5304acf959e2e82584cb5516192be60048a9895cf2bcc0194acd801e2b9c5664af385fa14a2577c00513992bae29f8499095612c41ad4ae9800e273253bc2fd14ed2a660b18a990241275602889d495cf25fc4e64ae384360192570c9a916750546822815095b315042c8479d807e133c3ce4705830e1c140be4ad7830e05ca56ac3c515191b567c186d505e52b4e16c8aa502f52b3e03e8ba2959b059c0b1800f00cd2aee1b78ab589a60daa556c07f137d2a9632a86c0951b0b745464a9f9f8a270a54dcf910eb126a64d48b6e953310f45304967892a1264176896680c3059c0b189cd00c2019a546ca650749259e18a8966950319548444a7d843601aa4dec2d9137927060c38a308eeb0eb44e042598eea0962044c5250caa107c36b8aa50111294e5298b8894f3061c0bd4a69831e131a3bac5990ee926a65c489a914a701f45ba49a99712059406c80db078a07ec52989a914d1294e0b1811f024209045294a6b878a41c2534c089083e1bb42924a65975e1cca530c25902c60b1c15f8aac84b3123c12c49bd975e26f252ecbc1166229245d44a5787a20f545e34a5585e22ebc384497b96ea01f44bd4775891e0b1c15f877484370b1c168819f14aa086c0b381632095086e52a82d1058e067c0b3816300ce086c16882c7034200140038ff28e9f123c222874e94ab25fc5ba477584aa1dd2526c6550d69292616b83b71421290e5ab8a9a8e332d5c38c4a4196ae3eb2344cb570d1125be5ab896e8bd32d5c2f4469f96ae1a7a326cb570c9928f65ab8ad68ea72d5c3a9456196ae1582264cb57099128e65ab8a5c8dcf2d5c3734a3596ae2932519cb5714ad192e5ab864a944b2d5c57c4a1d96ae29e250dcb5715b1190e5ab8642866b2d5c19a439f96ae0e7a50acb571f3116265ab858894272d5c5354a1196ae3f422fccb570bf11cbe5ab872e94032d5c7cd450f96ae143a4cdcb57133527f65ab8a8093ef2d5c81e49f196ae431a10fcb57043d19265ab86488c8b2d5c32249d796ae3e8a4e8cb571fb91d865ab876093872d5c7da475796ae1d5a24fcb57093d1d665ab8758937f2d5c7cb49b3860614a24ccc541133126a616382bf04a9268619e85289303048412a452996ae14a22dfcb6715d216fc585497f80c20b44163819e92f7035c5d1474fa04e022232acb570ca919ce5ab8b648b7f0dc418185be8bb3126424a831502ce2ed45798b1b060628942df898100fe25ea2dfc1670ce5018603082c705a206841ab8b8089eb107c12080888437086c2478163088210fc2ec811e8437125424782c709320afc04482cf04a9018624c831706ba01841ad84ef09ea0cf45a88191059a0b1c16882bf0436063c5b18aeb21f62cb210dc19102ce059410d454b96ae1c0437e86ff0db21d3c24f81eb0b7e152a4bcc07d1d1d246620b80f691eb078405b487f997e33141b38cbc909b102c12e4845857207ba41dc5910c5920e611a80f88e870c6422586ef8dde10d63a18434860b0bbc182437985de0de23fbc1d500611fd63fa87f70019208e13d819e8f530a7c50a47a387260d723d0c1dd033d1e7e422884300191e6e41c883b00191e5613d805b02811dde02e81408ecb0e4c02e835e822f10b408b45cb8732172a3aac27703dd02fe0fd8b6d164a057c0ae8acf017d1d1614981548e8308ac4d9471985ba1952389c5fb20ce177423a84408df70f3c52a46f788ea097236ec6dd085a10bc7a746dd9ea610c47a646d19d8238742188eb68d871b0c75f8e1b08623ad2361c6c3085e10ac70c46c38eee3882359c4ef21b11a1e3438ea31d4a0ec46a543ed87de0fb420682f88d3b15bc6d545cb83ca02ca2e0c1870e2115ce14f81d904b5118607e80d882d312b4230410b821612440b4410b821612240b4c3bd02d1042e0858169074e107c5ae8b6116be3a34728825d1d1e3e1c6a48e951d220e8c88187290e6619fc7d88f9f0db2030c062817502e60ba40f4822104c6071c181884c86c3102c239825c82d3042c5af816906c211cc12e810b083e0d841e28e95074a1ca47d8847302d21acc72884a50ae605cc0c084c70b4a16a617c83e88ae7) (q (ReplayFast.packedGroup 6 0xaec54281b500de140c3984a11800a00c41cb803693f7129429884c493d71fb400a87d093d314c428f49e58a62146a4f1c23b046e21724eac7cd000a00c443387e910be002406c882d010a032403b8bda93a703641f849cd840e26de6e883cf1ba926a61038db6934f1f34431c01710c52686104820518351fe648083970fb5006600c87f8933f0934616499d90ce218c17788689327005400d87d6931f11dc2ed49878206365a4bfc205040e349a4bec85f0036234a4bdc97b11b6032442347fb8012036417c87f30ff21fec3ff88010ffa1f9c17182ef019e377a4bdc0cb019a20da4bbc81b10420bbc40f49739b6236e41e78db492e31fa40bb87ec902f05dc085426784c6099c53347bf81b20fba178c22d05e11ed60a987bf0c211e8e235847112911e3e14c90f68e2b00240fb829b066118f62f9851a82d73c1c0b58ee313261a7a294c22f05e30a8410a420383ea1a320dcc8db05de234a0b5c4d509a63c7478a8203083e14a40dc82f91de205ac30e84731e0e14844b68ac11b9505ae08581b909a63c5417c8ef1099e3c3c2948203083e135478e8317094a0bc40a4852d0a36147c2e881a909f20cf41298c79007e0cbc0b5871485e30be47788901094a3b8c17883650a56126c26285f183aa06ca192c1f511690bc600284a5060630ac2958169083a00cc212851b0f4617c20dcc5290406133c78784d31e2a135478e82fd05e23bc425282fb03720c92294c203099e3c3c2698f1509aa3c7425285291de20bec0dc82f9064b11cc2068325029117c62e884f88a530ca4101841f09a63b4c16d83691e0e0ea42928dcb078a25c2192c52d09f2174428d4203899e3c3c2698f1509aa3c740048f0704060c9477885f106360ca448b85290c3a187c3c787b505fa28ec6e5863d042a08ac45f47b59da6241c17785248f1f41540a48941071e0bbc483452989521e3c2ed432584063c1c2678f0f09a63c5426a8f1d064a14a448b831b125114a617c84a9071e052430e897321050c9625484a51f0e24d477183ad1e3217ec2ae840f102d080e78384cf1e1e134c78a84d51e3a0b6c18f8325085a0cac2f88ef112ee25ec0a4820305ee0bf42948ee284073b4c0858009078a0f747718dcb0f6a0ebc101497b92220e3c17c497789521874841891112e713ac2ed45f19da60b6400483a91b9617c4191803f00860114195891718f2335c7198fdf078a25b489181208be30bc416c8655175e27444df86b50e661c6c34085f107460cbc1718ee28be339a417e8005073a35940b980c30302006c071803718550bc617887031f3e17c419182e71dc517c62f8810a92e3002406d80e112da08bc0458215134e343a4b6c00901b643e4070496985b628024b3c017002a22c425f885c92ab12a425281f5046a3242426c4a5071e0e4426047a9894a106c11c85cc8d3b002406e893b12661ffc46c80cd0d391de649682ef12151dbe00481210116047c21d829b0ebf09cc12b474f91fe144c4484741a0fe39d474483b71a811a6600281a304de1a62326c8b70bb319342ec8f048def2de476846ed89ae06541a1904e8d3327ec033466d9d8a3b941268e248c9b1de476d860b8762355a2ecca0f1dc1100e20182290a8e1d7a2dfc1db0b4309bc0cf45738052063a276c27d09da13d60ef81a089330df418c8376892b04bc450436186c2381a247cd0b1e110f1e714842b1c550ed6635833f18dd0ece47e88fb0a8e23ba1b0cc55032a38b21acc02f031d013e026804f10f50d5625281a309f2077c0cf43499dee0d0476e4227844e16820e8c1d101310d16004810909550cc6090827104ad03561028f8315a20352168c5410edd0b3e21589fc859b2f344f286988593010c1b48a608007000c3d442c78006213215fc0030ae5097600186f684b7000c1b0425980061d02129c00306b1086e00189ea842f000c1aa41f38006182a0cdc003033506e60018b90832f000c7ec416780062d1a0b2c0031645058e001825282b3000c1644149800609720a3c00304b504ae0218bae81cf0b5c17580899f3e1d5a030cab300ab036c11780fc80732c5c5db4003800600e457c80e6800704ac4d4848f092a02241f58b7515c20b340b182bf02ca01f45678bb3166a0ef4001821714ae2f1c10489e9134a02f4554400381ce2dd403e800300c22c1424a83bd166a0b8402a897f067a0b340b182c71fca07cc5e2899d14920edc02589e28257039c54c8038811325ec17c82fd00aa058c01c81210dda04aa01cc08905f200e2095c9a116e900e6095805516ea25fc16b833d093200e41b18049159a27340a3896714222b941d78af0828f2dd416b8055067a2cbc50883af176500e601c8b7a811304ac5ba8055067a2bca01ccb49025605240a3815902ce0594570812b16ea0b5c5d78701032e0bf401c81810c923e245cc8b5521d22c2c5658088832f2dd4549805482b301540958b75067a059c0b28159000a2b9a0a3c12b169212b424a82cd09320b4418a8197028e16945344147892a2b845ba82d70caa1b5c4d4848f059a058c15f83f1028e0c0c57b83d5042e2bb410490e7145e040c4f4419780aa0cf40958b4915c22dd416b86730932125418a84ad059a0b4415f818f098a14ac5aa81b912aa17641b8864d0b7d0566256825882932dd416b80e700aa0d5c5d78701067a2bec4b882ea8257) (ReplayFast.packedGroup 6 0x280c160838508b218fc00980bf060e159c46686350e91280e1ff83f9126514ce2528533098a07541c547dd89522c721aac18904de046c1aa819b0d311eee13882548ee70bf417b830107f216cc440445988ae11644144407922620fc5a58920868f0e1417189330fba210c49c893f07f205842358b2714061eec1a38773080d2d8e31d863912a52d864aa856296bf0a8c14d85dc92c7258c6604b5d88de28ea5adc1770a1a33125abc5e108ea17725aac29904292d465ef8c1906e230525a5c3ff09e12c6e1e2897b019e1fca307c4711736183a549c44109160d7211bc5fb096214fc2ae8b1b046e42b45494b3f8532084a4b5c473029125961e9820b11b5258e6518cb91926009c65d47478e8e25ac4b1807f12c92a4e25885fb09f614fc2ae8b1b046e2a4c09b9067053a09b429b8146952712c429f85fb0aba2c6c11b8a93167d2d260b58f72952714fc258849d0bf613ec1c8855d08ea2a4a5a3c0e105652d166f98df906d232825a1c3d51dd12cfe37585dc8b0f161c80a822496770b5c52a4b37801e3ff2597c58317251ace1c886b28ecf08d486d46bd83aa0a7c0da435f8bf60d7a28ac371130a06ac35e87670a292a462fd8a90940f346c5038d26944f289c6928de7075e37ea513ca271a3e0edc6f14ac98f721cec1ec4a278762289a506c2ef00ee33d2503c3cf1a3d280e2348b2e88ab2834501845308aa281a501ca0d1406116c5644a0d88a2115c22c8a0c966b0a6c2904b318bb222e2597c6352005155613c855495c313ac1ad471f82b61c7a4eac29315c102f605e88b6934f038c4d389d48e6b2334445829510662b8445a471f870a114439a435188a20ffc3a4871f06a12cb60d58c948aab08dc2aa81f0964f0a5c3084b25881a103c0b449f7807e27da591c39102912c6e29f84b119fd2c6616e8756826f14fc09b4b1785b2127a586c7070c851bf61cb808489930c3c60f433981822e1a08bc15d02b6045a18fc4a502120032060c0c116e50b3e26a8369059d030659283af01821a0437e82eb067a030433f87290d0a0ebc26483a3063e107c19c8b7e81830ebc0604b0ba02614840ec812e961311cc2224b0597d22f6c5f1802717b92c0e36280b515ff0e4c27e4431885e10c477a4afb86861192246ceeb1dce3ba47138eef091a3b5a57cc1d3034244340cf425984da09623c3c4150f0d299653283a095ef10b41d1804505ba2992579c2db14c92bc615c82c503652bbe093812104e2050a523c1d5148e063a576c22b042a0ae40f84ae595ca05ea575c0df041e1642574c31100652b9e26a8f1a95430b1416581f08cfb0c0c0c3867c8e971bfc55082e68a9315243a5875695cb01e400f4ae3814a021252ec46914b91efe23487be8a3b078c11681468717185c28e4099871602621bcc37f06f12b86238807f0a262f2256ec239031d28ee099807f052628ea4bfc28f08de055a0e6c97f039a344a56dc2a30c59272e27c908709f91db64e5876d1f752b3e10386c6959b10340a44acb85320592560c273028d2aa61708a9b88ea10fa0e8cfbb207e0742463c8b90a8e231a39ac3ff05c61cd254cc33708812a4e2d7814894fb16ac0a44a6985120552530c4eb0a7529762b586108387154c2da409980ea070c04c4a53819208840754a1b82b60e0c03b89e28bd70e7422f85ea93c711bc818499387c60bea49ac23d083a03ea24bc00f092e09ec03347c7883a08f42da47bf8ae218421bcc46706f10e362c0909883a30e340e845b39cba3bac0ca8c6c8b6306ac66c457d84da0a6c0a345278a56146a133c2d91536434a083c4ad020d00664c980190f8d07361048d5081bf149c002823b046e08c411e85ad14ce037c0e684b9006e1e7c45541cd81be08f411881cd0b66299c50d85ad0a4e278c2d8823704ce15f43cfca5d17f6301a2bec231046e22aa133c14908ba002410e82c305960aec3cf85030a3e146c54284750c3a01bc04e860304ae067c093813f10221fbc46482670c6e071c2be88aa838f073c0e388848afb294c2be88508f3f06d445581771115037e11b8231115607342d985ad0a4e278c2d88009000a08ec118823d05860b2c15d8a61006e0c3c25c87bf01bd142e44b892b0a1624c206fc1490012037c0da851b08ea187419d82570776049c36186871269037e0a4851f0f3e11d406f479f81160024002833b07761a1c491889b0f3e01fc43f40df87761a1c3ff893f1136037c4994a6780120362530c0091822268406c8bf69437021450d4a5d9342082c6174a1b8462278c542823d047600140188527046e286c4554a5791ae05dc44b497192e21fca529c15f0c760024002857d10821e6c1c082851fcd29263de86a91395259e28c81b48e63081c6cf4527802607344f18237046208f416587ef12ce006c3e988b1016a10640a485270972230a293c45d116a1fbc455800905960aec29181cf07021cc406e88bb019a149c445851f02ee14346db452780de06d428188330a4e0a3c51dc76d02ad1cc616582bb08ee146c0da808a839b278c11b823d039a1fbc4b3801b0fa60e5c45841cd847612940e68731145f0e642624a1f877622da398c23d046e08ec50881cd046222ac4f182cb0576286c4fd81b4839b08f411b823b142208c4455837b13c60e5c1ca87d3118607343988a1b8fa622d4445808702ee01e45ef47318596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57407f8103027e2042299c1ef0a6515ae454856b114919ae47f856b11f517de35586e888ab0434074800901c2159c22a855a8bab0f3c1e98dbe88ab11541e783d305f636fa22acdc307aa2c6c22a8ee88a6723342b588c480f7043403d8533079e3b2a2b3c56b0ade239a2adc95f0ae2238a03dc07b0a670bec763447f801214ca03dc949021a03a405f800900f611fc299c0db082e1074285c955117511fe10c88db0ada251420e8801019236ea23dc0431d910f5e64b8cb880f701ec05f896d1b7602fc03d896d0432236c1eb8a8501d2032407c880080f70f5c074889d198e01ec0748aad11390f5e045810d017e25b410c88db0216082c6dd410d817e043476942958732146a086c0bf0012043414a847b0432372c46d8f0707a20bec7784295801202fc14a430785ba1c64558429583f603840b78dca83db05ac6fc416f840a042a086c0bf001205bc074810d03f603846e580c9019e200445d82b312a9043625485e3001205bc07487a3017e16dc0b58f071dfa0b7421e8e33052a031c07080db045e0854086828311e223fc47781ed164e0fdc36b87b90f7a1cec35483d90b12055a086c16b1dfa10f4719810d15010a5610c847f1b9505be07480bf00120a540b780e10a1505be25485330bc6107c2ee8295074e03a405f80090b6e086406380db045e105c10a81c305f60a0c0b78ef105b23c1c1d187330db207b40868bae82df1e8c18381531292257c35283fb0e7605bc1eb4533817e0024299847b88f60382299c29501d202fc10c850b91b6372c58d8767115511fe46d814508b705ac66b8efd16260ff678383d11de10a5607480bf001207ec0708dcb0192033c4008767117503a605f85b7108e215c14a8219106e0a442b887bf0f721a4c22d80e90fce25ec1fe822101d636e46d58187105a20cc11986ea81d303a4421829508fd116e07488430952116c2ee447f8ece20ca22dc8330ab607d214ac0e91086215c4238469017e12a400485b7018e25b407080db106207ec1178417052a2d542ee85e30386107c429856b07f629743dc873b07ae3b4c0b7d06f074503a642b8847017e12a4004816f01d2178c425839d08b6086423dd09116a9116e423800901c220dc2b88f3f1d7a08146fe416f90ae211c05f84a9001217740b780df16aa038441b857108b615144e3883288b70e9c25484a508b61bac2b2416f90aa0e9c42384a9001212942ae88530a8e15ac0b7845b0f1e038222dcf431d8608647018205106d05be00480db0fce08644bd8e0281d3002442383f710ae02fc00285b70baa1e6c145816f10a615ac52e87b90cba1a4c419845b01b61f9c10c897b077208a46fe83b101d1116e1d3895488ab1eac49a4429882a0efa135c187198902fe7fd80bf0aaa12a42ca826b053e022c41985210aaa233445a888b00fe144c669426b817e3fec2aa80df095216542b485b70426031c13587a3119a0a5c59387bd0d52055c0378b0b036e1cd21aac07f19a509ae7fd80bf02df1554419415d82a61a8c36f824e817f3fec06f84a90b2a15a400485b70bba176c14c8213018e036c20e80bf06aa0624214816f04d60574486894710aa24bc1fc82ef15922c9a135c807104205bc4bb881b164e0fe4564418982361eea0b7c47b02dd05761aa84a90bb63fec004859501be177414c821301b6107405f85690b6e116c214815d02df11fc234846d08aa24120aecffb095217742ed85950532002406f821301b6107405f842908b609ac0ae83550c6a031c2b485b708760c1c14b8b270f6e1ef43d386a90bee055c0378b0b01fe09540c482c500de135c252812f216205bc26289d500ea063c01487da8877211c4208347107910a60ac843b086e06241c784a5097213ec1ad43558952176c7fd80090b2a037c2ee82990426036c20e80bf018e15a44a4885712c211ac0ad835504aa09b4466434787f20bbc1bf834686ab18dc498843b023605640a4882b121e0dec22d83f905de0d1e39c866a817f12a42ca8ffb01be177414c8213018e176c2b485b706aa02fc162825501fe046c2858347060e2224415842912c1142e41f8921060f1e8c14b87b4817f02fc28184a51ff6037c25485dd0bb6165414c83550a0206d4183845889cb138c272895688b3142c80e85130a1a256a22ac925108224c41fc84f0880f14c480943899a0e311c1a58cea817f3fec25485dd0b2a0a6406f8213017e002406d841d0712101c1de84a9094a1a3c2b2440781be12a42ee89c7202612e445843899ff612a42ee85950532037c10980c70bb60d5425285010012036c20e856908b20e24162826d036a1cd21c4c41d01be129412a8147087614cc0a484c5062218fa05fc7dd017d0d1e41788550852201a05fcffb01be12a42ee85950532002410980db083a0f0c7fd80090952165406f85dd0532084c06d841d017e129417e85db06aa14042b485b708b2131435e85330582063c22a80291dbe0d1c48d8389080d0d1e1718347127e0a5444d4533831618fa22cc307058a14e412a843b02910c1e0b1853b09162a6205fc005094a0bf47fd80df095217742ed859505320d5428080090426036c20e85690b6e02fc2d2853305820964036877311660e1417184590776210c278893e817f0bf47fd80df095217742ca82990012084c06d841d0fba14cc12c90130a6222cc0a4845d0776) (ReplayFast.packedGroup 6 0x115a1d9c85502b6247c22585eb077e24f20a9c07b0012038415080db045e08542c18617018e09940ae848b017e16dc2e885d70a520ecc0a98129023e2a621d9c3b30922122c1bd815907220e4c09882a716c6115c23588430f96114c0b0843a88d7056c280846b1272121c49545019206224c48087d708a60a4c50d446b82b611ac44d8897090f114c1a3446b82b60a4c51d89230fb6114c03a903088af215449789571476229a0a9c00901c2036c117815310521d54464415387660a9c00480e101b608bc063848b06f6054c07f8a9886c318dc46288b7106622c42a3871e82a712a4252855d001200140a987551fea047c280806d06c220320a9c15302b620ca1d9c3fb07ee24ea153c46b08ce21020a9c63708ae121c33086630f5e20cc0a982a705120ecc2fa445788a6115c489452989220ef2132c07b001215a413280e10a52036a242c075192909962b4821905f602fc28e82650baa370a169c1d70365099617d861d017d057605f807b095200240ae80e104ca121417b82d3083a164428e83fd0c3218764b28b428c33147429984a5082e107430c8da7098e0604363461991b212a425283cf073a377c46f83ad0ba215746f843fd895210742c882f7082e0ff46fe8de9140e25541d788b68a3b25cc30e8eb307a23af2169c48505ee00240ae80e1017e01ec0a4861908ea0cec16989730a3a18761e983d51d55147628e8b4885a701ec0a484750676002430c848505ee057407080bf05a607b40b58b4907a23d82169c009090a0bdc0ae80e1017e14cc41b82d311ad14ce103820b136d0b4e03d81490c421874098808b08ea0cec004848505ee057407080bf175a081c469888f05a60bbc03f896519dd1216132800902ba038405f807b08360bec0a4861908ea188430e833b0262022c242883711ae223c03f887f05a614cc4b283d519dd14ce0b58cfc890b12140678841175a08141048c390a3b0f44759448592e627346e5426585f6099403d815d0a3a02fc22a800901c2070403d815d0a3a02fc22a800901c226dc6ed426582ba14cc05f826511a61294263818108aa002407088d705de37444c58da285a71a3c0a442658a6601ec0ae851d017e115400480e10b6e1aac2e885d708ea05241fa841306260b4c3f988e311b22394468822904ca114c2a3848485a712a4252855d12e61af43cf86df05a624ec34e856f030e37cc3ba8de885a71af416983ad040e37a236fcdd9040e380a355c0bf02ba115403d851d0012038419d89731b9626dc10386ab11bd1af66fe82071ba91aae4b988d70d1e0524209831311b20e746d38df71bda378c60183190cf91a3e46b88370c421874098888f011601fc5968c9e8a6701ec0ae851d017e115400480e10a660bec0a4845d08ea188430e833b12e607b44db8207106e235c34788d30972238451d8131111d1a3e1778dbe8a6710542d781f507e51476254861914fa164223fc0850365115658d897b0fcd057605f807b0012057406f822d045608bc06d82190c32052425484a5098e104c2b184550bb2210c06587fe88ab1294254856307e7289c45b415d80f60a8400484a50426085406d86190b06052420d80f1020b1ea426340bf80f6002405f80e101b60a8411782150c32041423f8148820b01ec00480bf01c20a8406d822f042a160c30b810502620a0c0ae818e85071294263839509cd0576162889d108e0014252851d03c2076c4a187df010622044268075122a13f403484e300a23112098c1b7036a075c042410d82ba042a082c07b001202fc07082a101b608bc10a861701d2227442385b7020a23c4086810310421d5445d410d852622ec0f7827703ea097c13c88210a8a093c4a386e507e5041634788ba81d304340da40bf908e01ec254813101d2186c10988db0b22041405f416d814a020a0aec16d198d04360568005036e075437e8034817f04c405f88f1108e22ec08681030eaa2082086c131017e22ec0048d950eaa047a074c21911b603a44a2810d02ba070608582071b95057607489451b76043610c810c820b032408240e98432236c09880bf11e2211c03d800902ba07042e88941024e03a40888808838322ec4a388470432236c06488010b2e23c42548009094a1d9c3aa89330aba047c41085470206202471d415d826202fc47888470012057445d8755023e261c410415d8432236c4788847001222ec3aa811f1042040c6c982071b3104c642380bf11e20a240ad807b094a0aec165821d01be25140ae8801117608cc43481c1026209841328881128e13b426141c18382073c44e8967128504c6204863920c61e6409881f482bb08d445d40e991e2211c0048941024e044471e8d970416385205fc0bf00f60a740ae828301d2236a141c10b095207ec102820b0b223b4a0aec0df042604364bd810585662002074c20d04b222ea05fc84700f60a742eb894101d2174c4a380090482370c6dd8d95024204142a280be820b12a42528dc9020a236c10c85830f6104166e48dbb021612a40fd82071b9616942c840e981fe041412a8271104102fe0f588bb0dae271c7e480df0742151c4a2407b81d2043403d80bf0012042c10388db0432036c45d822f108a0852074c10d01d21e8c05f84a9001216dc22a821901b608bc5aa82150bba0a0c15c82bd0a661f1c2aa85fb0342031c457887504c2)) (q (ReplayFast.packedGroup 6 0x13dc13280050d561c2c01a814906a61c7c2d082cb01f91c7e25480090bc2047c549470b834605b427b84ef005e12a425285bf03b62d5c2ee819f0572174426046ab834605b427b84a903ba0e4c2d086aa8bab05b40d184f703be099425480050baa00cc01b83930b7e1aae5ab81488bab05b40d184f704ca13bc25284418baa037c80384c484cb00bc254838f02ce263c0a441df834605b4277870b005d05b60b684ed03be168441184a90bc22d5c19b8009023e11020b6c1a3005e0f1425284f908ae272c13e86ab033e020c0ed826508ee147c22c80e905fa1c7c03ac16d108201d43ed471f9a1a33ac7c28d00854f002406c8083054e1c7c1358cb48e3f05b43a388410192235a132c02f04ca0524385c40f081a1752132c1a308ae129427c827d033e2a840ed89cb0d56020c017871f10ba1c2c132407580ea225a132c1a3094a272c65681db05962f840c3828304ca33141c684588e3f00144dd470b82da22d2135c26b17d91b960d186ab09f11b7e1d7896e87e708141f946d3817a3552355c27d0f411a762a98691817a3582347c4410bb519d63e98b7d1185198e2c083f08c6f129434886d28c4330f462082071891187600284ed09d601a230cc4a9094a15740fa45f587220cda2f5c02f094a17ec11b849d09f6102c5914091840a081c04845d5894a130205ec0bd102117462c086308b9b01441da80528ae712942634567894a17322adc8d7111e144c4734559895212940fa81ef0bfa15722a7c205017d14a60d790cc8a0306ac08540bd817a1fba272c16b1ef5006600c87cd10c61fa2201c8c50fde232445b84031021033617d851d0a66033426fc68d1be5121e2c68218890b22ec455846b8a66147222dc4a902ca076c2ee827d028d0fde15c8b9c809f0fdc027887a88af12945e7445388a6156c4a244538ace25242b688da889b01a40a1404f87ee013c406443b99f233a41a08c4487ef10ec02683f688771f24028881c87ef013c3ec428d89ca0a32029cc6718be061c5ec404f809e014c3e743b383c215ca1bdc4a915d50d1e0ec81b483f301240fc430580a2138c0fc428d910a137c443426583a627a212fc531094a130c0ea89e882c314c424884a50b6a130c0b08098838b0b4c28f416183aa147a0aec18703a1054e24c844b213504ce04383990a3d029e0d780a7010d02fe79683d11e7d026629884a509861304188818e805f02fc132815302c200bc10c8dcb0566115203dc1d5031e2b8c0d9402f82c2037c0a9815d05f602fc03d861b0c2e160c0178099026604c404583051082225c495863b038a097c24287da84bf235c44b828d02b602340f087f9031e051c1fc80130052097c3fe8a530442296a182c13101160dec1a3816d072e07840c78147002600a412f83b300fe223c44987ed07f20c142ac8a52876720dc41888510fce0a340e2850d02be08847f3416d82da20c403c87ca868f32646498c9f05de0d9c5968c9b11260e3c19b416d80fe01dc3e8413382a605840ae82fb00f6185c2c1802f0c36026409982b3142104ce252893502660e5c262413381d21bf41c781b7066e05b41538347026600544f587db0a1a1f92099cbf717fe04cc600434792e21d1c64942a79b6e36a40c38c0482db06dc41687cd10da219c42d850d00ee327a074c4a5098902661c88399072a04c419b8099126a12ec074801917ee2ffc6008c0502670d9c52b40e9934e1fa204cc399000a410a017c07b02c2160c30b861b02a6057417d80bf08aa24d400980e902da04cc017802909760264418883d0f962144420850d05de01e46784099819e223c47088d30faa01d404c86750e46235c28683788267004c1bd834705260a9c067888f11c20ecc46983f911ae0c14385813287670e5c3ea88d700ea14340e842a7906e205c4184293800a0e641ca803482c3054c0ae807b09520a4c0b082a702a609940ae82fb092202fc10c8455050608e407d8013005e00a41d980cf11a61f5450688d68767114c41b8853107a088c1bd884105de153a0b0c2a702a609940ae848b017e01ec037808b054605841b9845a868f217c067882c854f054c1328dcb02a6057403d84a90527186c2c88213045a0a0a0b0c4a90c6206d4106859082a709940ae82fb017e01ec2548009094a031c07080db054208bc10a86170b06054c0b085e107661bac2af88bf09220dec41982a707f60fdc14942a782b6113431b85eb143d0a4e1df893a82c30a842db85d3109a0024093833b06f60014098808b08760e641ca84ed00d205844258929120e1f8c48b888305de01dc0288c4282c3022c153829310a620fc41e88410f9618e42258161068d0a4e22982930c7223ec3bc8111169910ee1538009024e0cec1bd843b072e115c1fd894d10a623ec452892d123a254c08883190a1a392a22bcb63011600240938457109623cc494894b0fc6228448b82890a1a01dc50d8d01135a11444cd445781160a4c41f884110a21f2c41883190a1a01e467d443b96c6022c1538009024e114c21d8293107e20f442088511062112c18c850d177e0d1a149c15b052623b448881110512112c888429382b60a4c448889502221d0a229c3fb07f2242a149c15b052601fc81889970846108467b443b909624a44a58a3b11410ece248837b095212942f0894f12ba1bac22f863907f6157c1d983910262) (ReplayFast.packedGroup 6 0x20dc43b88d711a2087623782610dc506b60458067147e07344d680ff001209041288265043a037c0d682e501b232b415b810d064b0c943e18550864b022c0868c95135a081465f82db09e50ade045826980120364418888f0fda032464a41ad80be222c45a8833115621d4462815b051e11bc0df86390e8a1a9c35086cd0dd209a446481ad0ba6144c4664265839a019c04589c702c607840f2888b118622d44558b5b10b9019e045802f094a019c0358265056e01d41cc86c502ce0524205840f098e06342ac80ae856f022c66380670116334c15b83251062222c6528103200a203a192c3bf064e144419243bf85ba333a193c10b195a15443ab81770e210ade3e2889111da14442798cac84cb019c045805f039a09941e183bf19a60c9c15b889711ae042c45a81770466219a1e1c08b198d0efe03381cd04ca022c02f8cd3064e0adc4208ca5116a040c0f88277103d0ade5b183bf10a2254c44288e11146056c237828f044609840df82b702161aa41028156877f14341c6c1f511150c9e47c88910a1a23b2132c08b005e037c1c681df88b2334a0e6c1f5015d059e2068397029101ae01784a908e61b6a033c08b00be00bc00284a500ce073403581df08b20a742e88255058a09c40368167209a13020b3c00500da022c0b341df811600144d7806d0b96059e03a804f187d01ae0e6806702ce017c017848b091211dc38584590ab609cc12a82bb057a077c25c85b509760f94159808b05f20f6c002810b006e4304102813f00d6013c00c8bd483bf11642ad84a90b1e26bc045800500da172c03a804f0c410736033802f039a11dc385845904e613ac30341cd80ce059c045802f095200240ef81490816103c208840d01b20be41ad83db04ca156c2c7832704aa0aec4e3813f03990c9e1368271039b02f40e6426589ae00bc2058411081e0a742e9825504da09c420141df8722116414e85d11099059e01784a900120cdc19d84370bae05b422c839112d5019e045802f095200240338167067610dc2eb816d12d60e4c0eec07519a505b620784110b1e03641f6416780ce022c0178cd300ea0e4c0b3870b02920d74205841100ba103c30c869082cf022c669827304aa0aec4e380af911622d403f883280cf059c045805f000a1294057816d0c0e13f44d7806d0b96019a0b6c08b02ce0cdc0578255053a12a4385868e815f017c0178009000a129416282c304da09c40368c75009e02cc2e580af134605b406c8029098905b6820869082cf017c0b382c504e609c4132816c82cf00bc02f825505760af44e3840d01160f1409f816d067a0e3c0b383c30676077403a80b500561a420eeccab135a33ec1938d0082db022c002806d209a019e03a804f188d017e01783c5095200240b6806703ba017c02d81df05fa10341cb814908e611dc38585e3024213b413e869904aa115c28d82bb05363fd40458459016a00ac1df80bd1b0635cc7c28d8a8883081c1048db686c320dc46b807f111d077e0b6806703be0274055805f094a016c01784a900120d8426284c100520634207814908e611dc38584410bc6048428d84590aaa2b2c34c80d90bf60f0c22dc0bd1ae635b469a8d23004e360a1edcbad021a225a1b0c16d00ce077c01780ab09da1c2c0a4840f0822016c2058619017a017c45a883311662324237836083bf0f6c22d900703be0aec16180df068e05a427a445b82da019c1ed8441014200bc25284c5098e13b4207870b0291110622d81b687b7019c04583da87ef219c03f882c87b71294362844083bf129480380df0981057617c8be102ba332c1818cc882bb2424286890080cf05b401784a900120014252815d0912102c2078411081a00cc1fb81a90106077c26384c10c6e401c27686b30ac60aec116806701b2062431883db00ea32540868be109de08142ec88d889df3a543438cbb138a32f20efc3f70352020c017815d081a0014208803303be118600c807517c10fde01783f702b9116e254813908b62d7a1fbc40d000a104401984a5081e0fdc0ef84c687ef001401984a50ae6401c56184c105760d1c44541df881a103c2529007164a130416184f482bb077c276827d02ba021428f81d30272126c0d0415d83be09f42768085036e01d42308459196a331467184ef07ee068483a82cb03b6048c10a8d0f040e1f54470815d10bd13be04281b700ea077c276816d0092135c2fd81f50ce911860ef84ed005e129423b814908c20e6c26084f707ee1742230c02f03be11dc0a48085036e01d413e84ed02da0124188838f08c200bc23b900709ce0e342e8845707ed118618882cb01be068414184d7158619d222dc4ed0c3e146a13dc085036d077e0b680050e1605240ef839113ba019c13d85350341077e385814902da00bc25281df07ee118413280850272147c42680df0ba2116c262446182da1c2c0ef83f7005e0014033827b0342076c23081890ba2139a0c4c4a90bb606242ee446182da1c2c0ef800500ce09ec0d081d30a3d094e23083f083bf129412984f882db12a40d1816d09de13dc2df81df010a147c5af813883bf077c35545bf8e3e068c0b684f7095216fc2ea85e08e3f05b40d184f704ca13bc0744265805e103413245d5805e068c0b684f70e16175441181db09de059c074470b805e12a4239898e8bab077c2ea816d0346))) (q (q (ReplayFast.packedGroup 6 0x11cc09b8325000a14ec15e89dd02860942178c04d026e0d6a0e6c1ef0ac506b60d4808b00e20144026805f094a122c2f581ad0722072e1c784c4835b001419b817700d202ac1cb839902ba334a0bbccad199a33443768c3e80e306a4017807102a605240b0c51f073201d20a9c4770a4101c60288071029206a42528075072e28ba038c10b039614040d4804d00be00bc239847700d604dc1fb8177030e0d846138071105e01fc43e407180ea06b463a80af01520962028c04d00be00bc1e2815302c206a4028848b08e611dc045833b026e00e469d845919a601d40f080b5005a0be477c8f0b1dda0da4495887d09c61192028c1610352054c01783c5011601c4028833b083e10f40e68cd30a0e0efc66782b5953e0e920e6c10d005e0f142808e2f1e06010429241cb8a0239920d3ccad034e07340c4887b08760d0c1a58ce683130654668405180e205840d481490116013402f85eb02a600bc002818905fa059c1c7807500d232b40d381cd0a1a21f43fc80511221069e6838cfb0dda31d20c4c2f9005e01340388523034d058e18181d080e305840d481490116013402f85eb02a6060400281630312072c25e839905f201d40348cad00e221ec21d8389039a1bb46664071869e265442089110fb601c41c441cb8352022c428892b00fe0c244ca41898352022c1c8838f072606244954163809a052401783370722072a0b0c04d005e05840b1833b086e052415a85f511450ad62918149066e072e1c782f9034f08941f4416382c220c402f887302a6013401785b702c6122c22e847308ee225c09b88a9052e34ec451845903960e040d3416380be05844398153009a05242f5808b02c60e5c1c98399112a228c44b82f909c608fe4ca823f1ece0dbc7ae423f86e20da47ba4163811620c40b1838f112e062603a82f91329058e3e887c110e606040028069112a014463a807180a20ed46228c6700e22a944c2416182a606dc0ea81c9036a0a6c0358ae30291054e0b08503005e16dc290851b03aa12ec4f2814908ba11cc035832508ae126414d8255028e01bc04280ff031a054c47a805d05690586017800908ee187c30b82f1029205840ea81b300f61bf417c823913a50586017847713d20522026c04d047e05840c4816303c6147a0c4c4ef02c3101c11f804d03aa05840b183c308ae13b20b1c407047e013401784770c3e185c1c64161847e0754203804d005e058409f818902c611dc30f838d87e205220b1c02f047e07540b0813f031213cc07f8407009a140c2db83c309da2cac0b1849908ba1c2c193806f0c0e13ac15b4189880e08fc02686170786058c06f822d07190586203804d05860c940c4861702c1057e0ad815f0fcd101e004802f082201342038617047e187c34580d909120fb2203c02f091212a4004816d080e08fc026802f095208b45aa84350bb9062615c818889eb23242a388c482c305840a444f381be4262277c521009913b60a482950932148214ac2950109126614d85f088af0c9459a8250886b1a2c15c8434880f00bc207823f009a29441c6836d0a410f0e035823f009a00bc0a483c305720b1420383f0886b2c9430343f189221a2c00481610472036421a82f907e108fe0fa823e886b10340b38149010a0e5453842b782a60ad641f8921055b2924282423f809a00bc11f84770e160c94293860682a70ab40a981550d4e1aa439387bd0c2624c424c8950855b2104425844b09320c6421a872482a7056c1568297051e24c44af895111ce0df40a9822f0812201211fc02f047e1034026850300be05240b3838f072a20cc43a87d3118622d44598077060908fe026802f056a08fc16282b709da14bc303870b08ad13b615b82b5009a00bc19384578292102c208821c864f11dc28d42b789161244193423f809a00bc11f8411056e0ae41618325029203f4201c005006a0a4c0e2c0a503890ade017823f0822013420181470c3e115c15b814888af013430f8b350785100e06f85728787013425485dd0c0e14b428d438d895225d2128c02f001211cc12842b7966a01aa11fc2b7056a08fc0a3802f064a0c9c2078572864f01344fd8148864b1c2c139806a831309fc0c4423f81be08fa15bc04d0c3e146c026861f05720ad401784a9056e163c2078531020e0524303870a856f0aec01790990ae50ad601784a5056a131a134c8b50a26222a128c98100d501360268251005e2724326426588e2055a128c02f09522a841158aed04b207c42c582790bb9087600480d9106622ac45b87ef0192289a0e6c501187d07260ea818f057606d20d6c1951e15064e43987d100a22252026c05f005e12a400484a5009a06dc098808505720a6c1518b5f00d6181c033816d0291019e1cc8afe809b017c045806701fe07340d6819310e620c444b888f0fa20a3c237838303920554353865f012e01344078269056e222a0c9c1ad039a019c51f80ff0116017c2db810d195a0874128826505ca22d441988ab10ea1f4c0ad828f08de06fc1c187450d4e1a8432f80970326042c58781fd0dd10996120808b195a04344d6800901b20c9210ec08b021a03fc004811f04ca087415b80d902de325210ec8af116a20cc10e8874856f09dc17241ad839a019c51f80ff0116017c01785b7035a01ac1c68cad02ce0be4132810b135a05dc1a7863284cb) (ReplayFast.packedGroup 6 0x2aac01781f7038623c4254858d0cd63b4a0e1c4a90cf21a0c2b581c30b1a25b410c84531da5070e2e283370c3e00bc06f8481097218c427586010c0a41442d282b9042a070a318c2fb005e07dc310802f0bd613842dd8631128d13864a482ef121d12062e2833705f6187c01784a9094a146c0db8131010a0ae414f877715f216540e184fb09021a242dd895b09c22222344c00901c2251c472882910aa147429981031c79070e06f80090aaa070c5a386d28ad719e430f88a90ad616ec4538555111515ae341889d0cf212a42c6856b1da51a0e325802f13b1101e25284c109d6101a33cc64b0cef00bc555465f912e227417788928c970cec2e2c2d71d8a187c2e28e2318b226ac3b04631805e07dc47e890d05de17aa310c8ed126216ec497461f805e3b52240cecd090238b230cc2d71401184e14d81b485bb0b5c1d6854885af0b7416b8eda8c1f0a7431745e58bca13e2303c24d03d517f666681ab1d2517d61cc808680ab015407045f3834226340d145f188260ef22f5cec7148a389a140c1a30501178614d82568bbb00bc5b845db86a625ac19d4025a036022c04281d70049175e1b2852b1395175626789688ba728246a4428183ea0a022e8c19518e1173678084cd1e11170e1d786728af3082c87490d70af116fe5fb8c17004e30220c4cc3f031232b22d4c2f905f60f8c0ac4497813a125a2c5c3cf0ef910d64f08ade85b70b6c21a42d980860da416c45878762025a0ddc369037515661e78a588a5f00bc7fb4529873a0cba292c00f0b35144652690a28a1b10444b5450785362b02282c239005203ea279c2df07d5138e2378154870708b41c1447f881a0faa16ac4ad05a9115e54d8126887701f473043c982e641dc85542f788221092095c12b0c9504261e48edb021212bc1e4845703e63b642ec8af6821311fc1e484e30a0e12b428284f3087612bc28680b91bce0bdc084450d88760f242718507095a141427984af1c8a07cc17b8e408a0f36bc05c8e168a0b390c05c8de489df0ec41c3875b078a165c33b90aa82130f240848ddf03e637821b5c4cf06d513262778ede85ef0b6c26787610d6e0f241d8817309d2061c1e284c905ed13de516864689e70f240848ddf017238fa277c2dd09a628e2276c04512d110ee1e48a97087639b2271c3c908763b1223fc3c91aad1196103876888c70b6c267876088af0f240848ed6887710ec10283c91d1d10ee1e48edb07920424257843b1dc207a436b86831aae0ec462d8c1e887712bc76b85d914d61eaa21bc9d10d02316a21ac0430ca90ad621582b4880f131c2e184c0880719e466443f7867e2afc17383a705fa161a1f8c3a7046e1762049c5a504aa16441508092878700bc16f8248877f0104667425d882609721c6c4630c250e262848614870707540c742d985b2295204dc22101350d7e16d8688869f12bc50c4345852e183a030c0b900c10d0e24590f484bf0b6c68e409984be026208bc045022d045616c8114865b0b844ef4265852e0992192c39114c10c7e251831e856f0e4457042558a7a2c720e1c4150385094e005834484a312bc61b423f88260562114c53f1629072e16d872e838f0b643a941bd8b4a14f4257855d04f230da0b0c59108ee163a0a7c0b901b504de0d181db2179025e16e8a6480e3103c0a4406b80fa3b6202fc1952145014614f80d8809b088411488e2805f00bc028804d081e1294254840b0ac615742fe832c80a3013402f802f078a0014028809700e204dc19b849d00d60e64149839500d20be40b085b3029e05dc1a48c6f00a60da44334177922220fc03b87d8829f16cc19b814f032a05dc72f4161905e21f403b87ce829f0cdc2d983b518de0da4488406b809a017c09b849d00e2025c037802f029201ac178815300ea079429d413780e200bc1c8896b02920cec570870a80e3025c037807100a2017c01785b7026e052423b8327036e216c41888971146116445481c70702053c2824137805e122c09b9013037a05841858fae82c3122c09b809700de146c30f901302c22a1410a802f00120c2412941bd891604dc809809700de0584542851b0c3e0854028802f00120be4201825282ef133c57d4097805e094404b813708ee01ac0bb808b053604c20bbc1b703bd04de0388051009a017c01784a5029217ac0e584a5026e1bf42624137866e06dc4398897112a228c271823f05f20c2c0b381ac812f09440388051009a017c04b81490bd60e641498391010a0cdc0db81ac812f0944038804d005e122c22e847308ee1c2c0358325067604dc87e853b1062022c44b88a9057a06f40f2829704aa1f4407f838302aa1a9c32f809700920d7c0bb4251809a00bc12882b7072205244b5847700d6115c0a9833b026e0a6c3b281d908fd0ade1288051005e129419381cb029109460178251010a0adc193901302ce16a215bc251011606c404285290a0600bc2db83990a32052422e847300d60c9412a814701fe037c15b4251805e09440a4806b064e054c178c29b0be50946026805f093a0cdc00282f10a36147c30f82d304a10bc619b8005073209460348176835b0014034885b10e622542e687d080e3013402f802f000a06a4038808b035a054c28f81490bd60e641c88069066e05da0d6c1a9011601c401781ad029211cc23b833b05e2077c0178477009a)) (q (ReplayFast.packedGroup 6 0xa8c23b847505f623c41a6896d0676234428e80cf040e07b20b7c093011600bc0fb816f0382234414f8215052b08ac45741c1801200bc0fb80050f360a5c23886090136140c049806f038608242b8856d04ca23c447d86a9081e1ef414a814908e60cec203416f801200bc0fb80050f360a5c238809b0a06024c03781c31fd21ef43548265018e08640b788d08137024c0e1802f03ee002404d8325079a0c0446880e103810f3604d809309520f341ee85950c4e04c404543dd8602024a1e6c09b012612a41be83010b290df6017898901150dd620b8954869b00248498218864b00bc0fb80930386042c10288d106030f74045409b838600bc0fb83cd112204c414f88d102de042c01781f7013611dc47f809300de0024002879b04ca1aa43de86a70e4e1a9432e86a30e3a0f344488131057a122c47683f30a1223e429d84d7053e234431a82b9052e056c23988f308ba070c10381fd0c2216e447e8603064a1514475859d06fa0c6422588fb06ea0d344f184b9060223a21f9c02f03ee0f34448809b02620a7c468847711fe0024002879b052e11cc479833b08ba024c03781c3080e1b443de82050d52099204dc02f03ee0f344488093094a026c0a483f307320e5c05281c909890fce0428092813700bc0fb8005001210443fa83cd1122262447f83f311a20a4404d84a9081e163c1f643f3805e07dc1e6889107bb0a7c09843cd83520886045809282d705ac77e409b818e070c01781f707ea0f741ef840f081a110c47d88e911e615b404d83cd0442391c7ac842f1ea10f367248f6f085e3d92110c2210606024204dc09b1d4e0c0c75943c7838600bc715824d1e110eee4bd845510010d561e388de8127024c1f9802f088e123a049c355005e024c2f583f303860eec65283691c510eee017824d1dfe0da466c409381260fcc17d83e30775024e1f983550126070c01784e10a1a093477f8cd906d229141e683090291143627083f306aa00bc71583c7194a38a42a683690bd62b5417d44e1805e0fcc222848f878e24a21f9c33b0b620fcc19d8355038600bc23a847305f617ac2b382bf0a42225c2188501091e33621f9c33b066e0d54049802f095212941f9850d0b620bec24484750bd6159c11782bf0a4210c422c837109c212e42c68215057a0c9433683bd12aa157446687ad0a26226a270c4e10a26197a2b3c1c3095200242ca80e10abe159c0b788da8acf0f441ea8f0687e70cec017848b08850d561f9833b0b6200bc0fb88ed07e60cec2b388910012001423a85210e9e0d543cd45b1805e110a2b3c3f306760cdc04981b70cee146c2b383910a19159e01781f711e20024002879b038612a415f88d10b2a038406781c087e700bc0fb88ed09520024002879b07e6111424a82fb08ea23c447f8567057e23442ca80e1019e15c45a2456787e600bc2228475001207dc00285670f3515ae2fe8cfa880f00bc0fb88f303863fa410386c287e700bc0fb83f2812700bc0fb8009000a101c2b585bf0b62024c3cd45b1801206dc028863c8127101c2df80930b62148421845bf805e002406d864101b116c60e1802f0216187c1268eff19b216c42df456b880e024c0e1802f0012036c06c84950c820afc290856b08621714126861f9c52329428085be8b8b042c0178e350b62044445045bf86de225a15fc1b715e22a1415f851a8ad700bc0fb856791da2244290874f06a9157e0e1802f1b2a09346e64495805e2c22247c24d194910c60e1802f1c5e093478b440781260eee017844703ee0eec1f9c8f3078f00bc1f983c71c690fce218802f091d0eee017844703860eec1268eff1e12373466c842d028a212a1ddc10b005e111c0e18e2b1c6a36547148ca508560814494884b11be01fc10684948127042c04983f3005e276c00480db0386156c203409387e600bc4ed80090676110c06d847509120cdc2548219041a163409780df0972148410984590572334c03a877701260eea203c02f13b60bec19d844308ea12a420381b715e22a1428d82bf0972165422dc4531b95101e01781f70a42371c5968897112217ac1b88c9487e700bc4ed80090676110c06d847509160cdc0e184a9000a15ac1f9803303c202cc02e84070a3606dc22c8cd30216116c2ca83610ab6081c700445b801200bc22180db091212a410c822d0426024c15c83bb877607c422d4407866e00141f98033067600bc221848b0ad6078405983570302276c00480db05f611d40e184a9097634ec2c68521043206a422984070abe3a9c75e8db9004e387a2afc00901b608640e1855b1b3237cc0208ad28ab725ec10284551349101e0e189631a0a33b40008ca087e715ac01789db00120cec22180db08ea12242458337038612a42528a470a422bd403a8cd308b212ec31b8567080e08b42af89630ab60ef41f9456b800a129401b856b0d8a13122b5c005006e00bc4ed80090676110c06d82fb08ea107c2528019098e131406f856b05f6070c01781f709522c142df807515e20afc2ca879f11a206e42f5456b838600bc3368c3118262ff47ff8c32890300645ed41b98372235a0e1c02f0c96070c0d48481021a2aac2904481838606a404541c3805e192c4ec802f03ee070c33c88ff090223b42b584b911f2146c2848ece8ad7070c01781f711da23c417d88e905de3b1a240c02f0c96) (q (ReplayFast.packedGroup 6 0x16941464297894a017402d84fc85230a342d28555051a154c05e8009005a16bc0a4828f824211cc016814f04320eec68a4289805a0024144428d805a00bc0048603051309fc139c273023d0a0614c825684d313d445b42678662049a132c2bd058a095a131c02f04da095a113c54f0a3908861dd8dca840708146e541cf8952107420b858d0432114c1fe850a838708bc10941c188a607b20bcc179043210542d781f5043905e625486ca802f001401988ab11621fbc3e98017022105be27e80690c0a056e0a88c24803721a4400801b1209055e06a859482a3129427e828d0a85052e44987ed002e1f4209ec97d0fe504463cf8111182104d621f812682231e7c4d08bf681ab026459f40cf851e03240a88a528137037c0c74099805e0aec161825681270b0c109402d8442129401680cf01aa0a7c09a809307ca1a2c088821481270884049802d026a02140eb80d506020a7c04d802f019e0be42f58157021607dc00480db12da08bc31183b3028e26740c38099020e095404e8601027a0a0209ac22101aa0a7c06784a504260db4088c0df098d0356085809b005e033c17c85eb005a117411081a9012601bc0e181350abe081446b81b9078a11dc23980d511ce0cec46f82890b8e04445348e4f0d520d9c3de838c826b00bc016810b0386002407083e508e6276c0b5820706a9033e0ab810b0136024c0e180cf030e026409a81fb040a157c533802b010904d608582210352070c7c18a890d7d033e1108093019e04d482b8382826b055c04d80cf0442075409a8a670abe042c0e1820503521ae40bc413584720d62067c02d0216026c049806f0386002443381350296140c4168289019e07ec102820712fe157c35480e10f7a11dc30a8870819f024c0168085011a04d40a580cf05fa12240ab82210352042c04d802f0012217c0ad855f0b5217ac36a8705078a026401580da82b708840d4810b013600bc25480c70432084c0bc83e10c46037c36085eb215e16320a5c131044104d643382210216026c049806f03860ae415d81b1053e0a8c218885f105a056c102820703fa25fc42e86a5097207c432e886f0a8a1672067c865066e219c11081a90216026c0e1802f026a093477f8319008a033a09ac2210352042c04d802f1c520c6418e80cf95a621ac2f5849505f5026604d81c3005e033a016c221012600b40d881a90216026c01781350302052c0a489e5061218b42f5817b0d821c1c04c84bf0b4a160410140998a6200bc25484a50132130411682fd217620ea0a5c13503020884049802d0362042c04d81c3005e00240a582f90bd605bc28c852b0976070434581cf03720814346855f06ea03720e7c2d7005e08840d4810b02f63e244ed82cd0eb10706254858d0b1e0f7c1b6416f805e129428d84c10b5618b20a5c02f0952106425e8313081a146c1c1883a826b00b4110809b005e12a4252813501be139c1418247098e14640a482fd061a10342c685eb078e110c19d82cd04ce05aa09ac221012600b40d88009094a02140a08149026a085410983df0b56036c20d84c682830e5c4fd41358442042c04d81c3026a103c2d5841d12da156c2af41358442026c01784a509ce131c28c8140805b088404d8093005e12941be802d068e0ae415d829f010a0e640a4814b026a131c0a0c30d02ce159c2f541358442042c04d8093038600240e483b30026036404e855f028208141dd88130fe6238c41b840b04c6040c09a88d8805b088404d8093001212941808131010a0aec0b781c907660364052802d0abe0524260840f077505be049837d013610c40ad810b0136070c01784a502ae061c26184c50832052418880ce82b721b4438850910cd055e04d81c3005e1c34703415584d223320a5c09b005e0024244840f083a16ac31482fb01b617ac10c8566819f267c605409b8126022c01781f70136073c476814b11e2119c0b7862309520704312883b11a2140c049806f001200143cd828f019e055c353872706f223a420c86fd0291052e01781f70136073c476851911f20e0431d816f0c46070446885690a06024c0378009000a160447d82230f3602140ad846f051e059c474814b080a1e343cb87230d4219841bb8155062e108c22288f2839f00bc0fb88ff038205bc46882910ad2026c281809300de070c00480050f3611c47f488ed0f7a1aa4085820512fd07060b785690136140c049806f005e07dc0048005044e0aac14b88fb039e190447f879b038211c44488fe90362099214bc16f005e07dc2c1832511fd073e0b7809b0952165c2c68625044e024c01781f7052e084c045822d0a3221840e788f8852f00bc0fb88ed02de026c25485970b1a188c47883fb0ad2140c049806f0012031c14a88e901b61bf420d8148852b119c17783790e7a0f62113c02f03ee05bc14b88ff0b0623ec32088f107f6024c04d862500120a5410980db011605bc2b4809b0a06024c01781f70a3223b404288f907660e044308959044d0a5601781f705290a5e0b785690136140c049806f005e07dc0048005038222440d8879b08e20a5c7f482658f7a1aa413280c7052a084a192c09b012600bc0fb81c1112206c40b785690a0601bc004800501be161410988f1018e11a43cd829717910706304809b035214820b7c1c3005e07dc00480050f3605bc47f822115b6) (ReplayFast.packedGroup 6 0x26d20afc02d0012057c09340bd895212942b280bd02f2080c6a781871a8905e625484a50aca02f45f9415f812601c406f802d0012001408f814f02be084c110817908ea148428d84bb03b212e401b8147038204ec1a14179812601c4016814f01be057c10983bb021600bc0a481cd0c5a05e2110c09300e200b40a7815f005e08840a4862f02f108860af809300e200b40a780df04260eec004811f002e12a4252848900ba11d42ca85b503da08843aa8564844300b40a7809301be084c254859505f609720afc02d012601c40a782fb01be12a415c815f01160a7c151859507760884244805d0b6a07b412d825d8aae121212dc09301be005c25484a503de1592110c02d012601c40a781790291057e15e802d012601c40a7810b005e00140af847505420a8c0a483bb08320734314851f0976430401b8075090107362d38dc882bf0af4016809300e2053c17d815f053e06dc0e0851a80e311cc03841c1812612ec25480050b2a0eec25c90c1006e00640dc415f8572024c06f815f03de02ba0afc093005a057c21c8149081e053c0bc415f8a420af46698093002e00bc0028459097612e401b90c100322fbc5f28be706ce1882085c0930a8a10a4085414383ea00bc13882810439042e2a2810a821b135421589f6812700b401784a90012024c09081270e2a0264138875504ae0a7414c858f01b204340b583ed0441043604588ab015e0a22049c01709521294049825b0219024e016814f02be024c0e684a90b2200b40178009056211d408f883b0572050a049c02d09520024049415f802e057c016814f0952002425281c101aa0864106811f0b1a04ec150825d028e08b4263420383ea21720e0c01702be00b40a782fb095200241dd85910406047c04c82b10382114c0a48df308261bac346420389520eec00b815f005a053c17d802f0276073423a825d10760aec0f7868d1b7d07fe17d84de839b12a42c883bb005a053c22d415f894a12a4086c55d021707d4326409381aa086408f858d02860a8404940cf88e62b32058c0b121e6022a059c02d0012047a00bc0b3002e033c0ff802d005e0024086811f087e00bc13f9051221a050a067c475021901366f98eb3040a3cb200bc0b303fe005c016802f09520024252811f04fe180c1468149051e0b1c2b1804d045608541ef8212809b12940178009005a07fc08f827f0c0612a42b1828f082210341fa854520a2042c026815f0406033c496856d1261033e067806f00fe07340d98991036d080e429856d10ad033e142802d01fe138c4c180ce82bf23ec2b688fe819f00b407f815f1006033c009863682bf088c2d1404d805e002401681ff023e09fc301854501fe235c3f988e311a2239c41b846d009a057c53486950d49057e41b88d700de01dc1b082d30fa9042e00480d90952163c017802d03fe047c13f860302be1514828810b0406235c3f988e311a2239c46c88d308da18e41dc828b06fe1e343cb86610f6611441c488d509d62382101c2031da50a3e25480090b1a0d34070845303ca0882146c0b3021a005c25484730b1a0d34229816a83ff00bc3af410d805a00bc0048121024e09fc12b40b3802e07fc059814904d60432144c9b107ad070601684a9029e163410c81c084d700b40048475053a049a086c2bd05760ae401684a90012043414c812708e6053c243410d805a12a40048a6702c2070423981270a0e07bc045852102d6073408688ab040e08240aa8db6839b22a4452856d111d05ae02e816a838312a40b08a6700ba0eec0e040b383fe00bc15c8605002e00b42548009091207347c3841308162f4c0a780b3221a10fc0938299053a1e1c1dd845309bd02ce0ff802d039a102c0a782b9057a0aec00b84a90012050c08f850705320a7404587870776114c05980751941073601782b90c060aec00b84a9094a07320ffc02f0572180c00b81e5077a00bc15c8603095212945b041e58952129420b8b60816f00b401780090619005e144802f0c0a005c25f84190292017425c80df005a002405b8257028e115c08f851b028604c40cd829703cd02de0f28017055610640a4805d097200bc1448605057a126c14880b7010a06dc03a8459198a32d42728ce3040e09ac36340b783ca005c20c8149097200bc1448605005a02d405b82970edd079600b80df055615541468553051200bc30284bf0832052402e84b9005a002400281e500620c6415e81ff052e02f41474319805a00bc0048257028e047c054814283cb004c20c81490056017401784a503ca0d740ff89cb057a147c03a862b118611640e887d283cb021406f802d005e002402482b303ca0c3612b8215024e11cc07041e589ae126c0db80750ce9016e03a81de802f005c20e814900ba0014252802f051218142aa80df005a016c1868035098a041c0f2814705220c642e581430edd0c6626d81b702aa02bc6694291805a00bc0048290861b10740a4805d09ae037c01484bb031602140a3849b036e01d40ff80490ce90a4614e845683ff12940cf8b3280bb07fc016405b8c7e005e17c802f0512181414685530aaa037c0048005094a0a440a182ab002e017402d829705aa12ec0f2803716060c0406c83ef07761fec0dc801b019a04f20dcc2f9022206e45ff4017805e181400284a500661874262818f057a085453380168557))))) (q (q (q (ReplayFast.packedGroup 6 0xa41c9808509220e44063848b036e01d4015821706a6068c0c4887d105e21cc5ae88848057000c0148393010a06dc03a839100f100a6026805d066e000c01486fd005601c40db807500f3077c001848b005a00bc004860f026901c6016802f0012001428d851f15e20a8c12b8139089a047a014c003073600a4074405d866e000c0028293073202142988535036e04dc03a80690129013602680030722026202ac2f90ad6332c5f0805d080501360268071036e000c04c839300ea12442d4838f00aa122c016800900f2049c05082170bb6068c0c4887310f21f3c442815d1996058c2014079894a01e456e84c48133000c248802d00120cdc0508127013203f2050c003091600bc21f4071800600b404580850262028c05082b91fb50136001848b005a00bc004851f00e202141c98337087e0132038c51f0006124454280fc80ab000c248800900a901761b383031201006e0d185010a2a16cc4394017800602b4002818b1375000e004807100060384001807105f6006c25482b30b2202bc02e8149082e005c4aa848480bb1224627805c815f01c4254800300360acc2c88453002e05ac0a4401780e212a4001801b0566164400b8417083607944aa826903fe22ac76182051e85024e10382051bf10176016802f001209ac23a90088007024c00182bf003608bc02e82b903de055400d805d045e0ae40f7800301260afc05780b280bb000c04982bf00e2006c016822f0952002410a858d0162047c3aa805c8167000c04982bf0a42334a058c01b045e085403c825900e212a4049858d00060afc02ec05d015e024c00182bf0a4201c417d868d02aa33c202ec00301260afc02e801b0a4212e4015805a8127006c117805d005a0024150821301e2052423a8127024201e4160405d80e2006c254805d012624d42c685910542070a049c05d00e2006c1bd809301f902560c481a710e5024e00d84a5083a106c082405d80e2006c004805d082e015448c405d8036024c07a84a50952005c00d8093126a157410c80710576026411a805d04d2114c78c409380e2002400d809308360152049c01b094a024c15e82c5059602dc0a4841d0209024e00d8add0c7e15ca038c01b08220524239802f001200b409387150132048413881ef01f20f944f980af001200b400d8411029211cc0938099024209c40f78477005e1c542908003002e12a425285650f8e09a40aa8d0c8007006c016802f0012000c208814908e6022c026c715024d000e00d80090006106c042802b00aa03da001c01b002e00b40048071009a037c20e814901660214093808b08ea000c4b682b28007022c03784a90ad21654180829f0006140c1098277018e025445d88b5012620f448788e90b760d12026c071003600b42548009009a16442c6822f0542084c7eb808b010a11d408f8003029204ec07880b0809b022c05a829f0546013205ac07100ba0d34026c45300990176016802f001218b423a8126809b005c0168ab3009a006c25484a500ba251445d87670aba24cc2a38f1880bb00b455982fb00360ff40a4805d03da20e411388aa809b0bec4978947121a2394026895c80e3022c03880a2809b0bbc2b7804c814701e43094071895201c405180d50b2202d404c801b039e03e205ac02f05621c5404540a380e2026400d84a9094a022c4b680850b1a0ecc28c84c480e301e404c806f01160a6c098857d0a0601c406a8b55018e15a445d88b5012622c204ac92f121a251c049c3f9052901c600d8009168d006e00b802d094a024c06f810b02be006c25d8079031e12fc0d28071084a05e42d0814909f6103c2d785ab029e271c1b18b5502a212147c040718126037c00d815f00f2063c0d284bb005a002424c851f012a103c0388149067611dc1ed812108b209c416081ef14ce22ac22084e50b4a0ef40a14095812a0bec049801b0976057c24c851f021600b414e8299036a11640a783bb029216bc6ff409582be024c00d84bb093200bc12b82710a3e00b4004814f0242035404a83bb08b2371a03cc02f04c9006e0af810b0126037c00b802d014601e40a4840f082a02d40a7808b01aa006c2d389c7043902d60028037005a00bc14d871504c6046c05e401b8012024c03c8149081e057c06f8b5501ba0014051803705f20eec0dc8019003604f405a851d03ae25c408080cc80f30014051803702be024c06f84a502ae2d5453384c503820bc436280190222235c3ea888f00f22f820e0c15f0126037c0ab8b5514ce017400280a3006e0be4017808b0e2a01c41dd81b903da006c235813c82af057c049802d005e12a40e0808b02f20a6c38a81310a3201c40a7815683830014051803702be070417886c508c1070605180e882f300bc045829b0e2a209409840a382f2024c20c80a3062906d60af829d0536148422c81c108f105e604980a3097210640a4815f005a00bc00482fb07c20f8c2398477064e086438a812108b2022c1388257057a02d403a82a7193e20b442f80c90fd1028e0028031012610640a4815f005e069425c81790116028c14d8715104a06d20bcc093097210640a4805d02be037c017817904ae0a7414c829b0a36116453383db03de22ac22084e50b4a10a410e41c180ba0f6c5338093095201c4669859507760d844d484e482f3005c00284a5058a09c4137904d09f6) (ReplayFast.packedGroup 6 0x35620eec0110019075e0f98ee883a309842fb41cfa22e08da0e6ca210b821c0a0c9c1931441072629584fa838b071471240b181d23f2405882fa838b38ac71480b31a55070e02186188383010c5d841b985fa00520dad04701bd06b60c080a6834f134c2b041a3841205720cfc0a30d69064e7c880de831f028c5574189830e01720bec043059d05e67cf80f482ef0354380402585ae1442001c003004905be16b8a3082d70b5c21b412b85ae04aa0b4c003166d058e0018a6e82bf000c196415d85ae2a020adc2d70a95055e16b8a42825b0b5c096415585ae0ea20a8c2d70755052e001859a82870b5c50e414185ae285209ec2d713cd04e600187708267000c7f9413185ae120a08dc2d708f90446001901a82170b5c324410585ae1912080c2d713ad03ee16b89d081f30b5c3b040f785ae270a07ac2d70ead03a616b849e81bf0b5c3ac40d585ae2eba069c2d714f503360018fe4801b000c00640bd800612aa016c1fb005902462048090816f0f3c54640b585ae270204cc783013102be16b84d5015d02ce1d7809481630f1454740af879e0ad2056c191014f041c3a882d4814b0c0c1af40a385ae1952050cf8302fa06a40c0877b048e18242cb857481370eb404a40998aee00b204ac69f039619cc1958ac4811314fc11b8713074e09042e4407b85fa136a03cc00305be2dc203ac18700a501c6001824880cf0b5c319405d875a27bc3d2405b87a6082c0698ad121d101562cb802c80a70b5c35d401b8006006a027c2d7011228a2026c2d7030e18ca017c2d70aa100b67c88f8905e63fc40be402985ae152200dc4af14dd006600182e11fc9005e00184ad0b3215042fd85a5044a1c4c06884c70a6e096413682330b1e186c0a3401582d2149c2cb87928013000c2924005a072000e00a800300120e3c0028393006600a4248828680130054001801700120c441cd4009802e002428f851b054600540e280028013005c19b8009002a013400184a506220e6c05580a500f2019c63981b7076a225200bc337001200540268003000a0e6414985310a6a015409b889500d20ed46394009809a000c024801700120e64298853500aa068c0c9401780060e4c04280030722005400b8019002a000c1888005072600cc0268029092220e444540098012012400a804d0006129444a89cb003602b4052801880370124042904f02ee0622004c049002a01340148003091600bc252833d066e002403c81a3073613e44e5830b04fa021c28f83db033e0af4106862f111e01d422c8dc7040a3312004c4a5067a13f40048337069100660db849303650026024802d005e002426b81a302a218148288272802b000c00a85310035005600d8003094a147c00a8a4703aa063c06f86fd0981005600d80030282000c014849101ee006c00a804f000600641c78070809f006c28d851f0546005409c8af1000600bc00284a501d20e3c0b740158006005419b838f01d1005600a80030036029c017848b0a3e146c56d82a3000a129402d8019071e048c26180df028e26342eb81a30c020544029804f069209dc459405b800603a41c780030036029c017848b0a3e146c56d82a3000a129409184c301be051c4c685d7034618040ad40158006006c053806f0a3e140c43687cd03a21f344368003094a00641c78865060a005402d84d703f2272a00dc003094a006c02e84c5072e09ec00184a5003601742628397050601ec04c804d00521244245802f10b6021c4f58c2708b2198c597807507762f6a02ec01b00f6000c0e4805d072e026a02ec04d1146000c245802d01fe00bc02e87d10c5e20c403a84590eda22a200dc07b01320134001802f000a148c1ca8399072214d429c8055066e0b3444b80870296309c5a8805b035a01a443981810036062202dc0050be50156001839904f5013602680030352021c052813309160df42fa807b012901360d4800313d2016c02a8c27009a028403d80a300ea026e00184a50732078404d84c08147000c25284c507320062050c003072e01d2026c05500990266184800280ab016c03d81a9000627a4014848b005e140464a805508b218a431782bb057a0a840c783bb0b020a0a02ac50100b606a400189e9072a0e4419b805480f700a4001849101f624d411c828280b706a400189e9000a01ec1cc8391052614d419b813700d2016c28081a680f706940018311035227a40148491091600bc25284c5098202641c98505012a02ac3318b2f00f20eec0338c950a0201ea04cc4a500060c4426081a5035227a40148491091600bc002803300b611642808ccb0c5218bc33185a505720b94346405b835201d4026c1a9000627a4669402b850e00ca014c003009a14c4001804d07220cdc1cc8085005200141ca8033036e016c0158019013214d429c85f3035902662808be08057016c001804d073202141ca81b7005600a4002803303c6063c119815480b7000c0268399010a06dc0ee404d80520134015805b012b000c1c98397094a131426081e101be063c05280ab036e116403c806700f700bc78581510aaa414434e860080f3000c1c984a50dc9016e026802b010a06dc02d405d8006001415d82bd15d2063a026c02b0a3500563f587cf002a2162015c5bf0053000c002804d01de00a41c78391072600d4015851b0a3e0a8c03d402b8006)) (q (ReplayFast.packedGroup 6 0x31bc01e8057020905460b48ee6820b0414773411b867a285a08ccd570c8e3b82083c5d5075e0462080c3a7140a13e2040c057038a35540e58ec5085a0114579900c804b040402b8081038a009405c810719c233dc64e8a6d02a1041e012807d1992040602b80250202041c0218ef4820f042400581e08203015c012807d0202010c76c410180ae02040e28025014201f405c81511b79028603e8ec480ab0f3c10380df00aa06d2012c0a1004a332466780b3190d0286083802580ae079401280a11db20b6c36b804302023b8c06a81e902a207ec6de811b1dae0924287411b8a8205a40b186e10c7e1282050c057010200940f280a1008601242db82db0dae03540a0816f02ba07ac2318183040209840cc86c9049d028608d85b716fe2e0c77a805f875e028435a86d702e605d40c2818300bd046e02b8d5a81431bfc7e482eb05d20e840d583a280bf07a40f5820103a1009602b808100be00940f280a100860b6c35a819501aa1c2436b810103d207ec08d8ed70efa092623183c51dc63b742a08ad9070e04cc2d281b7080607d4446411b82a2040416f8ee31b7a1504154830f023506561a081750ce606541d782488143079402b80810142017a0d5c45f08960fe41c286ee81433b6401d80d50e02055c35a817502e606440ca81811dee297c05380a11df206dc2a0852f0356058c7738371113109962a0813284c70da4021809501aa0b64287871b05c614a202fcc6b18de31c40218afd160216dc1318c6d0a1e0b642ea809507960bfc1a8805e84c70354380873300f227b463b41ed9dde08dc775405f86720ffc06a871b06d2143c17f832f08be0e74224843317163f8a012cc4d00ae098c01d80d502ae1c0435a805f1ab6355c01281ed1ab1098e02b8d5b17e200ec06a871b034a35641b4879d04b7355c6af8d5d043f0fc404a41ed85be355c6af834100e2176417541e59d96072c76281e3816635520e5c0571d91050e0fd86171919045e53a90e8822b0d9c55a410780ae3332050c1011df9020608a8ccf0142041c02b81151dea330c28783c501f63e9c2b485b71d96045c16c850f07f2042c338844f0ed60da427f8f03066a12dc0d580808143041c02b81151dea330c05040818102145c1c2842309e102861b480a302863b2c7838edb0142087c780414382163e240f240ad830202b208ac10700ae04546668045089e1ccc0a181cb03c6134c26787851a0e0f1467486170802095468441e3808a071a0e5c541008a1c6436b844f0f021ccc57b83a7046e078c6644143999a011421680b719ad025e1e780b7137e26f404b8143084e10841bf83ff150d045e34b8386822b015c083804101f61a6c509871b0e12045428783690b160b642168abb022e07b41e5836b065e072c1718385067a3b8c5bb8edf1dba0d4429584ad0092272c1c5402d86e6163c1e2802c81431e2436080a0822b096c2c48ec91dee045477c82631dfa099477d87211db1099630b853f0b4a2c2c2c742638b12345a12dca130e6616243bf86d701fe05c676482591df605c42a082f51db1096629f8713048207aa0f6c42d0669041e02b8107198607b402b8ef503ff175478041ed80ae041c66184ad1dd20b7c0f0c52f03d9041e02b810703c2333402b875d09d9078602b8107199a332c16f84ad0a5e03fc2a681e0820f041c02b81ff04b2010406a871b05be096c2ef825d834a02d460f425b808203ec7e28edd08021774786425980ae0104082c0fb1f8a04147cf8ed900f227b477d41ff9dce010406a871b1dd6177c76b410780ae041a0e7c3f115ed041e08384ad05be14bc2ee804101f63f1438c86d70d82073c3c283c50f5609640ff818721da3b8c2008f1884b33b442008ec4839f010438c86d702e33b2486f8efc820f010406a871b01f63f140828f9f0e321ad47738abb1dae3bb408384010a560604777817103222a42083ced71dda10040838eef05fa073a0f6c0a30dae07b2124c3f11e01089e2698bb084372a2c1d1405780ae086c7304057947e086c02b8e2a843728fc10d8e2504432824695421d8cca1c0a10dc057149e396a10bcb171f920f3c39f413d86061d2a05dc3af1a71018e1d382370e81015e02b8217043604f40ef8edb043a0b8407f81390176018c07882fd14e61d2c0c087a4843b08346114217827a015c0ef82e1077e028c08586c10dae3e443338ccf03da14bc0848edb03f20024611413d83be015c09e82e1042e2a0c10e8d57183e3b8c0c3852f019a1b1c2568ee103f6013476e84ef14950876170820d185614bc06684ad18521c84612421785c2003c09c831f00fa14bc5418ee2841b061c181874b0f49082601086f8827b35545048ec48203081c0ae405780ae31c402b8c6b1412313202bc10100ae3b6a080c1df020200f4227855905c23b8c2a0820c820300f4227855905c203b4080411987e2357a080c03d01f61a0410483af1f7100960858667030e0c0c01281191365015e01e81010cde357402b8f0107e204f202bc03d0696174402b420d82660b84297844f038e296454e83c5096508266b280cd1ac5080e2978ee283ff437c615411b983e31ac0c3811b02661ad44e78edc83f3061c510830315c907b676590df1e0d07967658f07163e3c0a0f1ccc705ea33520f0c7190dae335c86f8cc68143081c05041df83e6075e0eb8ed71412) (ReplayFast.packedGroup 6 0x2473483cf07421cac7c8878302aa32b405d809f03f6058c73540bb81b2008c042409f887a2bba02cce651cc201646ce8e5b181a02ec4e240599cb6303402c8367161a288202cce5b181a398472f80591c0e03f404f8c5681fb397c1708c0d060600f451e89bd0e020f3c5d38e69019a399a04fce5b060634e41d7910d1cb6398c26580fc80b3397c6068e5b1ca2015c0a0819305c20dc4656811100220b84088808b010a016404f8613023d05b61c9808482c70f3c2cf415586e243ba0a8c4cd1cc5050673584d11cc904c61d780fc80eb1d2c0744061807e313202fc131002e01e40a0805f00c202cc6c884d50b822c62030c1a501662fd202fc01700f20c5c0d28207162205440c3807521da135426986c11f920b6c0518045038a017c0304151840e01e458881a517e1050e26a8c2c828304c400b81411eb213540d2804d1869050609881a5040e005c06b8075183d04c603c8e8f01663522030cd671a2a2a3c40c83c500c101e6730813100f23a5209cc03f176101e60d28c23030e2b3c4c587911e0e07ec03c8dc28263398418b81c5008a3a5400b8f0901f63e9c303411b9d8a01f47654119875e1b9a085c10b1965045e61c86bd1b6904562678e968217042c089c07b1cad042e00b8e94821300fc6304107807e31aa082c36515b6149a056c0ad1cbd04065738efa81ff3e9c07b40fd82f20ba206bc4d51dc9030626984d51e2d02de26a8f1c815b135473540a589aa3b52050c4d51d3d025e244816c8123088c048408980ae397a040c0171cb501ee00b8e6080d731ac09c8c1e80bf0f4c2bc82ad022d000e00183ec804b1bcc07d401b801e02744fa401780ae009400b806b0142006c02f807b038a022405c8edb1b8631c40408205012e02b4017407b80f63b6a02fc01b014201ac00b81090016015c03e80a5038a02e402f8dbc814b011421680b70405006e00b80a101ae005c02b801b038a02e4084800b00fa14bc6de8d5701820294771401b80ae005c03580a10036035e77480d71db5030676b802d834a307a00dc04501aa1ccc01680ff003500b6216807d005a0462050cecb0142005a035c06b00ae3bd2035c05700d6005a052c18700b5017e0aa839e80ab0ca41918bc2802f015400b805f1db6020602b808118463bd40e6867d063a02d2040c0571846061c77a817308ca1ad435886ff0e9a3ba478382df0a8204cc78084cf157e0fdc2ec405f9d96005e02a801700be020460f81871aae1b1c0fd8205040e36f47718ab301b20f141ef80fd079208d41a78ee08103017c762407987ce2aca02fc055002e01e402f80b304b602945f84079820e015404080b317e2061c02e80791ac502060598d5880ab041c01280170102022402a8a0b18d5015600b81070102022401280ff0b6e0ce402a8c7117163b2c04b80ad01ea03dc0178fb11f4e08040fe817302ea07ac0c181d0815b357426783291e020fc408282fd09b1025e08083f103fd01560408107012e02cc04a825b141e133c25780f500aa3e7c3b183f71ac9025e0f181068113022476d803f1aba067c0ca4089807e113c07d873308c61a040608edd04b60fc41d08bcb01860f146de80e3029d02060838089010202b2044c1070216022405980968217042c0d28ed6821700fc1a085c3034a3562083c01700bf03fc02b85b700bd041621284db01c60604515410182822ce4339405f86723b647648ef51706017c6ad40c1807e0d040838672815b31c40b48ee8812f31ac0b48ed6811335640b48c4c81033b6c01f834113e23ba200bc0171db6015c0e280171dea01ee02281ff008a00e427f8bb0807303543808141015a05ba00bc08100ae071400b8045085a00e42278af704be02dc23183c500f602241d380970c163b8204bc237033a3d5a044c045089e1c0438d8709085a071c699903680f70114227871b022a2bdc1d3807b046e3b7c022844f0e36045457b80b3171901ee022844f0e3604542318f550166361a01cc0170102015c0e280390037011400d807b04ba3b5a03dc42d00f60bec1e2825e80f73bbc24683ad175612b42958a7f067a179200dc42d0a7e12bc00d8ed700f614ac11b85fb020101ee76b842d008a29047754039805a00e42648ed68073011401c8227016a309a01cc42d0072134c51281a51ddd00e67768f1302d22eac1a08c74805b14fc2a2801b1dae10b477684d31466266c1d381ec802f015c76c8039020a020402b8017026214fc610818706061bec77e86170b4a09542c783c503f6194a00bc0390102015c0e28105004a005c77d811b0e42113c38c8ef70e661e0436b8170802f01bc00b8ef7005a00f4637807b0226022436b8fc90435022629f90df03d2050c77e407b83d62c1c36b86cf1f4e1bfc7d880f702e613740c0807b05cd00b65c180c1095e14fc08580971dfa185c2d2802c80730414040805701123b6401c81319df630840c387748073005c61080390099022602b8ed90102015c0e28105004a0544044811b807a31bc77d800f013a0eb4098811302362eaa098c1eb160e1b5c0c886ff158e01a2044c057038a020408281510a7e022412081130e2600e4545899a81133be400b8ef71a5a04c200bc089046e096477e83a70dae205400b4151889e1c645d887330f021b5c0b88038820b015c0828ed91dce01e477d81891841041602b81c502a2))) (q (q (ReplayFast.packedGroup 6 0x2b401c8e50807700ec0878a3f0281043e51f809f8076027c12d8c3a813f001451f85cf041a074201dc105011206bc00f833706ae07cc01d82e1003e043c76d81130266078404f8ee2821f001405ac187003e04f4360817b03520d9201dc005199631b401d80b4811f029c087816f014e04140448e8d022200140c3801f198e3b4c047910d18d1023e18b81ff000a023c76283031d9608748694111862e07fc74680050112061c00f8111022a31a4663808f1d8a1bdc1818b530bd9045600f835705a9041600f8005002644340b64101990a3a4a053c0a51cb2005c746408d81423a4a00fc0a703e6007c0ee8e90803f007c0dc801f014e015c747401f800a029c1708303020a0cdc19e813d05ce1b0437c8667003e015c2ee8e9b0afe3a5200fc005020205440c3817b003e06a40468086820b041405381ab021f015c7464105800a0c0c05382e1020a17340808151030e1bec0ce877503d90416002830305c2015c2ee8a3f1d36384c74a810f02ed040674f84cd1d2d029e0538115014e3a4a05ec303032626ca053c2cd002e072a02cc53d0b4a094411281610b220c44163403d8d0e22e2002c1c7000a07940e380050073005c02b80591cbd001605e81c7000a308c6598cf30b9a00e401e811102023b2c7828f091b86357405c83b7078207d471581f7049a2a5201eccf30b9a3c1c7308ecb159e081c83481e90302064436b86ff014d00e665985cd1e1233cc0ad8e61001231c401c803d020a38aa0adc1111e0a1764765815b0b2504067308ecb0d5a081483486d70d8e064437f81ac800b040405e81c7048e001450481cc83bb348412040059412358c0a182e1000a07cc6ac8d650ab2196c0ee4247820215fc05e41439ac213446b34101817a050c08081a51961040605682531dfe09b405b8d5b075e0304166852b048e06040b9810114ee0892123c0c1059a14ac2568247098a048c2cb82fd086a0402136c249059a03041d7801484a702cc12440bd8446071c0dc8ee503a207cc76b8edb1cb60b846ab82531dc2176400a8ee302e6060425680bd048e15ec293417389ee05cc2de870e84a707cc76b82e1000a3b8c5418ec4838f067c0d7ce8f0ba63a520cfce931d2a02842678e971d1e05c604a80d7874e0eb411b8e9a80f701640318e6b1cc210ac07b8fc51cb6403469c405980c601ec00b8e6100b2022407b8fc5010239a42a0861704a600bc0fd8205070e163c6ce83c5074a107c29080d905a226640d7823d0a0d020607b8fa721bd01ee00b85b7048201ec17d83c51cc60c5c0b88e5b067e41ac69c407b802e0c5c0b883c3033d018e031807b01ad018e031808101ad018e06b81c7002e018c04a41c7802e071a06bc0d709aa359c0598f08848b09140f542419cba005c7794137826e01a203cc0791d6904a6631803b19750356094824101a900860c38303004109ae08f8bb0802b0f3c69b82af0e560bf43c1801484d3037c7c48f8303523e720cec0cd0bba0672131cce119ba1b7c66d409192de0ebc78f404f853e26e2014c3b701ea00bc014804f0cfe02420abc157190d098604e81b10105073e76d81cf1c49097e0e8807d19e504260848dbc84bb31ec01e8e3482db0cdc0b690f4820f041c76c41dd85c204cc19d83650a4e06a423a8adb0af6077212dc81904b5006600c8f0484b716a419b425997f23562127cd5d00023452124cd6709aa356a082c1050675089e61480191855041621c81048447035c76c421b86d20dbc7a44203854a049c313843e83ff2a9c76341ed9e361334786410d868204320f1c60309f5047e64a80411b29044e635803b1991042603e8dc281ab02e408f40b182123a4a044ccad1cc239440448e5d03e6035405883c30396044a058c1f31cbe07cc05680b11cd5035606a80571cbe067e72d87410129035606a80ad0227078c30c40d5848602267308e51043602240898e5f03da443402c867b01aa067c73441ed82a2085c7344113822639640f685450dea057a089c1ff02263944101821b84c6396a101c08903ff398472c8abd03db078c056830683c7010c72f41e18bf21b0429383650af606a40eed0dd048d074676f84d11dc9067e384878b033d047608e8dc0816f02dc77e41cd9abe13346b34143828630820e5c1c71cbd05460a88e6a838f133c73141b99dba133477241b59dfa001477d41ab9daa1334766419f879e06e4869419d9e3a1334787419985c207720bbc177174d065664d802719cd064e18d8b3a831f0fac2c84189807631c20b7c16f1d9d01860308d5a830700fc634402b89220e3c01541798cda01140c741719d9601e477a40a5814a3b220b7c4d11da903060608c5c82c73b2c03c8bea82ab356408c8ed682570274007803082230b8400240fd87a203dc7e2873e8177140c08880bb025632b205dc0fd0176397a088ce5901da2c4c0888d391cbe396c1d789ef0c85044603c8e8081fb01640a08e5d1a7239845cb8e5a81db016472e409f81aa156202cc0590876396a03ac30300e901667328e6100b2396c72c8d9d07a203b472f80011ca10166730809f00b103b62f48e5a813f396c0598d3880b3016472f8e590012315c04f8e07007a0c1c0a080bb80ae394204fc0591cbe396472d80131a720ebc04f8e5100ae050472f8e5b1a720ebc00c8e67005e03b416e868501230244061409f8296) (ReplayFast.packedGroup 6 0xb2c0548041004a066c0ed803503de17c45de402581520094007818b004e00d2020c2c5059607c4015c3c11661009e17081e700d20e5429b835a804b007c25182e1001e06cc16280a903a607540ec803500d20e3c09181e306b5006e253801b05760b0c0158043003e16b401380410b1a2aa400f808900160b841338257038a047c0124041800a006c007802b0086009c020822f045a00dc17e8031015616b411581fb003e022416182bb00160f140cb80cf081a021c36a81a902a6099c1358402808300142d68089094e16440b084f301e6065c0c08066804f0014007801b005616b4021801f01120aec00584a705c201042c88161087e13cc07981970302014c1028267004e11ec66340418056006c021800f045e08b401b82fd006202ac041801f0576002c1708093078a033c13381c5008226f2049c01b045e08ac0494083801e006c0158043003e020c117822d006e0c4c0078083045e08b401880ab006e08ac2d682c3010e024e45e883501961fc2043c641019e0b7c4f9834f0c06232c46088cf118e16e47b640838b5a129c16f859102c20fac2088197046622b441a80c90fe1010e25382df0086028c2c8816107d611fc17b4043847608f4095402b85be0fbc10c802b010e00ac10c8dc3000a0b7c1f7804301023742021c3cf013a237400b8730805700ac6d58017015d00ae10c82df07de006c01580b51e5a39f4102801711ba020c05088ac805700141708f731e7e3d447458205176209a40218d048037001416f80ad07de086400d802b012602bc05b8f3f040a09a205bc2df1de202d61e888dd040a3b4a057c2e11c0a37a46fe8df90232349a049c0ad0036086416f83ef05c2021c049809d1ba237d46ef8deb040e046450388dc813b0b841e788dd040e374c0578ddc8127001401580ad0d7a09a2043c2df041623741ea83d31dd100ae056801b04320b7c1f780890056237400282df05c2020c0438dc3079e18646f580431931021e00282df05c20f541e98f5b038633ba041c00505c2020c0438d051ee607047a84087800a0b7c17083d11e9633d40e08f6081070b7c1708df3194238146fe817d1bf100ae16f82e10056020c1038093040a045c6f98ca105923812041c2df05c2020c10590b90d7a374c6e881bb1bb9020e16f82e11e7e3cb47a28ce502fa3ce2015c2df05c214cc0158093040a045c6f98ca102fa3812015c2df017e376a013c2e1038a111c0fb8025816a009200dc01f00363e740d480268037007c04e801705be006c04181b101d9006e00f801700360274007819b010e074c0d0849700560b841ad849680370b7c0078a630276006c07682611f86051a056c0ad016e3e7404440b7802e02dc00584a705c2030410982a105720a64093843f03de1224239858d077a02f2060c017016e002c0608267094e0b8406940d78016129c170813b0242034e21f8aa908e61652060c4a7002e02dc056800b05c20ae4101829d0b1e165420783bd03de02f62d28b30816f02b47ce8089003e02dc1708447038a01040fb80b5817a02d447b40bd800a09341838f08816f0b8401281c480830b8402080451986065466f40b5800a0b845d886dc815b06a4505801f15e217840138039836e003c01c81b3015207544fa40398016129c16f829f0c4a013c2ca8127081e4462013c2e1038a009401c8027008a02b40968dc2815b07dc1708447085a23dc04f866c804b0b7c1708c59004e3b2c6dd80251d8d029e002817e814b00145d840a3845e08b409540a1846a08cc095409f800a28d204cc3cf0131026e0028560811f001406f4063800a25ba02ec00501e9016e00280e880ab0014069401f802e022200ec619000b0074002805b003e028474883c31d2a3a6c747809b0009007600280550039009e6e08ec91db2009c77a401d80b63a3a002c05b1d26016c0f9833b083e3a3c74a805b003a00146d686571d21016e02d805d002e09240f9805d002e016c6ac81431aae001405a805d9a72016e02d805d00c602b4046c0391cb1018e00282431cb6288c730405d803a367202dc01d00c6005c02d8005030e007c6e18dcd00ba3724258815f1b962b3c6dd406380c6001402d831703fe3b2c5118ec480c71e44002405d876205ca02dc0171966016c11180b31dfd016e00b805d19620b7c6598005030e007400f84d5023a016c0728a370369017600b8cb3000a007408e8a23044500ee1d382370d0d007601d805d1d26007401d805d1c52001472f80171dfe170436786071d9101560318055000901ce1208e9080c702f4002405d8076007400f805d0076018c1298063043e007a031c03b021501760e78222807700ec02e801f003a179c19d405d8076074400e800504be052c19b833d0b9e05040c3805d18762d3c4c9844280bb0014181820905cd00ee02b801f1d2a3a3c06b85ee803b0014009801d0076007c25a80b9033100ee01d809f003900ee00e81050111007600e810f014d00760cf8017014a067c00281870076064485186af1f1205ec0d486671f22408c0fd86b5002e02e410380b7014600740458736803b00140c3817b002e01cc00e80e30dc232c40fc822280770014047803b003e043c088808d0446018c0c38cb3018232c416f805d159e06d2060c223000a030400f82d5067a19f2088c08f007200ec7478e931d2a00e40b8801e821f)) (q (ReplayFast.packedGroup 6 0x4402b804d00590046001801d002201340048c1e8023044c0298dbd006e008c0084003835e3a4c00180250389000e0d78e931d2a017c74b8e8f000635241d786e71d3d017e747805f1d263a544058d4880bf077c02f8c610012303c74a8303005e352202fc04909ae01b202bc0571dd20554039405783ae3b9a012c09f1d1d001663880051de9008e04580850352008c05381fb0049013e19d8e5e8087041c00e403f840e009a007c00f00d500ee00781688013003c0044037801e052a006c00f001900c600780dc804b0364007c02512f2003c08d40259d963a54007c00f00370814013400f801e042405c8e2b001e3b2c0078e61003600cc7d3800f002e181c784401b9d2a003e4bc807d1d8a00940158017003600c40078efe80630424012802b002e006c03e80b902f100ae72f807b1cb1009602b801b00fa3b140078ee4803701f4590400f804a181a001c00f1d1a28fc001400f802e0232001ce93001e3a3c0018237074e025474a40038036000c74a8e9b075a018c04d80691d3a0c8401582648037107c00d8e9b00863a5200dc03b083e000c176823713e60ef420b80310036353401b814f1b6900de0b58037182e0da455b8cb68063105c6428ab7029e01ba00dc03b083e0e8c3948fb10e5a1c5c11b83bd082e27cc0018031067a12740c8814f02ea19446cd40039d220b7c132805f1d220b7c0388e9b0076013c74981a50006318c7518d4b182600fc0b58daf0172161c1e2801a8007017c0278e91034a01e416f808506860be417d8397000501e67498c7f0135013e01d8b9f067a013c7488b1300be3a9c09481a304b636ba02fce91096a3a4c03f805f007601e48938e5280ff3a4416f826480ef0f4401a407583063b22037ce911d1e303c6d689c51d2901b655c805480d33a5474d83ad009d019e1d780c4800b001409c4029800a00a2032c005042d0166002807480a7001407e404d800a0132028c00500cd013e00280e6808700145124041800a0e7a01ec00513fd00e6002899a806f00144fe4035800a13a2019c00501ed00c60028332805f00140984025800a03fa00fc00501f1006e07d868102ba2a8c061400f800a02c430c400d801e0034005c00b094e0b84007801b00a6007c019806f004a148428d8af103b206cc09782bb009e0a6c2ca809700620f940f7802f16be0adc25c8149015614b4032402f85c210fc170800b024e00ba018c4a7004a007c019806f00a6148428d81d9025e165400581b3012e0a6c15d801b05be0b846d680392232071416881450d86213a012c03300de007c029801b0c4a185c3118031015200d401b8147007a084c012403d803e014c0188623006a02ac0788148804b035c0124037894e0b7c07780f30b5a08bc0c7403580a6007c31186170c4a00cc037801b00160b8401a82c304ae00dc1078135004b0b840e28447004900de00f8053006a003c2d68043006e00c431184a702ce164201ac01f00a6189401880a9028e003c02180370c4600d40fa8059047e06f201ac01f00a6189401880a9028e003c0218037006a147c311861700360104028806d04fa0c4c06883bd0079014625384a305c20adc11f85650079010609d8040808700c405480ab00a600d428f801f0c46185c312801b05c2003c295818d0976051c21f835b00b2014409d87950d86010c01540518016129c25182e100da092c0284059a15a2d62018c053006a147c007806900b200c2034c053006a147c00f862505c2003c3278081028e2634298852b06b501460b2805080b3014c01a851f003e188c20d8395029101460928058806b014c00f86230c4a00cc037800f036607540e9807f015200d4034841b02b100ce00d8a0b196d007e505807700a2002c16f801f01e203bc82a803305420382019c2df20aa002c10a80e0803f002c02880770066036406d8215046208ac320818d003d00ce15080d8806300cc25e803080ff003c15181b301521fda03bc051003632dc16f83ef0a3a249c424807f00ee227c3f082a3015206ca028c01b00a6148428d8af103b204bc0d982bb05be07bc02883ef0a3a22f2028c29b0016129c16f82e100a2038407883e908e6049c2f181c5027e1b0c47b884f0206209a040c035047200ca032c13700690166361802a80a7006c16f82e1141632dc0db80530202016444c8065034e3a62032c5fd1d6d016602c8ea906de3aba02cc37106d23ada029c1b705be0b8465b8ea10806086c44c404185c2111c017c6c311810096361802480571a1c1e08936804b32dc3068dac803f003c01b84a3003e0f042098228803f006c25384a30ac600f200dca0b0036007c002802501d20b6c672800505be098c6444025800a020400280e905b6335a00fc00505c2037c00f8efd05be128c17082071dce026477a401f800a0b7c1708f391ad23c9c0488f308037009415c82bb03de006c01282110572007c253802b0b4a034412880590b22058416385350c09009600f801b094e128c0078025008200bc0a3802b0b4a034402185ff04950106012801f09460b840078053028e09d413b827900da01940fa80ab008206f2029c01b0016129c007820f01de16b411980dd02c2065a017c20f01de00ba021c2e101a20d3c2ff827f168101064f983bd06b6095424481c90c5d00be2d689f8804f00140174025803e129c251800f058a) (q (ReplayFast.packedGroup 4 0xc00f801100361a1436c8001005a019c06a81ea8017007400280090226016c5048020800b002c667800502c6015a002cecb00063b6c0028d5d007e00a400c8f06800b3b6c0048004801700240c4801c8013002c001800f003e1a1402e800d004a0ebc01a83c5005a02542e08009004e07ec06180e3006100267648009183900b600180331f8a40341d7803d089600bc1c2803508be0fe400f868506722cf437880510d2601340c280eb018500366ab8025001e012400180170672007c04786690d6e196c36c8f911ace2ca468a8d55048a003418b8009014a00b45f88769214629e40fe8201037e196402381f904b1003600180171ace00cc7e28d5b151e0f140068bf101361da402281fb15660712012c053004a00ec00180c71ab6093c6aa403b804a003c001804100ae00ec5f887911aa9014e6ab80258016003c1d780770027449c02b400f8026003a00dc01b0005004e00f86b715ae000a007c00d1845002e02480250026002c0074025804a000a010c15718990006110801700b6000401080331f8a007c51e842f201a3132010c25d0e31000600b805f00a600846e680011da9008600b800d185a023c01b8d670042314c02b405f803e1adc0048ad71815014e004802d80663f14217900d003e1adc56b8bf0804b013460f40118006) (ReplayFast.packedGroup 3 0x47288003006e00aa001c0050006000469c83af0026000405d8e650012001c0028d3900060ebc72880151cd2033472c80291ccd002600080051a72000c1d78e630072202c20f804e800b000473040039cb6000600080090016010a000c003009a001400580010012000c00b8bd718420434616400b800a00440f9805700020014005857f00ca089a005c1f300b2015a000c01d0002001400580110002002c0a680048017002403a4001800a002400e8001020e007c3428061016631bc02a804b00cd000600181a500ae002c01b80011aae008c1274001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32339 : (runProg 6 (evenMask 217) (s32339,get4 s32339 0) p32339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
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
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h26 h50 h51 h57 h67 h69 h74 h79 h82 h83 h85 h89 h98 h103 h105 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s32339 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4098,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1371,Z5152,Z1371,Z1371⟩,⟨(R u48 Z2254 48),Z6771,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3205 u110 110),Z7393,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z326 u3 3),Z4346,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1570,Z5540,Z1570,Z1570⟩,⟨(R u48 Z2461 48),Z7001,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,(R (R Z7539 u82 82) u105 105),Z3417,Z3417⟩⟩,⟨⟨Z620,(R Z4558 u103 103),Z620,Z620⟩,⟨Z1820,(R (R Z6055 u21 21) u85 85),Z1820,Z1820⟩,⟨(R Z2785 u117 117),(R Z7154 u105 105),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3641,(R (R (R Z7668 u21 21) u85 85) u105 105),Z3641,Z3641⟩⟩,⟨⟨Z989,Z4816,Z989,Z989⟩,⟨(R u48 Z2038 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3031,(R (R Z7273 u74 74) u105 105),Z3031,Z3031⟩,⟨Z3849,Z7846,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4166,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1419 32),(R Z5217 u79 79),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2302,(R (R Z6821 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3253,(R Z7422 u83 83),Z3253,Z3253⟩⟩,⟨⟨Z383,Z4402,Z383,Z383⟩,⟨(R u96 Z1605 96),(R Z5636 u26 26),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2508 113),Z7066,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R (R Z7589 u83 83) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4618,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,⟨Z1880,Z6166,Z1880,Z1880⟩,⟨(R (R (R Z2839 u103 103) u115 115) u117 117),(R Z7183 u74 74),(R (R (R Z2839 u103 103) u115 115) u117 117),(R (R (R Z2839 u103 103) u115 115) u117 117)⟩,⟨Z3677,(R (R Z7692 u89 89) u98 98),Z3677,Z3677⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z4971 u103 103),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6494 u89 89) u98 98),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z3077 u52 52),(R (R Z7310 u82 82) u98 98),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z3871⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4222 u79 79) u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1466,(R Z5265 u79 79),Z1466,Z1466⟩,⟨(R (R Z2343 u105 105) u110 110),(R Z6890 u89 89),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7445 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z4452 u26 26),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1647 96),Z5748,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7100 u83 83) u105 105),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3505,(R Z7629 u83 83),Z3505,Z3505⟩⟩,⟨⟨(R Z721 u110 110),Z4674,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1931,Z6282,Z1931,Z1931⟩,⟨(R u113 Z2930 113),(R (R (R Z7208 u74 74) u82 82) u105 105),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3733,(R Z7724 u89 89),Z3733,Z3733⟩⟩,⟨⟨(R u32 Z1206 32),(R Z5069 u79 79),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),Z6618,(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110)⟩,⟨Z3115,(R (R Z7335 u21 21) u85 85),Z3115,Z3115⟩,Z3919⟩⟩,⟨⟨⟨Z292,Z4270,Z292,Z292⟩,⟨(R u32 Z1521 32),Z5386,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),Z3337,Z3337⟩⟩,⟨⟨(R (R Z564 u67 67) u79 79),Z4498,(R (R Z564 u67 67) u79 79),(R (R Z564 u67 67) u79 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5943,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2749,(R (R Z7121 u89 89) u105 105),Z2749,Z2749⟩,⟨Z3594,(R (R (R Z7649 u21 21) u85 85) u98 98),Z3594,Z3594⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4730,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R (R Z6403 u21 21) u83 83) u85 85),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z2995,(R (R (R Z7234 u21 21) u74 74) u85 85),Z2995,Z2995⟩,⟨Z3774,Z7774,Z3774,Z3774⟩⟩,⟨⟨(R u96 Z1244 96),(R Z5116 u26 26),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2232,(R (R Z6736 u21 21) u85 85),Z2232,Z2232⟩,⟨(R Z3156 u117 117),(R Z7354 u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4123 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1376,(R Z5167 u103 103),Z1376,Z1376⟩,⟨(R u48 Z2261 48),(R Z6780 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,(R (R Z7400 u82 82) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z351 u67 67) u79 79) u103 103),Z4366,(R (R (R Z351 u67 67) u79 79) u103 103),(R (R (R Z351 u67 67) u79 79) u103 103)⟩,⟨(R u32 Z1575 32),(R Z5564 u103 103),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2473 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3427,(R (R Z7549 u82 82) u105 105),Z3427,Z3427⟩⟩,⟨⟨Z627,Z4574,Z627,Z627⟩,⟨(R u116 Z1850 116),(R Z6102 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2795,Z7164,Z2795,Z2795⟩,⟨Z3651,(R (R (R Z7672 u21 21) u85 85) u105 105),Z3651,Z3651⟩⟩,⟨⟨(R Z1014 u52 52),Z4863,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u48 Z2047 48),(R (R (R Z6466 u21 21) u85 85) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3041,(R Z7284 u74 74),Z3041,Z3041⟩,Z3856⟩⟩,⟨⟨⟨Z184,Z4182,Z184,Z184⟩,⟨(R u32 Z1432 32),(R (R Z5236 u26 26) u79 79),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2311,(R (R Z6826 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3258,(R (R Z7426 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨Z391,Z4418,Z391,Z391⟩,⟨(R u32 Z1628 32),Z5687,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2519 113),Z7074,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,(R Z7597 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z671,(R Z4630 u103 103),Z671,Z671⟩,⟨Z1887,(R (R (R Z6187 u21 21) u74 74) u85 85),Z1887,Z1887⟩,⟨(R Z2866 u52 52),(R (R Z7188 u74 74) u82 82),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3697,(R (R Z7698 u89 89) u105 105),Z3697,Z3697⟩⟩,⟨⟨Z1148,(R Z5057 u79 79),Z1148,Z1148⟩,⟨Z2138,(R Z6538 u98 98),Z2138,Z2138⟩,⟨Z3082,(R Z7316 u82 82),Z3082,Z3082⟩,Z3875⟩⟩,⟨⟨⟨Z247,(R Z4232 u79 79),Z247,Z247⟩,⟨Z1478,(R Z5272 u79 79),Z1478,Z1478⟩,⟨(R u48 Z2349 48),Z6899,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3319,Z7459,Z3319,Z3319⟩⟩,⟨⟨Z518,(R Z4462 u26 26),Z518,Z518⟩,⟨(R u96 Z1651 96),Z5800,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3531,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3531,Z3531⟩⟩,⟨⟨Z737,Z4690,Z737,Z737⟩,⟨Z1942,(R (R Z6302 u21 21) u85 85),Z1942,Z1942⟩,⟨(R (R (R Z2970 u26 26) u50 50) u57 57),(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),(R (R (R Z2970 u26 26) u50 50) u57 57),(R (R (R Z2970 u26 26) u50 50) u57 57)⟩,⟨Z3758,(R Z7737 u98 98),Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1215 32),Z5077,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2197,(R Z6650 u105 105),Z2197,Z2197⟩,⟨Z3125,(R (R Z7340 u21 21) u85 85),Z3125,Z3125⟩,Z3978⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4290,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1534 32),(R Z5436 u26 26),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3359,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z588,Z4514,Z588,Z588⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z5978 u83 83),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2771,(R Z7132 u98 98),Z2771,Z2771⟩,⟨Z3614,(R (R (R Z7653 u21 21) u85 85) u105 105),Z3614,Z3614⟩⟩,⟨⟨Z830,Z4742,Z830,Z830⟩,⟨Z1990,(R Z6446 u83 83),Z1990,Z1990⟩,⟨Z2999,(R (R Z7240 u74 74) u89 89),Z2999,Z2999⟩,⟨Z3823,Z7790,Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u26 26) u57 57),Z5132,(R (R (R Z1278 u9 9) u26 26) u57 57),(R (R (R Z1278 u9 9) u26 26) u57 57)⟩,⟨(R Z2236 u105 105),(R Z6741 u105 105),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3166,(R Z7360 u98 98),Z3166,Z3166⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R Z4138 u26 26),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1405,Z5183,Z1405,Z1405⟩,⟨(R u112 Z2275 112),(R (R Z6807 u83 83) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3234,(R Z7408 u82 82),Z3234,Z3234⟩⟩,⟨⟨Z372,Z4378,Z372,Z372⟩,⟨(R u32 Z1579 32),Z5586,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2481 112),(R Z7050 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3433,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z634,(R Z4590 u103 103),Z634,Z634⟩,⟨(R u116 Z1863 116),(R (R Z6124 u21 21) u85 85),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2803,(R (R Z7174 u74 74) u82 82),Z2803,Z2803⟩,⟨Z3660,(R (R Z7681 u21 21) u85 85),Z3660,Z3660⟩⟩,⟨⟨Z1095,Z4916,Z1095,Z1095⟩,⟨(R u112 Z2070 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3049 u115 115),(R Z7292 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3860⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z4198 u79 79),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1446 96),(R Z5253 u79 79),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2315,(R Z6839 u98 98),Z2315,Z2315⟩,⟨Z3262,(R (R Z7431 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨Z401,(R Z4430 u26 26),Z401,Z401⟩,⟨(R u32 Z1636 32),(R Z5728 u103 103),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2553 113),(R Z7087 u82 82),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,(R Z7602 u83 83),Z3491,Z3491⟩⟩,⟨⟨Z679,(R Z4646 u103 103),Z679,Z679⟩,⟨Z1894,(R Z6202 u74 74),Z1894,Z1894⟩,⟨(R u116 Z2872 116),(R Z7194 u74 74),(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3704,(R (R Z7705 u89 89) u105 105),Z3704,Z3704⟩⟩,⟨⟨Z1194,(R Z5061 u79 79),Z1194,Z1194⟩,⟨Z2146,Z6572,Z2146,Z2146⟩,⟨(R u116 Z3093 116),(R Z7323 u83 83),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z3879⟩⟩,⟨⟨⟨Z263,(R Z4238 u79 79),Z263,Z263⟩,⟨Z1502,(R Z5298 u79 79),Z1502,Z1502⟩,⟨(R u48 Z2359 48),(R (R Z6920 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3323,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4470,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1655 96),(R Z5837 u103 103),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2692 49),(R (R Z7113 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3555,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3555,Z3555⟩⟩,⟨⟨Z745,Z4706,Z745,Z745⟩,⟨Z1950,(R (R (R Z6354 u21 21) u82 82) u85 85),Z1950,Z1950⟩,⟨Z2982,(R (R Z7225 u74 74) u83 83),Z2982,Z2982⟩,⟨Z3762,(R (R Z7752 u98 98) u105 105),Z3762,Z3762⟩⟩,⟨⟨(R u32 Z1221 32),Z5091,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2204,Z6710,Z2204,Z2204⟩,⟨Z3134,(R Z7344 u89 89),Z3134,Z3134⟩,Z3994⟩⟩,⟨⟨⟨Z302,Z4310,Z302,Z302⟩,⟨(R u96 Z1548 96),Z5479,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6975 u21 21) u85 85) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3384,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3384,Z3384⟩⟩,⟨⟨Z600,Z4530,Z600,Z600⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6002 u105 105),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2777,Z7141,Z2777,Z2777⟩,⟨Z3618,(R (R Z7658 u21 21) u85 85),Z3618,Z3618⟩⟩,⟨⟨(R (R Z905 u26 26) u50 50),Z4758,(R (R Z905 u26 26) u50 50),(R (R Z905 u26 26) u50 50)⟩,⟨Z1996,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1996,Z1996⟩,⟨Z3018,(R (R Z7247 u74 74) u89 89),Z3018,Z3018⟩,⟨Z3828,(R Z7800 u105 105),Z3828,Z3828⟩⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z5140 u103 103),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2240,(R (R (R Z6752 u21 21) u74 74) u85 85),Z2240,Z2240⟩,⟨Z3179,Z7367,Z3179,Z3179⟩,(R Z4072 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z160,Z4148,Z160,Z160⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z5197 u79 79),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2285 112),(R Z6814 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3249,(R Z7415 u83 83),Z3249,Z3249⟩⟩,⟨⟨Z378,(R Z4392 u103 103),Z378,Z378⟩,⟨(R u96 Z1599 96),(R Z5618 u26 26),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2485 112),Z7059,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3445,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R Z644 u9 9),Z4605,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1873,Z6150,Z1873,Z1873⟩,⟨Z2822,(R (R Z7178 u74 74) u98 98),Z2822,Z2822⟩,⟨Z3668,(R (R Z7685 u21 21) u85 85),Z3668,Z3668⟩⟩,⟨⟨(R Z1119 u21 21),(R Z4932 u79 79),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2076 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3055,Z7305,Z3055,Z3055⟩,Z3864⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z4210 u79 79),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1456 96),(R Z5261 u79 79),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2336,Z6875,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7439 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4444 u26 26),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1643 96),Z5743,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2671 116),(R (R Z7096 u83 83) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3498,(R Z7609 u83 83),Z3498,Z3498⟩⟩,⟨⟨Z697,Z4658,Z697,Z697⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6230 u74 74),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u116 Z2885 116),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3716,(R Z7710 u89 89),Z3716,Z3716⟩⟩,⟨⟨(R Z1198 u85 85),(R (R Z5065 u79 79) u103 103),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2162,(R Z6602 u105 105),Z2162,Z2162⟩,⟨Z3108,(R Z7330 u83 83),Z3108,Z3108⟩,Z3883⟩⟩,⟨⟨⟨Z284,Z4254,Z284,Z284⟩,⟨(R Z1515 u89 89),(R Z5306 u79 79),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2363 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3327,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3327,Z3327⟩⟩,⟨⟨(R (R Z559 u67 67) u79 79),Z4486,(R (R Z559 u67 67) u79 79),(R (R Z559 u67 67) u79 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5883,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2742,(R (R Z7117 u21 21) u85 85),Z2742,Z2742⟩,⟨Z3561,(R (R (R Z7644 u21 21) u85 85) u98 98),Z3561,Z3561⟩⟩,⟨⟨Z777,Z4715,Z777,Z777⟩,⟨Z1966,(R Z6372 u82 82),Z1966,Z1966⟩,⟨Z2989,(R (R (R Z7229 u21 21) u74 74) u85 85),Z2989,Z2989⟩,⟨Z3767,(R Z7768 u98 98),Z3767,Z3767⟩⟩,⟨⟨(R u96 Z1236 96),Z5100,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2214,Z6726,Z2214,Z2214⟩,⟨Z3150,(R Z7350 u89 89),Z3150,Z3150⟩,Z4014⟩⟩,⟨⟨⟨Z310,Z4330,Z310,Z310⟩,⟨(R u96 Z1558 96),(R Z5524 u103 103),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6980 u21 21) u85 85),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3395,(R (R Z7528 u82 82) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R Z614 u74 74),Z4538,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),Z6026,(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,⟨(R Z2781 u117 117),Z7147,(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3633,(R (R Z7663 u21 21) u85 85),Z3633,Z3633⟩⟩,⟨⟨(R Z958 u51 51),(R Z4773 u79 79),(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z2002,(R (R (R Z6456 u21 21) u85 85) u98 98),Z2002,Z2002⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7265 u74 74) u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3832,Z7812,Z3832,Z3832⟩⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z5144,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2247 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3184,Z7375,Z3184,Z3184⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1372,Z5158,Z1372,Z1372⟩,⟨(R u48 Z2255 48),(R Z6772 u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3207 u110 110),Z7395,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z4350,(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,⟨Z1572,Z5541,Z1572,Z1572⟩,⟨(R u48 Z2462 48),(R Z7009 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3418,(R Z7543 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z621,Z4562,Z621,Z621⟩,⟨Z1822,(R Z6062 u98 98),Z1822,Z1822⟩,⟨Z2787,(R Z7155 u105 105),Z2787,Z2787⟩,⟨Z3642,(R (R (R Z7669 u21 21) u85 85) u105 105),Z3642,Z3642⟩⟩,⟨⟨Z990,Z4854,Z990,Z990⟩,⟨(R u48 Z2039 48),(R (R Z6463 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R (R Z7274 u74 74) u105 105),Z3032,Z3032⟩,Z3852⟩⟩,⟨⟨⟨Z178,Z4170,Z178,Z178⟩,⟨(R u32 Z1420 32),(R Z5224 u79 79),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2304,(R (R (R Z6822 u21 21) u85 85) u105 105),Z2304,Z2304⟩,⟨Z3254,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3254,Z3254⟩⟩,⟨⟨Z385,Z4406,Z385,Z385⟩,⟨(R u96 Z1607 96),(R Z5649 u26 26),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2509 113),(R Z7069 u83 83),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R (R (R Z7590 u83 83) u98 98) u105 105),Z3462,Z3462⟩⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R Z4622 u103 103),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,⟨Z1881,(R (R Z6182 u74 74) u83 83),Z1881,Z1881⟩,⟨Z2840,(R Z7184 u74 74),Z2840,Z2840⟩,⟨Z3680,(R (R Z7693 u89 89) u98 98),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z4981 u26 26),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6506 u89 89) u105 105),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z3078 u52 52),(R Z7311 u82 82),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z3872⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4226 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1472,(R Z5266 u79 79),Z1472,Z1472⟩,⟨(R (R Z2344 u105 105) u110 110),Z6892,(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7448 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u26 26),(R Z4454 u26 26),(R (R (R Z483 u2 2) u9 9) u26 26),(R (R (R Z483 u2 2) u9 9) u26 26)⟩,⟨(R u96 Z1648 96),(R Z5792 u103 103),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7102 u83 83),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3506,(R Z7630 u83 83),Z3506,Z3506⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4678,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1934,Z6290,Z1934,Z1934⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7210 u74 74) u82 82),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z3735,(R Z7730 u89 89),Z3735,Z3735⟩⟩,⟨⟨(R u32 Z1209 32),(R Z5070 u79 79),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),Z6620,(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨Z3119,(R (R (R Z7336 u21 21) u85 85) u105 105),Z3119,Z3119⟩,Z3927⟩⟩,⟨⟨⟨Z293,Z4274,Z293,Z293⟩,⟨(R u32 Z1522 32),Z5427,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2404 48),(R (R Z6961 u83 83) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z565,Z4502,Z565,Z565⟩,⟨Z1723,Z5951,Z1723,Z1723⟩,⟨Z2750,(R Z7124 u89 89),Z2750,Z2750⟩,⟨Z3595,(R (R (R Z7650 u21 21) u85 85) u98 98),Z3595,Z3595⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4734 u79 79),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R (R Z6404 u21 21) u83 83) u85 85),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z2996,(R (R (R Z7235 u21 21) u74 74) u85 85),Z2996,Z2996⟩,⟨Z3810,(R Z7779 u105 105),Z3810,Z3810⟩⟩,⟨⟨(R u96 Z1245 96),(R Z5120 u26 26),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2233,(R Z6737 u89 89),Z2233,Z2233⟩,⟨(R Z3157 u117 117),(R (R Z7355 u98 98) u105 105),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4124 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1380,Z5173,Z1380,Z1380⟩,⟨(R u112 Z2269 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3222,(R (R Z7401 u82 82) u98 98),Z3222,Z3222⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103),(R Z4370 u26 26),(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103),(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103)⟩,⟨(R u32 Z1576 32),(R Z5565 u103 103),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2474 112),(R Z7044 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3428,(R (R Z7550 u82 82) u105 105),Z3428,Z3428⟩⟩,⟨⟨Z628,Z4578,Z628,Z628⟩,⟨Z1851,(R Z6118 u83 83),Z1851,Z1851⟩,⟨Z2796,Z7165,Z2796,Z2796⟩,⟨Z3654,(R (R Z7678 u21 21) u85 85),Z3654,Z3654⟩⟩,⟨⟨(R u116 Z1034 116),(R Z4904 u79 79),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u48 Z2048 48),(R (R (R Z6467 u21 21) u85 85) u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,(R Z7287 u74 74),Z3044,Z3044⟩,Z3857⟩⟩,⟨⟨⟨Z185,Z4186,Z185,Z185⟩,⟨(R u96 Z1440 96),(R (R Z5242 u26 26) u79 79),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2312,(R (R Z6827 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3259,(R (R (R Z7427 u21 21) u85 85) u105 105),Z3259,Z3259⟩⟩,⟨⟨Z392,(R Z4422 u26 26),Z392,Z392⟩,⟨(R u32 Z1629 32),Z5712,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),Z7078,(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3467,(R (R Z7598 u83 83) u105 105),Z3467,Z3467⟩⟩,⟨⟨Z676,(R Z4634 u103 103),Z676,Z676⟩,⟨Z1891,(R (R (R Z6188 u21 21) u74 74) u85 85),Z1891,Z1891⟩,⟨(R u116 Z2867 116),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u116 Z2867 116),(R u116 Z2867 116)⟩,⟨Z3699,(R Z7701 u89 89),Z3699,Z3699⟩⟩,⟨⟨Z1167,(R Z5058 u79 79),Z1167,Z1167⟩,⟨Z2141,(R Z6540 u98 98),Z2141,Z2141⟩,⟨(R u116 Z3086 116),(R Z7318 u82 82),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z3876⟩⟩,⟨⟨⟨Z255,(R Z4234 u79 79),Z255,Z255⟩,⟨Z1482,(R Z5280 u79 79),Z1482,Z1482⟩,⟨(R u48 Z2350 48),(R (R Z6903 u74 74) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3320,Z7464,Z3320,Z3320⟩⟩,⟨⟨Z519,(R Z4464 u26 26),Z519,Z519⟩,⟨(R u96 Z1652 96),Z5811,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2682 49),(R (R Z7109 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3534,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z3534,Z3534⟩⟩,⟨⟨Z738,Z4694,Z738,Z738⟩,⟨Z1943,(R (R Z6304 u21 21) u85 85),Z1943,Z1943⟩,⟨(R (R (R Z2971 u26 26) u50 50) u57 57),(R (R (R Z7217 u74 74) u83 83) u98 98),(R (R (R Z2971 u26 26) u50 50) u57 57),(R (R (R Z2971 u26 26) u50 50) u57 57)⟩,⟨Z3759,(R Z7739 u98 98),Z3759,Z3759⟩⟩,⟨⟨(R u32 Z1216 32),Z5078,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2200,(R Z6652 u105 105),Z2200,Z2200⟩,⟨(R Z3126 u57 57),(R (R Z7341 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩,(R Z3982 u79 79)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4294,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1535 32),Z5459,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2408 48),(R (R (R Z6972 u21 21) u85 85) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3366,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3366,Z3366⟩⟩,⟨⟨Z590,Z4518,Z590,Z590⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z5982 u21 21) u85 85),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2774,(R Z7133 u98 98),Z2774,Z2774⟩,⟨Z3615,(R (R Z7655 u21 21) u85 85),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4743 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1991,(R Z6448 u83 83),Z1991,Z1991⟩,⟨Z3005,(R (R Z7243 u74 74) u89 89),Z3005,Z3005⟩,⟨Z3825,Z7791,Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u26 26) u57 57),Z5133,(R (R (R Z1279 u9 9) u26 26) u57 57),(R (R (R Z1279 u9 9) u26 26) u57 57)⟩,⟨(R Z2237 u105 105),Z6743,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3167,Z7362,Z3167,Z3167⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨Z141,Z4142,Z141,Z141⟩,⟨(R (R Z1407 u83 83) u89 89),Z5184,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z6808 u83 83) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3235,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z374,Z4382,Z374,Z374⟩,⟨(R u32 Z1580 32),(R Z5597 u26 26),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2482 112),(R Z7055 u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3434,(R (R (R Z7570 u21 21) u83 83) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z638,Z4594,Z638,Z638⟩,⟨(R u116 Z1864 116),Z6137,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2807,(R (R Z7175 u74 74) u83 83),Z2807,Z2807⟩,⟨Z3661,(R (R Z7682 u21 21) u85 85),Z3661,Z3661⟩⟩,⟨⟨Z1112,(R Z4923 u79 79),Z1112,Z1112⟩,⟨(R u112 Z2071 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3050 u115 115),(R Z7294 u83 83),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3861⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4202 u26 26) u79 79),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1450 96),(R Z5258 u79 79),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2318,(R (R Z6841 u98 98) u105 105),Z2318,Z2318⟩,⟨Z3264,(R (R Z7432 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z403,(R Z4434 u26 26),Z403,Z403⟩,⟨(R u32 Z1638 32),(R Z5731 u103 103),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u116 Z2665 116),(R (R Z7088 u82 82) u105 105),(R u116 Z2665 116),(R u116 Z2665 116)⟩,⟨Z3493,(R Z7603 u83 83),Z3493,Z3493⟩⟩,⟨⟨Z680,Z4650,Z680,Z680⟩,⟨Z1896,(R Z6204 u74 74),Z1896,Z1896⟩,⟨(R u116 Z2873 116),(R Z7197 u74 74),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3706,(R Z7707 u89 89),Z3706,Z3706⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5062 u79 79),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2151,(R Z6574 u105 105),Z2151,Z2151⟩,⟨(R u116 Z3098 116),(R Z7324 u83 83),(R u116 Z3098 116),(R u116 Z3098 116)⟩,Z3880⟩⟩,⟨⟨⟨Z267,(R Z4242 u79 79),Z267,Z267⟩,⟨Z1508,(R Z5303 u79 79),Z1508,Z1508⟩,⟨(R u48 Z2360 48),(R Z6932 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3324,(R (R (R Z7491 u82 82) u83 83) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4474,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1656 96),Z5848,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2693 49),(R (R Z7114 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3557,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3557,Z3557⟩⟩,⟨⟨Z747,Z4710,Z747,Z747⟩,⟨Z1953,(R (R (R Z6356 u21 21) u82 82) u85 85),Z1953,Z1953⟩,⟨Z2984,(R (R Z7226 u74 74) u83 83),Z2984,Z2984⟩,⟨Z3763,(R (R Z7753 u98 98) u105 105),Z3763,Z3763⟩⟩,⟨⟨(R u96 Z1229 96),Z5093,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2205,Z6712,Z2205,Z2205⟩,⟨Z3135,(R Z7345 u89 89),Z3135,Z3135⟩,(R Z3998 u26 26)⟩⟩,⟨⟨⟨Z303,Z4314,Z303,Z303⟩,⟨(R u96 Z1549 96),(R Z5484 u103 103),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),(R (R Z6977 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3385,(R (R Z7517 u82 82) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z611,Z4534,Z611,Z611⟩,⟨(R (R Z1789 u3 3) u51 51),Z6014,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2778,Z7142,Z2778,Z2778⟩,⟨Z3619,(R (R Z7659 u21 21) u85 85),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z907 u2 2) u26 26) u50 50),Z4761,(R (R (R Z907 u2 2) u26 26) u50 50),(R (R (R Z907 u2 2) u26 26) u50 50)⟩,⟨Z1997,(R (R (R Z6453 u21 21) u85 85) u98 98),Z1997,Z1997⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7253 u74 74) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3829,(R Z7801 u105 105),Z3829,Z3829⟩⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z5141,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2241 u105 105),(R Z6761 u74 74),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3180,Z7368,Z3180,Z3180⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨Z161,Z4150,Z161,Z161⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z5203 u79 79),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2286 112),(R Z6816 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3250,(R (R Z7416 u83 83) u105 105),Z3250,Z3250⟩⟩,⟨⟨Z379,Z4394,Z379,Z379⟩,⟨(R u96 Z1600 96),(R Z5621 u26 26),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z7060,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3446,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3446,Z3446⟩⟩,⟨⟨Z654,Z4606,Z654,Z654⟩,⟨Z1874,Z6154,Z1874,Z1874⟩,⟨(R (R (R Z2834 u103 103) u115 115) u117 117),(R Z7179 u74 74),(R (R (R Z2834 u103 103) u115 115) u117 117),(R (R (R Z2834 u103 103) u115 115) u117 117)⟩,⟨Z3670,(R (R Z7686 u21 21) u85 85),Z3670,Z3670⟩⟩,⟨⟨Z1137,Z4942,Z1137,Z1137⟩,⟨(R Z2079 u103 103),(R (R Z6488 u21 21) u85 85),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3056,(R (R Z7307 u82 82) u83 83),Z3056,Z3056⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4212 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1457 96),(R Z5262 u79 79),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2337,Z6878,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7441 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z4446 u26 26),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u96 Z1644 96),Z5744,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2672 116),(R (R Z7097 u83 83) u98 98),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3500,(R Z7611 u83 83),Z3500,Z3500⟩⟩,⟨⟨Z705,Z4662,Z705,Z705⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z6246 u21 21) u85 85),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2890,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2890,Z2890⟩,⟨Z3719,(R Z7711 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z5066 u79 79),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R (R (R Z2183 u98 98) u105 105) u110 110),Z6610,(R (R (R Z2183 u98 98) u105 105) u110 110),(R (R (R Z2183 u98 98) u105 105) u110 110)⟩,⟨Z3109,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3109,Z3109⟩,Z3884⟩⟩,⟨⟨⟨Z287,Z4258,Z287,Z287⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5342 u26 26),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),(R Z6951 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R (R Z560 u67 67) u79 79),Z4490,(R (R Z560 u67 67) u79 79),(R (R Z560 u67 67) u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5907 u21 21) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2743,(R (R Z7118 u89 89) u98 98),Z2743,Z2743⟩,⟨Z3572,(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),Z3572,Z3572⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4718,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z6390 u82 82),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z2991,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2991,Z2991⟩,⟨Z3769,(R Z7769 u105 105),Z3769,Z3769⟩⟩,⟨⟨(R u96 Z1238 96),Z5104,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2223,Z6732,Z2223,Z2223⟩,⟨(R Z3152 u117 117),(R Z7351 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩,(R Z4018 u103 103)⟩⟩,⟨⟨⟨Z314,Z4334,Z314,Z314⟩,⟨(R u96 Z1559 96),(R Z5534 u103 103),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2456 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3397,(R (R Z7530 u82 82) u98 98),Z3397,Z3397⟩⟩,⟨⟨Z616,Z4542,Z616,Z616⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),(R Z6034 u74 74),(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,⟨(R Z2782 u117 117),Z7148,(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3635,(R (R Z7664 u21 21) u85 85),Z3635,Z3635⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z4774 u79 79),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z2030,(R (R Z6458 u21 21) u85 85),Z2030,Z2030⟩,⟨Z3026,(R Z7268 u74 74),Z3026,Z3026⟩,⟨Z3842,Z7813,Z3842,Z3842⟩⟩,⟨⟨Z1360,Z5145,Z1360,Z1360⟩,⟨(R u48 Z2248 48),(R Z6768 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3189,(R Z7380 u105 105),Z3189,Z3189⟩,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1374,Z5160,Z1374,Z1374⟩,⟨(R u48 Z2259 48),Z6775,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3208 u110 110),Z7397,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103),Z4354,(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103),(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103)⟩,⟨(R u32 Z1573 32),(R Z5543 u103 103),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2466 48),(R Z7019 u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3420,(R Z7544 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z622,Z4566,Z622,Z622⟩,⟨(R Z1843 u52 52),(R Z6074 u105 105),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2789,(R Z7156 u105 105),Z2789,Z2789⟩,⟨Z3644,(R (R (R Z7670 u21 21) u85 85) u105 105),Z3644,Z3644⟩⟩,⟨⟨Z991,(R Z4860 u103 103),Z991,Z991⟩,⟨(R u48 Z2041 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3035,(R (R Z7275 u74 74) u105 105),Z3035,Z3035⟩,Z3854⟩⟩,⟨⟨⟨Z180,Z4171,Z180,Z180⟩,⟨(R u32 Z1430 32),(R Z5225 u79 79),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2305,(R (R Z6824 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3255,(R (R (R Z7424 u21 21) u85 85) u98 98),Z3255,Z3255⟩⟩,⟨⟨Z386,Z4410,Z386,Z386⟩,⟨(R Z1624 u79 79),(R Z5652 u26 26),(R Z1624 u79 79),(R Z1624 u79 79)⟩,⟨(R u113 Z2510 113),(R (R Z7070 u21 21) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R (R Z7594 u83 83) u98 98),Z3463,Z3463⟩⟩,⟨⟨(R Z669 u69 69),(R Z4626 u103 103),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1885,(R (R (R Z6185 u21 21) u74 74) u85 85),Z1885,Z1885⟩,⟨Z2864,(R Z7185 u74 74),Z2864,Z2864⟩,⟨Z3682,(R (R Z7694 u89 89) u98 98),Z3682,Z3682⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4996,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6524 u89 89),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u116 Z3080 116),(R Z7312 u82 82),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4228 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1473,(R Z5267 u79 79),Z1473,Z1473⟩,⟨(R Z2345 u110 110),Z6896,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3317,(R Z7450 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u26 26),(R Z4458 u26 26),(R (R (R Z484 u2 2) u9 9) u26 26),(R (R (R Z484 u2 2) u9 9) u26 26)⟩,⟨(R u96 Z1649 96),(R Z5794 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7103 u83 83),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3510,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z3510,Z3510⟩⟩,⟨⟨Z735,Z4682,Z735,Z735⟩,⟨Z1937,Z6292,Z1937,Z1937⟩,⟨Z2946,(R (R Z7212 u74 74) u82 82),Z2946,Z2946⟩,⟨Z3741,(R Z7732 u89 89),Z3741,Z3741⟩⟩,⟨⟨(R u32 Z1210 32),(R Z5071 u79 79),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2189,(R Z6642 u105 105),Z2189,Z2189⟩,⟨Z3120,(R (R Z7338 u21 21) u85 85),Z3120,Z3120⟩,Z3931⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4278,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1523 32),Z5429,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),(R Z6963 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z567,Z4506,Z567,Z567⟩,⟨(R Z1733 u50 50),(R Z5962 u74 74),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2754,(R Z7126 u89 89),Z2754,Z2754⟩,⟨Z3596,(R (R (R Z7651 u21 21) u85 85) u98 98),Z3596,Z3596⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4737,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1980,(R (R Z6410 u83 83) u98 98),Z1980,Z1980⟩,⟨Z2997,(R (R (R Z7236 u21 21) u74 74) u85 85),Z2997,Z2997⟩,⟨Z3813,(R Z7780 u105 105),Z3813,Z3813⟩⟩,⟨⟨(R u96 Z1247 96),(R Z5122 u26 26),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2234,Z6739,Z2234,Z2234⟩,⟨Z3158,(R Z7357 u98 98),Z3158,Z3158⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4130,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1385,Z5176,Z1385,Z1385⟩,⟨(R u112 Z2273 112),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3228,(R Z7403 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z353,(R Z4372 u26 26),Z353,Z353⟩,⟨(R u32 Z1577 32),Z5580,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2475 112),(R Z7045 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3430,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3430,Z3430⟩⟩,⟨⟨Z632,Z4582,Z632,Z632⟩,⟨(R u116 Z1852 116),(R (R Z6122 u21 21) u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2797,Z7167,Z2797,Z2797⟩,⟨Z3656,(R (R Z7679 u21 21) u85 85),Z3656,Z3656⟩⟩,⟨⟨(R u116 Z1035 116),Z4910,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u48 Z2050 48),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u115 115),(R Z7290 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3858⟩⟩,⟨⟨⟨Z186,(R Z4190 u79 79),Z186,Z186⟩,⟨(R u96 Z1444 96),(R Z5247 u79 79),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2313,(R (R Z6828 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3260,(R (R Z7429 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨Z398,(R Z4424 u26 26),Z398,Z398⟩,⟨(R u32 Z1631 32),Z5720,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3488,(R Z7600 u83 83),Z3488,Z3488⟩⟩,⟨⟨Z677,(R Z4638 u103 103),Z677,Z677⟩,⟨Z1892,(R (R Z6194 u74 74) u98 98),Z1892,Z1892⟩,⟨Z2869,(R (R Z7191 u74 74) u89 89),Z2869,Z2869⟩,⟨Z3701,(R Z7703 u89 89),Z3701,Z3701⟩⟩,⟨⟨(R Z1172 u21 21),(R Z5059 u79 79),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2144,(R Z6560 u98 98),Z2144,Z2144⟩,⟨(R u116 Z3087 116),(R (R (R Z7320 u21 21) u83 83) u85 85),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z3877⟩⟩,⟨⟨⟨Z261,(R Z4235 u79 79),Z261,Z261⟩,⟨Z1485,(R (R Z5287 u79 79) u103 103),Z1485,Z1485⟩,⟨(R u48 Z2351 48),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3321,Z7466,Z3321,Z3321⟩⟩,⟨⟨Z522,(R Z4466 u26 26),Z522,Z522⟩,⟨(R u96 Z1653 96),Z5812,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2686 49),(R (R Z7110 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3540,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3540,Z3540⟩⟩,⟨⟨Z739,Z4698,Z739,Z739⟩,⟨Z1945,Z6315,Z1945,Z1945⟩,⟨Z2978,(R (R (R Z7220 u74 74) u83 83) u105 105),Z2978,Z2978⟩,⟨Z3760,(R (R Z7741 u98 98) u105 105),Z3760,Z3760⟩⟩,⟨⟨(R u32 Z1218 32),Z5083,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2202,Z6676,Z2202,Z2202⟩,⟨(R Z3130 u57 57),(R (R Z7342 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z3986⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4298,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1546 96),(R Z5473 u103 103),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2409 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3372,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z591,(R Z4522 u103 103),Z591,Z591⟩,⟨Z1765,(R Z5986 u89 89),Z1765,Z1765⟩,⟨Z2775,(R Z7135 u98 98),Z2775,Z2775⟩,⟨Z3616,(R (R Z7656 u21 21) u85 85),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4751 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1992,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1992,Z1992⟩,⟨Z3006,(R (R Z7244 u74 74) u89 89),Z3006,Z3006⟩,⟨Z3826,Z7795,Z3826,Z3826⟩⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5138,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2238 u105 105),Z6744,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3175,(R Z7363 u105 105),Z3175,Z3175⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨Z158,Z4146,Z158,Z158⟩,⟨(R (R Z1408 u83 83) u89 89),Z5185,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6809 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3236,(R (R Z7412 u83 83) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z375,Z4386,Z375,Z375⟩,⟨(R u32 Z1581 32),(R Z5601 u26 26),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2483 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3437,(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),Z3437,Z3437⟩⟩,⟨⟨(R Z639 u9 9),Z4598,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1866 u98 98),Z6139,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2810 u51 51),(R (R (R Z7176 u21 21) u74 74) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3663,(R (R Z7683 u21 21) u85 85),Z3663,Z3663⟩⟩,⟨⟨Z1114,(R Z4926 u79 79),Z1114,Z1114⟩,⟨(R u112 Z2073 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3051 u115 115),(R (R Z7295 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3862⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z4204 u26 26) u79 79),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1451 96),(R Z5259 u79 79),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2319,(R Z6846 u98 98),Z2319,Z2319⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7433 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z404,(R (R Z4438 u26 26) u103 103),Z404,Z404⟩,⟨(R u32 Z1640 32),Z5733,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u116 Z2668 116),(R Z7091 u82 82),(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3495,(R (R Z7605 u83 83) u105 105),Z3495,Z3495⟩⟩,⟨⟨Z694,Z4654,Z694,Z694⟩,⟨Z1897,(R (R Z6206 u74 74) u105 105),Z1897,Z1897⟩,⟨(R u116 Z2878 116),(R Z7198 u74 74),(R u116 Z2878 116),(R u116 Z2878 116)⟩,⟨Z3708,(R Z7708 u89 89),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z5063 u79 79),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2154,Z6586,Z2154,Z2154⟩,⟨Z3101,(R (R Z7325 u83 83) u105 105),Z3101,Z3101⟩,Z3881⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4246 u79 79),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5304 u79 79),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3325,(R (R Z7493 u82 82) u83 83),Z3325,Z3325⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4478,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1658 96),Z5875,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2698 49),(R (R Z7115 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3559,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z748,Z4713,Z748,Z748⟩,⟨Z1954,(R (R Z6362 u82 82) u98 98),Z1954,Z1954⟩,⟨Z2985,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z2985,Z2985⟩,⟨Z3764,(R Z7759 u98 98),Z3764,Z3764⟩⟩,⟨⟨(R u96 Z1232 96),Z5095,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2209,Z6715,Z2209,Z2209⟩,⟨Z3141,(R (R Z7346 u89 89) u105 105),Z3141,Z3141⟩,Z4002⟩⟩,⟨⟨⟨Z308,(R Z4318 u26 26),Z308,Z308⟩,⟨(R u96 Z1556 96),(R Z5486 u103 103),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3392,(R (R (R Z7524 u82 82) u98 98) u105 105),Z3392,Z3392⟩⟩,⟨⟨(R Z612 u74 74),Z4535,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6018,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2779,Z7143,Z2779,Z2779⟩,⟨Z3620,(R (R (R Z7660 u21 21) u85 85) u105 105),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z908 u2 2) u26 26) u50 50),Z4763,(R (R (R Z908 u2 2) u26 26) u50 50),(R (R (R Z908 u2 2) u26 26) u50 50)⟩,⟨Z1999,(R (R (R Z6454 u21 21) u85 85) u98 98),Z1999,Z1999⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7257 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3830,Z7808,Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5142,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2242,(R Z6762 u74 74),Z2242,Z2242⟩,⟨Z3181,Z7369,Z3181,Z3181⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4154,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1413,(R Z5211 u79 79),Z1413,Z1413⟩,⟨(R u112 Z2287 112),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3251,(R Z7419 u83 83),Z3251,Z3251⟩⟩,⟨⟨Z380,Z4398,Z380,Z380⟩,⟨(R u96 Z1602 96),(R Z5624 u26 26),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2501 49),(R Z7061 u105 105),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3452,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z663,Z4610,Z663,Z663⟩,⟨Z1875,Z6158,Z1875,Z1875⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7180 u74 74),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3672,(R (R Z7687 u21 21) u85 85),Z3672,Z3672⟩⟩,⟨⟨Z1141,(R Z4953 u26 26),Z1141,Z1141⟩,⟨Z2084,(R (R Z6490 u21 21) u85 85),Z2084,Z2084⟩,⟨(R Z3074 u52 52),(R (R (R Z7308 u21 21) u82 82) u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4214 u79 79),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1458 96),(R Z5263 u79 79),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2341,(R Z6888 u83 83),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7442 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z472,(R Z4448 u26 26),Z472,Z472⟩,⟨(R u96 Z1645 96),Z5745,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2673 116),(R Z7098 u83 83),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3501,(R (R Z7616 u83 83) u105 105),Z3501,Z3501⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4666,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1924,(R (R Z6247 u21 21) u85 85),Z1924,Z1924⟩,⟨(R u113 Z2921 113),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3721,(R (R Z7713 u89 89) u105 105),Z3721,Z3721⟩⟩,⟨⟨Z1201,(R Z5067 u79 79),Z1201,Z1201⟩,⟨(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),Z6612,(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2184 u74 74) u98 98) u105 105) u110 110)⟩,⟨Z3113,(R (R (R Z7333 u21 21) u85 85) u98 98),Z3113,Z3113⟩,Z3885⟩⟩,⟨⟨⟨Z288,(R Z4262 u26 26),Z288,Z288⟩,⟨(R (R Z1518 u85 85) u89 89),Z5368,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2401,(R (R Z6952 u82 82) u105 105),Z2401,Z2401⟩,⟨Z3333,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3333,Z3333⟩⟩,⟨⟨(R Z562 u67 67),Z4492,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5923,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2744,(R Z7119 u89 89),Z2744,Z2744⟩,⟨Z3589,(R (R (R Z7647 u21 21) u85 85) u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4722,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R (R Z6401 u21 21) u83 83) u85 85),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2993,(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),Z2993,Z2993⟩,⟨Z3771,Z7771,Z3771,Z3771⟩⟩,⟨⟨(R u96 Z1241 96),Z5110,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2224,Z6733,Z2224,Z2224⟩,⟨(R Z3153 u117 117),(R Z7352 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4022⟩⟩,⟨⟨⟨Z315,(R Z4338 u103 103),Z315,Z315⟩,⟨(R u96 Z1560 96),Z5537,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2457 48),(R Z6987 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3399,(R Z7537 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R Z617 u74 74),Z4546,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1818,(R (R Z6053 u21 21) u85 85),Z1818,Z1818⟩,⟨(R Z2783 u117 117),Z7150,(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3637,(R (R Z7665 u21 21) u85 85),Z3637,Z3637⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z4775 u79 79),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u48 Z2032 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3028,(R Z7269 u74 74),Z3028,Z3028⟩,⟨Z3847,Z7816,Z3847,Z3847⟩⟩,⟨⟨Z1362,Z5146,Z1362,Z1362⟩,⟨(R u48 Z2249 48),(R Z6769 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3191,(R Z7381 u105 105),Z3191,Z3191⟩,(R Z4090 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4122 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1375,Z5163,Z1375,Z1375⟩,⟨(R u48 Z2260 48),Z6777,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3210 u110 110),(R (R (R Z7399 u21 21) u82 82) u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z4362,(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨(R u32 Z1574 32),Z5557,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3424,(R Z7545 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z626,Z4570,Z626,Z626⟩,⟨(R Z1844 u52 52),(R Z6076 u105 105),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2791,Z7163,Z2791,Z2791⟩,⟨Z3649,(R (R (R Z7671 u21 21) u85 85) u105 105),Z3649,Z3649⟩⟩,⟨⟨Z992,Z4861,Z992,Z992⟩,⟨(R u48 Z2045 48),(R (R (R Z6465 u21 21) u85 85) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3037,(R Z7283 u74 74),Z3037,Z3037⟩,Z3855⟩⟩,⟨⟨⟨Z183,Z4172,Z183,Z183⟩,⟨(R u32 Z1431 32),(R Z5230 u79 79),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2308,(R (R Z6825 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3256,(R (R Z7425 u21 21) u85 85),Z3256,Z3256⟩⟩,⟨⟨Z389,Z4414,Z389,Z389⟩,⟨(R u32 Z1627 32),Z5658,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2518 113),Z7073,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3464,(R (R Z7595 u83 83) u98 98),Z3464,Z3464⟩⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4628 u103 103),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,⟨Z1886,(R (R (R Z6186 u21 21) u74 74) u85 85),Z1886,Z1886⟩,⟨(R Z2865 u52 52),(R Z7186 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3684,(R Z7697 u89 89),Z3684,Z3684⟩⟩,⟨⟨(R Z1147 u82 82),Z5007,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2136,(R Z6532 u89 89),Z2136,Z2136⟩,⟨Z3081,(R (R Z7313 u82 82) u105 105),Z3081,Z3081⟩,Z3874⟩⟩,⟨⟨⟨(R Z218 u21 21),(R Z4230 u79 79),(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1476,(R (R Z5269 u79 79) u103 103),Z1476,Z1476⟩,⟨(R (R Z2346 u105 105) u110 110),Z6897,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3318,(R Z7451 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z512,(R Z4460 u26 26),Z512,Z512⟩,⟨(R u96 Z1650 96),Z5798,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3528,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3528,Z3528⟩⟩,⟨⟨Z736,Z4686,Z736,Z736⟩,⟨Z1941,(R Z6298 u83 83),Z1941,Z1941⟩,⟨Z2958,(R (R Z7214 u74 74) u82 82),Z2958,Z2958⟩,⟨Z3756,(R Z7733 u98 98),Z3756,Z3756⟩⟩,⟨⟨(R u32 Z1212 32),(R Z5072 u79 79),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2193,(R Z6646 u105 105),Z2193,Z2193⟩,⟨Z3121,(R (R Z7339 u21 21) u85 85),Z3121,Z3121⟩,Z3974⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4282 u103 103),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1533 32),(R Z5432 u26 26),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),(R Z6966 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z568,Z4510,Z568,Z568⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z5974 u82 82),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R Z2755 u50 50),(R Z7129 u98 98),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3613,(R (R Z7652 u21 21) u85 85),Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4741,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1989,(R Z6414 u83 83),Z1989,Z1989⟩,⟨Z2998,(R (R (R Z7237 u21 21) u74 74) u85 85),Z2998,Z2998⟩,⟨Z3821,Z7787,Z3821,Z3821⟩⟩,⟨⟨Z1250,Z5127,Z1250,Z1250⟩,⟨Z2235,Z6740,Z2235,Z2235⟩,⟨Z3163,(R Z7359 u98 98),Z3163,Z3163⟩,(R Z4054 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4134,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1396,Z5178,Z1396,Z1396⟩,⟨(R u112 Z2274 112),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3233,(R (R Z7404 u82 82) u105 105),Z3233,Z3233⟩⟩,⟨⟨Z354,Z4374,Z354,Z354⟩,⟨(R u32 Z1578 32),Z5582,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2476 112),(R Z7048 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3432,(R (R (R (R Z7568 u21 21) u83 83) u85 85) u98 98),Z3432,Z3432⟩⟩,⟨⟨Z633,Z4586,Z633,Z633⟩,⟨(R u116 Z1854 116),(R (R Z6123 u21 21) u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2801,Z7168,Z2801,Z2801⟩,⟨Z3658,(R (R Z7680 u21 21) u85 85),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4912,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u112 Z2067 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3047 u115 115),(R Z7291 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3859⟩⟩,⟨⟨⟨Z187,(R Z4194 u79 79),Z187,Z187⟩,⟨(R u96 Z1445 96),(R Z5252 u79 79),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2314,(R Z6837 u89 89),Z2314,Z2314⟩,⟨Z3261,(R (R Z7430 u21 21) u85 85),Z3261,Z3261⟩⟩,⟨⟨Z400,(R Z4426 u26 26),Z400,Z400⟩,⟨(R u32 Z1633 32),(R Z5727 u103 103),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z7084 u82 82) u89 89),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3489,(R Z7601 u83 83),Z3489,Z3489⟩⟩,⟨⟨Z678,(R Z4642 u103 103),Z678,Z678⟩,⟨Z1893,(R Z6198 u74 74),Z1893,Z1893⟩,⟨Z2870,(R (R Z7192 u74 74) u98 98),Z2870,Z2870⟩,⟨Z3703,(R Z7704 u89 89),Z3703,Z3703⟩⟩,⟨⟨Z1184,(R (R Z5060 u26 26) u79 79),Z1184,Z1184⟩,⟨Z2145,(R Z6566 u98 98),Z2145,Z2145⟩,⟨(R u116 Z3092 116),(R (R Z7322 u83 83) u98 98),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z3878⟩⟩,⟨⟨⟨Z262,(R Z4236 u79 79),Z262,Z262⟩,⟨(R Z1490 u21 21),(R Z5293 u79 79),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2352 48),(R Z6914 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3322,Z7467,Z3322,Z3322⟩⟩,⟨⟨Z531,(R Z4468 u26 26),Z531,Z531⟩,⟨(R u96 Z1654 96),(R Z5833 u103 103),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2687 49),(R (R (R Z7111 u21 21) u85 85) u105 105),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3553,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3553,Z3553⟩⟩,⟨⟨Z740,Z4702,Z740,Z740⟩,⟨Z1948,Z6348,Z1948,Z1948⟩,⟨Z2979,(R (R Z7224 u74 74) u83 83),Z2979,Z2979⟩,⟨Z3761,(R Z7747 u98 98),Z3761,Z3761⟩⟩,⟨⟨(R u32 Z1219 32),(R Z5089 u26 26),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2203,Z6686,Z2203,Z2203⟩,⟨Z3132,(R (R Z7343 u89 89) u98 98),Z3132,Z3132⟩,Z3990⟩⟩,⟨⟨⟨Z300,Z4302,Z300,Z300⟩,⟨(R u96 Z1547 96),Z5478,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2410 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3375,(R (R Z7514 u82 82) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z599,Z4526,Z599,Z599⟩,⟨Z1770,(R Z5990 u98 98),Z1770,Z1770⟩,⟨Z2776,(R Z7138 u105 105),Z2776,Z2776⟩,⟨Z3617,(R (R Z7657 u21 21) u85 85),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4757,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1993,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1993,Z1993⟩,⟨Z3009,(R (R Z7245 u74 74) u89 89),Z3009,Z3009⟩,⟨Z3827,Z7796,Z3827,Z3827⟩⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5139,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2239 u105 105),Z6747,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3176,Z7365,Z3176,Z3176⟩,(R Z4070 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4147,Z159,Z159⟩,⟨(R Z1409 u89 89),Z5186,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z6811 u83 83) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3248,(R (R Z7413 u83 83) u98 98),Z3248,Z3248⟩⟩,⟨⟨Z377,(R Z4390 u103 103),Z377,Z377⟩,⟨(R u32 Z1582 32),(R Z5603 u26 26),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2484 112),(R Z7057 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3439,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3439,Z3439⟩⟩,⟨⟨(R Z640 u9 9),Z4602,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1871,(R Z6142 u105 105),Z1871,Z1871⟩,⟨(R Z2813 u51 51),(R (R Z7177 u74 74) u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3665,(R (R Z7684 u21 21) u85 85),Z3665,Z3665⟩⟩,⟨⟨Z1115,(R (R Z4929 u79 79) u103 103),Z1115,Z1115⟩,⟨(R u112 Z2074 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3052,(R Z7296 u89 89),Z3052,Z3052⟩,Z3863⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z4206 u79 79),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1452 96),(R (R Z5260 u79 79) u103 103),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2335,(R Z6866 u105 105),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7434 u89 89) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z405,(R Z4442 u26 26),Z405,Z405⟩,⟨(R u32 Z1642 32),Z5738,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 Z2670 116),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3496,(R Z7608 u83 83),Z3496,Z3496⟩⟩,⟨⟨Z695,Z4656,Z695,Z695⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6222 u74 74),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u116 Z2879 116),(R Z7199 u74 74),(R u116 Z2879 116),(R u116 Z2879 116)⟩,⟨Z3715,(R Z7709 u89 89),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z5064 u79 79),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2156,Z6600,Z2156,Z2156⟩,⟨Z3105,(R Z7328 u83 83),Z3105,Z3105⟩,Z3882⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4250 u79 79),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5305 u79 79),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,(R (R (R Z7494 u82 82) u83 83) u105 105),Z3326,Z3326⟩⟩,⟨⟨Z542,(R Z4482 u103 103),Z542,Z542⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5879,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,(R (R Z7116 u21 21) u85 85),Z2734,Z2734⟩,⟨Z3560,(R (R (R Z7643 u21 21) u85 85) u98 98),Z3560,Z3560⟩⟩,⟨⟨Z749,Z4714,Z749,Z749⟩,⟨Z1960,(R (R Z6364 u82 82) u98 98),Z1960,Z1960⟩,⟨Z2988,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z2988,Z2988⟩,⟨Z3765,(R Z7761 u98 98),Z3765,Z3765⟩⟩,⟨⟨(R u96 Z1235 96),Z5097,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2212,(R (R Z6719 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3147,(R Z7348 u89 89),Z3147,Z3147⟩,Z4010⟩⟩,⟨⟨⟨Z309,Z4322,Z309,Z309⟩,⟨(R u96 Z1557 96),Z5490,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,(R (R Z7527 u82 82) u98 98),Z3394,Z3394⟩⟩,⟨⟨(R Z613 u74 74),Z4536,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z1812 u103 103) u115 115),Z6022,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨Z2780,(R Z7145 u105 105),Z2780,Z2780⟩,⟨Z3632,(R (R Z7662 u21 21) u85 85),Z3632,Z3632⟩⟩,⟨⟨Z941,(R Z4769 u79 79),Z941,Z941⟩,⟨Z2001,(R (R (R Z6455 u21 21) u85 85) u98 98),Z2001,Z2001⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7262 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3831,Z7811,Z3831,Z3831⟩⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5143,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2243 48),(R Z6766 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3182,(R Z7370 u105 105),Z3182,Z3182⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z4158 u103 103),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1418 32),(R Z5213 u79 79),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2295,(R (R (R Z6819 u21 21) u85 85) u98 98),Z2295,Z2295⟩,⟨Z3252,(R Z7421 u83 83),Z3252,Z3252⟩⟩,⟨⟨Z382,Z4400,Z382,Z382⟩,⟨(R u96 Z1603 96),(R Z5634 u26 26),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7064,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3456,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4614,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,⟨Z1879,Z6162,Z1879,Z1879⟩,⟨(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R Z7181 u74 74) u105 105),(R (R (R Z2836 u103 103) u115 115) u117 117),(R (R (R Z2836 u103 103) u115 115) u117 117)⟩,⟨Z3675,(R (R Z7689 u89 89) u98 98),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4957,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2105 u9 9),(R (R Z6492 u21 21) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3075,(R (R Z7309 u82 82) u89 89),Z3075,Z3075⟩,Z3869⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4218 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1463,(R Z5264 u79 79),Z1463,Z1463⟩,⟨(R (R Z2342 u105 105) u110 110),(R (R Z6889 u21 21) u85 85),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7444 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u26 26),(R Z4450 u26 26),(R (R (R Z480 u2 2) u9 9) u26 26),(R (R (R Z480 u2 2) u9 9) u26 26)⟩,⟨(R u96 Z1646 96),Z5746,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 Z2674 116),(R Z7099 u83 83),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3503,(R (R Z7617 u83 83) u105 105),Z3503,Z3503⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4670,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1930,Z6274,Z1930,Z1930⟩,⟨(R u113 Z2924 113),(R (R Z7207 u74 74) u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3724,(R (R Z7716 u89 89) u105 105),Z3724,Z3724⟩⟩,⟨⟨(R u32 Z1203 32),(R Z5068 u79 79),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),Z6613,(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,⟨Z3114,(R (R Z7334 u21 21) u85 85),Z3114,Z3114⟩,Z3886⟩⟩,⟨⟨⟨Z289,Z4266,Z289,Z289⟩,⟨Z1519,Z5375,Z1519,Z1519⟩,⟨(R u48 Z2402 48),(R Z6954 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3335,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),Z4494,(R (R Z563 u67 67) u79 79),(R (R Z563 u67 67) u79 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5942,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2748,(R Z7120 u89 89),Z2748,Z2748⟩,⟨Z3591,(R (R (R Z7648 u21 21) u85 85) u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4726,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1974 u110 110),(R (R (R Z6402 u21 21) u83 83) u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2994,(R (R (R Z7233 u21 21) u74 74) u85 85),Z2994,Z2994⟩,⟨Z3773,Z7773,Z3773,Z3773⟩⟩,⟨⟨(R u96 Z1242 96),Z5114,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2225,(R Z6735 u83 83),Z2225,Z2225⟩,⟨(R Z3155 u117 117),(R Z7353 u98 98),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4026⟩⟩,⟨⟨⟨Z320,Z4342,Z320,Z320⟩,⟨(R u96 Z1561 96),Z5538,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2458 48),(R Z6989 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3412,(R Z7538 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨Z1819,(R (R Z6054 u21 21) u85 85),Z1819,Z1819⟩,⟨(R Z2784 u117 117),(R Z7153 u105 105),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3639,(R (R Z7666 u21 21) u85 85),Z3639,Z3639⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z4779 u79 79),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u48 Z2035 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3029,(R Z7270 u74 74),Z3029,Z3029⟩,⟨Z3848,(R Z7824 u105 105),Z3848,Z3848⟩⟩,⟨⟨Z1363,Z5147,Z1363,Z1363⟩,⟨(R u48 Z2253 48),Z6770,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3202,Z7392,Z3202,Z3202⟩,Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32339 ok32339)
