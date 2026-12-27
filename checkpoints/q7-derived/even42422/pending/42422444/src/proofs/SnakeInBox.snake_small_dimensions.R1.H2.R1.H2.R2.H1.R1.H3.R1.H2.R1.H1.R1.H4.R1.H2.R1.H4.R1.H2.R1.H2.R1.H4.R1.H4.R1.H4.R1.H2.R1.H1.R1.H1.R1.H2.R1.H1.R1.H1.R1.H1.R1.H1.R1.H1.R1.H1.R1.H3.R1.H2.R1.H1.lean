import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s37078 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342709) (lf 882790193923768346) (lf 90117)) (node (lf 130853696299150) (lf 918817891967811608) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436465169) (lf 981886981804605498) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 9076437670186895654920) (lf 2023543) (lf 2023543))) (node (node (lf 25840603766799) (lf 89620399243288) (lf 1108015258624950308) (lf 25840603766799)) (node (lf 8120639543) (lf 8043537106642709839900) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 1157540562082611208) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 9002704739286475030540) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107210760) (lf 837765199141748782) (lf 130855037943876) (lf 84628054252200188107210760)) (node (lf 8523341871) (lf 963872580610506782) (lf 8523341871) (lf 8523341871)) (node (lf 778273) (lf 945844442769276954) (lf 778273) (lf 778273)) (node (lf 3473689) (lf 1071934784022036494) (lf 3473689) (lf 3473689))) (node (node (lf 270353) (lf 117658683949142) (lf 8781713137456840015942) (lf 270353)) (node (lf 15638077577) (lf 1116987274044571692) (lf 15638077577) (lf 15638077577)) (node (lf 1135037413930401964) (lf 17248993398) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3293509) (lf 882787994900414486) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 8560235090792355086362) (lf 22541666230281)) (node (lf 11879702697) (lf 7822176175558769311768) (lf 11879702697) (lf 11879702697)) (node (lf 1522266157846528083) (lf 1080976069211586636) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 135805928128694) (lf 9002704737087451774984) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 44531361898509) (lf 85770362970140) (lf 108856349179942) (lf 44531361898509)) (node (lf 16711622809) (lf 7600896313666168111132) (lf 16711622809) (lf 16711622809)) (node (lf 1777879) (lf 10805673996) (lf 1777879) (lf 1777879)) (node (lf 1056889) (lf 129751768203276) (lf 1056889) (lf 1056889))) (node (node (lf 50029725442059) (lf 981891933230809140) (lf 137453047332946) (lf 50029725442059)) (node (lf 96718788214909369626001440) (lf 981902372551442462) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 23757406242) (lf 141300532297764) (lf 23757406242) (lf 23757406242)) (node (lf 3490079) (lf 945833992576712718) (lf 3490079) (lf 3490079))) (node (node (lf 30239724216359) (lf 5756068777307456864272) (lf 30239724216359) (lf 30239724216359)) (node (lf 7181295627) (lf 8043708253324154880046) (lf 7181295627) (lf 7181295627)) (node (lf 1080995317913600174) (lf 1157560357318737988) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3162451) (lf 135249997512726) (lf 3162451) (lf 3162451)))) (node (node (node (lf 221195) (lf 734172510832263184) (lf 115454224154660) (lf 221195)) (node (lf 64325255864371) (lf 9297942723055982067736) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544200349672429731908) (lf 1080981566769725526) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641107641) (lf 1125974681820905480) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7674638256168252850316) (lf 136350381572126) (lf 1071965570347876390) (lf 7674638256168252850316)) (node (lf 137451571470490) (lf 9150566931048665137180) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072694811) (lf 9530515470) (lf 67626072694811) (lf 67626072694811)) (node (lf 3350935) (lf 82472901722126) (lf 3350935) (lf 3350935))) (node (node (lf 119859250954395) (lf 927843788759089210) (lf 891820483057057842) (lf 119859250954395)) (node (lf 9445588753034933305504) (lf 819747499614322728) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136355549880488) (lf 141303082745894) (lf 136355549880488) (lf 136355549880488)) (node (lf 3375405) (lf 9002902898769591320590) (lf 3375405) (lf 3375405))) (node (node (lf 89464347826477860678582280) (lf 837748699420672016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100344827939109294114897932) (lf 1116988373556199470) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057856689) (lf 1157554862176436328) (lf 132507057856689) (lf 132507057856689)) (node (lf 3473761) (lf 9076743922658138800150) (lf 3473761) (lf 3473761)))) (node (node (node (lf 95117487743115) (lf 89620398456856) (lf 16778215460) (lf 95117487743115)) (node (lf 65424633258023) (lf 774704900767727644) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907539) (lf 141303082745889) (lf 65427317907539) (lf 65427317907539)) (node (lf 138005018534075) (lf 9002902895471056437256) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 47832447049751) (lf 92369916510248) (lf 1108019656671526950) (lf 47832447049751)) (node (lf 16980091067) (lf 1116985074618007582) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 10805755926) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 9529753614) (lf 3211535) (lf 3211535))) (node (node (lf 34636696870935) (lf 981897981551394894) (lf 1108019656671526962) (lf 34636696870935)) (node (lf 14430101703) (lf 8043618180232095678508) (lf 14430101703) (lf 14430101703)) (node (lf 68727060930605) (lf 14094180434) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 9224480000436622770190) (lf 3359031) (lf 3359031))) (node (node (lf 103365905588364) (lf 9298275985030361579536) (lf 103365905588364) (lf 103365905588364)) (node (lf 6375989263) (lf 1080963974583681078) (lf 6375989263) (lf 6375989263)) (node (lf 68727329169461) (lf 630578717172793352) (lf 68727329169461) (lf 68727329169461)) (node (lf 3342701) (lf 10335076378) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1335435) (lf 3277175) (lf 1062934181702942746) (lf 1335435)) (node (lf 1450033) (lf 981868287690522648) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 1116994970625966138) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 8559964864919107715080) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9961593097067841052682) (lf 783715955829489692) (lf 1126035154961088548) (lf 9961593097067841052682)) (node (lf 3825541145) (lf 7600833263271384809500) (lf 3825541145) (lf 3825541145)) (node (lf 972895731106496662) (lf 1157555955245629448) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609204256956) (lf 1062926485121433612) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 14563877015) (lf 963865988708352046) (lf 115462009143366) (lf 14563877015)) (node (lf 12819292335) (lf 1135009369000722462) (lf 12819292335) (lf 12819292335)) (node (lf 729169) (lf 1157559254988521498) (lf 729169) (lf 729169)) (node (lf 3244315) (lf 9529868302) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1135026963804553306) (lf 9224435013918372233320) (lf 1335331)) (node (lf 1044949476048404616) (lf 7822239238048180518958) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 62129856929839) (lf 108862456250418) (lf 62129856929839) (lf 62129856929839)) (node (lf 3227975) (lf 1062931982679588886) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188972293469052932) (lf 3473789) (lf 8707908122574102265882) (lf 1188972293469052932)) (node (lf 11879686289) (lf 9297915701458217795608) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 8855392031758801862734) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305946681) (lf 74770146426888) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 82208726765350394861289480) (lf 95668450738206) (lf 130849266090022) (lf 82208726765350394861289480)) (node (lf 67624059232307) (lf 9150422815860589019164) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711885013) (lf 891801246301208588) (lf 16711885013) (lf 16711885013)) (node (lf 2105585) (lf 137448349712396) (lf 2105585) (lf 2105585))) (node (node (lf 50031738740763) (lf 837769597188259894) (lf 135255500439656) (lf 50031738740763)) (node (lf 1564833) (lf 119855223881758) (lf 1564833) (lf 1564833)) (node (lf 1990851) (lf 141303619682340) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 1098956382189010958) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 7526956208386795044880) (lf 1384489) (lf 1384489)) (node (lf 1486246157188956170) (lf 927837189206294574) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 62129856946281) (lf 1157552660871446598) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293523) (lf 945838390623223830) (lf 3293523) (lf 3293523)))) (node (node (node (lf 84671925944459) (lf 774708755769425936) (lf 134148203528228) (lf 84671925944459)) (node (lf 64325524299813) (lf 819738703521300504) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564368595) (lf 9298239996915272777818) (lf 14564368595) (lf 14564368595)) (node (lf 9445854496202495295672) (lf 115457848393736) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14295474329) (lf 783718705078321192) (lf 1062964968028782630) (lf 14295474329)) (node (lf 4094124077) (lf 1080949680932519964) (lf 4094124077) (lf 4094124077)) (node (lf 14698561690) (lf 1157533965415399438) (lf 14698561690) (lf 14698561690)) (node (lf 3514795) (lf 8559964868217642598414) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025421) (lf 1080966176089964602) (lf 1107993268392067122) (lf 33537051025421)) (node (lf 1613893) (lf 918826691416653864) (lf 1613893) (lf 1613893)) (node (lf 893035) (lf 141304022384678) (lf 893035) (lf 893035)) (node (lf 3506477) (lf 8781695092272004923406) (lf 3506477) (lf 3506477))) (node (node (lf 101166882300040) (lf 9150341744470226436112) (lf 101166882300040) (lf 101166882300040)) (node (lf 130305886822541) (lf 918833288486420532) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818463007429755056) (lf 1157562558757945448) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3162467) (lf 9224443976037650251798) (lf 3162467) (lf 3162467)))) (node (node (node (lf 112711552835723) (lf 783715955561054232) (lf 135247849472036) (lf 112711552835723)) (node (lf 65424633159703) (lf 837755296490438684) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 141304022384673) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135045111048782010) (lf 9003083039456151584776) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1252047979033067543) (lf 837764099630121004) (lf 13288128562) (lf 1252047979033067543)) (node (lf 12684992669) (lf 94566456066078) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 1157540563022135318) (lf 6376087631) (lf 6376087631)) (node (lf 3440913) (lf 1062927584633061390) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431771) (lf 1135020368882270286) (lf 9076689904751377694788) (lf 52231030431771)) (node (lf 15637995717) (lf 9150503889449974857772) (lf 15637995717) (lf 15637995717)) (node (lf 13429788191944845393964) (lf 15570313320) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3350935) (lf 7305604289999667413014) (lf 3350935) (lf 3350935))) (node (node (lf 129754989961356) (lf 6198808653873847435288) (lf 129754989961356) (lf 129754989961356)) (node (lf 131405666967751) (lf 8855355991966666555450) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675407238955171892) (lf 9076428662987640897544) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3309935) (lf 1044919782924927002) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 7305793443383040573466) (lf 2483101701)) (node (lf 7583703087) (lf 83571339673624) (lf 7583703087) (lf 7583703087)) (node (lf 1712333) (lf 927853681880711244) (lf 1712333) (lf 1712333)) (node (lf 136905775538391) (lf 84671522357256) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95667176464522) (lf 927831143905607708) (lf 14093533222) (lf 95667176464522)) (node (lf 12416639145) (lf 6862972507520915324956) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1157562552315494408) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634747998) (lf 882782497342275596) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14563877001) (lf 1135002774548742190) (lf 134153707094086) (lf 14563877001)) (node (lf 516129) (lf 1135019264605519902) (lf 516129) (lf 516129)) (node (lf 663585) (lf 17247289380) (lf 663585) (lf 663585)) (node (lf 3391773) (lf 127552879132686) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 131954482593904) (lf 9224444023316650246252) (lf 29140078370853)) (node (lf 6107553869) (lf 9297978763947629002798) (lf 6107553869) (lf 6107553869)) (node (lf 69826438324271) (lf 141303619682354) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195211) (lf 10066739222) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11342651529) (lf 3383707) (lf 9003074042152501477402) (lf 11342651529)) (node (lf 16174686353) (lf 6641611576436974796824) (lf 16174686353) (lf 16174686353)) (node (lf 1089988771796639938) (lf 1117005965742243918) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 136905775554793) (lf 1071931485487136776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 79724190736521) (lf 107214866432030) (lf 945863679390810150) (lf 79724190736521)) (node (lf 67623924949019) (lf 8043699236229295472668) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 1098966829160628236) (lf 16711884953) (lf 16711884953)) (node (lf 3219847) (lf 8560181039900245147660) (lf 3219847) (lf 3219847))) (node (node (lf 10404369013426366930954) (lf 981884785264377910) (lf 135255768875116) (lf 10404369013426366930954)) (node (lf 1548449) (lf 136347898544158) (lf 1548449) (lf 1548449)) (node (lf 66528037642281) (lf 1056806) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 8560172033800502018062) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663433) (lf 6862891436130552741904) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315529805) (lf 8855419035764380090414) (lf 7315529805) (lf 7315529805)) (node (lf 111225898279995991999184944) (lf 1157555959406379078) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539285) (lf 7305793441184017317910) (lf 3539285) (lf 3539285)))) (node (node (node (lf 24740957921293) (lf 837759150552727568) (lf 13153894436) (lf 24740957921293)) (node (lf 16443187381) (lf 963853891597418520) (lf 16443187381) (lf 16443187381)) (node (lf 14564368581) (lf 1135026961321525338) (lf 14564368581) (lf 14564368581)) (node (lf 69827377979451) (lf 134149546344456) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14228357272) (lf 918826693899681832) (lf 1071984262045827110) (lf 14228357272)) (node (lf 4094074909) (lf 783718697226534942) (lf 4094074909) (lf 4094074909)) (node (lf 137453652033690) (lf 1157555955648282638) (lf 137453652033690) (lf 137453652033690)) (node (lf 3211529) (lf 9076473702282449567758) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020239958042) (lf 981896879892283468) (lf 1098987168514752562) (lf 10478164998020239958042)) (node (lf 1459212463857246212) (lf 1134999473530830888) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16040960235) (lf 13153894433) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 8781713106670514438158) (lf 3162419) (lf 3162419))) (node (node (lf 1044936280432255112) (lf 774698309201002512) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 129756131000460) (lf 8043618185729653817398) (lf 129756131000460) (lf 129756131000460)) (node (lf 16846348531) (lf 1157562559026380908) (lf 16846348531) (lf 16846348531)) (node (lf 3309923) (lf 10335059994) (lf 3309923) (lf 3309923)))) (node (node (node (lf 112711552966797) (lf 837759151089598488) (lf 1107993268392067108) (lf 112711552966797)) (node (lf 104465954168982) (lf 963856087935860764) (lf 104465954168982) (lf 104465954168982)) (node (lf 103367511432038939215052822) (lf 141296371269640) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 8707502790911056789516) (lf 2072701) (lf 2072701))) (node (node (lf 14362542231) (lf 927848737165393964) (lf 15972810802) (lf 14362542231)) (node (lf 4228341815) (lf 981883680853491742) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 1125988427595989014) (lf 8523604055) (lf 8523604055)) (node (lf 3162391) (lf 1125977980355772430) (lf 3162391) (lf 3162391))) (node (node (lf 86441664234464075638292494) (lf 981901277938794580) (lf 9076861041537218084932) (lf 86441664234464075638292494)) (node (lf 15638143175) (lf 927836089694666796) (lf 15638143175) (lf 15638143175)) (node (lf 130307900154029) (lf 17248911468) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473729) (lf 9224065673668950442006) (lf 3473729) (lf 3473729))) (node (node (lf 34637770711055) (lf 8043483061248158040088) (lf 34637770711055) (lf 34637770711055)) (node (lf 130855844044998) (lf 8855364999165921312826) (lf 130855844044998) (lf 130855844044998)) (node (lf 139104933028021) (lf 78074452492296) (lf 139104933028021) (lf 139104933028021)) (node (lf 3457393) (lf 108861986488346) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 4630814725) (lf 3219847) (lf 9224254827052323602458) (lf 4630814725)) (node (lf 3288670225) (lf 6715371531134182948888) (lf 3288670225) (lf 3288670225)) (node (lf 1712273) (lf 9298140910026889052236) (lf 1712273) (lf 1712273)) (node (lf 136356019716310) (lf 7748326140072920563720) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 113261375774858) (lf 981891931620196380) (lf 16375513126) (lf 113261375774858)) (node (lf 12416622745) (lf 6863008536317934354460) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 88520081571852) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711701987074490430) (lf 107761535320076) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 17044376608779) (lf 918833290969448500) (lf 129756465823826) (lf 17044376608779)) (node (lf 1056829) (lf 1135020364117164062) (lf 1056829) (lf 1056829)) (node (lf 1777825) (lf 2105380) (lf 1777825) (lf 1777825)) (node (lf 3522845) (lf 135249460641806) (lf 3522845) (lf 3522845))) (node (node (lf 10773132750418941878306) (lf 136350381621368) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 6107537419) (lf 9297996778346138517550) (lf 6107537419) (lf 6107537419)) (node (lf 13503584176538449985582) (lf 945863684692525124) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342667) (lf 127553416003606) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1812045835) (lf 3506559) (lf 311332) (lf 1812045835)) (node (lf 1378133375302656034) (lf 7822203197156533583896) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 48933972369477) (lf 1135023662786642004) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775456441) (lf 882780298319020040) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 97316510998665) (lf 117658683621406) (lf 1098986069003108390) (lf 97316510998665)) (node (lf 104466222637210) (lf 8043708243428550230044) (lf 104466222637210) (lf 104466222637210)) (node (lf 6376087635) (lf 78073982910478) (lf 6376087635) (lf 6376087635)) (node (lf 3285391) (lf 8781695091172493295628) (lf 3285391) (lf 3285391))) (node (node (lf 120409073885339) (lf 100064014286883) (lf 137454926381166) (lf 120409073885339)) (node (lf 2105529) (lf 8043564134837543878696) (lf 2105529) (lf 2105529)) (node (lf 16712081641) (lf 141301337702438) (lf 16712081641) (lf 16712081641)) (node (lf 3309863) (lf 9224254820455253835790) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241161) (lf 702640715162943504) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628109) (lf 9150666020136072118318) (lf 7315628109) (lf 7315628109)) (node (lf 132507192107241) (lf 1157555960211685458) (lf 132507192107241) (lf 132507192107241)) (node (lf 3318163) (lf 9224254824853300346902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000833945388945089052676) (lf 981891930814890000) (lf 15838576676) (lf 81000833945388945089052676)) (node (lf 31339772796967) (lf 9298275989428408090648) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1135043453995942008) (lf 1761367) (lf 1761367)) (node (lf 13946306041455445884986) (lf 1044909887320375304) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1237015) (lf 981891932425502760) (lf 1108015258624950310) (lf 1237015)) (node (lf 8389107741) (lf 918826688060915742) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 1157560353694859278) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 8559982882616152113166) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 112161125810252) (lf 1126027458379579442) (lf 103914386186381)) (node (lf 179226167328839) (lf 9297942734051098345516) (lf 179226167328839) (lf 179226167328839)) (node (lf 68726792478797) (lf 13288128545) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309875) (lf 9076870019049658892302) (lf 3309875) (lf 3309875))) (node (node (lf 11068532865974057410572) (lf 7896125277042280857616) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6375989319) (lf 8855392018564662329398) (lf 6375989319) (lf 6375989319)) (node (lf 2007157) (lf 1157562559563251828) (lf 2007157) (lf 2007157)) (node (lf 3309929) (lf 945840589646364698) (lf 3309929) (lf 3309929)))) (node (node (node (lf 918828892453707914) (lf 963859940656201752) (lf 1108000964973576228) (lf 918828892453707914)) (node (lf 135252682399894) (lf 1134992876326076444) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804250415303) (lf 10805641224) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419804) (lf 693631310979350540) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1253401) (lf 1116987276527599660) (lf 108864805060676) (lf 1253401)) (node (lf 4228309039) (lf 100064014286878) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 10335821850) (lf 8523603999) (lf 8523603999)) (node (lf 3326231) (lf 891790796242862094) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 116559172321364) (lf 9076743949046417866822) (lf 1318945)) (node (lf 14027366537) (lf 9298140892434703007788) (lf 14027366537) (lf 14027366537)) (node (lf 139104127393965) (lf 16375513121) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178821) (lf 1071939182068531222) (lf 3178821) (lf 3178821))) (node (node (lf 131403519221903) (lf 783709901133430808) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855776862350) (lf 963872583295090746) (lf 130855776862350) (lf 130855776862350)) (node (lf 1135043461982863540) (lf 8559928836122088685576) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3178869) (lf 130852219371546) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 286725) (lf 3162487) (lf 891797393312727066) (lf 286725)) (node (lf 1071961176731410574) (lf 927825091356770328) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965261) (lf 9298239979323086733370) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511255) (lf 675614713312362504) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 43432789811215) (lf 89620666892316) (lf 1126029657402867748) (lf 43432789811215)) (node (lf 3825639465) (lf 756690507761254428) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 1044909887320236040) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245805) (lf 76968364376076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330573028833030774792) (lf 918829992434565166) (lf 134153572876356) (lf 10330573028833030774792)) (node (lf 8523341855) (lf 981886979388424222) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 1157540563290570778) (lf 761945) (lf 761945)) (node (lf 3490073) (lf 1098956382188912654) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 1080983768276009050) (lf 9076897071433748742214) (lf 1319069)) (node (lf 15638143113) (lf 1135001672554086444) (lf 15638143113) (lf 15638143113)) (node (lf 1135039063399170220) (lf 16778215457) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3342661) (lf 891795194289373206) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061028098951421956) (lf 3391869) (lf 8707809043382299934746) (lf 9740061028098951421956)) (node (lf 11879702673) (lf 7895963151853741735960) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 9298276018015710412876) (lf 185823237144659) (lf 185823237144659)) (node (lf 2039929) (lf 9224065665972369047560) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854089) (lf 89620667678748) (lf 115454224252966) (lf 26939175854089)) (node (lf 9150418326558640242840) (lf 7822257242551085383708) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885015) (lf 17248124940) (lf 16711885015) (lf 16711885015)) (node (lf 1056881) (lf 130851279847436) (lf 1056881) (lf 1056881))) (node (node (lf 50031738724379) (lf 1080962877555081268) (lf 129757942218856) (lf 50031738724379)) (node (lf 1564861) (lf 1080983764853276702) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 127554154201124) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 1044913185855258638) (lf 3522847) (lf 3522847))) (node (node (lf 1324083581899038754) (lf 684626310210977808) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 7181393931) (lf 8855364992568851546158) (lf 7181393931) (lf 7181393931)) (node (lf 131957436039342) (lf 1126007669787672644) (lf 131957436039342) (lf 131957436039342)) (node (lf 3195219) (lf 137449020801046) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9597722763) (lf 878287698908119056) (lf 127550328455204) (lf 9597722763)) (node (lf 33538661834789) (lf 7600878297068635340824) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230546) (lf 1117010363788755030) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302812360920) (lf 9127215112) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7674638256168252850312) (lf 138549404860446) (lf 1098987168514752550) (lf 7674638256168252850312)) (node (lf 137451705688218) (lf 9298140883638609985564) (lf 137451705688218) (lf 137451705688218)) (node (lf 8255135771) (lf 17248141326) (lf 8255135771) (lf 8255135771)) (node (lf 3416479) (lf 675618012786769934) (lf 3416479) (lf 3416479))) (node (node (lf 981886983818403978) (lf 963872585778118714) (lf 945863679390810162) (lf 981886983818403978)) (node (lf 1614019) (lf 8043618178033072422952) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 141303216980006) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 9076689875064563744782) (lf 3391789) (lf 3391789))) (node (node (lf 89464347826477860678565896) (lf 918813493921300496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130306155323589) (lf 1135002772065714222) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057660081) (lf 1157559260223012968) (lf 132507057660081) (lf 132507057660081)) (node (lf 3490145) (lf 9076843001849941131286) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112709673787531) (lf 107212584501272) (lf 107756703334436) (lf 112709673787531)) (node (lf 65424633258007) (lf 783712100156686364) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641470487) (lf 141303619682337) (lf 52232641470487) (lf 52232641470487)) (node (lf 138004481663163) (lf 8781695088973470040072) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1252030385236410391) (lf 783720904101576748) (lf 1126034055449444390) (lf 1252030385236410391)) (node (lf 12685058221) (lf 837764092583575582) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 17248206870) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 78068681310222) (lf 3244303) (lf 3244303))) (node (node (lf 52228882915351) (lf 1080977167783411747) (lf 1126034055449444402) (lf 52228882915351)) (node (lf 117661570228418) (lf 7600977387255553949740) (lf 117661570228418) (lf 117661570228418)) (node (lf 62129722466349) (lf 17248698450) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359035) (lf 693636808403271702) (lf 3359035) (lf 3359035))) (node (node (lf 129754989985965) (lf 1116971880881782800) (lf 129754989985965) (lf 129754989985965)) (node (lf 7449731087) (lf 1116992771602710582) (lf 7449731087) (lf 7449731087)) (node (lf 1675407239156768852) (lf 76974940848136) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3211631) (lf 84665751093274) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1597579) (lf 3309943) (lf 1071941381091901466) (lf 1597579)) (node (lf 3288719405) (lf 1080947480969068568) (lf 3288719405) (lf 3288719405)) (node (lf 1712335) (lf 1135009369135480890) (lf 1712335) (lf 1712335)) (node (lf 1684415537923153974) (lf 9076473698983914684424) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 9961593105863934074890) (lf 837759151358033948) (lf 409638) (lf 9961593105863934074890)) (node (lf 8120639529) (lf 8043555121041219354652) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068054) (lf 1157559253780561928) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69827243729007) (lf 1071933684510392332) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 101715094462601) (lf 981880387217866798) (lf 127556637229126) (lf 101715094462601)) (node (lf 516157) (lf 102263037575198) (lf 516157) (lf 516157)) (node (lf 1056857) (lf 1157562553523453978) (lf 1056857) (lf 1056857)) (node (lf 3277083) (lf 107761669537806) (lf 3277083) (lf 3277083))) (node (node (lf 303139) (lf 119857707204698) (lf 9003083092232709718120) (lf 303139)) (node (lf 1044953874094915720) (lf 7896026214343152943150) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 69826572574799) (lf 141301337702450) (lf 69826572574799) (lf 69826572574799)) (node (lf 3260743) (lf 1071939182068547606) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188972293469110281) (lf 3506557) (lf 9003056027753991962650) (lf 1188972293469110281)) (node (lf 16174686381) (lf 756688308737998872) (lf 16174686381) (lf 16174686381)) (node (lf 133605092925651) (lf 8855419053356566134862) (lf 133605092925651) (lf 133605092925651)) (node (lf 113643749955258445950812216) (lf 882780298319003656) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849072140) (lf 98966985670686) (lf 135247849472038) (lf 82209907429036952849072140)) (node (lf 67624059232283) (lf 9297996768450533867548) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 945844441829752844) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 882782497342373900) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707979) (lf 927841589735833654) (lf 137454523727976) (lf 50031738707979)) (node (lf 2105535) (lf 1117024657037197342) (lf 2105535) (lf 2105535)) (node (lf 1990819) (lf 137447611514916) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1107963581577969678) (lf 3260709) (lf 3260709))) (node (node (lf 26940786663461) (lf 7822104113566684741648) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486246157188972554) (lf 954858786970566702) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 62129722695761) (lf 1062958374515998790) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342675) (lf 1071939182068645910) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1155085) (lf 783715955024183312) (lf 135247849373732) (lf 1155085)) (node (lf 11363464596172608782372) (lf 8043618169236979400728) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 134704470319301) (lf 1080983765792981082) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056315) (lf 127552476479496) (lf 2056315) (lf 2056315))) (node (node (lf 14295670937) (lf 810740302842593320) (lf 1108000964973576230) (lf 14295670937)) (node (lf 4094124061) (lf 1116978477951549468) (lf 4094124061) (lf 4094124061)) (node (lf 137453652033690) (lf 1157552657113350158) (lf 137453652033690) (lf 137453652033690)) (node (lf 3547567) (lf 8707538820807587446798) (lf 3547567) (lf 3547567))) (node (node (lf 51129237069837) (lf 1116994973108994106) (lf 1126007667169984562) (lf 51129237069837)) (node (lf 46734412128261) (lf 9298140890235679752232) (lf 46734412128261) (lf 46734412128261)) (node (lf 8255299691) (lf 409633) (lf 8255299691) (lf 8255299691)) (node (lf 3359023) (lf 9003056021156922195982) (lf 3359023) (lf 3359023))) (node (node (lf 127555698294953) (lf 7527046280379342618640) (lf 127555698294953) (lf 127555698294953)) (node (lf 129756332400836) (lf 1080962875072053300) (lf 129756332400836) (lf 129756332400836)) (node (lf 16577896691) (lf 1157559260491448428) (lf 16577896691) (lf 16577896691)) (node (lf 3195235) (lf 9076897045045469675542) (lf 3195235) (lf 3195235)))) (node (node (node (lf 95118293082253) (lf 878297595049787416) (lf 137447141163044) (lf 95118293082253)) (node (lf 93696104730989123407855638) (lf 918820090991067164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907479) (lf 137449759055994) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135045110511911098) (lf 9224470989938833129480) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1252047979033116695) (lf 918828892922937388) (lf 14093533234) (lf 1252047979033116695)) (node (lf 16980091053) (lf 837765192095219742) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 1157554856673509398) (lf 8523604059) (lf 8523604059)) (node (lf 3457297) (lf 1071934784022020110) (lf 3457297) (lf 3457297))) (node (node (lf 34636696838159) (lf 113258154016803) (lf 9076743947946906239044) (lf 34636696838159)) (node (lf 13356277897) (lf 9298077842039919706156) (lf 13356277897) (lf 13356277897)) (node (lf 132507057873101) (lf 17248878696) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375425) (lf 8559982887014198624278) (lf 3375425) (lf 3375425))) (node (node (lf 1062952877965025420) (lf 6346382606463792283672) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912858267791) (lf 9298077849736501100602) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664576181) (lf 5534662808028219293704) (lf 139104664576181) (lf 139104664576181)) (node (lf 3375473) (lf 1125984577425555482) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 4630585349) (lf 3506553) (lf 8560172040397571784730) (lf 4630585349)) (node (lf 3288703017) (lf 6346436649659320827928) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 954875279644983372) (lf 16174948557) (lf 16174948557)) (node (lf 136905775538359) (lf 693629112761401352) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 113259362508938) (lf 927848736091652124) (lf 15570108454) (lf 113259362508938)) (node (lf 12416639129) (lf 8043564128240474112028) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 725157614727577612) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634747966) (lf 1062926485121449996) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 119309428007049) (lf 95668451393582) (lf 135253218738246) (lf 119309428007049)) (node (lf 499769) (lf 112158642372638) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 294945) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440925) (lf 129751902421006) (lf 3440925) (lf 3440925))) (node (node (lf 24741763391493) (lf 1135043453861691427) (lf 9224471044914414518380) (lf 24741763391493)) (node (lf 7181295693) (lf 819750798149206062) (lf 7181295693) (lf 7181295693)) (node (lf 61030076637231) (lf 141303753916466) (lf 61030076637231) (lf 61030076637231)) (node (lf 3244363) (lf 107762206408726) (lf 3244363) (lf 3244363)))) (node (node (node (lf 92369178460297) (lf 3408255) (lf 9224434971037418749978) (lf 92369178460297)) (node (lf 8855234388183685070992) (lf 6715398552731947221016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1089990970819895490) (lf 1135020364251758670) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905775554777) (lf 1125974681820889096) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 114908697059469) (lf 112161125400606) (lf 1044942872669356070) (lf 114908697059469)) (node (lf 11585104751533025091610) (lf 8855355975473992138780) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1794139) (lf 1157559254048997388) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 8707754992490189996044) (lf 3227907) (lf 3227907))) (node (node (lf 10404369013426501148682) (lf 1080963977066709046) (lf 137454792163436) (lf 10404369013426501148682)) (node (lf 2105533) (lf 138546921832478) (lf 2105533) (lf 2105533)) (node (lf 1621361844068098088) (lf 2105382) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3211559) (lf 8707745986390446866446) (lf 3211559) (lf 3211559))) (node (node (lf 57727649128487) (lf 7600761199080276983824) (lf 57727649128487) (lf 57727649128487)) (node (lf 6241755205) (lf 9150566940944269787182) (lf 6241755205) (lf 6241755205)) (node (lf 111225898279995991998988336) (lf 1157559257941311558) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3359063) (lf 8560172038198548529174) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42333143965709) (lf 918823943845543952) (lf 13288128548) (lf 42333143965709)) (node (lf 16443220149) (lf 981868290106933272) (lf 16443220149) (lf 16443220149)) (node (lf 16443449557) (lf 9298276037806919712880) (lf 16443449557) (lf 16443449557)) (node (lf 68727731871803) (lf 135249057988616) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 116560313417880) (lf 927833893154439208) (lf 1099005860212703270) (lf 116560313417880)) (node (lf 8389107765) (lf 810740295393411102) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 1098956383061966862) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 9224047654872394416142) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280076) (lf 981896882039767116) (lf 1107994367903711282) (lf 85837127663781805736280076)) (node (lf 14295867589) (lf 7527055302971760164908) (lf 14295867589) (lf 14295867589)) (node (lf 16846266603) (lf 13154656324) (lf 16846266603) (lf 16846266603)) (node (lf 3195187) (lf 9003074035555431710734) (lf 3195187) (lf 3195187))) (node (node (lf 1044936280432255112) (lf 819734305474789392) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1062963875027648652) (lf 837769594705231926) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577880275) (lf 1157559260625666158) (lf 16577880275) (lf 16577880275)) (node (lf 3342691) (lf 84665751076890) (lf 3342691) (lf 3342691)))) (node (node (node (lf 774704907479523466) (lf 878304192119652376) (lf 1126007667169984548) (lf 774704907479523466)) (node (lf 135252682408119) (lf 981870486713778204) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311441748167) (lf 74769341095944) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732084845) (lf 8781289767206029213708) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 117659959230615) (lf 963864889196724268) (lf 16375513138) (lf 117659959230615)) (node (lf 4228341807) (lf 837769590141796382) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 1157562553255018518) (lf 6376054815) (lf 6376054815)) (node (lf 3211543) (lf 9529769998) (lf 3211543) (lf 3211543))) (node (node (lf 86441664369572614550798358) (lf 981901280086278228) (lf 9224434994127162933316) (lf 86441664369572614550798358)) (node (lf 14564253833) (lf 954857687458938924) (lf 14564253833) (lf 14564253833)) (node (lf 139104396091597) (lf 15972810785) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506497) (lf 10066624534) (lf 3506497) (lf 3506497))) (node (node (lf 61027123585063) (lf 702645113209454616) (lf 61027123585063) (lf 61027123585063)) (node (lf 114363102445710) (lf 8043735281518988918842) (lf 114363102445710) (lf 114363102445710)) (node (lf 136905641074869) (lf 639585917232857096) (lf 136905641074869) (lf 136905641074869)) (node (lf 3482023) (lf 115459056353306) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1122313) (lf 3244411) (lf 8560181047596826542106) (lf 1122313)) (node (lf 7583703081) (lf 6862945483724127797272) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 981896877409255500) (lf 16174948497) (lf 16174948497)) (node (lf 136356019716278) (lf 8559982879317617229832) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 1187857) (lf 1116982328255512604) (lf 16509747238) (lf 1187857)) (node (lf 16711622837) (lf 8043600157037493141532) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 141296639705100) (lf 5973385241) (lf 5973385241)) (node (lf 2105473) (lf 108861046964236) (lf 2105473) (lf 2105473))) (node (node (lf 32437673631771) (lf 927840490224205876) (lf 130855977467986) (lf 32437673631771)) (node (lf 466993) (lf 113258154016798) (lf 466993) (lf 466993)) (node (lf 2105553) (lf 17247387684) (lf 2105553) (lf 2105553)) (node (lf 3359007) (lf 137448483930126) (lf 3359007) (lf 3359007))) (node (node (lf 10773096719422698307588) (lf 136352529105016) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7181279243) (lf 837765196658720814) (lf 7181279243) (lf 7181279243)) (node (lf 132507191861423) (lf 1157554859760517188) (lf 132507191861423) (lf 132507191861423)) (node (lf 3391821) (lf 129752439291926) (lf 3391821) (lf 3391821)))) (node (node (node (lf 106507) (lf 3539327) (lf 3355754532) (lf 106507)) (node (lf 1378133375436873762) (lf 7895990173451506008088) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 64327403610195) (lf 9298140915524447191126) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775325369) (lf 1071931485487153160) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 114908697043081) (lf 119857706909726) (lf 1107993268392067110) (lf 114908697043081)) (node (lf 137451705696443) (lf 8043735265026314502172) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087579) (lf 141296773939214) (lf 6376087579) (lf 6376087579)) (node (lf 3293443) (lf 5682272792713718054926) (lf 3293443) (lf 3293443))) (node (node (lf 120409073868939) (lf 100066497904694) (lf 135256305746036) (lf 120409073868939)) (node (lf 1450145) (lf 9150368779262130241576) (lf 1450145) (lf 1450145)) (node (lf 136905372803241) (lf 127550328455201) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326247) (lf 7748524301755060109326) (lf 3326247) (lf 3326247))) (node (node (lf 57727649128485) (lf 756683904920043536) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315496973) (lf 9298239972726016966702) (lf 7315496973) (lf 7315496973)) (node (lf 132507192107217) (lf 1157560358258262098) (lf 132507192107217) (lf 132507192107217)) (node (lf 3375457) (lf 7748524306153106620438) (lf 3375457) (lf 3375457)))) (node (node (node (lf 81000834017446539126980612) (lf 1080953530431176720) (lf 15972810788) (lf 81000834017446539126980612)) (node (lf 65424767508519) (lf 1116976278928293912) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106587207) (lf 88520082333708) (lf 48934106587207) (lf 48934106587207)) (node (lf 13946297033705294348346) (lf 1071931485487251464) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 30238650343447) (lf 1080956280485314600) (lf 1126029657402867750) (lf 30238650343447)) (node (lf 12685107381) (lf 927833887449874462) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 1157562552718147598) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 8707556835206096961550) (lf 3244301) (lf 3244301))) (node (node (lf 12684861581) (lf 112163273293900) (lf 1108015258624950322) (lf 12684861581)) (node (lf 21878128711) (lf 783720901618548780) (lf 21878128711) (lf 21878128711)) (node (lf 68726792478765) (lf 13288611910) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326259) (lf 9224443971639603740686) (lf 3326259) (lf 3326259))) (node (node (lf 90673421238059478307602444) (lf 918813497277120528) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449731143) (lf 954863185017077814) (lf 7449731143) (lf 7449731143)) (node (lf 68727597867093) (lf 1126035157578367094) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342697) (lf 1044919782924910618) (lf 3342697) (lf 3342697)))) (node (node (node (lf 918828892453732493) (lf 981874339165716504) (lf 1126015363751493668) (lf 918828892453732493)) (node (lf 1515577) (lf 85770362929180) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 9127862280) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419772) (lf 84671790792716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48929945346057) (lf 94568939765804) (lf 115461874925636) (lf 48929945346057)) (node (lf 4228309023) (lf 918836583665713182) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 17248239642) (lf 778333) (lf 778333)) (node (lf 3375385) (lf 945833992576614414) (lf 3375385) (lf 3375385))) (node (node (lf 270367) (lf 1080981569252753494) (lf 8707908146763358076998) (lf 270367)) (node (lf 15638143173) (lf 9150666019036560490540) (lf 15638143173) (lf 15638143173)) (node (lf 1135039063399416012) (lf 16375619700) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3195205) (lf 1107967979624366102) (lf 3195205) (lf 3195205))) (node (node (lf 131404458745999) (lf 810731499300306968) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 8855419042361449857082) (lf 1712209) (lf 1712209)) (node (lf 1117027414004367540) (lf 8707502788712033533960) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3195253) (lf 134150754304026) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 286731) (lf 3211639) (lf 945840589646479386) (lf 286731)) (node (lf 1071961176731410574) (lf 954846689523646488) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448785) (lf 1080966173606936634) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511223) (lf 675614713446580232) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43433863553039) (lf 107212852936732) (lf 1108016358136594468) (lf 43433863553039)) (node (lf 3825639449) (lf 6862963500321660567580) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 1157552656710696968) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606975676) (lf 9395535884) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268893321) (lf 927837191689322542) (lf 135253084520516) (lf 10268893321)) (node (lf 12819325111) (lf 1080966172666970142) (lf 12819325111) (lf 12819325111)) (node (lf 761937) (lf 1157554856941944858) (lf 761937) (lf 761937)) (node (lf 3522841) (lf 1107963581577871374) (lf 3522841) (lf 3522841))) (node (node (lf 1319065) (lf 1080983770423492698) (lf 9224471024023693590598) (lf 1319065)) (node (lf 1044953874766020804) (lf 7600869301964008489006) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1957999) (lf 17249026170) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 945838390623125526) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188963496839159812) (lf 3416479) (lf 9002956948562189631514) (lf 1188963496839159812)) (node (lf 16174686383) (lf 8043537104443686584344) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 1117004866230616140) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440393833) (lf 74769341120520) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44531361898505) (lf 92369915805726) (lf 127550328553510) (lf 44531361898505)) (node (lf 1531963) (lf 8043618171436002656284) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 882794047046451212) (lf 14564384921) (lf 14564384921)) (node (lf 2105597) (lf 134149814779916) (lf 2105597) (lf 2105597))) (node (node (lf 32437673615371) (lf 1116991674574110772) (lf 130857453863016) (lf 32437673615371)) (node (lf 1564857) (lf 1117012562409111582) (lf 1564857) (lf 1564857)) (node (lf 1925315) (lf 141302814277668) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 1062927584633176078) (lf 3178789) (lf 3178789))) (node (node (lf 1324087979945549858) (lf 6198790635077291409424) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1486237360290627594) (lf 9150512897748741242926) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 131407344681134) (lf 1157562556342026308) (lf 131407344681134) (lf 131407344681134)) (node (lf 3227987) (lf 882787994900512790) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10403029131) (lf 89619861585936) (lf 129749620146212) (lf 10403029131)) (node (lf 64325524299827) (lf 7896026202248525037592) (lf 64325524299827) (lf 64325524299827)) (node (lf 12544308438262711230532) (lf 1135024762298269782) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302812229816) (lf 107761266884616) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7674638256168252833928) (lf 10939777054) (lf 1107994367903711270) (lf 7674638256168252833928)) (node (lf 1548349) (lf 981870489130188828) (lf 1548349) (lf 1548349)) (node (lf 138003407855771) (lf 78073983025166) (lf 138003407855771) (lf 138003407855771)) (node (lf 3449251) (lf 7231799294908138962958) (lf 3449251) (lf 3449251))) (node (node (lf 119859250946186) (lf 981886984287633466) (lf 1044942872669356082) (lf 119859250946186)) (node (lf 1630403) (lf 9297996775047603634216) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 141303619682342) (lf 7449976939) (lf 7449976939)) (node (lf 3440941) (lf 9076743918260092289038) (lf 3440941) (lf 3440941))) (node (node (lf 128104984289417) (lf 981863889644011536) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724033677) (lf 819754096684089396) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107209818288) (lf 1157560359734657128) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3514795) (lf 9224416954439885979670) (lf 3514795) (lf 3514795)))) (node (node (node (lf 95118293049483) (lf 756694357796782104) (lf 127550328553508) (lf 95118293049483)) (node (lf 65425170161703) (lf 810733698323562524) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426781003847) (lf 134151224172660) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135045111048913114) (lf 9003056017858387312648) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 1252047977422454807) (lf 810742501865848876) (lf 1126035154961088550) (lf 1252047977422454807)) (node (lf 12685058205) (lf 918828887084204062) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 141297310908438) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 882783596853886990) (lf 3375377) (lf 3375377))) (node (node (lf 34636696870927) (lf 1080977171206242382) (lf 1126035154961088562) (lf 34636696870927)) (node (lf 14027382981) (lf 8043699245025388494892) (lf 14027382981) (lf 14027382981)) (node (lf 68726792233005) (lf 15570108449) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473723) (lf 84672461881366) (lf 3473723) (lf 3473723))) (node (node (lf 129754184654988) (lf 1134986279391297552) (lf 129754184654988) (lf 129754184654988)) (node (lf 61028197523471) (lf 1135007170112225334) (lf 61028197523471) (lf 61028197523471)) (node (lf 1675407239156768820) (lf 7231754255613330292744) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3244399) (lf 891797393312628762) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 13020446858) (lf 3408249) (lf 1098962979258777626) (lf 13020446858)) (node (lf 3288719401) (lf 1116976278524903448) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 8855365009061525962828) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 9224047651573859532808) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 9961593105864873598986) (lf 878304192388087836) (lf 13153894438) (lf 9961593105864873598986)) (node (lf 8120639513) (lf 9297933718055750565916) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270018969750) (lf 1157560353292206088) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 69827243663423) (lf 1098955282677268492) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 119307280507017) (lf 1080959579020197934) (lf 129755660517446) (lf 119307280507017)) (node (lf 516153) (lf 981896874993221662) (lf 516153) (lf 516153)) (node (lf 729121) (lf 2550431777) (lf 729121) (lf 729121)) (node (lf 3293467) (lf 108861181181966) (lf 3293467) (lf 3293467))) (node (node (lf 319523) (lf 1117024659922944112) (lf 9224471042715391262824) (lf 319523)) (node (lf 1044953874766020744) (lf 8855256906177794457646) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 69826572574767) (lf 141302814277682) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293511) (lf 1107967979624382486) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10268844169) (lf 3539325) (lf 9224416956638909235226) (lf 10268844169)) (node (lf 11879653521) (lf 7527046284777389129752) (lf 11879653521) (lf 11879653521)) (node (lf 133605361377491) (lf 9150666037728258162766) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 891787497707962376) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907429036952849072136) (lf 100066497314846) (lf 137447141163046) (lf 82209907429036952849072136)) (node (lf 34638576115739) (lf 837755301054070812) (lf 34638576115739) (lf 34638576115739)) (node (lf 2040025) (lf 1157540562351046668) (lf 2040025) (lf 2040025)) (node (lf 3187075) (lf 8707745985290935238668) (lf 3187075) (lf 3187075))) (node (node (lf 10404224882845128286218) (lf 963870386754863158) (lf 130857722298476) (lf 10404224882845128286218)) (node (lf 1548473) (lf 131949851967518) (lf 1548473) (lf 1548473)) (node (lf 133056612024482) (lf 311329) (lf 133056612024482) (lf 133056612024482)) (node (lf 3309861) (lf 1125977980355887118) (lf 3309861) (lf 3309861))) (node (node (lf 22542605918217) (lf 684626316653428752) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 9150548926545760272430) (lf 1679437) (lf 1679437)) (node (lf 62129722695729) (lf 1157554859894734918) (lf 62129722695729) (lf 62129722695729)) (node (lf 3391829) (lf 1107967979624480790) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217674763) (lf 810737552788455440) (lf 137447141064740) (lf 42334217674763)) (node (lf 11363716799950966136882) (lf 918817895323631640) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14295916741) (lf 9298276025712291807322) (lf 14295916741) (lf 14295916741)) (node (lf 69827377979499) (lf 129751499767816) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 14295670941) (lf 819747502097350696) (lf 1126015363751493670) (lf 14295670941)) (node (lf 8389107771) (lf 1134992876461064220) (lf 8389107771) (lf 8389107771)) (node (lf 16779010202) (lf 1157554856136638478) (lf 16779010202) (lf 16779010202)) (node (lf 3383707) (lf 8781325797102559870990) (lf 3383707) (lf 3383707))) (node (node (lf 10478020867438799962124) (lf 102265521160250) (lf 945864778902454322) (lf 10478020867438799962124)) (node (lf 178125984538628) (lf 981877086199955496) (lf 178125984538628) (lf 178125984538628)) (node (lf 909419) (lf 1318962) (lf 909419) (lf 909419)) (node (lf 3457327) (lf 9076842997451894620174) (lf 3457327) (lf 3457327))) (node (node (lf 127555161366664) (lf 7600833256674315042832) (lf 127555161366664) (lf 127555161366664)) (node (lf 114362968211596) (lf 1116991672091082804) (lf 114362968211596) (lf 114362968211596)) (node (lf 16846332147) (lf 1157560360003092588) (lf 16846332147) (lf 16846332147)) (node (lf 3228003) (lf 9224470997635414523926) (lf 3228003) (lf 3228003)))) (node (node (node (lf 112710479126669) (lf 810737553325326360) (lf 891820483057057828) (lf 112710479126669)) (node (lf 135802102669463) (lf 927827290380025884) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1157502079175065608) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298289549712696230074) (lf 9224479997138087886856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118209782161559) (lf 918841537910636588) (lf 15570108466) (lf 118209782161559)) (node (lf 16980091037) (lf 927837185984806942) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 1157559254720086038) (lf 6376087583) (lf 6376087583)) (node (lf 3490065) (lf 1098956382188896270) (lf 3490065) (lf 3490065))) (node (node (lf 52228882882575) (lf 113260637438030) (lf 9224317900536851087428) (lf 52228882882575)) (node (lf 15638077639) (lf 918828890439909420) (lf 15638077639) (lf 15638077639)) (node (lf 139104127639757) (lf 15838576673) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408193) (lf 8781343815899115896854) (lf 3408193) (lf 3408193))) (node (node (lf 1433647) (lf 6862891440528599253016) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 918836587021303866) (lf 131405666967695) (lf 131405666967695)) (node (lf 134706483601589) (lf 639585916293333000) (lf 134706483601589) (lf 134706483601589)) (node (lf 3408241) (lf 10335174682) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 2483134469) (lf 3539321) (lf 8707745992987516633114) (lf 2483134469)) (node (lf 3288702993) (lf 6420223625954293252120) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 8855419052257054507084) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 7231817306008113594376) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 927837190414786698) (lf 963859940924637212) (lf 15838576678) (lf 927837190414786698)) (node (lf 16711622839) (lf 6862999529118679597084) (lf 16711622839) (lf 16711622839)) (node (lf 8120901719) (lf 1157507577001721868) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 1098955282677284876) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7969822190145161576584) (lf 819754099167117364) (lf 137452242026566) (lf 7969822190145161576584)) (node (lf 499761) (lf 981897974504865822) (lf 499761) (lf 499761)) (node (lf 1777873) (lf 1318948) (lf 1777873) (lf 1777873)) (node (lf 3473693) (lf 130851414065166) (lf 3473693) (lf 3473693))) (node (node (lf 29139809902597) (lf 1135043458626453624) (lf 9224480052113669275756) (lf 29139809902597)) (node (lf 5302231051) (lf 7600896323561772761134) (lf 5302231051) (lf 5302231051)) (node (lf 69826438094895) (lf 141304022384690) (lf 69826438094895) (lf 69826438094895)) (node (lf 3260747) (lf 108861718052886) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1138699) (lf 3441023) (lf 9224443978236673507354) (lf 1138699)) (node (lf 32439284441139) (lf 7527055291976643887128) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954113218) (lf 981901275455766612) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554745) (lf 9127116808) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 97316511015049) (lf 113260637044766) (lf 1062957271447273510) (lf 97316511015049)) (node (lf 138001394393243) (lf 9298077833243826683932) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398278171) (lf 1125988426924900364) (lf 51133398278171) (lf 51133398278171)) (node (lf 3252619) (lf 9002902897670079692812) (lf 3252619) (lf 3252619))) (node (node (lf 102814874558603) (lf 1116992774085738550) (lf 134156391448686) (lf 102814874558603)) (node (lf 1515697) (lf 6641611585233067819048) (lf 1515697) (lf 1515697)) (node (lf 197919610052648) (lf 17247387686) (lf 197919610052648) (lf 197919610052648)) (node (lf 3227943) (lf 8781532962685419290638) (lf 3227943) (lf 3227943))) (node (node (lf 31338833174537) (lf 7895909104260166680592) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315497029) (lf 9298140893534214635566) (lf 7315497029) (lf 7315497029)) (node (lf 111225898279995991730552880) (lf 1157552661676752978) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3424599) (lf 8781532967083465801750) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42334217707533) (lf 927831143100301328) (lf 14093533220) (lf 42334217707533)) (node (lf 134153036562613) (lf 9150666008041444212760) (lf 134153036562613) (lf 134153036562613)) (node (lf 16443416773) (lf 1117024657439916144) (lf 16443416773) (lf 16443416773)) (node (lf 69827243630651) (lf 137448081276936) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 14228553880) (lf 963862690173468712) (lf 1108013059601661990) (lf 14228553880)) (node (lf 4094009373) (lf 819747494782369822) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 1157559254183215118) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 693632410490978318) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020239958028) (lf 1080976071694614604) (lf 1108000964973576242) (lf 10478164998020239958028)) (node (lf 116561924366530) (lf 7600842279266732589100) (lf 116561924366530) (lf 116561924366530)) (node (lf 16846282987) (lf 13154394180) (lf 16846282987) (lf 16846282987)) (node (lf 3227955) (lf 9076861011850404134926) (lf 3227955) (lf 3227955))) (node (node (lf 1417261) (lf 8043618164838932889616) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 918834387998048310) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 1157560360137310318) (lf 16846315731) (lf 16846315731)) (node (lf 3178857) (lf 882790193923653658) (lf 3178857) (lf 3178857)))) (node (node (node (lf 918820095555379338) (lf 918823944382414872) (lf 1107994367903711268) (lf 918820095555379338)) (node (lf 1107989974287310998) (lf 1080949679992324124) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415315) (lf 141296371286024) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366109) (lf 5682272791614206427148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117659959230615) (lf 981879287706239020) (lf 16509747250) (lf 117659959230615)) (node (lf 4228341791) (lf 963870381587218462) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 10335035418) (lf 8523604047) (lf 8523604047)) (node (lf 3277079) (lf 78068681326606) (lf 3277079) (lf 3277079))) (node (node (lf 86441664369572614550798350) (lf 1117009266760155220) (lf 9076897070334237114436) (lf 86441664369572614550798350)) (node (lf 15637995657) (lf 963864886713696300) (lf 15637995657) (lf 15637995657)) (node (lf 139104396091565) (lf 15973228654) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 82466727821334) (lf 3522881) (lf 3522881))) (node (node (lf 61026049777679) (lf 756688302966554648) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855844044942) (lf 8043744288718243676218) (lf 130855844044942) (lf 130855844044942)) (node (lf 139104664330421) (lf 7231763262812585050120) (lf 139104664330421) (lf 139104664330421)) (node (lf 3506545) (lf 127553684439066) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 13745036271621) (lf 3277179) (lf 9002902905366661087258) (lf 13745036271621)) (node (lf 7583703057) (lf 7527028270378879615000) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 9150666036628746534988) (lf 1728595) (lf 1728595)) (node (lf 1117028513516011702) (lf 8707556831907562078216) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 9346855575561) (lf 1116999920441557020) (lf 16778215462) (lf 9346855575561)) (node (lf 12416524441) (lf 819740902544556060) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 141296639721484) (lf 8120901657) (lf 8120901657)) (node (lf 1056895) (lf 115458116829196) (lf 1056895) (lf 1056895))) (node (node (lf 50029859676187) (lf 963869287243235380) (lf 134154512400466) (lf 50029859676187)) (node (lf 1056825) (lf 981901273039798302) (lf 1056825) (lf 1056825)) (node (lf 1712289) (lf 107762944606244) (lf 1712289) (lf 1712289)) (node (lf 3408159) (lf 882783596854001678) (lf 3408159) (lf 3408159))) (node (node (lf 10773132748219717271556) (lf 138549404876924) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7181393999) (lf 8855355985369596788782) (lf 7181393999) (lf 7181393999)) (node (lf 131957436268750) (lf 1157555959272161348) (lf 131957436268750) (lf 131957436268750)) (node (lf 3457357) (lf 130851950936086) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1812062219) (lf 734170311808974864) (lf 107756703236132) (lf 1812062219)) (node (lf 1482805) (lf 8043564126041450856472) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 981902374967394390) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641238745) (lf 1098953083654029320) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6493974569610265067656) (lf 119859854393374) (lf 1126007667169984550) (lf 6493974569610265067656)) (node (lf 1126004373065261210) (lf 954848891365916700) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8255135827) (lf 9529729038) (lf 8255135827) (lf 8255135827)) (node (lf 3318163) (lf 675618011847245838) (lf 3318163) (lf 3318163))) (node (node (lf 102265051635850) (lf 107214598553654) (lf 137455329034356) (lf 102265051635850)) (node (lf 2105521) (lf 9297942731852075089960) (lf 2105521) (lf 2105521)) (node (lf 16175145129) (lf 127554154201126) (lf 16175145129) (lf 16175145129)) (node (lf 3408169) (lf 8560181040999756775438) (lf 3408169) (lf 3408169))) (node (node (lf 57728185999397) (lf 774698303697960976) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 1080959576537169966) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074449) (lf 1126015366369067090) (lf 132507192074449) (lf 132507192074449)) (node (lf 3408225) (lf 9076689879462610255894) (lf 3408225) (lf 3408225)))) (node (node (node (lf 81000834017453136196747268) (lf 89619862372368) (lf 16375513124) (lf 81000834017453136196747268)) (node (lf 34638307680295) (lf 1134990677437808664) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587159) (lf 88521021857818) (lf 48934106587159) (lf 48934106587159)) (node (lf 13946306040904549089338) (lf 9076680864566774104072) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 47830836387863) (lf 1116985077504344104) (lf 1099009158747635750) (lf 47830836387863)) (node (lf 12685107373) (lf 954855485616750622) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 141297310810134) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 9224065669270903930894) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413228684) (lf 963883580894396494) (lf 1126029657402867762) (lf 846764701413228684)) (node (lf 21878194247) (lf 819749698637578284) (lf 21878194247) (lf 21878194247)) (node (lf 59930564993069) (lf 17248600134) (lf 59930564993069) (lf 59930564993069)) (node (lf 3391797) (lf 9076897040647423164430) (lf 3391797) (lf 3391797))) (node (node (lf 130304007577741) (lf 8855364976076177129488) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 963870384271835190) (lf 5302181903) (lf 5302181903)) (node (lf 68727597867061) (lf 1157562559697469558) (lf 68727597867061) (lf 68727597867061)) (node (lf 3178861) (lf 1098962979258662938) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1171471) (lf 981891931351760920) (lf 1071984262045827108) (lf 1171471)) (node (lf 3825655861) (lf 6420223628153316507676) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 17248092168) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658288700) (lf 8559982881516640485388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10330428900450345598984) (lf 810743601377476654) (lf 127556503011396) (lf 10330428900450345598984)) (node (lf 8523341879) (lf 927843783054671902) (lf 8523341879) (lf 8523341879)) (node (lf 778329) (lf 84665751052314) (lf 778329) (lf 778329)) (node (lf 3408153) (lf 1044913185855160334) (lf 3408153) (lf 3408153))) (node (node (lf 270365) (lf 1117010366271782998) (lf 9003056051943247773766) (lf 270365)) (node (lf 14564237449) (lf 1080958477025542188) (lf 14564237449) (lf 14564237449)) (node (lf 1135039063399415980) (lf 17248977012) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3227973) (lf 1125982378402283542) (lf 3227973) (lf 3227973))) (node (node (lf 104465417232526) (lf 819738698689265688) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465229) (lf 9150566947541339553850) (lf 5436465229) (lf 5436465229)) (node (lf 1135041812513849524) (lf 8781289765007005958152) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3277173) (lf 135250265948186) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 141839281766404) (lf 3252619) (lf 1044919782925025306) (lf 141839281766404)) (node (lf 130854635823246) (lf 963853888912605208) (lf 130854635823246) (lf 130854635823246)) (node (lf 7583965201) (lf 9298276008120105762874) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 675614714251886600) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43433863667727) (lf 774708756574732316) (lf 1126034055449444388) (lf 43433863667727)) (node (lf 8120639541) (lf 7527046286976412385308) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 1157554855733985288) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609606910140) (lf 882782497342259212) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12416393367) (lf 927848737299611694) (lf 137452107808836) (lf 12416393367)) (node (lf 12819325103) (lf 1116994970222805022) (lf 12819325103) (lf 12819325103)) (node (lf 1056861) (lf 1071941381091762202) (lf 1056861) (lf 1056861)) (node (lf 3195163) (lf 1125977980355788814) (lf 3195163) (lf 3195163))) (node (node (lf 1319057) (lf 1117012567442522202) (lf 8781713156148537688168) (lf 1319057)) (node (lf 972891882010476680) (lf 7600878309163263246382) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 69826572574827) (lf 141300398063666) (lf 69826572574827) (lf 69826572574827)) (node (lf 3211591) (lf 1044917583901671446) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188972292932182020) (lf 3441021) (lf 9224317877447106904090) (lf 1188972292932182020)) (node (lf 11879686313) (lf 9150341748868272947224) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 1135019264740130892) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528306077753) (lf 9127100424) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44531361882121) (lf 94568939094046) (lf 129749620244518) (lf 44531361882121)) (node (lf 33539064487963) (lf 8855274910680699322396) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777877) (lf 1157532865769537548) (lf 1777877) (lf 1777877)) (node (lf 2105593) (lf 135249326424076) (lf 2105593) (lf 2105593))) (node (node (lf 50029859659787) (lf 98966986276916) (lf 134155988795496) (lf 50029859659787)) (node (lf 1564849) (lf 1135026961187029022) (lf 1564849) (lf 1564849)) (node (lf 1925283) (lf 134151224066084) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 1071934784022134798) (lf 3195173) (lf 3195173))) (node (node (lf 1324087980348203042) (lf 6346364587667236257808) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1486246156383649802) (lf 9298086850338686091310) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 1974385) (lf 945864784204152902) (lf 1974385) (lf 1974385)) (node (lf 3277139) (lf 891795194289471510) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10403045515) (lf 756694357259911184) (lf 130849265991716) (lf 10403045515)) (node (lf 64324987412517) (lf 9150404799263056248856) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 9150666044325327929434) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302006923448) (lf 108860778528776) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12147990681) (lf 774711505823563816) (lf 1126008766681628710) (lf 12147990681)) (node (lf 4094124085) (lf 9150666010240467468316) (lf 4094124085) (lf 4094124085)) (node (lf 16779010258) (lf 1157532865903755278) (lf 16779010258) (lf 16779010258)) (node (lf 3482023) (lf 7305586271203111387150) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 981891933633462330) (lf 1098986069003108402) (lf 1286173)) (node (lf 1728707) (lf 837761898123837480) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 141303753916454) (lf 8255283307) (lf 8255283307)) (node (lf 3457325) (lf 8707908115977032499214) (lf 3457325) (lf 3457325))) (node (node (lf 128105521160329) (lf 79173293162512) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323533) (lf 8043618184630142189620) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464106941382832) (lf 1126027460996972648) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3539297) (lf 9224434968838395494422) (lf 3539297) (lf 3539297)))) (node (node (node (lf 112710479093899) (lf 878294296514854936) (lf 130849266090020) (lf 112710479093899)) (node (lf 65425170161687) (lf 819740897712521244) (lf 65425170161687) (lf 65425170161687)) (node (lf 47834326425623) (lf 141303753916449) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135045111048913082) (lf 9224434961141814099976) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 10256777044239291973655) (lf 819749701120606252) (lf 13153894450) (lf 10256777044239291973655)) (node (lf 16980091061) (lf 981879282806915102) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 1157532866440626198) (lf 6376087639) (lf 6376087639)) (node (lf 3408145) (lf 1044913185855143950) (lf 3408145) (lf 3408145))) (node (node (lf 52228882915343) (lf 1117005968225271886) (lf 8781541999571487998020) (lf 52228882915343)) (node (lf 14564253893) (lf 8855355984270085161004) (lf 14564253893) (lf 14564253893)) (node (lf 13429734148749316948012) (lf 15570575464) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3506491) (lf 7231817313704694988822) (lf 3506491) (lf 3506491))) (node (node (lf 1062952877965025420) (lf 702645106767003672) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61029271330831) (lf 8043699252721969889338) (lf 61029271330831) (lf 61029271330831)) (node (lf 1675405039931916340) (lf 8707493781512778776584) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3285391) (lf 945840589646381082) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 872488965) (lf 3424633) (lf 1125984577425653786) (lf 872488965)) (node (lf 3288719377) (lf 1134990677302820888) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 9298086866831360507980) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 693629111821877256) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 113811198713999) (lf 918823944650850332) (lf 13288128550) (lf 113811198713999)) (node (lf 12416639157) (lf 774704906270769180) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 1125988426656464904) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975227999) (lf 9395552268) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12416393353) (lf 1116988376039227438) (lf 130855172161606) (lf 12416393353)) (node (lf 516145) (lf 1080976068271767582) (lf 516145) (lf 516145)) (node (lf 1056849) (lf 10804838436) (lf 1056849) (lf 1056849)) (node (lf 3375389) (lf 115458251046926) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 131952335110256) (lf 9224480049914646020200) (lf 417827)) (node (lf 1044953874766004360) (lf 9150404811357684154414) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 62129856700463) (lf 141303082745906) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342663) (lf 1125982378402299926) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11342585993) (lf 3359103) (lf 8781713113267584204826) (lf 11342585993)) (node (lf 16174686377) (lf 774702707247513624) (lf 16174686377) (lf 16174686377)) (node (lf 981902380739748034) (lf 9298239990318203011150) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 113643749955257345633878072) (lf 1044909887320260616) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82209907429036952849055752) (lf 102265520603166) (lf 891820483057057830) (lf 82209907429036952849055752)) (node (lf 67624193450035) (lf 7600977378459460927516) (lf 67624193450035) (lf 67624193450035)) (node (lf 1777817) (lf 1157554856002420748) (lf 1777817) (lf 1777817)) (node (lf 3195139) (lf 9076680866765797359628) (lf 3195139) (lf 3195139))) (node (node (lf 10404368998033204142090) (lf 963877534855512118) (lf 134156257230956) (lf 10404368998033204142090)) (node (lf 1548465) (lf 1135043453861691422) (lf 1548465) (lf 1548465)) (node (lf 1908841) (lf 1318950) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 7305793436785970806798) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 702640708720492560) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436448837) (lf 963865986225324078) (lf 5436448837) (lf 5436448837)) (node (lf 62129722499121) (lf 1071965570347876385) (lf 62129722499121) (lf 62129722499121)) (node (lf 3424597) (lf 1125982378402398230) (lf 3424597) (lf 3424597)))) (node (node (node (lf 24740152582149) (lf 819744752043212816) (lf 409636) (lf 24740152582149)) (node (lf 11363716799950966136868) (lf 7896134288639582126104) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443416787) (lf 1117012562812010586) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979483) (lf 130851011411976) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12080873624) (lf 837761900606865448) (lf 1062977062656868390) (lf 12080873624)) (node (lf 4094074925) (lf 774711497837576222) (lf 4094074925) (lf 4094074925)) (node (lf 137453652033690) (lf 1071934785297694734) (lf 137453652033690) (lf 137453652033690)) (node (lf 3178761) (lf 9002686725987477143566) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875817996) (lf 927853684363739212) (lf 1071965570347876402) (lf 10478164982626875817996)) (node (lf 178126521409540) (lf 1080956278002286632) (lf 178126521409540) (lf 178126521409540)) (node (lf 1007723) (lf 2105394) (lf 1007723) (lf 1007723)) (node (lf 3506479) (lf 9224416950041839468558) (lf 3506479) (lf 3506479))) (node (node (lf 127555698237576) (lf 7895981161854204739600) (lf 127555698237576) (lf 127555698237576)) (node (lf 129756332400780) (lf 1135006070600597556) (lf 129756332400780) (lf 129756332400780)) (node (lf 16443662547) (lf 1126029660020228204) (lf 16443662547) (lf 16443662547)) (node (lf 3260771) (lf 9224480004834669281302) (lf 3260771) (lf 3260771)))) (node (node (node (lf 112711552868493) (lf 819744752580083736) (lf 1071964470836232228) (lf 112711552868493)) (node (lf 135802505322647) (lf 954848888546902044) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 74769206878216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1130536563082215610) (lf 78074720927756) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 12215058583) (lf 927836092177694764) (lf 15838576690) (lf 12215058583)) (node (lf 1564735) (lf 837768490630152222) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 1157560354231730198) (lf 6376054863) (lf 6376054863)) (node (lf 3522833) (lf 1107963581577854990) (lf 3522833) (lf 3522833))) (node (node (lf 52231030431767) (lf 963886879429279828) (lf 9076843027138708570180) (lf 52231030431767)) (node (lf 14027382921) (lf 8855364991469339918380) (lf 14027382921) (lf 14027382921)) (node (lf 139104127639725) (lf 15839010924) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440961) (lf 9002704744784033169430) (lf 3440961) (lf 3440961))) (node (node (lf 61026184060967) (lf 7526974227183351070744) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405532684431) (lf 8043708259921224646714) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028053) (lf 639585916427550728) (lf 139104933028053) (lf 139104933028053)) (node (lf 3441009) (lf 107762474844186) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 4630618117) (lf 3187075) (lf 9002893898167406329882) (lf 4630618117)) (node (lf 7583703085) (lf 6641584554839210524696) (lf 7583703085) (lf 7583703085)) (node (lf 1974481) (lf 9150566957436944203852) (lf 1974481) (lf 1974481)) (node (lf 135805995245751) (lf 7305604282303086018568) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 113261375783055) (lf 981874339434151964) (lf 15972810790) (lf 113261375783055)) (node (lf 12416622761) (lf 8043591149838238384156) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 1157509776025010188) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186097745982) (lf 9395650572) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1269787) (lf 837768497676632116) (lf 127557442535506) (lf 1269787)) (node (lf 499745) (lf 1080977167783411742) (lf 499745) (lf 499745)) (node (lf 2105561) (lf 1056804) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 134149948997646) (lf 3490077) (lf 3490077))) (node (node (lf 88253503491431971867082756) (lf 136347898544163) (lf 9224471046013926146158) (lf 88253503491431971867082756)) (node (lf 7181393997) (lf 8043618181331607306286) (lf 7181393997) (lf 7181393997)) (node (lf 13503521126143666798638) (lf 1157533969039278148) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3293515) (lf 115458787917846) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1006739467) (lf 3473791) (lf 9224470999834437779482) (lf 1006739467)) (node (lf 1378131176279400482) (lf 7600842268271616311320) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1744981) (lf 1080980467258097748) (lf 1744981) (lf 1744981)) (node (lf 136905775456473) (lf 74770146443272) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 114908697059465) (lf 116559171977246) (lf 1071964470836232230) (lf 114908697059465)) (node (lf 138001528610971) (lf 918820094346887196) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 1157562552583929868) (lf 67626206978075) (lf 67626206978075)) (node (lf 3260675) (lf 8707908114877520871436) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603019) (lf 1135007172595253302) (lf 135255903092846) (lf 120407060603019)) (node (lf 1515681) (lf 7600842277067709333544) (lf 1515681) (lf 1515681)) (node (lf 197920146923560) (lf 141300398063654) (lf 197920146923560) (lf 197920146923560)) (node (lf 3260711) (lf 9076680867865308987406) (lf 3260711) (lf 3260711))) (node (node (lf 57728185999399) (lf 8043483056850111528976) (lf 57728185999399) (lf 57728185999399)) (node (lf 5167947789) (lf 981880384734838830) (lf 5167947789) (lf 5167947789)) (node (lf 111225898279994892218925104) (lf 1157554860700041298) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539287) (lf 9076680872263355498518) (lf 3539287) (lf 3539287)))) (node (node (node (lf 42334217805837) (lf 963859940119330832) (lf 15570108452) (lf 42334217805837)) (node (lf 1499191) (lf 1080947481909264408) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109380) (lf 1135039055949430896) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827243499579) (lf 882780298319118344) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14228553884) (lf 981877088682983464) (lf 1099008059235991590) (lf 14228553884)) (node (lf 8389107757) (lf 837761893560287262) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 1107963582316724238) (lf 8389369947) (lf 8389369947)) (node (lf 3326217) (lf 84671925010446) (lf 3326217) (lf 3326217))) (node (node (lf 10537361549) (lf 1135019267223158860) (lf 1071984262045827122) (lf 10537361549)) (node (lf 1630279) (lf 8855220876281263800364) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 17248583748) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 9003083042754686468110) (lf 3277107) (lf 3277107))) (node (node (lf 59926403915789) (lf 7600977371862391160848) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 927841587252805686) (lf 5436465223) (lf 5436465223)) (node (lf 1126035163149394130) (lf 1126030759531855982) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3211625) (lf 891797393312612378) (lf 3211625) (lf 3211625)))) (node (node (node (lf 918828891648401546) (lf 927831143637172248) (lf 1126008766681628708) (lf 918828891648401546)) (node (lf 135252279746710) (lf 1116978477548159004) (lf 135252279746710) (lf 135252279746710)) (node (lf 119311441748119) (lf 9127075848) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366077) (lf 82472767504396) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14362787991) (lf 981891932693938220) (lf 16778215474) (lf 14362787991)) (node (lf 8523341883) (lf 981884780365135902) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 10805788698) (lf 6375989279) (lf 6375989279)) (node (lf 3293463) (lf 882783596853903374) (lf 3293463) (lf 3293463))) (node (node (lf 86441664369572614550765582) (lf 1117009268907638868) (lf 9224480030123436720196) (lf 86441664369572614550765582)) (node (lf 15638077637) (lf 8855419034664868462636) (lf 15638077637) (lf 15638077637)) (node (lf 132507057627309) (lf 17248927854) (lf 132507057627309) (lf 132507057627309)) (node (lf 3547567) (lf 891795194289356822) (lf 3547567) (lf 3547567))) (node (node (lf 11142328850567662002190) (lf 774702701744472088) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1071971074416623758) (lf 9298122885732774887482) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1135043461982863572) (lf 7305550239107557474312) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3539313) (lf 129752707727386) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 22541129293829) (lf 3342715) (lf 9224263834251578359834) (lf 22541129293829)) (node (lf 11879702701) (lf 7600815246673852039192) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 9298239989218691383372) (lf 50033618231379) (lf 50033618231379)) (node (lf 136356019486902) (lf 8781343808202534502408) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 26939175854093) (lf 1135014318951071772) (lf 107756703334438) (lf 26939175854093)) (node (lf 16711622825) (lf 7527109337371195686940) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 9395511308) (lf 14564384981) (lf 14564384981)) (node (lf 1056893) (lf 127552744914956) (lf 1056893) (lf 1056893))) (node (node (lf 32437539397643) (lf 981883685752750132) (lf 135254024044626) (lf 32437539397643)) (node (lf 401441) (lf 116556688949278) (lf 401441) (lf 401441)) (node (lf 140751985574048) (lf 141300398063652) (lf 140751985574048) (lf 140751985574048)) (node (lf 3473695) (lf 891790796242960398) (lf 3473695) (lf 3473695))) (node (node (lf 10773132750418740527108) (lf 138551552360572) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6107553803) (lf 918829989951537198) (lf 6107553803) (lf 6107553803)) (node (lf 131957436268718) (lf 1157559257807093828) (lf 131957436268718) (lf 131957436268718)) (node (lf 3490125) (lf 134150485868566) (lf 3490125) (lf 3490125)))) (node (node (node (lf 122891) (lf 878285499884830736) (lf 108856349081636) (lf 122891)) (node (lf 31339638579237) (lf 9150368770466037219352) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 9150666042126304673878) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641238713) (lf 1107960283042988040) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7674566190327676371080) (lf 131952334995486) (lf 945864778902454310) (lf 7674566190327676371080)) (node (lf 1126004373065261210) (lf 8855419025868775440412) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6107586587) (lf 10805690382) (lf 6107586587) (lf 6107586587)) (node (lf 3326211) (lf 675618011981463566) (lf 3326211) (lf 3326211))) (node (node (lf 119857237680266) (lf 918836589504331834) (lf 137455463252086) (lf 119857237680266)) (node (lf 2105505) (lf 783718702595293224) (lf 2105505) (lf 2105505)) (node (lf 16712016041) (lf 141302814277670) (lf 16712016041) (lf 16712016041)) (node (lf 3424553) (lf 8707754993589701623822) (lf 3424553) (lf 3424553))) (node (node (lf 57727112224777) (lf 819734300642754576) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 9298276001523035996206) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057856721) (lf 1157562557281550418) (lf 132507057856721) (lf 132507057856721)) (node (lf 3440993) (lf 9224263832052555104278) (lf 3440993) (lf 3440993)))) (node (node (node (lf 86321394720907) (lf 878287699444989976) (lf 16509747236) (lf 86321394720907)) (node (lf 30239992635415) (lf 756690501989810204) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470535) (lf 141301337702433) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067032763) (lf 9224254817156718952456) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47832447000599) (lf 1134999476013858856) (lf 1108016358136594470) (lf 47832447000599)) (node (lf 12685107357) (lf 981877083783626782) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 10066599958) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 78067876003854) (lf 3326221) (lf 3326221))) (node (node (lf 17044242358287) (lf 981897979403911246) (lf 1126030756914511922) (lf 17044242358287)) (node (lf 179226167328839) (lf 7527109346167288709164) (lf 179226167328839) (lf 179226167328839)) (node (lf 68727060930637) (lf 14093533217) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424565) (lf 9224470993237368012814) (lf 3424565) (lf 3424565))) (node (node (lf 130304812884109) (lf 1080943083862753296) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449862223) (lf 981884782781349942) (lf 7449862223) (lf 7449862223)) (node (lf 66528305913909) (lf 630578717038575624) (lf 66528305913909) (lf 66528305913909)) (node (lf 3244397) (lf 1125984577425539098) (lf 3244397) (lf 3244397)))) (node (node (node (lf 17043571204107) (lf 1135014318682636312) (lf 1126027458379579428) (lf 17043571204107)) (node (lf 3825655833) (lf 6862945485923151052828) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 1157532865501102088) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 8707556834106585333772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330573028833030774806) (lf 819750800632234030) (lf 129755526299716) (lf 10330573028833030774806)) (node (lf 4228243487) (lf 954865381221548062) (lf 4228243487) (lf 4228243487)) (node (lf 778321) (lf 84671052791834) (lf 778321) (lf 778321)) (node (lf 3424537) (lf 1062927584633077774) (lf 3424537) (lf 3424537))) (node (node (lf 270361) (lf 1135024764781297750) (lf 9076843028238220197958) (lf 270361)) (node (lf 15637979273) (lf 9298276000423524368428) (lf 15637979273) (lf 15637979273)) (node (lf 1080994218401956012) (lf 16509747233) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3260741) (lf 10066640918) (lf 3260741) (lf 3260741))) (node (node (lf 130854635831471) (lf 837753097467183128) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965263) (lf 9298140900131284402234) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982617780) (lf 9002650693891923230728) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3309941) (lf 137449289236506) (lf 3309941) (lf 3309941)))))))
set_option maxRecDepth 524288 in
private def p37078 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ec4fa89e725220b1419782e905da056c4fb8a0f0f3e28047438353140a17840e98e8d0a7e17fa3cfc4e10aca1d260ed83c10e921f143cf52918302028c00e815f099e006c00f927313f64a444f3818313ea03641a0822124b20214501929583064a5294cc3210d324a5e3b5882f906220ba94ac40b0a3e4a4e25380d4a5230044000869b0d4a1a9c5088a0f141a0b4c2ee8287049e1d74361876d06420bdc17e812d01c61c1c947c8190de54a3634d86a50d4e28445078a0d06024a2e169828720f7177493746b9897e41ea125c2c704fa08d419086b904954a26412875ca4df093c936c3210d731d74412876c8a0f1a8422287ad0d861ef4406851308d618aa267c15f022e007400f80a30302003c00886b90c96133c13d8325065a49b44fa8297052227ec4fe8507057e499a936c32d064a0a7493782bf15ad347e09987a50e13201c38444cf803600740af8011001e004c0c080a5003e1ae493989f5099e192c0a380d120a20cac193832308aa49b434282d9141d133e00e81470026004406784cf05b627fc158904e899f192c0a380d1099e414268ecd1f1a3a0d02267c117089a0afc26789ff02462822943c2b121cd4a1624c8444a4db0d4c22a8a0109c6055438a86c70f3a0f042ab8689141e157c50584170a7a172235cc00f0d7249b474752838aa61602940c53f0c9149fe11382e3193632641a0527d844e0b8c0f0450785a2141a93dc18524aa145c1a0475f82aa093c38988110ebd49e62e8852ca4db057c08b801d003e028c0c0800f002249b413d8325065a0ae493382cb24de27d414b829113f6141c4fe526da4da1ae40a380d90136004c00d811501a2033c2f684a724ee01ec1a984570baa42f293bc2e304a949b60a3815f022e007400f80a30302003c008926d064a0cb415c926724de27d493ac297019d49be165827b05320a741498ad315aa141e11a82f10a0e092a936c14702be036400e801f0136004c008801b24de01ec0398009001649b2939c0d9022949b60a3811501a20d4c208926d20e549c62b7852ca4df045406880cf10c627d443082e3044e09540f184550a5a154c839526d879649ae2a9852ca4d30ae408a89fea4cf2b5c14e89fea4cb1c5c19086c90ee5498e08a8a28a4c306144fa525f9a9e35341a0525d9a5e34cc1a0525b868a003292bc0cf24ae035a92cc11513f148f61a1923ca4af12ac92a4115830a12bc08a5255830a0452929c343001949461a1852ca49f1e4c3d2524da4921e22925c2d924811cd639a9249900e1b8a923c46308ba144a922c34508fe10d23b1c8310ec5490e2aa852c8d331a7434c52418d3e139419081550eda48fe41287108deb0c843f887f30ee11ae60af801d003e000c37a825f0d7148f622684328deb004482746b981c61bd435c8737034948ee41287ec9037201c40d47b390621eca3eec8170fb948e639981a28f971f2c29045078eba1d7c36186c50eda1c4c190850702a948de3f386f4a46b1aa43528c330b1a30ba919c1f5198547ce2e991f2a463488c1ad478d8f721e328e8d1d107551ace3598006a45f477c398522d800e1aee35e86baa45747241ad46c18d821cea914c73b06be489e360878ea42f1ac43c3835e8dc320643705205890203da8fec3dd23f947be0c691ef034d1ad619586b50aaa1a941999205242d47b60c6826123da4792912c18d0d521a9c2a081a906b6068c911c78d0f721ce2902c32b0d6a155435283330992175490252218aaa1aa42ce521f88ca48761af921b884e48663c388190f4547f62a487cc8f27201c3c946b58d4a0ccc19586b523fa485e15c866aa42b0d44909c7790d5a1aae3558006a4231de440b8750a3cb06348f2472f8d821cba907d1c70f4146fe00391bf033d47fe0c691fea41b17742ed82392417480421247a98f721ea23e7c7cf0a41482629084250f9f1f3c903c7e70f4d47f68fe84c88e67148439988190f95481615c8666a407109c11d92018f521ee43ac51ff83ea069a8fec6b50d4a17548db8666a3f709848f351f990321d4a8fbc1af034947d60c6826123ab14848ea823aa3e71a9c19c832b0c32186c2418270a3e30f6c2d48c0ca3df1ccc3588753047547b60d391eba34e1d4a8f4c2370ea61ac439981a4a3cf097c67751e584c208ea8f1c7cf0a4147863a891df902e1c928eed1dd23aa14828eec24704711b6640b86d8a3b715248d851d9a3521e4a8ebc6a70d4a113c2fb51d58f9e1d5e3f38756a3a70ea48e8c0070f26473e40386b2a3970d1c8e551cd8162010c04a51cb889a0d528e0c60917811f363e683aa96b31aa435291c116b11e5e3dc8796a3730ed41d451b187521f368d887928d6b1a942918553236e19a46b884c90a8614948dc87cd0d6a1e4c2598d7719f601041d483ab075a0ed41ea83db1aae35741aa842906c547268d98790a38f205c3bc51c58d4e11fc30c51c386a60f2a8e0c6a90d4a158c2b28bba96b32d642af8b56a373150c8dc51bf8e4a205c35551bd8a4e14948ddc043001946e60c68520a36f0ccc19582b8a36b1f2c8d9c8190f0d46c635a91af8f9a14825c2c6a70d4a2e145d285dd174d46b62928523090210d28d5c5630aca31228d4c8070f99469e40c8732a34b063469951a39ad606bc68c51a1831a069a8cfc18f046d467619581fca3370cf419c81caa333146c28b83610709) (ReplayFast.packedGroup 6 0x281c16285071412136c09c8a0090cf1e7c501874588160ce40c184a70a3d0c6619c807d053a27e418c84af14350c6618c808101062cda18ccad1010a2b6a0a6c12d01b2007400f80a3014a0604009801100361d1493989f5010205ac0b68083142a287c18c814d0d361a943539263144e03345278a20829b219c432886b019a288450d84a114460b140a68a248633036450b83190d361a9435392632516289a18cc0d91436128451180e106322862435c69d14551d1600d8011001e004c05280a3003a04b4939818301b201f451482e50e8a020c5208517094212b4253886b0442290c95a834090d702040c0886b10d228ec51f8a390d420b140a68a3c948334745204a4f8932293a520c16d010203640c0807d254e076c51d80cd1472124c50d869b0d4a1a9c5208a3f149f176c26e8a318a264a7c22247459a3a21844318181254e1d1425084ad094e281c5068a050d420b14504814d801a04dc0a647458816218c0668a050d620cac3a28e8d13ed28a600d801100260294051801d025a49cc5148d1d1461290e5278a3514852b4e1a38488946b0c2493f4a318102060c06c818100fa4a9c4348a3108162b4c2488517094212b42538a3b147e28e414385df0a0e136c51a8a3794660f340338a3695a7102c040816b03022b4c51f86a1050e1ac43528a4105a641ea0edc40b03b52b4e205818300fa1a9c29f8a33071d28a600d8011014600740969273030201f44fd8a2924d249fa514c0d903024a9c92c9293145128069528a0094fb060c16f8305068128a64fd8183251a4a5250dc40b0d63060c28f4319861209c20a6d2ad099104b60a68335064a04b400e801f014601f400783190d6227d404081fd14291ac613d807d05320a4c15086b113f30cd419281fc8d630604358808102d62cd453e89f916751ac652f8ad315c22b5456882d10d420be435849f985a21a84358479f810a020c4fc4319829a0a7493a414d863204b406c801d003e028c0528181013601f4009800f0022006c08a89f5010205ac0b68083142a053450f479d8b9a14b20a6c40b01b204544f489f5029a034495b8a1d09c6053c38a86c70f3a0f042ab8e8701a227a422a879f06620ccc519479f9436284c16a879f19361a245144a1b843e079a0a6c0d9022a219450d814d008a4abc0684a1b88160c2450c80e11446076e1b083f2829b036408a89e9019e4ac450d82cb029a1c4438a86c30d8e1db43de874701b204544f48865019e4ac450d82cb0816034495781db1faa01a462e8455143a1a6c3538d0909c60c8451386290a25076e509807b03b60d4c2ab83ca98bb102c10f8fd505c601a41a0844d143a0fcc6808c5d09c60d849238a22a5630b6c15c52af894e102c92d807525570d4c1c34ca7808a003218cc319194d4a9e9538a02994f4abc95892ab003a01f4009800f0022006c93f8ca69a3b08840e44ca78136034468e80d900fa4a9c5018c9b193228cc7434ca5994a329c1a052b786a60f3268ec04524ca01d411382e306a6347295ac40b06560ca428f83f306e207422e4c6a90b914a9e042808324b128de20892a69407280c0408a36a5671db419052b1a5564abc0968013001e39ec068809b1fde11541a9927700f54abe95580ce94870384521527f844207f2519c40b24fe147a4fec9fd010228ca956c42f0862175426652ab803649ca94bd29706414aa629781d2a54f496c1f9431980360c62950c34306a94a56205851ea523172c30d527f86ce0fca932c04500e547e62e8861895bb1b2c3e34ad98b0a080a379d1f90de5282e362880e8e93144c38888250f790b1626982c48d6349940a644cf904a1d0a18cc32703910b1627392a0825b060405280a3003e00740af84cf058a045c192812d13ea0a7c5068011052e27ec14889fd0d42092c933832d0571092e178824a825b0cb413d8117002600440008299053a0a4c1508a5f15aa2b4c57080c915ba177c24c8267059e0b1c567812d254a1c1c56c86b109b61bcc28380e484cf1a84127875d0d861db4406832104ce18aa162d295058a0cac193832302be007400d8011001e004c05280a3003e133c93989e713ea033450292a713ee49fc500831909b64a4450584170a7a17242ab8748863349fc00d8011001e004c00e8181014a045c0af84cf24e6279c1628323252a4a9c0668a051402136c4fb800106320b2416b89ff025a283c3838a110d621bcc07284f12542282432f84cca4ff057c00e801b022e133c93989e7058a0c8c0c1886110c649fa953c0cd02be21844318117254a0d5494d8e86a54b060c038815ca52b006c0088181014600740af84cf24e6036416289fb24d249640428a0306564a544f352a38a7a074a950c493083e144c220929f8f7a4a7641287ac8f871b243e18512a4d30c1c93489fea5370194006526985de0c244fe8a110d3a092a162c15f003a006c008800f00260294051801f022e133c93989e7058a0b940c189f510c2218c0668a051d1a27dc3a28341045e282c9349291140249fe93f815ca523136c2b18748a4ff019c00652698036007406c801f13ea279c1728011001e004c43180cd1d1a27dc08b82c924d11d1635286a70d52283c5068a0b09ba0b5c2ed84990ac211140ed87af10221d12746c2e5044e49fc03883551a390b160af801d003600440078013014a028c00f84cf24e6)) (q (ReplayFast.packedGroup 6 0x10c68280c3199a2be44e9815f010633ac5eb836101ed1d46230851b23861aa45f086a717c61d445a08531051611843528be50d36146c5ed85db09321374317880d0d861eb4222834907951d461ef801b067a0ce4954875d08c228a46e583ad1b8228f41ef846112721a9c35285170bfe17dc11e85cb0b9e37346db8d8f046e1d4435687791492366c1b48dad090e11945ee4a4980260d3251ec4610a36470a514c4610d4e2f8c3528be50a36176c8e18bda941b24ec49e800c8ebb1a945f286a9147a2f821efc6a717c61aa45f0833d06721d7429785311682074c3548be10d4e2f8c3ae8531168214bc23086a517ca1a6c5068a29006200bc52489d302fe12742038a4f17aa13842af8a8d009602bc37386e90dd61bb436186c50d8e1b243cd86ff0f821fd41e081010a2616cc1a483df17ae46645ee861f08d63732546c6a917c21a945f2855f08c20cf41998caf00aa079c5ae4a4f8d522f843538be30eba14c45a0802f13a600c45248a29141a118428d83cf0d522f8420386a717c612740bf804b148702bc520c6e90d8a1bfc081475d8eba1aa45f086a517ca157c5ea8a3d8ac22d74230893b127a0cf419981eb144f01a4006475d88c21a9c5f186a917c21a945f2869b190e37041ba837f141a289c3f786c5101e28a43ae8bdb0bb61264317475d8d4e2f8c2308c87145237041ba837f0d522f845068a270fde1b1439f8d9b1b5a10dc3ae8495093a29240188b41038600641ae834f1477471c3c24a2985160a345a0803114911d762308c871b820dd41bf86a917c2283451387ef0d8a203c37f8c610d4e2f8c3528be50d3618bc31685dd0eba2f140808a28944f11843548be10d36146c2db85b108060ffc203858517aa2f5c4e983d301620fda506c21b043a2d0401789d28ebb036430084610a2e37041ba8dad091a11b45ee446188c228342ab86a717c61aa45f086a517ca1a6c28b857d0af61d7451d85030a12125424c849d17ba2f6c524835308ae176406480cb153a17e416c85cb0d02122c41181050d86289c3f689d3043a16da51dc75d0d521a94506857b0d4e2f8c5f28517147617642ed8bdb06a6115a51dc4610aae1a9c5f186a917c21a945f2869b0a360cfc19e8a3b153a05f427282d914721a0418d828b051a208c4158b4114921b0c36487ed0e2e16dc0aa84070096274c01880c494771aa43528a0d0af615f423085570d4e2f8c5f0869b147618bc406880f10261b0c36286c910461fbc3818a3d149205fc081801b144e274c51fc21d080e16da51ec6a517ca1a6c06480c717b62f1426e82d30d0128ee14682871492031c5e24a3985b213943178681146f2034515c825104528a60658a48944f146c19f833d00de0312512c6a70d521502511c5cf23ad288639688038f721e023aec6a90d4a28342be86a717c62f9449d893d067228843ae4461941a24ec49e8461100628862e7852c8ebb49dc3ae48038d4a1aa419c8a0d0afa49dc3538be30d4a2f943aeca1d17891c1640888268bdb1b2c382446188c21aa43538be3141a155c3528be50d360ce42be857b24ee2f142ee82d30bda0d241a98bdb0932137434088270d8a1ebc22245ed8d4e2f8c3548be10a622d04297851b0a2e115c1c7803101a911863548a0d0aae24ec49e86a50af60eb4510852d0d4e2f8c3548be10a622d0428d852f0a2e0e3c0188a49093a0a3401789d3080e08740c0801b0bb21a945f2869b067e0ccc23085ed178a0b4c08186fd0dfe1b0c362875d10461ba43b7824d0d0219ec057832109ca135c02582af153a2f7c5e9813902b911863538be3093a0a343548be1080e08740c085d90d4a2f9434d8bdb09ba040c37e86ff0e061b0c36286c90f5a1ba43df8813088a110c05785130c56005c1a684610c1e1de440b880294431aa43528a0d0af62f843538be30a622d04297869b0a2e0cf419c834906a617dc5ed85cb0b9a131c0e98bdf005e0dac4e984870302101c1628bdc943f372425e8db4943714c46b54a0d8a461a9c5f186a517ca286c5068bc50bf228762ee8d7c9437148c35486a70d4a146c19e833303c2160c1e68a1b08aa17da50dca1d1af928362a88523127624f435386a5143617dc50e8dd32376283250dc5530d4a2f94199832b019a2a7450d82bf099a2f4c5ef81230ca6342a50ec6a717c61a945f283390666177412a8bc4943724ec49e8ca6943314843bc8a17902e1f22506c6a917c2146c19e832b0b0a080c1fa8b930b1e2f5a435c5d510d5281e01f83a6940b1aa43538c170abe311a501c0470289280635486a50aa215ea4fec4270f4f001c3d387e70d6d27de01389f58e621b3e40b86ce90d71a9433284c50d691cee39d922706b9219e24082668f3f011c0064749826e05723a2c53b0c91141e28382cd05922a32283ca8505ae2aaa1b1c4950d420a0417c8607064218b418cca0b0edd099e1a2836283b71044955414d8e920552096c01d003e028c052818100fa004c008812d0306053413d83390632076c4fa88650106287c20587451442286c24884a1095a288c51380e114320a3c50b85df0a0e136c51b8a1c83b7076c03e89f8849704d400641db85220c6403e879f13fa280c125808101c2076c51d424b86321e7c501829113fa0a7c14b8339065a09ec0c089fb141a1a84125926710ce281424c85df04ce0b3c4fb8a1b0942) (q (ReplayFast.packedGroup 6 0x36408280ed018a0e341ef8b3113c614bc17d8704885b0c5c35383d70926310c24d8a5b0a1213f44cc8343086e2d041e4833f0666057456587ad09921334216926a8f5b1a9c28b8c4f0f5a123424485d308651eb635386a918aa1a6c28d8517067e0cf406c810501da03141c683df1662278c29782fb023a1c1610e85b702e61fac220c8310e350f5e35383170d5231545a083490686137434d851b07ae1eb42208bd70a2511065a0834306920c5c1eb84410d4e266428d8b3109ee30c43cf83f288831374353869b17b6313c26484cd083a192c220867f0e0a1eba5edc6a709da2cc25ebc3ff080e30c44f183f107e6023c5eac5510b3d1eb626e86a70d361ef436187ad1046110433f841d0c96131c25e8c4e87af1a9c4cc833305b20b3416b8acb18122e0412592a4862f10dc5a083c906920eb426e86a90d4e1a9434d833d0666176c24c84450f5a1ebc36186c50f7a209c3408679062e0f5c2fb852317a707842be43d78d3636cc659803b0a9e0f5c5e2d22b074d0f5e1eb83d90a252d0621b92a1032e1a943548583086e1a9c28d857b1402149429383f11afa176c2f08c31179a2f145a08d9707b636725e2c6a90d4e146c28b854124fa0e1c3a8929b01a12d0628d851706920e1257cc10312720552402c8191009065e0cb86a50d4e1aa42fb85230b9615ec50686a90d4a065c35385f70a4615ec5a08a3c95a30ac48ea4237831e1a9c35285cb0c32186c2fc845904ae08f42119201046d1ade35b8006832f065c2278a4f15a228f435486a516920f7c5e285230b9615ec5068b6d0a2e122c57c8ab6978b065c5a483df089e28f435486a50a36145c5e48bc509162adc57c8a0d0af6280449e91bd07ea099a5e4c6a70c352f160cb8b49149e2b445b6c10501dd2d263538339065609c413985cb101f121430c4197886e293c51e86a90d4e1a9428d8517070a065c2e5861b0bf2150412b823d0352203c2308a9d1a82363c0c691e8901f1aa4352858303aa2db20cbca4f15a2113c21b8a3d0d521a9c352851706720cac243827307be2e7c55b8b4915f228342c1880f03aa08f48d285410352065c68d91fb1a212e7e08280f295f31aa43538af89693361c5a48da0949f0d0c5274b939b5a36dc2328dcc9693098c6734ad1947a2d2435486a70a822e4c5cf8b411b352a7635486a5153a2b4462b4b9f947a0ed46b84b9383521aa435386a50b06203c2bd81d5047a148c2fb843716db2db468d8d870316065a5b6c18f1aae34640cbc019032e2d76510834e941b363c6e68339065628325a4c51b0a2e0e3a5a0c6a51682157c2b1846117052d0635486a518ae118454e4b3b867a0ce40e94b35876a3682589c6a70d4a032406385fe95f32b6c2af8c5515c3181c6204adb8d4e1a9462c860718892b5635386a50bf203342fb4ad18ac62e0a54ec6a915392ade6c991e71a8d2a762af856516f92a3628d8517070d293e22a835494530d44510819c8ddf1b2c3774165867a05943528c270d52308419981eb145128f651e816508c129360c0821d080e02bc24e828d148128f60b286a5184e1aa46108a2996da15846b8435986b228768da85208e8748ec3a1475f82fa1d7a50dc49d020528366a089db84e6274e13083de8f931f24290495b8a4247641d341658d4e30943548c210d4a160c0b2895b24fa150450d8b4892b71a943538c25184e2f244078a1c927b1a9435487ef8eba160a0b2c6a90d4e3094610804b0fde006c49e89d302ca2f24143880f1b86318c2988b49005e00c44ed8a4d043a101c24e8a42901f1aa435386a50bf2148c2bd416580961a9435487ef003624f42ab86a702ca15ec29185530bee203c0668ab682cb012c35286a90b061fbc00d893d13a6256c4ac86a7184a309c6108dc318c614c45a4802f006200344ed8a4d008a010c032821d051a342466a8ab724960594589493d8d4e30943528c270bba176c5e48c13019a032c55b8a4d02fa139416c8155093a0a3408189398e22209437e47ef8d4e30943528c270fde177449e8bc88fdf1a9435486a7184a308419e833913a6074c5a485311b8615ec29185530bf237243f780451271274e35286a90b06012c2ab8c210d36146c19e832b0a5e15ec5008553101e2adc03589db0302087420385b70fea1b2437680ab00fa080c1fa8b9f010a3042407c6a5184e1a6c199832b02fa139416c868110561b2438b8153022e0afc2668bed0246306a3f7c6a50d52160c2ab86a7184a309c610869b0516086c29887ef00d62adc27282d914721a0428488290b6e1fc636387f08fdf1a9c61286a9184214c410d828b0aae1a6c4ed8075080e16dc3f786c5101e18bc24c80cd182524f63528c270d4e30942ed8c13019a2adc16c855709ca1a6c0be804b02aa1c5c364882b0cfe256c4ac8ca71273192c3528c2706660cac15f84cd17da194c60d475d867a0ccc0f047518d521a9c018854088c30cf419981e287bf146c1ef801b0a2e11841c6852f0eba0d243548be10ea22f5420186a517ca157c270893b127a1a6c19f833d1272012c1e0879b0d861fb42db821d13a646ec061446188c224e63a88bd507be006c28d833f067a24e23aec75117aa0f7c00d851b067e0cf43ae8939818a2a344e9475d87be006c28b851b070e118650686a917c21a945f2875117aa157c1ef801b08c2146c19f833d008a) (ReplayFast.packedGroup 6 0x31493d89df14ae029c51e805318da00845a78197196617745e5927d02cb160c54e8cae814f1a9c3548c550a3629443528c57014e176c95b8c36814f029c28d8a51079e155c35386a918aa0cf419583330672027c06c866124f6295c146849d067e03144ef86a518ae1a6c6458a3900420592053c51b14a20f341e785570d4e1aa462a833d06560ccc19c809f01b2198493d8a57051a127419f80c513be1a9462b82d909ca05f434d85170bb22d0434088230d861ef4406862b0c02122c620846908d632b464080a70a25198635286a918ae0b6427286a718aa006c51b8c370cc21b2452b849d0fdd1c761dd8c968d93198435286a918ae0b64272817d14a21a6c28d833d06661de40a887170d9220ac34085570e39198652886a90a36045c596811b023a301462584cd0992198c330876d14ae1de48eb844d1966367c1e683b7147928de35286a918ae0b6427286a718aa1a6c2ed8499146e045c596811d18961334264864b083a19f4221c8270d8a110a51bc6a70d52315424c86a518ae176c16c84e502fa294434d851b02a21c4c38b86c50d921ebc41584450d020d241e68a3d032e0efc65947ef82fa0a34081893902a1110e3d784428edb1aa404f80d9165a263c4c8851701ba036c62083df0852122c30b852c82e30b64272867d146e18aa04fc6a914a20cf4199809f03c22df204fc6a50d52315c272817d013e1b0c388882306c61db4528898f1322146c19f833d03aa01444ef80c102e200323b6ca510d520cf41998a3d0eda07ac5be8a9d00ae32ba3b6c6a50d5229443f7475f8aae146c19e83330e3b079c1e78a9d147905c635286a918ae0b642728a510d36146c199832b008e0f3c2ab857d0cfe154c26682bf1485029616c80a389ca02860be8154813f1aa40be86a718aa1bf404f8a57093a0a3407f409f8d52027c5e5880d0d4e31543528339065602843bc80cb19da30dc24c80a305020f7c13a85cb0bed028e19c877919da0cac35386a918aa1a6c315860104ea0f7c5118ae081432944354851b067e0cf405089df020a0312050c6a70d52315459d8c41092a1ef438e86a518ae13940be8a510d36028c1868105165a13cc2898177014a028463640a3901a1aa43538c551676310424a80a30f7a1db438e86a518ae0b64272817d14a21a6c199832b0642041459684f305ea144c60282b9022e1d7c0b880a518d9028e354831b04322d3c35386a918aa1a6c3bc8105014618ba59dc6a9013e2f2c406876d0d4a315c16c817d14a21a9c62a869b0a360cfc19e80ed165a0f7c14082fb06421de408280cb018a30dc4ef8499043218bc0b2cb4f014714bc59d409f8eda1c7437e86a50d52315c16c817d14a21a9c62a869b0a360cfc19e85dd050e2f5c52b816509fa125424c8c41186e2f740768b2d07be0bec190817700fa03044ef809f01452f765288bdd19d9027e354830f013e05dc59640a38d521a9c62a8165092a310427e86fd17ae295c143876d0e3a1a9462b82d902fa294434d8c9501da2cb41ef82fb064205dc10c80a3169e00c4636475f8f7a1c7435286a918ae13940be8a510d36146c19f833d165a13cc289817100fa028406089de82cb1a9c3548c55050e1a9462b85dd0d36203431786fd17ae295c3af86a50d52315c3538c550bba08f4528816519da17fc5eec19717b7115438241658a5e1aa411e814714a2146c19f833d020a03144ef805302ca146c28b838f06a6035a3afc52f0d4e1aa462a82870d4a315c2ee82d909ca294419e8339192a1d7c0828c6d03a606fc5a74bd7850e05f424e80fe95f305fc57c4bcd8c0209d25dec6a725212b8635386a918aa145c677848b15c12d0635386a50896173c2fb4b31864204043b786ff90221bfa589c98f1322003252dc76f064129463548991131e003435486a5067a0cac0218a5103fa2ef4596808113be018c0308a3d0b062a746b84a518d4a1aa462b83330656010c0228cbb0d6a0afc2668cdb148730143298c4a86330c6419049e38d52146c1f985a2933705fc52147ad8dfe20443744781986e03345e547798d4a1aa462b86a718aa176c2ee8c3701962f2a3b0c8310ec11af6146862b0206204c1ebc7c50e050e1e2a8859c86c70b640aa43178a36145c18b838707ae12642ed8317168210dc28d8517070a006c35386a50d36145c19c832b0a5e0d8c2fb85cb0b9e1d44139848707be2e7c1408ab70c5e181c4098a510d5b1b240bf870302050d8e1d68d9f1b6635140c68c630a5e1aa43538541035234a400c834d0ef21e0435686bd0e621e1439681a503460d740ce819b04160b4c1b1471b8d521a9c35285f70a4615f2382c51b07991bae28986cd8dfe20443df442d886e03421ebc3d70d4e266c4cc8317168213742168acb05b2003428d8a8d00360f3435386a918aa012c034806302aa2e044f18715042e101c05786c78d8e1baa216c6a71336266428d800d00ce0f321ebc6a702fa05fc5658a5b1626031c63185e117990c5e5a086a70a360cfc19e83c9062e0f5c0bf818114b6278c01680c487af1a9c18b8999068610dc5a083c909ba146c28b833f06720ccc1eb84fd0a12124c24d8c4314b610b408b8705091a122492a85d3005a10cc00689e30e9204ec0238b31159630241f982f505b20544618870f01061b3438d81748e0b1a9c3548c550d36146c28b833f067a)))) (q (q (ReplayFast.packedGroup 6 0x1634576475f983230542b08b648ebb14848da835a8e7728f435486a5181a162c5b18561181d018e35486a517462c5c617808113ba018c0308c0d0aca2dba391c3c90af51b8e0af808d000e473c371471b82fa0a2408147178a9a165c1d387970fd11c165c791c117590e2e20d823101850e261c4851507151c0e208851e8b6b1a8c2da46ed88320302366c6a5053617c432246c985b219fa362c4a1252919862a885a486ab15e41aa433f892e037407f41558302014c271815483a705f416a805102a903162e78347089e10ca053c28d093a144c36680fe8063029c018804303a5029e28d80a7079a03120b2c5d10ccd031601886a5133a267c19f833d0666309c49e81e71706059402b8acd0f3e0572053c6a50062074c0238333067e010c0ae8acd0a360cf435386a9014e0dfc06289e5013e05f403e869b0a5e19842ab8a3f0fea1f14376819700a22e0c0298c2706d2145c2a081db24fa035a330c51b067a0ccc0f383cf0cc117fe39d81a48b070604146849d148202b2284c7230bfd00c60188cc287ef07841e68582806300c40538375067e1a9428d833d0186279419583f6814f1a943538c59013e029c298919b16a1029e0538dc31a4a1a9419c833304aa36341238bce87ef1b14599428b99aa332c3128cd8840b0a2c0e1414f8ba64712018c6a50a360cf419f803101862794195820503fa278a018c6a50d4e316404f801b029e14c45a886c9006200bc52e89e5051a1274203899b0d4a027c3538c59029e14c45a8802f13ca00c4364801b040a1614025809f080e1a943538c5914ba1274146817f0d36040c38187c50fea1d7c2d9414f8d4a1a9c62c814f07ee1a9438289e50302006c28487c50e061a9c62c871716a200c450d8a5c8e2f06a451245098d4a1c144f285090d92027c34d87f50b6a1614102470580361a943538c59067e146c19e80c1005e00b45a88a5d05161a9438b8c270d4e316424e804b133a267c006805f00c22b345c184e30e091c5e352899d133e1c46031800c8a13006c35286a718b2027c19f851b067a142428284070806279461380c1005e00b4037806d00962d4452e8b83159a0a2c382c2d515f11b2604f86a5043608745a8802f13c9081628d833d06560812362c08103fa2f0a1fbc6a50a36332c3648da8840b0fdc10286c48d930fcc1ee8c328d8b1a94619809f1786163c3528c330d522f0c2d1808519a11b0e3fa82c58f8a1bb20cbc21d080e02aa0a7c28b051a2d440188a5c814f288c36286c90d86029c352851706720cac0a785cb0ea2121c1398a5d17ca2e7c521414f8d9214bc352899f0bb21b0c0cb82c50e0a2ab4025899d001a2b540318acd09922ccc4f2814f18a11b2636182c5014e16ae28d851707090b1636286c3014e1a9404f86a70d36145c1a48b4108aa30e438d85f70b9a172c1bf84c7090e3144622841f1726317c6da85ab05891b1636180a70d4a1a9c28b8a8d1682115461c85f70b9a172c2438c45098e314420f8d628d871d740cb806903a5053e04f8407043a0604352869b0a36136408e814f0e2e1c443e288250fea1b9c2da80ab0b0a0f8c03e83f51865074e352899d133e0032053c197014e012c2ec8345155a1b2403380630d861b140e98d6a8d8b065c352851b06660cac1b482b90796302c3918a3713bd074e3528acd0d4e31640cb809f0a360cf419c8333065614c45a881d306d600c41e580d10fde154c22782bd0996277c4c846c38bb2027c353869b067a0ce43628acb151e26e410b82d70ac20604203878110461b0c37387ed015e28fc00d852f0a62074c54146c5832e176404f86a70d36146c0be84e505b2055456487130aae158436283cb17021ebc1a48455250a2dca364c6c924b52b262728363153a1a02364c09f0d4a149c4ce88fb16921fbc2b086c8955b027c352869b022e01140ab800d133a228c47d817d0ac22ab20b2c6a90d4a059451e4a438d4a2b6c5218c44955b139416c868102a22a764158a578f8a1c5a528c5cb0a59290e06f8cee8edb1db45628aad025229ea3b6c76d161604746004a378d4a17343344a0d86a60f4a4efccfb1b0a0ac46a745ff8d4a17fa391c6a5099a13242a985d50ccd1b2e365872293233004585811d1a0612f468547ef8d521a942be46618d521a9451e8583153a19823c0c6a5159a1a6c340867b09ae192c2668ac48deb1bd42db4779813e1a9c6048531168d1db6091811b16511b265de8a0c8cc30cf41998caf03ce19844dc805713a119860298055151d0c5e69f8dc504c23632053c51b067a0ccc0cb83cf079a11543b6409f94a2029c04f8197062e0dac382431794a21aa404f81970d4a315c28d875f0e0a0f3c22a8317186d027e1998a51067e1aa404f8ac90cc205744c786a518ae2644006824b0ebe1d246028dcb1896194c6ec85ff8aa619aa053c66114a2029c3648cb2814f029c52886a50d4e1de45ed85fe8ef31aa404f8ac906662944053851b067a03341e7876d83c21c6a364c6a90a360cf419f8a51018a277c3308c8b013a3354354833f14a20ccc04f8ac902ba011c58940a78d52146c19e833f14a203144ef86610666027c564815d131e26440cb80a68cc31aa404f8ac90d4a315c3538c550bb617743c040a7991632cc04e879f19a9027e52886a50d52315c3538c550a360cfc19e833906660cac04f80d90cc2) (ReplayFast.packedGroup 6 0xd7268ed2970d2d346e3c983a89a132fb440b4d05886e12cc2124d0388b20d7a680c0131c49332e433840b199533ce1da835099df484411c4ceb8eae1ada673c5d5086211cc28f4ce5852a191266cccd900e9326e2ea8c9b086133762ea843099b70d34510819a84f30f741ad427784f20c9413b4cd985d2078a666c36d19970dc428f4cc78372069265dc5d5089a10c423983650a3d32de13482611d8532ce25984591915326e250848c992f09a45a747dd8fba1f2264ac44b0861322e2ea8434990f0114640c157027d31b6909834c98c70f743c6835e98c308f48cf4c5f80261aca62ec22700ed31661d58c57a49e109262ac555179531462d4853498971ac409f4be3897e2f8a36fc263186519ae13480ea80b70d3402d86df0f0519a633585230cd12fde0d68bf6943b2874624c3db06bd311e008922c988b09a48d04c43a51e03aa620c721064130f68e483aa8ecf1c843b34c3b943a0d7261cc3b512b530de00c80111c7130ce123919e986309cc613c29301e130960dc87ae97472e8c2904c21a542306e21b835d183348642114c17a46e1ada60ac1050065304e009922c982348b4605c759233d0ad615a8c0a981f1734606c5550cdd302e15b8340981312c406a4c05876a2922600c23d0bf52fe60df8bf78022066a5f8c3ab17db11645f2c3d504cd2f8e1d5924f102d2f862119201233d2f7e123919f17bb47840cf4bdb8efa1f442b44bd7802a066a5e7c04524a52f2e1a1879c97871f2c5dec8050c192ebe08280d0975b1f0c41c4bab8e9a1afa5d2c15700f12e8e3d484229727493c1d44b7d808a2df2564c345194d28e61dd83a6904b1d6c3cc4819876a0d3240bc4bf084d20461ee835e900f16cc3fec7f10f791fe601680c28fe7109c259866e8e4b062c392414d82fa05320b8c69f02e1029e0bf80a68fcf05f456447df8d3e28e235ec6a10d791f5e0be92408f8b063c90647b982fa492a38dc49b0e350d561a18354867f05fc19f46c98d3e1b221b1c17d06c51d1635387448eef0a4413847698d4e4a02317c6a10c5d18b6350862c82a705f40a9415182fa054234ac69d0d291a5e34e86968d231a7434846938d3a1a4a054c181015118ae350862a8cf71a7c33d419b8316066a0cfc18b033d06760c5819c8333062c0cc40af830202ba055c181015516c635185b08b6f1a8c2db410382fe040a07fc17f01fd03f60bf80fc820305fc080467d8d3e19f2340c69f0d0119e634f86788cff1a7c33f45b38d4616ca38cc7770e311c863e28720800f1da4003475b8ed21d6a37cc7690df11b7e3b486de8daf1da436b470d8f721c3237bc7b90ded1b763dc86dc8dab1ee436a474d8fe61d323a3c7f30e8d1ed640887b48f3720943cd47d58fce1ff2385c7e70e151f4640387de8db7201c36d47c790321f5a368c8190da11f0640b87f88f7f205c3ea45218fa21482289c7c70a251ef63e085128f771efc28947738f7a144a3b8c7bb0a250c863b983208d7f1dc419040078d7e001a357c6af000d2e2e1a191ba82e705ec0b9417582f605d2056c181015908e60c78238834b06340d241a3831a068a0bbc17b02ed1bb60c386ec832f06040cb4a3f8d4628fa0edc4a703b51d260c187489707104495b4b81852e49da56ec7e9246902fe0c380be817b061c05e40c3830e030a060c187018105760c1815c8b8f1aa42e345c58d521712218c347086110be1a3842e88670d1c2194435868e10d2344c6a50d11192635386488c8f1a9c32346458d4e1912321c6a70c851a1e35286868d0b1a94342438b830e0e2a3b7c2e9254907060e0873f86421dbc408873e8eeb0c842898add0ee92df60ab81428ed71dac1904b5786421ddc3ba4b5587de099a5a8c043016201da5a7c18d23ed2d3602380989667119459947e58a4246a43f2420783ea423a100c201064e081a371c03d0dc52d1e0208b3d876a476a59dc51b0796333466383b50e7520c601f91fc8b33152c2cc474b90621d2a59cd1b30e4d17fe0c685fe966f063c9014b33897a48720b2c6a502c92cb604f86a90d4a2fc43288c2e963746cc3a94a4194823522435c86b1a652c5e312860c95db2bb45c34b138bb62eaa576c6a7175218145d24ae186be2b6e306878b10131f9c404481d8fce207256ac6a90d4e2cdc5d285311745285e50b8d8095a30ccc19586b5057d2b361f183dd1b612b2e69981f51aed285e6b184651ab908ee0c7823a8f0f20643c3835a8e4b067c2908a170e4928a60c58a28956f12f42618d02955b1a9c04f8c4f0a622d32546c6a90d4a027c624865117f52a0e91491a094bb48c48d049918d4a264449e8bf90c9e2fda4c8c6a513222fd2521c18f23a9069e0d386bb800e1aec39c4a419b2a097c6794a37831e2b42512c65123dd286e29080070d761f42502cc31174a163461649dd93ba337455b82631a69279634589da93c71a9459f8b3d0c9e2ce24efc35f000e1e1c40c86ae8f9f1f3c21349dd956e09841348ce48e671ccc0d249db9b020cf41958339066649744ed925e8b331a2c2cc47058d4e1c144ee86050c062e2a4eec6a70e0a0f7c3038bae933f1e442cc87e390321f8a18bc339065609cc18b83de932330ec3288c3c8fa71f4c290493d8cae194c0184823940a31323f7cb570b162d523f6ccb7077637423f4c5950b1e027a3d7c18d24711e063548b1b162e)) (q (ReplayFast.packedGroup 6 0x46ba4cbc54f02761aa44cb868b1aee15442ce83d5067a0cac0fe91a507de14843468d5c932f189409d86a90d4e0cf419589970a421e3452085510b3a0f540fe83ef06b63572520c33d065607fa512c6a90d4a146c1e6857a943f2b742d94a0598320d7a4f2c15f0119278e1a689d39442067a346c78d06b5177640e865c87ef07d40d1431794320d3a145c8db11c21634464413b8d4a0a2c2ee85530cca274c264831707ee01145ad813b068a1a34354851b194e15ec2be806f01220fd48f4890513b7244c2c5890c93a71774435c55310d517766c2868d0bba35da3e2ca2b0ee5177632585dd1a4a276a2eec32b06660ce419e925f0c960aec145813b0d4e1a940a78bc90c32131c6b1825708b212f45468b37084e1eac3ad919f047a1f142ee85f91af91f162c687c4862f1a346bb831713a618044f249d382760d1414585ab0a5a154c6c2431782760d1414585ab0a5a154c18b8d848f9f063c29043179b0204ec1a2828b0b5614b42a186a7067a0ce4199832b029e186422c925f1ac6063c18b470586d235aa30bcbb90d521a9c502442b897a109a18bc4bd0f9d0a2e5ad828b0d4a1aa4291857b075a33246a780350a9a1fa40c7895a857b185c615428b98fa04ec3538517057a00c45e0828b062e053c2e5870502760da42638bb7143e0da43538bc1013e0cf419c89d2862f1a9c15e8bc1013e31f409d833d06720c5c6d0836913a6371218bc6a7057a2f0404f8c7d02760cf419c842b06d20c5c4e9c5311b522cfa382cd9f08ae2c4a215cd3706720cac13989d31b0d0a2e15e8c7d06720cac2e8828b04e634dc6c389d31b410af663e8b5b0d521a9c352851706720cac15e85cd0baa1744139828b1a6e361c6d084571b3e09845c48b8f0bb62e42145c6a50d52148c2bd83c902760da42e885cd16b60eb429583450d1a35f419c832b04e60a2c69a8c9d1a8e34fc0c7842a85171ad428d8d810f3e0fd45768bb907c60a2a215c54d0c4a00ec5dc895a857b31f45ad813b06720cac2158b4923f609cc0a782670e0a1a94295813b068a1a3428d833306560fd4263879f057a2adc5cb87c58ca22ed2382cda51a920da41b58dc919221534612442b96b604ec354842b0e0a1f145124705827631f429583450d1a1a9c28d833d0672099c382861f1b4237746a3836b06d232340e883f51b8a06e43cf84cd13c51f165ad86a502761164242848123de29043e284c7097a2ed2520cd491bba09846ca47c596b647bc354868b0c9e364c0c784c7084e2e345d8442b98fa2d6c35286a902761a9c215814f0b96187c5c38b9514821f145dd864f098e2ec23e2ca4108b21a942c587c506c22e9a3e2c6a70c9e1f142638bb2972b3644676825f1a891f1632785db0f8a362c69a8421031a2e363d48c4e8f8b193c3e28ce904be34e25c3c6a9144b2e342c58361170d10ae35486a70d4a145c4ee8b8f1722289434587051b4a122c2158b41172a2e22512c9dd1bba364c5128d4697132f642c68b88a3fb097c52151fb8c2e30ac24085d6a3ef00640cd51ef9b761a2c6df51e9867a0ce4199832b24664972692cd850d163602664c13b0a56496a63ec3490d521a94291857d0af614ac09d83450a3631f2284c2b90a1131f651383cc989f161c29045dd8d4e00c462785dd0bb6482c8cf47c58ca21f12615c339065609d25e9c727234e0692565c7c70a6d04ee346813b1aed25ae35d81a48fdf2b34565413b82761fbc1fb837f234a25ac6ae835b18fa328c3c7800f0076001a5d4c33d06720ccc195922524b92e861f183db19912e1619e833906660cac6ae8cc324ba2b2e56592248fdf1a9c354813b0a82146c34683f1170a473463892330fde35725cac5db1bb12e1619e833903912cb636b878e8fdf0f6c91247238d521fba2d5c6a90d4a149c39185aa82771a3409d8d7695bb1fc441b413b827625ae1ed8d5c8b571aa4352833d0666149c5e9413b8b561aa4352833d066604ec2a9857b0afa0f240f0413b827616ac28d868d07e215341a18d5d1b0a2b744b5875c95bb2b74354833306561634327896516592b5637f8102827716ac28d868d07e20d0c6b58ad5170a04ec6c246ad8d5a0c8209dc6a5174e2ea44828333065619443278b9502762e825c2c51b0d1a0fc448286a90d4a154c2bd857d179635f41e4927d17092cb65968c2b02770afc09d800c97731fa435486a71772162c5e04b9d8b162e725adc68d1aed0fde35486a50a360cf419983f68fdf34943f78b5a9a4b1fa43548b6f0b1a2dc2642c34d18eb28ec1ad4c71867a0ce4199832b24b92f560588bd518e234440dc8d2497ab2f5464281af18e92f560d681bf1a7d1a363548bd48c4f087420382d909ca05f441587f50cfe1a042d985b70c4e1a3419051e7852a191a588c15d05ca035255acb1102362ad22b3c5a90fba159a8f0c5d5098a10ca8ecc30923af0a4c13951d58f52109a58dcb1b233d473e33e91c994564aca630c25718c147161da83510752470621b84b3086546d613081a4a35309a40d2519988b241ee21b84309d1b13146454e3984c608ea6e6c347194d372e1a3879e9b871adc385812e9b830b8c10f8340995b32b465583409b6f189429b4db3887e17a26d8c261233d36b631285e49b530dac0e84d8f87760ed47484d8d90121cda6a0c5a70a6934ce12b81a48cd711a43354d2988ca) (q (ReplayFast.packedGroup 6 0x24f43af83cf013e00c42b08005068a045c0b880670ede23ec00641718a3604ec49e875f0796027c274800502e22d0411b87050c4a16a46ec8b131ba51c16002851b027624f43af8705079508de002814f083a146c09d893d0ebe0f2c1b4809f09d237746e285a9162608da0b8c117006213243b682a5132605c42ed87ef0a3604ec49e875f079612fc1a98c349327010449e8b8701b2152400285170c02122c13383d5074e1e543ab8e391b1611a45f14171822e132401884e902e212fc3f74171958a294c146849d02e11fbe002851b027624f43af83cb06d2027c2748dbf1b6a2c4c2d48db88ebf2e1c51e47518d521a943a88b6516f2157c5bb475183aa1aa435291ab0ebd1cce0c58a188b47063439944e9800a13a435486a706ea0cf419c81c90a8113a609d8d710b461d4427447798372068a3a8ca231af9168e00284e9029e35ac2a786a70d4a19cc6c0862513261f2c8f187c70faa14dc6d6813b0d4e1a9419e833303c634640c88b7e89d335ac32584c70c960cf419c833306560aec0e58778800b0014354851b067a0cac1f981fd0b462f645668b84800b0ccc19e813b03c6001435486a70a360ce403e84e917b215045d081c900360dfc1e58b51177228945a989cb147a2d9c108858d080e16d436180ac89d331c400281ed17d631c419e832b03fe1aa41ea859d0a4a149c27487510f3e2b42274c33d065607fc35483d50b3a149c0028d6b0fde31c46e58ad1099a13a23a8c7ef000a131c6b584e986660cf409d81e30d521a9c352869b0a360ce42a08ba103921d441bf83cb16a22ee451289cb145a2d9451e8b5f16d22dac5b381810802087424e828d09d2135c17b82cd0ee91fbe63880050d521fbc91085550b3e07b41ea8beb9ad648946ae47ef8fde31c435a8047000a146c19e832b07e207fc04a8d6b17431aa4353833d0672150401781c88fdf31c428d83f324422f646ae87ef19852b365d08acd19a12f660028d6a9793097c8cf4bc3808e024a5e0cbff02362b0a4f2c03d13c92eee240843492eb04ec4ba8dd0976b2ed460e475f8d521a943af4bb9867a0ce4199832b17720eec65283b5177304ec6cd83b7195d2ede8ef819c976b1a9c3528c230ac22da25d9c4bf08492ec602083aa8fcb00641a645998fca16625d4c019069d2e9e21f834e974b478c5cac757233d2e460228ba4971f1aa435386a5067a0ccc6118c1d0ac2078c5b44b8d847a2e260ab80d6970f027c2af803096df2c0457980df13fd2d6e3278b0a9697158c2b08bea9693113c21849638a360eb42a483f50d5200fc5a485a912c52d2628d813b07960eb42a48d6b06d21d746ae4a178a92256a39dc13b0a360cf419981e7079e328c1dd873b1aed26461f18d76846f37540a78db8800b24f44c88005046d1d761ee922b140d08de35485a303da1524297833d06720ccc195925d23461eba002cd5d046e24f42a4852f0a360f541f98a17075a2f14002875c942f010c09d851b0a2e0cf4199838d0162078c03b4237932208dc49e813b0a360f3c50b83d51aba15245a28ca300762f1250bc6a90b4616740f68555142e2d161dd8ca2942f152450b86731b09285e19e83330d521a9c35283390656308c60f85310f5e49724c8c51b07e208dc4c8893d142e35746bb813b0d521a9419e83330b520f6c617856503c62dba50bc6a9142e35748f88d76942f357435486a70d4a35dc2d483db185a30bc2ed8353185108de11b8d7c9323146c28b852f070908de297851b0a2e0e146ae86a70d4a2d046b18991046e17dc50b8c1a9323145c199832b0b9617342438a171b0a131c15d899086b3180c1ac4b3f84c62f0a589c6a90aaa1674354833d06560fbc2aa81fd0b3d2bb63008694956f17442454a259ae234640eb8ca294030ae433449978666010c023815c92ef00d4006496392c6256a4bac3b51b4924f609d8d708fbb1f742b4486b868a14b21c3c01906a105960d781a2827704ec0f6833d065621ac0b2836903fe0e1c1ea8ba91ab905960b28d6a90d705946b5813b03da1aa435386a5067a0cac2a081a9127a07fc2a88387140215f41ea83ad03aa21ac2d58d11244a3482435cd97244a34da2d5c01919b51426907842282cb14242d5886b12ea059429789771b0a466c3bc49778a1216ac435897502ca47cc2634975831e1a9c352833306560a9415d82b90ba2199430c861b0966131422c82572406358a435c33d06720ccc195925e8b5704ec19e832b0aa207fa11bc6a70d4a172c2fb84371ac608dc6a745098d4e1a9443589970aa614242e686670cca17dc2fc82a5096610dc11e8d4f241608e2284c86b132e154c20e86a70a2e0ccc1958d811afa18942d584571aae289421f897512ee329c28445ab867a0ce4199832b068616ac55b879f0d6a497255bc33d233a04ea556d22f03452a3636087da932f265c6c2486b932e21ac6c243878d520e1a435c86b1ac529062a8852c8ef329043bc493d82761aa419e832b03fe07f42a883ef0b391de63bc893d1559290635486a70d4a290449e864f1806301c2988b4494831a945468a410a622d2c3288b4294831a9c3528c4d0ca22ff24cbc13b067a0cac6c089971afa07fc29786a90a36145c2a8859d07aa29041c28d5d16822ccc6b14a4194020eb42a886a90b3a0f542a7833d06720ccc19583ef1986281c3c9925f031e) (ReplayFast.packedGroup 6 0x4ee08e8aaa825b00dc91640fb97322e6c3278b96813f200c3ff408f8bd210943d487fe80d300641a7806194420672018c3d506b50016096893d02760cf41998061000a002415e81e302de01e45128b4511d50016030893d000a0d1409d833d06720ccc195800d00d2010c02381e700620eec38e8bb9254211342648cad097e1d42018c005068a00340348047011e14b419e83330276010c0f38997127a0184018809f235a198c3148cfa813f00141a2800d00d2011c19e83330276010c0f3893d00c21182047c6a506660cac0b84069874e01a40028ac90e0901a600280310a360fd4433832b0d4a0ccc0b64061800a146c09d83cb06d20f3c49e86a90d4a0cf419c83a700c205ac0348043057a072c0b7807317aa237c46d8561118d0186661893d0ebe35da018cce301b2027c018808f0d4e1a9459780050e760cf4199813b127a1ad43548c530ac62dfc0f38b130656010c0308617040627846688081177d023e39d808f127a1ad41da803101b200141a2813b0d521a9c19e83330abe15944c68c3f16f61dbc0f38b130a5a03ec1b58d9d237a185a07dc00501b21cec35380310d521ad449e855f067a0ccc09d856516f6079c589898d076a145c19c9255029e03ec63f8781191103ee0bf8005068a1a9c01886a90d6a24f42af898d07720eec1d88b8709d21a6c07d8b2b09f20c0c3e1851310721c6434b8363001a185c4cb8ac68e771ad41d6803101b224f42748005068a04ec35386a512ea1fb439d92a1194e113468584cd1b7e12fc411414f8d521a9c35287bc811f1ad41d684e9011e11a40a78975239636fa3deca550abe29620a7c08f08d2053c6b1445d86061a5a0a7c93d0d6a001422c826700621a9c352851b0baa2c4c1fa814f0abe158c0348b7e829f24f435a800500620d1409d86a90d4e1a9419e8333131a314c296856516f646f40f3408f88b21ad401880d9127a13a400286a90d4e145c19c808f092e11743de814f166a37741b4836b0fd2371492a85a914a91ef66df87ef1b75023e274845911420014133893d0d6a2e1c27883b907760ec401886a70d4a1a6c28d87c30f7a20e436386910d2a1614187830306020fd403e80ab126e157c5df808f13c124de35486a7165522866348c670fdf1a9c8fc47e9800a2c4c6bb47819716185a3b7c5170baa2ada30bc5850062146c19e832b07ea080c30b475f87c6258a35ac4e91b0a036435a873b8012027a35ac0050a3604ec3af83cb00621cec3b78361244200141a2833d06562e2c65382030d6a185c6a1476f800a146c1338b8b074e0fd23afc031127a04ec5c7473b927a04ec35486a70a360cf419983cf03d62ed2399c73306a100c606c8031013f00141a286a70d4a0ce4195809f001a14ac13889370c362772391c7cb0f8e3142388c82f0d2d16be5588b0d02362f9a230c4c908c21d42031c4c5027d00c6002803100c604b42d7804716261c1628d83f5198624f44c8873a8b5f0cf4199813b03ce146c1e7893d0d4a46dc33484c919f618a45dc85af254118a635486a50c521c145a58be88e0b1aa43528ab50ac22c3c08d8ab28c532d7c543811b15c916be2268bb888c3358c25f8cfa80c713a403183a71b090f7e5308ae702462b8a1d3cb13000905c62ea816c80c7018c6bb413588521322031c043067a0cac101851b07ea011403187811986057c67d406387c6330a018c031127a001409d851b067a0ccc195812d02e2265c09a8749026e019c03284c916260fd41018cfb04ce10a49508d770e460e9c0318b3a874f1fa45ac83a6826b1a94199832b0cd204d415c43a78d521fa45ce40638d4a057c0318561163105c60968005068a05c400682bd8d4a08de293852b0cc905c60028345001a05be35283330656149c295866702720ae20b6c4c9140105ae09d851b079e2e2c1e5412d89d2361204fc93d000a0d1435486a706720cac00680690a5609c430d89dd11ce1584499406f9056295c0a8406982761182018c0d90062146c09d893d0ebe0f2c002833d06720ccc195836b24f500c609d851b127a1d7c1e7804b013e00c42b084e90d3605c411b8069142227cc517817b05b213940a9806f0e2a295c91f89ad0d8e20ac10e8407032e19f40b5816d064218a43b94069846e05c409d851b127a1d7c1e7804b0796027c018856109d21a6c0bf828d093a01a40b7816b02da04b415e82d909ca054c52b923f064216bc3b942bd951e01bc4dc412d82da05ac01f849d051a05fc28d813b127a1d7c1e583cf00962e1c018809f0a921a6c10e840701060e9c3cc82bd0f7a1dd436382d9015e22840968006857b139426e8353157905be0258a7b05b213940a98a5710560d4c33e85db163d01a611b81710276146c49e875f079e012c04f80310ac201a45748a7b00de0b6427289c702a6065c363871480d31274146817f0a3604ec49e875f079e012c04f803101b21a6c19c832b01b60f7c15e806900de1c1410e8407032e1ba43638a0b02de2f34315416f8cee19d435f816f0f791c16002834510ba003215ec51b027624f43af83cf0096027c0188561000a0d1447d8a8f05b213940a987150d8e065c38889d0846f146c09d893d0ebe0f2c1e7809f0062158406c80050d4e1a94033807100da2ba451789d101b603741ef8b75057a0d841a985f716e2024c5b980830bb633520b8c51b0276))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c59186a5164d2b0633a811b030e271411e82cb02f2060c28e832114ae05542d78ac123862c72560c183030a2b4233ac1830662061433a8ac30d122b04069c5f10bde034a356c02104321ab2560c331030619d4561868914e60bd41ac851d06762b04146849d17c6172455f8c0305922c7c5454c038306061c4db821d093a0a3435085d902f22d5c40a862f0a622a0419b833b03952fd66ba8d670b5235ba5f1c18315821a8419886870d12176453982f5030e26dc44c889702f2147419d852f0e0618bc2e28815157e08745ab82c903c62a2a33ac18314e60bd41ac8671059a2f8c560828d093a19a433a4beb82c603fa33ac69f0306061c4db8a7301f605e428e833b1b9e1db427c86750a5e172455f821d0b52347233ac18314e613e434f8187136e05e45f58abf043a101c5ab8775102a19d43174beb830629cc27c869f030e26dc0bc851d067617142c28697106a20e441d8a0b16ae18bc107867515261f0c2cd840115712f8e166869f0ce2060c53982f5030e26dc1ac80fb0a320cdc0bc851d067619a43b68dcf17c6172432386491b8e2afc30085d90b5208743498833107628ac5ab867d050a137454b8be98be62aea5f1c0fb0306061c4db8761191e008429f8a808ec3061c0c2853f006509ae3b5876104d52f760c389c1043a2c12554c183160e0474554413b830604ea4f6c183030a27b408e89fe97b32b0408d8b24975b046c2728b2686b3060c0c28a09023627c207dc3310c961a1c0c381830a3a0cec3b68bcd177e275407d8359043a08645fd8b430c9b14f42e4435983062a94198864b0d0e2ffc27282d9160613e4181869d02f2147419d8bad06422d5c41d88150d3218045ec8bfb0b9214bc1ac853917f90d660c18aa50662192c3438bff09ca193458184f9030a292c0c389d50d3a22840bc8603093a2fd43e1862f080219cc1ac8bef06c236aa5ecc17916ae1fdc0c28a4b030e275428c8337080e2aac3ba852f093a191c5fe4bad960613e418181851496061c4ea869d0a320cdc0bc828904fe0a341428b4317a22ff45e38bd717f6101c29f8647171e180430a8bf30d322fd42498bac97af147419d853b0b9103ee198864b0d0e060c3b68bcd177e147419d85850b8a2fec2c680fb06760ca40ff4bd581b609fc6208176979b060c32b8651029d2efe0c1864f027704ec5844bb996fe1e3c1ad4bb596f20e3a5d0c17f02f6119c0724b9d82fa05ec6e14b9b8e1204ba5cccb99190606bc6394b99835a06fc69d43c1802a00641e04b8f853617cc3244b878956115a5c2c03d000d2dfe0c6800696f701045f14b798816099a2adc55b0bd12dde0af80e296eb0bac10f81e096e717442a9866e96e31c240994b6b8aa61734341866c96d30f8c8e84b678eaa1e9411c8425047a10dc06b4b6583ca23aa5afc34d07260d6a5acc5450f911fb617a82b30ece05d23f4c7e9083a13243f68b0e963f0cc419d81e28fdb061c0c1803500e600d40c1813d03aa0a943f68183030a2c7c68a4b53a42e1e8a5a5c1d717ad2d162e586208acf15142b34b4188b203c259dd22f03352cd60d685aa965f00fc65f4b1f963e2cae11e80ce963f000458ccbdd04711fa60c18331065200d458c8d6100c61fa258cc04119ed2c4e31885f8961f00ec6504af58792354a387c15102e6110438749e38032278a574c0ff0dfe296a30bc30b061a185c0504ae785b219f2374ca0b0dd12b8e675823a95a310dc0694acd8102324a563c625069e28f429b41e98982109a0f2c1e5065e07a2562c3dd13bd016e1db805a957b00cc2508ab7883205c255ac3e506b52ace005822d04420252555c21d080e16d23d6c28d093a04043d680ac953b0d1c1a28a8f8942121a546c08105fe05da543c3af07661eea53ec3430d060f2a53dc28d0c552966260842494ab108c529d20f069d28f640187d894671a0c3334a2f88ce108a512c157027928065008a2387c60f748a74a11886e0352500cf2707b63c7a4f9c18f031a422a4f0c43f10452776334866f0b9a1a224e8c4bd18b1272e3e2867c938f1b443bd834e9373105c2e349ad8f0a1efc6284997890a03ca3a3c7470ec9264e14b80d4932318943b4c7690a6d263625e893c92eb127c06a496b89420cca4b1c3e3075524f61d5924f084d24e68f386130a5924de3be8793140d237e11382dd02dd22860c78d4c90470d443ffd20f08491fbe233921c8fdb0cdc198833b0652497a3f4c2bb02791ef60c1818501a11e060c3818500651dbe206859b044a171a3b4c78d0fb11d7e22692a106fa0cca37cc0eb06be1be43c74751893e05c239dc54f09860eaa38ec18d04be25aa38ccce50c2649aa382c61519c91c0e2aa879c8a1b140c285850d0ca20bdc8e746c58906174c21846b5853e1da2267c4cf03b1054e27280570aca054c54e867e8d630bac2bc86868d5306e429b8a8d03491a9e25084af01e51a962e2869b8d0e15543ce868882b7056c0674629890a099a30bc93901fd147e25886488a3716e42ce451780f201d411480c289d3035c068829924a911862dc857e800b00146e043a7800a32ea1b1c00519990d060028cca867b00146254339800a339a15ac00505690cce00287028657001436242c3800a1ac2160c00514f90af60028a3282e3001428f416f800a0d020b6c2c106460b0a0b5c15f04c62bd20a7cbc1164d) (ReplayFast.packedGroup 6 0x171434d8a7909ae1a7c0bc85130bda12ec0c18187135e06144f381eb0c9a29dc52f828d0042040a25dc1850306279c24e81eb14ed0c2e051811f0252048c0c188851106147419d85c50d3629e4166869f0b0a061c4d7818513ce03ec0bc84ff080229b42cd81eb0eda298c53b82f7041e0a3468e40a3823e03ec0c3817903060cc428e833b13da19d44588a69138222bc56080a315520a3418584ff080e10045828afd0b8a166c35285850eda2bac09d8301041e0b6468e430b823e27b40518aa9093a0a3456081830cea29a426c8187138205e43b684eb0a260c2c25d80210c9a2b5a185c11f13da028c554849d02f2060c33a8a6909b22b043b684eb0f861fd441588390a260a340908187138203ec4508331160a12ec00e922d0c4e16a42c28a950d2e1a44343830b0c4a19f409d4627989e2aaa2d4c1870cea270408f89ed030629a40518aa9051a127456084d902f21db427585130976007458287c3024203ec45083310b521a1c4ee8543143516a60c1876d027619a431385a91bad172600d81d0897717b408144978976047a051cac10cea047c0c185c9092e028c33bc4eb0ed9125e33a818314d2047c4f68519066e126c24b8aff16021db40f58bdd0cee1d843238649171e18542f78aef15e604ec169828505fa1f5a3b0c1eb17ba2c142e4818713820cec194852f0a7e2b5c01080af058a1fd42da85850b1a07fc5754677830e27040c18a690a3a012c0298a0d15f507ae28e833b03d517260c389c10a3a0cec20385c88147047c0c1867514d213640bc851d06761f0c3b98513105648fc94e85ed0146172658281eb8a721722051c11f030619d4534812109b227b407d83310cee1764344813b0d9215841ef818314d20b640f5804b014507ae198833b03d519de0c389c1030629a4450833115ce2c2434485ef0be22bfc577828505a22c7a33ac11f03060cc40c286770d1219d40698aa88ceb060c08f811d0cea2a9c276876d0d3a0cc433b86890bb227b4146849d0ec22a445fa4761830e060c4d88aa7080e05e428e852f0c5e204c3e184d509a62a7c8e18aa28cef2a440c38183023e04744d88675154e101c10e876d0d3a2f8c27689ed01f605e409d866909ae373c6eb85a91b8e1d84554828d093a1dd43e18677102618ba3b0c187030626c43b08c8f004214fc53f4a91830e060c08f811d136219d45538407043a1db434e8be309da27b407d8519066e05e419885850d2e20dc41c87f10b6a14bc54a86870276135c3e1849d15522a443244a95866215544ee4a918bb220cc515883902f2060c26b867d0f860b4c24d8a950be62a8a33ac1830eda1a745f1811f023a223444584ed13da03ec28e833b0b8a17242c2852f0d361a5c09d8669106a20e441d84d71b9e282c33a8539155119d60c38183136205e4146849d0c5e1f0c33b840116ae2a84107859b1521047e0c1811f16062c940c1811f154a2c0c4a389450a3a0cec56f8bfb0b8a1a6c5e082d909ca16140c28a4b0cea2ff424e828d1582061c4ea80fb02f21db427c8697107220ec3e18b570802083c5f7859b172d117627c845c8d370cc434d4adf830a047c525867517fa12741468ac103062a940c389d5160605e4198833b17d605a416a81e316c105a60b48407043a1dd4190814b058a0f5c0cb815f01fd05a610e81689397087424e828d05b2272c0b4c16902c62ba2568c3d701fd272e16c84e5080e087424e828d0eea058405346759582047c0c28a4b0306061c4ea8b0301f6146456f867505120a145a18bc717ae2fec3b6840709f21ad40c28a4b03062a9458181790bb217cc2f88bf31782137c24d89ca9583060c38dc69d0ed919d608f8beb15be19d40c28a4b03062a940c389d5160603ec28c833702f20cc419d832125660b141eb8a2b15a22d0c010871b17e62b043448649178214e427286c917f6101c2b080af16c2012c0f54ad1823e2fac56f8675030e275407d8bd715a2101c5fd4beb96062f8e0c18b2586061db256fc183023e2a94581833105a20b645e38be317812b460c28a4b03062a94581851902f20c8495983d714561ad45608bf309be126c5f58774958317642f78bc109ca19f233ac18713aa086410e8b4317ae2fea08fc0fb030e05e40c183590cea046c16589c5023e13f428585030936127458e8b250d5a1db43d88ac316ae086410e8ac115bd2b0e28c8289050a2b7c57885f30d691ec628c8337107620b434a86010c8a17642f787b08d5b060c568411f8cea046c0c1811f15be1db41ac8289030e046c4e282cb02f21a7417b86ac823f19d408d8187138a0d6407d817903060cc4561811f061a09fc146828515ee2c945788bd71646101c3b6868f0c02185459084f10d2a20e43e18bad17c717c4344468f8306046c3b68187138a101c1658519066e05e4366864719ca2eb459386690a5e17646ed867d105220ac3f887c30d1e2aaa08fc183023e2b4617b876c823f19d408d8187138a047c10e8ac18c9a2c8a3d8c67d164d047e33a811b15822bc41ac8187138a05e456182cb14b61bfc190864d1646295c5ab87b1105a047c450833115a21a242ec85f5163a137c58fc10302aa111400e8c6c95a319d408d80fb03060cc419d8bad164e1b242b081e307bd193628e833b0c992b0e35186a116462f5c5924ac18cea046c45d88bd0662147419d8ac10d46)) (q (ReplayFast.packedGroup 6 0x60c28e833b065206144a389451606292c4ea8119029a066418e864d0d4212740a4876d060613e40b48bfb0a1614bc2e3855105a22fbc3b78b9714a2083c0408bd504e6189a168c1790b522c0c0c389d5030a292c18e864d0d4212740cc81190306028c3b6830302d22fec27c814d0aae1004041814b042a2d842ba814f09ca1f0c415868082971afc3ba86c7029602aa0a4c18514960c74326849d0d42066408c818713aa2c0c2d48179030605245fd8b2502d1052658185a903062c9418e864d0d4206640a68119030e2754051855702f2060c0a48b5705a220b45b08051196201ec2b9814f09ca1a020a4c18514960c74326849d0d42053408c818713aa2c0c2d480a30aae05e40c1821516c205242bb814f17ce1db42728681080a13e43e2450b8d42155c3ef862f17fe20542ba8b57042a2d8218ec199029a04640c389d50b52028c2ab8519066e05e45f5831d18ca192429786f50a722fea18ec5a917d606640a68119030e27540c28a4b1606028c2ab817903061db434e831d17f608740b48b570a06126c4168bf30d0217bc5ff431d814625144a387d68333053408c818713aa06145258b030b52028c2ab817903060c7414682850c9a2f1c3b684f9033217c42f9814f17e6139424d86810fce20ac02880530f862d842d784070aee2fea0ccc18514960a34326827f0c4e0a245a1831b128a251c0518519066e0cc43a2871917f61a140cc814e829b06145258945128e028c28c83310bb215bc5ff8685029a09fc14686270e3219320a6c18713aa05345b08215023216a40bc85eb0a16140c0e98a5717d60c822f5c0a3066217642b78bff0d0a154c4a289470b5214640c185eb09c6137c2d78bf306a6115c30bc5d50a5917ae0c389d5030a292c0a68b6100a208542ec8119160616a428c817903a62be43898a5700421bfc5a180ff0d6a058432686a1064115be0c389d5029a2d840288215030a292c58185a909ca15bc326849d051a1ee40b086168adf17640c389d5029a2d8410a819917f6146419b85390c9105362ec8119030e27540c28a4b160616a40518519066e05240a7869f09ca0b4418d8219043a2d0c5fd87450aee19345f3849d080a014c050814d0e26058c37f80fe85a305240a7818713aa2c0c051851d03322fec2bb8be7080a014c16886c7015601f40408083172e2fbc2cd83f485a3061c4ea80a30292053c0cc8bfb0aee2f9c08c871502a9066634f818713aa06145258b030b52028c2ab8519066e05e44e584070c9a19245f5852f147e1fd43fb82c50f761ad45a141498232061c4ea80a30aea15e45fd8be700a6138c0a48715014105260c389d5080e087405185570a3a1b1c3f881970b6601f41f1858507ea2fba08cc5a9160604640c389d5030a292c0518313062a0b540a482d105b22d845e38bff0aea2fec2b7802103322d0c2ec8b808adf061c4ea8407030a292c05185570a3202bc4cd82c5093612743fa8bf30c9a16dc2978b8e83332d84051856f178e061c4ea8185149625144a388a100420074916872d033214b42f58d2695331a0420287c48deb087420386f4952b060c0c389b7154a16a40518215043a2a2c2ba8806952315cc5df47fd880e1ff451f4a638b52298c05185d90aae060c0c2876d01a6060c534830309da061c4d88519066e04ec5df84d70cf22084414882f0fe21a5430086470a5e28fc532c539154d298e05185d90b52155c28c8337030e060c0918129135e1db432b84eb05ee277453c82cd0cf62084414882f0fe21a5430086470a5e28fc506c53914e927760c2818301a522160c185a90eda29cc17a83590bb205e41558bcd056217c454b828525664a24126480783062afc08d8b228faf1a943b047bb80420a24057814916ad1d8628c83370a72191a352c51d0676172c3188a410b8d1a6e2a88a508c9b16a43268bfc829f16a40c1814e8d230bdc34a4675a3d60692326c18317b1189e2d4818317a22bcc08e8a988b8b15cc2ce45a98306050467b455f87aa1f32286c5510b72167a27fc5d3248912ee10e85b2892f0874203880683d71a2c30740a3830605040518cf683cf18c42a0411f88ca281207dc0fb0ca6194459440fb96b62c0a051c519066e061c0bc81830662061407d811f014604a409189e7135e07ac53a86a3043a101c24b81e70b0a1db454a82f70d0e1a5c53c8833106e20bc26b82cd14561fc43b8867d0b6a12742ec852f0c9229da185cad50f75079e24b8183023e028c0948187024626bc0f58a75080e0874351818513ce03ec198851d03ce1a2453c84d7059a1db433482f71b9e157c535830b0936470c537430b830a060c4f3851902f21dc43ba882f04fe0a3434a8a6714ee180467241e7892e060c08f80a30252061c09189af03d629d4203821d0d4606144f380fb02f217640f38a7909ae0b3433e882b0f86126c24e8a6f14ee17cc532876d050a14320f3c5d9092e060c08f80a30252061c09189af03d629d420386a3030a279c0bc81e70be217d453b8a6f051a127426987bb141618bc2978bf483cf0cc424b8183023e028c0948187024626bc0f58a75043a1a8c0c289e701f605e428e833b0652299416382850eda0bdc1908b57058a20ec34b858d14c6080c03e819700960f3c0f38a6b00aa0f7a0f5c11f030619dc08f80a30252048c25d830b03062214441851d0676) (q (ReplayFast.packedGroup 6 0xb143fa85b70231053620381198a722c1207ec0d30b52028c2ab8519066e061c0c1814d14c619240b3811913da26c407e814f080e29920a7c187030626c453f80210432053c05640fd830e060c4d88a7f00420a2453483370a321924297855702be14e45538a3f0fea0f5c07e414f830e060c4d88a7f04320cdc28c86490a5e0b143fa85b714c9046619b851901a6298c324852f023218042d481830252053c50681830b52034c0948187135e028c2ab8a3f0fd620bc3b686570d21059e2d480d3029a146453186b4829f034c2d481830ced05360c18aa9025229da08cc0d30a320cdc531864481a716a40518519066e061c0c181191132225c55289b701a6086410e8a81100e053432687450a761a94323414d8232034c2d48183154a061c4db821d100e053410c8a81063629cc0c289f1065212740a7810101b2036c3bb8a9a829f04640698a95029e060c0c389b7042a2a2c05185a9154a087440385771562138418a85570dfa28ac0b4867e82ab057c0b386eb020105360c18187136e0864540814b866e0cec0a4c01b2545034e0c1811914e606144f88aa50b5205240a6815f01a60c4c1638a970296193424e80ff030604640a6807d14e6061c4db808115262a942d4876d02aa059c17a86fb105e080a069c1830b5204640a4814d14e61db434e815502ce057c55282f5030a27c428c833702f2034c155864d03321dac52d882f0dfe1a540808601093619142f78aba855712741468b3081a705540c1811914e6061c4db814d01022a4c2d4816700fa052455282f5030a27c40bc80211502034c32686a1051a1dac417876d04070cec1948ad90d2d05560c18187023226dc539814d0b52057c0a48aa5024a0bd40c289f1114205e4198864b05561a143b6869d0caa2214326849d051a296c37f8163020105360a4814d0306046455285a914e6049417a818513e2061c4db88a102f20cc40aa864b05561a143b6869d0caa2214326828d0d7e1b1c0568163803a286a0aac18302322a942d48a73024a06144f88187136e22840aa8021003a48b439681630592066c68a4163830a060c08c89f10292061c4db815500422a04069864d051a1a8455285a914e62284092801d245a0bd40bc83210ed6296c390882f1416080c051818302322a9453982f5030a27c42d4833702f20ca43b68b7309f205dc5ea80d902c5080e0c28183023227c454080d30c9a0a3424e87d9154a29cc17a85a911420cc434285d90c5e1db427c8697189e14d2069c1850306146406986b482ab05240a6818302322a9453982f5030e26dc0518519066e05e405682c502aa080c326864503321b345b58a9718d60b1c19042038306061c08c89b7029a29cc0c289f1066e0ca43d680d901b6058e13a8a9a82ab060c0c38119136e053405686e5105e0b145528a7305ea06144f885a90c02055432687ad02c61a543b641558292060c08c8aa514e60bd40bc819904060c8416381548407060c38d85a8833306140c1811913e20a140aac14b152d05260a6818302322a942d48a73024a0bd40c389b7029e052427d84e109ba16bc55d81690eda19a40aa8203015a1b940cc882f15d9080e0c2818313e2061c4db88a1003a31b40e9c3531b4506660b4818302322a940a782cd0d3e29cc17a818513e2028c2ab8519066e05e437382c514560c8433d828d0bb219143264155830604645398187136e0cec194807d01022a4c1018119030629cc0c389b701062ae40408a930b521db40b4814d154a028c2ab85850b36117450f88068293060c08c8aa5029e16a40a4815482d3060c2d4814f0232052455241558306046455282cd0d3e053453982f5030a27c42d480a30aae146419b81790cfe2084415882d105e2d5c14682850c9a2a5c3b684f90d2a1f0c300849b17d219120a6c18302322a9453982f5030a27c40c389b7112e22642d480a30aae14640bc850f0a0a101420385af100e15dc2b58573029e141c0a6867f105a2d5c144827f051a2a0454d864d0a7624e20a6c5a903060526328876c823316a408c814d02aa1ab40a44155830e16a408c811b138a028c0c186a30d3e201c59385730aea2c3403d805318b505360c385a90232046c4e2821d100e028c0c1821507be15dc5868575175a053c165855701f61b244158a5702a905262d4811902360b2c1ac817903060cc40a484fd0a06126c24e8b1d0c9a2b0c3b68b570f62192c5e685ef0d0905262d4811902360d6405185570306052413f828d050a2bdc3268af10eda052c0a78bad179a1b244158821105e05342788b210c2a1d843478806829b061c2d48119023627140bc87c3080e1a5440386010ec1052e051851906621b342f88b730d0905260c385a90232046c4e282cb06b2028c2ab851902f2060c28e86bf16ae4acc19087f1105a48fc1eb8149029605343ba8bad09c6137c2d78103163a15cc00d8353100e0e3c29786f4829b16a408c811b0596028c2ab84fb02d216cc403814d030e16a408c811b138a028c0c1857503a60f7a0b4c07d0b52046408d851d0b0a0f9c1fa8b14829705e408c82cb256605245ab882d0d7e1b1c0c385a90236271405185570306052c05584fb00a2014c1ef85af0af205360a780fb0cfd05260c385a90232046c4e282cb0146155c0c18405080e16bc403857707be014426741198b52028c19b818702f2) (ReplayFast.packedGroup 6 0x1502080c327066a09c207ec40701561b0c25d40fb88da0d7207ac21f03f9034e163827d0d7d029e2c785b48147198c15d401d830616a400e876c809f01540ec401d81ea16a4069801d024606140c1812913ce0a3424e8187135e1a84051855702f2195c27582f7009e29e426b82cd0cfe20ac41687c316ae1014203821514d629d42bb83de809f007417b80d309d6195c07a85a9024606140c1812913ce0a340c389af0d42028c2ab851902f2147402784d509a629ac53785730af229d41ef821d05921bd45ab852f10761a5c34a83530b16180c1c28a6d06c229c2027c0a30b52034c00e81230252013c17b84eb0cae03d40c2818313ce0a3424e8187135e04ac35088a1066e05e419487710a2620bc2f686970d2a18043028a670a9a058c08080d904e9013e0c18187135e10142038a6b0ae629d200ec0d3030616a4051804f16d6029c08e88af11621db42758187138213642ec80f513da1274350855702f200741d6840500a61f0c26184bf105632d46de867900f6173c938813a803b034c2d480a7023a060c051804f0eda13ac0c389c1024213642ec80f513da0a3424e86a10aae2bec00e814d030e27040bc8b05080e0c2a00ecafb030e270424e86a11142146428e801b0042007456b922d18da03ec081838f101a0d4c94e844515fd029e051804f16d616a406989ed1142061c0c189b114d2049c053801d01fa135426984b7153e31b40e98aa281fb034c2d4818314d222840c389b113da029c00e8127245a0084051804f0eda0c0c27685d901ea0a3424e86a10aae05e407e8103102620543e18b57080a101c54f8aa70aee15cc28341038fb20a3424e86a1114205e43178535189e125a07ec183030e26c42d480d313da029c0108a7f043a052c55340a7830616a4051804f0eda034c53484ed030e26c42ec80f513da0a3424e86a10aae05e405380fd154e040c18a8215150a15dc2ba8a9f153204ea081c18302f227b40c389b114d213b407e8aa70606053c202811915222a7a07ec21d080e053a053c5a90146013c5b580d3096e12d40628dbc809f03d42d480d313da0a3424e86a10146061c0bc8183014e13b408e89b101fa2a9c10e8407009e2a14081814f09ae135409d8579153d040e0c180d30b52029c08e804f150a061c4d8812713da028c450801d020604ec2bc8a9f072e286a081c0d30b52029c08e818313da061c4d8802114fe006c07e8aa709da03d424e86a10146155c19b81790676135c95487fc809f060c06985a9014e047409389ed01460cc408184d709aa134c25a813b153e2a8c342856d02aa028c2d480d3014e04740c18187136203f45538407043a049c07a89ed051a12742ab88a10292057c08087010d8e1fc43b680af0b66161c0278a1a82ab060c54f888d1116061c4d888a1003a31b429683530baa36620a4c187030626c4203821d0b05040e0c3818301a616a4053811d136203f45538407043a13b407a89ed051a127435080a30aae05e40b387fd0a2629fc29786ef020605540564103866e0cec2e440fd8306034c2d480a7023a13b407a89ed093a1a84051817902d2058453f80fd0a2617b44f6828d093a0cdc19d8149020503f606985a9014e04740c18187136203d44f6828d0d42028c2028a9f0aee2a1410a876d060603f408c4161814616a4069811d02d2061c0c189b109da03d44f6828d093a1a840bc8167080a2a7c2b9813b02c2193c3b64161823a060c0c389b102f227b4276816902ce101454f8573027615dc28380210432155c08c867f02c2209c37f810082d3060c26b84d5027615cc54f4167804208640a7c1550a261bbc0564119830e060c4d8855702f214142028a9f0aee15cc283813b16ae20b433f40a781ea16a406989ed051a127405181870306270453484d902322b5c01080a7080a101c57d8b05029b15dc1ef82d500a22be208cc187138216a4051818302322f7410a83df0aee2bec20280a68233034c0c18a6909b2061c4e080f50b5227b4146849d0d42028c2ab81790eda13ac07d80fd014e1014203840115f62c1457e85770ae61dbc1ef813b15d60b5433f83012391029e2d480d303061db407e84eb14d2136407a89ed093a1a8405185570a320cdc0bc8331065206143e1882b0d9204ec342855316e619bc2ea80a701b209d42458b6e81fb0cc43258685177d03ee0c389c102f214bc29e87fd160903d606985a90a3203f408e8123160e03d435a80f501a616a407e811d02462c1c26c80a30aae060c28e833b0bb227743b6813b09d62efc16c8681104220bc07d830f17ba1a5c29d85850b8d03ee2ec80fd0b52034c091811d160e277409d82d909b2028c2ab868110521fc4410882f03061db45df84eb01ea061c4e08519066e03ec18686950c02191c297853b029a16dc58240fb8bb203f42d480d30246047458389dd02760b6426c80a30aae1a0441681830eda03d434e88b1115e146419b817906760ca45ab83010a7e2bac32385cb148207fa07ac0d30b5203f408e8123160e06144ff81871382028c0c18ad7004203d45b589dd0eda2efc3c08c8e81eb16a406980fd0246061408e89ff030e27040108219160e22c445780a30aae146419b81830c8a19240a68119015e014402983df15f615e42b8852d0276184c30885d101f62dbc07a8cf08233061c4e083370a3219240a6852f0432)))) (q (q (ReplayFast.packedGroup 6 0x197258ec54d2235277623486f70f52277258ac2b114f52c362348263031e1adc18792370eae03ac0948e389613098c2348be083d7152c0f54b058b9a49aa581c54d0abd118e0c78c6c887b118c21e4b018d06199257fc6830bf92bf613091fe95f70edc749455f8a421ea42af4af98696286a57bc4c90039157e40b84bf0082157a578d09d0a96425a577c54f22412bb6158912095d710fc574c18f06b12b9e2a7913c95c7153c8994adf8a9e15348c84adb897e315c2cd41cd893a073253dc18f14f52b66158913295af063c62f86b7061e2876384875714392b562a78ffe8d7f00fc35f4ac7831e001c187879917e12b1611e87ad0bf51ece3d984708abf11642af8266958710fc904431d807e0c72560c54f0a9a3f2255fcbd303352aee18c862a95733dfc131909a8c2f155430b4ab184be098c86549dd93ba19aa553c03d02be2a9c35b47b9847a1ee2555c46904c6063c8f18a43246e481c3358129084d201e00b8806887b10f421c87749553188c6004aa7a46e03aa0f5d1e3101207aa552c4690ca238e2551c03f1de52a862e58a9e90771a640bb86cb8d9620ea54fc6310bf52a6e31886189533130c1d44a9788b22d523ddc18d0f752a4e3388a92952b0ac48304a93847a17f20d3c25f034d2a462428b548d77062c0d786ba85571a84155471b877e1c6a545c2a504752a160c692149503097c608408d83ea023253fc0b902dd29ee12f8ae294f3004c63643c7878e05c253bc54d0fa529d61da871894e70eb43f246bb8d760fda1f5c3eb02e129c61da8a3f831628fa537cef307de425a386c70d04750e6600088030f520e641a84a6d864e078a533c0411fed1b26364835094cb15341f187cc94c715348964a5b8a9a14822ccc54b0b31294e0588074949700648274a3f803231b250fc4bf168d287609980e1047528663d4880a941b0c240fe49fd9a3e10924f8c25f23fd27b6158911493bb049c21348a18a9222824eac041097e15248dc459b8082166a450c3b51141274e14a864893970f7461e8810938b119c50d85210f1a1ea4377839f873e109a4e0c459102114ce35186a10a6526de1ce84268f4f1e9c11d49b187ba1b8a4d6c3dd16f524e673f8e1d16a23b6a450c041097e2e4c44bc43f176500c601891cc911b2b6c07d488b87aa340a442c1af16760592366c18f0d9920b63619219145d20a6742801720a12086233843f18321b0a40ac6ed0065203601b8006900f00e491647ffa12a075c74747fd8a0a47ac3be47f78dc20222386c1330e1a1d623fac46d04c61be23f5c2a514851f9e2a28a1a8fbf28641a647d7835a1f465e9819c8f8b163c0d147bb807a286a3dcc67109c11ec62a38a368f5b188c29b477d835e1df23d3cc430ea51e0605880728efb097c0d245098a120e1a3bbc2610bfd1dbe23e91f88edb119c90d86c28ec306bc62844bb887e091c25d474598ea292239dc0131c4d1cce83281b9207513ee0df84fa8e5326b41ad4723806606a42d5471b8a421c6640187e48e2b1e8c59b928f024a03aa389c43f20a11c16158854706151c063ad881e8ae3119c2b846fd887e0d6625f804106b11bee63a87e48deb088c0b746ef88ce0d7a375c46716a628ba373c3ad10451b363d38a2e8d93346c3be46c388ce0d7235fc0411dad1af60d781ad1bf11ad60ab80d08d5b152450c46a585c6078a348c25505ca0342347c54d14391a060c1818700e519ee0a381308cf31b54396467785b609522d4c0190b5119a6517801314a5198e2a48f1289d719cc32d44e1833e15a43e887288977006427084bb09d519566d88651a402108a327c9d3070d19363c7835c8c5f0c140b74627880a3c2230ac625062913560c584d48c271e0c1a746119e1a0f6c78a45c9830a17222f5cf27048e3d5a2e4c183019d16de0ce8b950e55077e0ef81dd02dd146e24f851a8b5f1ffc1a745a9a38e0d3a2cdc4bf0751161e0c587d3003215ba2c1c54d1e2915de0d680288ae7115c25580ce8ad706bc2b545718ade1eac40b456f8082001a2b5c269034a363458b455d848e36c22adc477089210c22acc1051be1147e07c80d48a37129406a451381f200a2287cc75069d142e24d919e8a0f12fc02091d287330e642124505848e2f22281c47f086113f63c6880316bd13ee0ce85df0a6d13b62a483b5040513ae1a887830efe1cbc3ea855b033d138600c818b23c61f4c10187d50e5e17a42b2819e89b32dfc3e944d58032286a269c54f1e35133e1cb839b06b112ee00c855d0ab2067c6d987d50e5512de12b8459029112d625e854f2411126e12b861c892f116412b86230c3910161238f1687cf0f540f685a487bf0ac42608b3687af3c6c2a38f1286c308940fe43598f4e109219ec013158d0c762a68b688637063c5d24315831e2cfa155c17f05550c3e0c789fc80b700ec02d430d807e2b12185c18b23b90b462a28722859b152461c4275808a0cf2069c2f101a5013e10a804e8433063c5c2420380321cca0e9c18b188d073e16c87e6839b05fc35e41998b9e325207ec21d01f9029e10880a681470b7405141698aaa49e20a9c2d702a5059e20384ba82c713945734161839e0cd40e641558aaa16720a7c49d14f505362a8851a8297010439d41498ba2188209dc4ad0d69048e150851e8243128c382411d9a52119460c41198966116421a41038b72) (q (ReplayFast.packedGroup 6 0x40211bd08b0a5600242938671046e0a94336909d056205147f042378ce214ac52c84352122149c11b866d143a251211bc67114de08dc84e4a659efe422c84d827715722992537c52b14b210d4848908b0012192c0b6813f05be0aec182862101ee426c55c8f7f14cb11a44964a638a92425252ccd2f12d528ce40b924f0b3528a60048c80943b12f484e49cb854a14ac29386710ca619b484e47a786ba423a38ac71509421e9a410c43f14a91c5641087151a5e272c50e80d4939720842958431212228a412a828f05360a644e580f30c3a3dfc234909a94531c5469782e501a22876257817093bb0ac484e49cba11614ac147829b053224b4079861d1571208625387a78e2a34bc0b8473f84ae2e7a38ad08b2072426412380090822106439e8715212a152439281d503ae01dc74747158e7a149c208840b082e42642bf857b03aa0bac38a86848e7b40e400c8011211a0de471a4715a072422c12387250a9a055484b46ad8d5a3012030c06106991c0688081f521191bf60fa90f08d8700fc4e5405b802e016a306c96b2541073e34f81ce8a3f006451443ff8a92298a053c3ff014d06d62a491c4836306d40d8926e8a170a6412a424f81d209048cf41b382ae033a0c7c0f91421000e00184bf0ed904ae1a291ba800704ac00980191c4e04ac00c9039025600640d980171d0a12fc000818f04be287c00185430a9a153c82c905b20c2142c770815f049e1c3421f82a520ba1a0c2e686668a1702c4021843d87de024a127c15f000210943d187a50f564a3c384875b16ee04bc8cf80f9028e2caa0d9c50b025710f402081b30a3e06cc020812b031e18343579129234e1df482f41b38d860ac415284bf0082063c0d9909d0ba22ba421f9099049e08645328799212e27542aa8a332129093e697818f1de62c0c84b8a6f16aa055423c81b7882e05c20d9c6c3054e0ab415884bf008204ac0c78a810ade0d643578b9d047a1e6421b843f234e275437e877d0e3a06dc0d9824f2512345c95946fda256449c89185d115fd118e16e82b8887b04ac0c780410d860ab4153908f2216356c6ac8a810e3a118c1ac8b81050606cc1d7843c834f063c0d346c3897e01040c78b810d66287435b466b80aa009a28fcb0d21350f7e0d78abe840b00f477941c3886e08f406a412b840a04ac29781c3050b006481c41c38026006412f86c30e721d648d081a50476467c10682a70506070c39e92891042093a095c205031e15c2093c46704be0a1438a812b024e1e9a142c25f08ce063c35b830f175a29ea120c23d0a3d08161208205050a006438080d904ee1074247911308d2098c497892d07be41dc8478aab0a861e72142c20504821bf4142460d88d2063c4ee8b0d0eb238e4335812b09834a3c3d18426850b426c0c78ae9008215bc21b8a8114f61e6411e82b113aa44fc5e49130840b09042978a59087e130400c801320be11a41318aa508460ab415387a30f564a3c8d388050eb603a45c9919f050a40e4307860d188a069434e820d0e7e0812335c66b024a2c3252cc24120ba006489d86fd80822c32120c2410dfa1c06009801906ea389a37ec2410a1700648294241848213043188b8108b247e2260c18f0982142c37e905c8a17063c37e83751ca242640208b148983063c37e9110848329642858a9f00260904260870106ea38ca380c4bf0e01090652c8a9f0a16225c3d187ab251e469c3ad8bd1209a097c5c9823b233e0ab41538241002614bc0d291a1041a070c695873e898344f425f80410562153c260834b0b361e543858757240e04cc5b7823a898313041ef825f20912a7e28584bf00822bac56b85cb15d210dc54f8bd9047a2a048264ad795ae44f2285c4bf0082063c00c8bd717ba172c3188ae9086e2a7c5ec823d15020dd47208c130a162e025eec01900822b5c87183751cd62c560d6871c95af12fc02082b114f62b5c1ba8e3c94b32c5452c4bd1897e153c0014a59897e2f4483b87018a9e296421b870097a3444444b87ab0eb62f7411d82b117a12f7612f903e8e030ac4380450b88b21d642854b15803201045eb8b150b9612fc0208ae9086e2a7c11e8a81218e2f66158854f0e012a060c78a8097af00645754b15a30a2c548614497887e091c2f38423092e467a24dc45909352f5631891f894b318c42e582b114b21eac3ad823b04ae186a4fec15f11791c062e58a9f16e608f433882390e02196a260c4c1056229643d087ab238e1d6c11d80e113fa00041a74bd1a18e41dc28291849627172c5894bcd8d064a0a52ac01914a92f262e68afe947728ec1a84bc788ce2f041d083a30fdd2f060c789df073a0c3a5dfc5210732286a001c003000248241a591b08547071c1514bada46e04a4075471588ce1c542134ba58ec60aca328c4650ca247925cbc55121e12e5601d8e9a972705ec0bf80e28cb31a7434f8658971f15347ad46c38f1a1b0a5c0c041097e0c3a5bdc44102ed2dce2e586310bed13ae2a384ea95271d5c40e8a9304712dbe07081e895272a4c32d4b69876e46c25b0c54f22292be625f804124122be48d84b5b8d0615ea4eec9dd24592d4e2a6854f20692cfe2a79196967715342a7915e966f12fc5d84b31a3fe3b5a594c22d01852c9e25f87ab0f3234245d84b258a9a3e72591c419071d2c862a690f0963f153c7d1465d8e02) (ReplayFast.packedGroup 6 0x1d544c491e101a2360c17280d123c205fc0bd886102ae0d1c0bf817b001a092c3a489ff141203143298685141d1bce0bf817b0de5262611e817f02f604143798cde8eab08f46a5834702fa06040bd825719ea272c06580c7145212cc3aa812f007200f44c48c9f197a02c442047558e121d548cf4a2999ea352c0be817b086617540b68d83056229a24e5c17f02fa05ec4f3834705ca05740bf818102f621844e54a1d803235424e5c9a300bf017c0064989807200f464f91bb1979255625f8b9c8317062c00c86fb06b646cc5dc839b0f95209e17488268c5f0a3c317487589922daa415d1b31a51063e36a88030052063c1a7448d889e173c2188aa109c21232379d19f0de6038a413c15d019d1dde23287768f4f00440d68aad03391cf625f84c322d91ae635c8fdf097a3f6235cc4c30d711cae39590cd09863f9a395c4bd097e3faa260c469098203aa38ac29901dd122e250848a8ac30b1c2b045bf8836171a2b0c2830ed513b608280f0818308c406040fba33e1d4c8d980fa89af0c24112816e867f12b432143178b9a17f42fb84ad0536191a178c01903160c5a0dec5b9037715fc2bd82eb0d0906de2aa866483130cfc69784ed02e206dc259856108b2062484884270f42471c8ef81bb09ae34bc81c852707020ddc20b8e35211a0bc46029094831315840db8459031206f47f084c5213a153c2df8c3b211d1a4e8d9835c8b7f34bc276817106da06ea178c019033e07544b5857e837b06dc08b8041099a34bc2b0860d211a06ec27681b709661c540c4852702e206f459e9094837b16fc341896b0af506ee697856103764244306908d08b213b40b8873d037a1c9c396872b23be46cc40187570d26423c24082f08d2706241a687c907260d7a178c56108b2135c845919f157211fc3d341bd9a5e13b42b081710e7a06ec84890392126135c0ce81a9037e38d455e81bd020a0dbc24641bd8e7a34bc2b0860d211a11640c4847f211e30ec1ae87850f1e471c003839b069906ee81c9093036e158422c84ed09ae12cc697908b0a56107421387a10f56477c3ad919f04ae06ec0b8873d033a06a40df8e35157a041430d848a8377135c84581b70966158422c84270f561d6c8cf823905e21e848ef87a9083a40e484984ed0e2a34b46988d2f0312209c2f8817101aa0a843238601124e1cf40cf819d059206ec0de876b098e20bc52d864b0d25209e15281b70a56149c33384c68ac313b46978561211e1ac65bc81708ac315841ea852b086242440db84b30e2a1ac454d921f21351ac61ab856109da34bc199840b25420e122b0c52b086242440db84b304ce423c2b0876d1efd1586133908f0ac214ac218909109da06dc25987151a5e1ac4213846521360ccc950810515360e22358d08b09ae1eac3ad919f04ae03da2b0c52b0862035438a85610be24244295861901e229922b0cd2f09da06dc06881710a5610c42938333082e4a842bd908d212a13241da815712ae2d942b0895489db14ac27685af894210c2276c4a1212214ac276861911ea2992276c7150a56128c31986b1086213b2270cc090bf5135e26b81b70e2a138422784c689c3135c84e854f09c2423411e81b7096606242668b891d1e00ec5b4450980760edc1d444ed94ca4242270c23d0e2a34bc29584550bf64a84256833289af08f438a8d2f0a560cfc2fd80d50962135c84683332541135e26b8fe10e2a14ac11e833f0bfa1a0c84a81b7096606245a344d786921c54295823d067e17f434190950bf62e241e883b514390cfe0db84b30e2a40e421b8455089e423484880190b5d08de0ab8074836f1c5481c852b036e0cfc21b84d708aa113c8469091097a427411b823d0bf21a0c2769094846f149c11b84d70e2a0cfc2279091097a4274845903908aa423400c81b70a5614242fc866d019a0a942708b188a1308dc26b8715067e113c84884bd213a115484685f50d06296448c44e1a072002429381d500f216043ff44d7846e254419f85270e2a14ac22a908d076a425426b8b012139135e38a833f089e424421b818909690cfe11b92a1211a0cfc1db8e8f145208dc295843321221c540db85f72542423419f83b5212a1a0c84e84bd0a12422a19fd039046e4a8484680190a5606dc38a85fb047a17dc33884332122254425e84bf213a3f8434190950a9213840ea81d717223a3a0dbc2370e2a422c81c833f2542423426b823d0be206dc4a889570fca272c67741b789ae1c542f88237067e4a8484684ad0a4e34bc0db44d78a560cfc2199091046e4a848468715211617f426b83b7076a3a3c84a8683213a12f45c485099fc205b44c444d78a560cfc2199091046e254425e84bf213a28747f0433f846e1c542ec908b207210dc2f785f314de25444ab891909ae08fc1218455089e42348488509097a12fc33e882710561bfc52b8151111e032443a833f116529be38a85ef095a149c11b8d2f08aa42340dbc3b5212a06dc2bd4a59876a425250ec715207217c43418b89212a3a3c0eb8b64846f34bc2958a59086a424411b8a6511ea0cca4c4c2b1128923d608480f08d6312c407842378e2a14ac52c862104ae422c29382370cde199434182a5212a152452142378e2a14ac52c86190c6a18c43108237086a424481c909d097a26242f785f10d62247c47a819111ae03540b081cb020a))) (q (ReplayFast.packedGroup 6 0x1724068844f04a9270e01a813e934f151c29049a180ae269a216c187030606144d489eb00aa268203dcd53085a006400b8c99030e060c03d49bd88ce20f2216caf9076e00ec0c18185085a1d224d7c9af137926a60c1818513de061c0c28a2d00a226a24d7c187030626bc5358051138526be0c3818300ae01544d74af9830e060c03d8ca095cb10dc3a44aaf88ce2aaa530c469155526f60c3818315ca298402989bc93af061c0c189d716c60144557498d8a9e2632364c017076e10dc3644af7886e281236dc72f0fa5016602c86db0d652bd6003878295d729e46704ae98ba2187256fc2470b6d28e601d854914712b762a48ade95af1b3c35549f7835a27dc0d24ad188b21932561c9cf03452afe1f189d98a9a2cda4e7d1a70d5d1d864e787611a79273e0d681b91a4526d64da89cf00ae276255cd20710e12ade8d987ca955b00640ce4a7994f23532210ca6f08411bce0c381830d021bcc03a4aab94de109a553c83f181501ee15f807a94f329e40c2833701de0ca4078848304e52a960c18185089a034254fc011035a2a2e4f9819c803b0c3c41f84b30eb22a2c00e4a7f885a1092409c49d051a18ac568881294f335840c1818501a2172421b823d030a03bc078825708b22f8253bc00f107d29be00387aa94d306a42ff464d800e19324e6c3bb101926ce0c38183139a015c4d94a658756296e3c986b28d5318943544a59962e295e404887094ab0d6c003878e887b061c21e46f586620ca452a42bf94ae0cec19881e103c6061c0c180750012002c02282bf0aa614b415f85d509921bd215fc4cd057d295e37983310676078c57a81e094ab0ae457b49f3907e1cb2096c9f3025928be4f98b3c8d5b27cc356468f93e61a3a514c9f3177d07ae4f981ea900f27cc40344d993e613622afc9f30abd12d64f984b4943f27cc57c4a1d93e629e250dc9f3143d285e4f98a76941f27cc5614a0993e62a9a3f3c9f30fcd27fe4f98a5a8e3727cc38d49c593e627124fdc9f317091f7e4f987de93cf27cc8df49b193e626c2283c9f30a0d0d664f983588adf27cc2b7457193e615c24efc9f31875133e4f984ce8fbb27cc3ee49cb93e6286a186c9f306190c764f9831c935727cc904498993e62d623e6c9f30f99256e4f98a1685a327cc168495593e62e8a2ccc9f30b3122c64f991b08acf27cc2b348af93e6313a439c9f312b50b364f982cc8d5f27cc35746ab93e61aaa359c9f30d651ade4f986b68fa727cc3e9487193e6478a3e4c9f30f91218e4f991ae8a4327cc29047cb93e61f2a41fc9f32459001e4f980068dc727cc371483d93e6277a418c9f3106120364f991da8f4b27cc60941b78ba206da3b0c1bf0372343a3aac9f318d90afe00e85190662147419482be8e9327cc90a46f58a320cc428e8329003a09d415c42bf84ea0afa379c3ad1a2a075419b833106760ca4379925d166a31e2379c1d5030e061439146978212114c068445188a205c22dac4a91811144625980c48a0312b467244f5894a12ac218431f89ea1a7410e858b25310c46288831f062214042c585b515ba1a5a36ec87110e60032358c2e903c1092e18486f4831b08a40f04179915e22c4006414185d201ac0ae40c1897e04ba05ac41b0181017e0a08cdf020a02d421b817f02fa06040bd825701aa08f46898d4b233e1d6436e886110c6268c006805f006a327c00a8059075a4a841db8d5081cf0de41be817902e102d60738d5f1a2606340a08cdf020a02d406a84551aa22d0452a40b584ae352c0738d5f016a35fc689824b193e005411e919f0eb2200c3d4842308ca35641b5834f1aa1092e0a08cdf020a092c02fc17f02fa05ec430886300be279a125c17f030205ec4d140b5831a050466f80e71abe05fc0bc818104ae09b413789f31a96041468980b5049626ac35884551439092e05c824b04a605ba358c17f030220f441f800d194e00d44aa8cf4816b05e40828d1302fe05f40c08c9f002a1ac411e8253233e05bc3ac812d197a02d44d580cd13411ac60bc81051a26327c00a80d5019e114c22a8d510d6205bc1768b1303962adc01946b1820a327c0bf818102f61ac411689a28d6300cc05a834f197a20343c1418d8282337c0c68437020a0354068828f05ca0952329cb9b0f4906366bc8d4b0de60632125c15b14fd06360a08cdf04ae352c0738d5f020a467c3ac87a91682108a0a0c0e71abe095c0a08035031a092c60b8b928497092c6a88017193e011467a80031a9506360c68d2c84970dac6ac8ba108ce48dc3c5835c8283095c69681411af2352c5c9928f0ea61414689414184ae2e4c9478753028208f48cf8d4a8283095c0738d5f17264a3c3d187531a96092c11d80d7054a10dc22a84251aa212cc001814119e9092e12b80e71abe2e4c94787a302f2092c329843708a6108c51784590d623562329c2571a5a2e4c947875304760a9406c82770de21efc0a28cf50562360c5b58c0f154235b46b98d650ec2344a125c4b3084a109c21b845908ce03546ac811116f20b0a073c17f02f6095c6a5824b0ca61d2466f8d13048e35e42e7844f0862116407392370e6e34b413b877d08fe12346b247498ca6092c6a5810501aa113c6bc86f3848e344a329c2571a96092c0bf817b0de6337c08289fa8497352c0bf817d02f6095c4c4824b019a279a125c2571a96) (q (ReplayFast.packedGroup 6 0x177c143862a8f0b0c148eb436186c216722e2cab706b509d63e591b309b20e541ad42378b8a447c82f8275001225c4889878502e2104420c8951220a287c26a8ffd007608dc753495192e2444c3c281710822102c0c485c5223e417c13a92a106ee0de421b912902c206bc46988d1072226aa3c2d05f0f0a0064008910506fa394a3c2c4af12a2171488f8275138a1e124b8c95120be062413a8b7902e20dc41b983672252394c88281af00221f4c290872f031e08f455649518b8a417c0c4827509420af40b88a8f08220d941b7836d220a394c0b081ad11a2234c1ca84d48b5f14ac2d745c58a56209c882905f003209d429585270a421f4c3c688030e5e0d3c3f28437075a0ed4218913108b212840b8835d082e444c2bf836f06da07547298bf922510e961d68872872f149c55285a484eb0e5c2a491310a9a44dc87a905f03120e9488985c5057a102c1f781711e3209d42578371007e44148948019035e1c743c2c0f11f41171629385c4872f1524898854d226e149c1ea83972226171613384a10f090e5e1ea83970a9244c42a683dd226e14ac2e2911f12a216be25385ae92a3149c3c2c1710b7616722e2c357096610743b68fa1151e2af21cbc5492262153489b854f227e0e5c3c29113074a0f541c989510a56149c2e286648f0b0e5c3c2911f0a9244c42a7913f12e20afc4a8839312be2b0e2058170947f0fa40b849718a56129c4b88367220a10fc89d8683095a17da1cbc54d226e417c1cb839d07460e948898ac302e20d9c51f910495870fa4208894e8f0b153489b854f227e417c29584331916127c56184590f0a0e741d18ae3107a444a571d0f50312120413b8fa102e2097c1f4892a8f0b153c89f8c8b21ea06243c29113090209dc7d0825f12611e165719105074a0e4c1d0878495c714ac91e4785a0be14ac2198ac315c90e960c4905f06b61e148e383a5223e2b8c1cb83a30fca2ee488280111ca62b361be837902e10e961d2835b0f1e1524898905f0a5610cc566843715860e6c01d83a30a1e3a9c4a883c922090e960c4835b0f121e4c2a7913f20be12cc571911f098a3ff40208bb915860e92571c35b0f16481c3c487930f0a471c2a4913120be109421b83a5073600ec3f28ea7220a2b3e1e492a0874b417c0c483a517720eb400c92a122092b3682f852b0866001c561c019089a441255ec0090a4e2a9404c85a51eb12a9607891d901ed2a260d68011158529fe00d8021119614fc0b0419f80322d740cf4a79929a16544804a158012079416e8a1494d7155c0eb83bb16c9297e00c8cf2942b01d411481e2942743bc123912e93d70b740f0457585d615d411581e293d3087c0ff414385ba050a4ebca0d1215270e25f9120936b12f47f949b3876a3a62029c05100a623aa4d7c3c703c126a629381e50af608ac0f049a58a5e017c5cc8d0d037231ba413c44d06a5019608280cf00ca209a4d0c00b0012490a4c6c13f05be0aea4b5c37111bf2de40b847e99cca38bc1238e588ec31744606475f9be2010c6f14751899a10d237ac3470baa49aa379c4bd0f991a062a48ae28c5f11ec306c36f02e117261ee8a048a3b00fc1ee898c86a70d4c2184519a452068a26bc40b082e0552125c0130a1d007600e824a88a30074228443d803a135a216c01d0ea1108600e862e878f00741e343eb803a0faa0efc01d03bd0e9e00e8abc86c700744b54353803a18321a0c01d0ebd0cee00e88de800b00740024339803a0e9a19bc01d06c50cce00e83408657007419c42b5803a0ad215fc01d06650af600e832a84eb007415e4171803a05c20b7c01d02dd074601f8006830f471c3e441858a9a060e25f88b080f715343e6401d8306061c00e86f5008a0afc039401d80f600740c2818306a6034200ec1d1197e00742e48aeb04ea32a44f58cab0653119c1864275803a074403d8a790a32147415f83f3135e0ca404186f315d626bc19d80dd030e060c4da401d80f60dac19b842119420afc4d782750b922bac63c809d0676037406d801d1a99108603d8aa51ac10cee0c38185135226842164337997e074637a8047030604fc13a85c915d612cc0e889eb1ac2119c1878d4c8653060c4eb89b300aa014c54441d183a209d63f486f50306270a0e8c5c9000e09d40e887ab00f6060c0c28aa514fe369a0e8c6f5087a0afc03d8369008e01140c2818706d60cdc0c1833b065207f40e887610d021bd415f804515d6061c0c180dd084110f6575843d01ba01ec0c3836b0dea0cdc0c1833b057e27a40e892650ec210864dd8a5f08422b3a21ec43d13d20afc19d832903fa26924f4c36900f526960c2807b030e0dac37a833703060cec0e892650ec21a064f489a5142628549308051159910f60c3809307aa10f4535442180a2328213ac2750dea17240c3818308421a040238b0f00c6001c3cc8aff087a024c1ea8b03061e2c741d54b0396420eaa57fc5c91b4e0c3c6c4442193d62cbc21047bd88fe3a3213ac9eb0a32131c37a851d04ea2c3c210c7bd086e35842e484208d03010c15f86808ec31d8463c4af9868605a2535c5c91aea15345324a2d956e1bba4f7c3db02951bd637a89eb954a01ea2e4c07b154a060c0c385c9057e499437a46f3954a12222e4cd15002a3282198c3ad0e9101ee03d8d530a3a0f3419b81830662061437980450dea) (ReplayFast.packedGroup 6 0x5ec082812f1a260da45cc89c6825f31dc0268d510686003401a812f08b2194e0be817b097e194c40b412f809a35441a1800d006a05f40bd8707193e12fc097870b17a11c1e01a817d030205ec0218cbd097e04bc38386e117ca0222270c04d1aa20d0c0bd810518ee1e841b48d6509c225544df8c9f144e1e7c65e8be50fed289e0bd89a5138f058445249bf82fa05ec5648157110525560088d128f4304140268d511a960d0c0c0817b090a03b46bf8d2d04c222b44df8bcf0c5f1e7c1b280be89c32de4211c6a702e10e1e2a783dd0de50136696838718ee1e846bc8d1302fe004c0c081ad00461b443938bf703aa2ab411e86af006a1dec31784370692108c6bf85cb0fca0eb40268c9f00ee2a842708b2288470e1c21147a1870e31dc21f8d130c5f004c0bf8181035a271c011442398ee004c0bf81811a2606b401186d50e722c6c0d24387944e337c02f8b9f020a0e1c21b80d5047a344c00c8423155a06a41d344238e5a210c41f4387944e337c02f8b9f08b2108c3d091c71a26289c66f805f173e11643178d59070e28141c989548c5f017c5138cdf173e289c3178cde963709846a54a27944e344a071c0e31a96097c6964a279636289c63b4b1b803205fc0c0817b1a5a06b401186d3246e2c6a615c6d3246e2e4a513c01902fe05ec69688430d5e4a3c58d484382fa060401a803f008200ec65e8cf5193e02c40ab807310862104513807498530edc02c4b1b81c6097c6a54ae180be31dc12b81a5035a344a2efc46515c20d7c50285df163530962aa81550b4a08945064b2d82fe06040098025165a0d6a611c0130032389a60fc305027903ee13180fa97cf15245f3488d8c4a11b4131888c86970d2c4d5438b8716030c60ec4150afd306e5a6888b01ed30662ea83472485305e2a18520914344348848ff12222228487c499f8a9a267c4b143a587ba00fc1d292a0982714541f94c118f1a09e24b1c03f0a9a258a260c26309811fde01b809d0fee1aba607c45901ed303623f8c0b88622de4604c4a702e1301e2a5852084ff084c167832081bf09fc06f80fe88430b6c2104821881205c23eac37702e1184e21f80191042091c1a786130efe1d6c3ea919f0c0e179a127d2370eae093a2a3c323065e07f2275c54710e220742754acb8c4a2b2c3e54c03851e09cc19182549803153c26188b097af2f5c0d14bff84c2331a5fec36702e119e633c802697f713b40788109071d2fd60828bf3806610641c246918d2203525e9c1af04c22f4c55646a984c21aa25f8d07b069d2fbe197833504a901860d6806097d715245f4c3b50fbd2f9e1da875c8d1b0f6c34689fe97c706bc5564503889a140a5f0c44d23c12f7622791e096232c440684bd9894a03425ebc085004d02de05b809297a300e400786b696df13c45b7467d89e219f25dfc22f052205ba41dc5550b3d13e627c80870b2a20ea5bac57b16ea15fa5dcc4a102e10cee182833a975b0b840b74573868e0d0c2b980d69747002c0494b498b9e2d225d0c22f0a7a26e25cec5ef0c912e6e01f87cc970b18f40b84b7785ea05d25b7c6030d292dae2f7864492a312644a84b51854212c492a42e980862d44174807496c712c415086448cfb182434a45b3880616ca221c4430cf92d660fa8f1a96330b6c183816e960712f44584ae3956e34a2074c26908da03a253fc013002e377a2eec5dd10e100865618020922b06840c4486d8bd606bc8c5824722ad17ae86e82472151122e48289650b1a25b213dc92b03422412010c02116b109161308f7480430a6c1508245004221b453f841910990916150829b053e09ec1228295122a17ac2938335064a106420b848b0b3a07fa245c84d1236002447e8095034202146f7427b883200ca010c5eb052a0a84245827b004218e40c481ad209e098482f402188320a8414a85eb0916002419683250c6a135c11a82bb10a2008436e4877a1a206fc823427b85420a7c2f58335064a07fc14a848b04f60622245c86f00421064427427b95c606840108419109509162f5848b04f621dc0d082448fd3106404942458bd6122c14a82a1066a0c9412287e912262da40ff4877852a091449d427b84f638da3f4c93b163209ec12f80ef1605091624585eb048a1fa458c827b035e389a13dce3d048e3892122c69d091617ac14a82a104f60cd4192852f16d207fc5b18b6b120a24ac43b82f9041a06840bf8e371c7a09140e04b6b8b2a162c29c890c96d3149c2de859c96c738c45b18e5a96cb12b40b84ac3895a2b0a5b1c2471cd12d7620b81708bd70a7c14d88cb09160cd41928b590816106420b88db108e234c004852711c216742c581ff1192025404285eb1dd52d665a08170968f3e9c2328fa896830a6c2da4b3d9f5a3dec1238fca966b098c12f8e3e9607382470181af1c091cce20c88548c6b1ccc0d681bf214915961d680090a4e07540c880550aca01dc2c08e8889172c0c31a863f0c820a6c14a82a101aa113c22a838f07122de4077848a923f24c448f823512892cbe1c888d696332c647144b2b8562395258cce37035e396258ac8c90322238a587cb0f125a036c45c4b0f81ba037c4564b0d8596046c3874b038c820a7c150803315ff10640b84aeb9f063e342328f8495c721940d088688d9705cc3658694957b1a8c10d876a92e313cc27c898092a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231432f894d02360bd4165852b0c4247e4010827101b2260427982bf12b2138c38744139172250c08d82c0827304e433040bd8a4e14ac8fc86210042199c182827101e212c415f80bc82a71ecc3b840bd8a5618848fc80210a4e199c182827101b21994300864b10de02f419782b9022e04e420989af058223ec45181531339104e4598959058325c418186ca817b149c8fc80210a56199c33289190a5618842938667060a104c2c281ff084247e401082c10cca21bc13880f1096205c405e8b490c91122e24589db0b2a163c4c740bd801201e406c80210c0218c427681c90aca103c04c80bc8acb2de4004858501220fe42b288b312b2240c27c894e8acb1614004809107f221dc2b2897f0c4e3b82209c52723f2008429586670cca1884182886f0b0209c407884b101b21804004864b08261bbc262817105722de419782db05be01e45a48649104e13b40e485bd03fe106400480910aca0fe44bf89ba8b7b16f44794565919223f4471884b0aca24424bfc97f0102021445a49bb9ea239cc1df8f3492ff211442e84f90e651bbe29391f9004214ac3338621060a09c407884b10dde4a84527864906ee11424abc84320b51bbe8fc85270a56199c3108305004209c407884b10dde2a6c0b88b7909da0e22377d1f90a4e14ac3338621060a0084138866501e212c422b86ef05b60b7c06b46ef804209544bf4413804222cc475895712e20b5c37785d9027619dc20949af914e230c0a9888292ff0ae409c80d692330ad426448f3907605540fe889187da05c2437c46305ba04e44d481df14291bbe4ac895706061174419883914561c840b18173111e045c330c2df0571104e459895911a22464475817b12e20c0c14182130fed07762e686830bee2b0c5e4841305c6173434185f705360774115816f0aa618f429c8661137118f618386668c673c040d68eea83bb173434185f703ba18f43418553057e15ea1e6c17b030226ea18bc30504e5077634183170d06154c2bd8bc908260b8c2e685f70c6626bc2e686830bee18cc2a9857b0dde1a0c2a9857b0826077420883cc81c3116458780e110dd128e451888909f22242221c4a30911104e5e685530d0615f420985cd0bee2e142e686830bee2f342a9857d0826110c1a28343092312b41c24443979a190c34185530b9a199c221841d0afa104c24885f68887190c2e68553088611642188bcd0d0615f420985f70cce124624884c889bb11b48844491827205c425880d088872f342a986830afa104c221849102e1110e5e685530d0615f420985cd0bee17643258171094614b44b7897f11e60b5c26e8442948f005c3aa4a2787b630f4624465d8cba38e22b3c3bb0acd060e1d68041030527de02189f5816202424e3c03b076e21ca4dfc221061207fa4d1c15724c925561a385d3148122360c087c28be30b9c2f845b58b6a05c243bc927123622ac27c88fc90872c540c888a711f623bc27cc2ff09f108be11781ca8fef1a7468e464789620a8432347e9835a06bc72547d18f4221dc71d47a1835a06bc7314713a0aa1c4c82e4711848e1f243e085e48d0f1a7417b87110ac115b62b686868be30a6c2f882548ebb0c0c34a4707807622c2379d1b318911bc620981708ddf0f0c0b846d3835e1f42329c3471481190e2e68553160118be2e98c0c88471134217437d8b9e209a1a9c411079d04be20587e881cf11f40b840e586ea3912071c02500b235645bc88f502e100ae02c8d5906d634b401280591ab200ac66f83691aca01346af81991af231dc226804d1abe1b146a586a91afd00ae63b802500b235640268d5f089a10c42e98d4b1afe098c615802a804b01646ac80251aa2038c63b80e50de21b3c01540e580b235640268d5f0902337c22c817f02f60392071c02501ce354202fc5d5104d009607180591ab201346af848119be11fc6bf845902fe05ec0128c7701ca48dc39b8d2d1a2609a40d281af06ea3592012c0591ab201346af848119be11640bf818102f6039437886cf004901660bf805f025e31dc000818100b2354401286d50a420e84596412f9086017e02c8d5100be038e00c8d1280bf2bd435791b306b61abc8d9805f193e01646a883dd197a0d7422c804d1abe0d1c8dd852b17e1017e02c8d51002e05f40c08c2880b301346af817f00b2017c1bf8d6506fa209c2e985cf1afe190c6a58d791a5a1894446826119be0414523405998ee01346af844d009a357c02c8459086217546c1812f193e4a841d6854f0eba038c65e412f82fe060400780250da200ec3574059a54201346af83ad00b2327c1e483531ada17541ae8d830f1a269a02cc17d0302003c01d805881c72e2c2958352809b05fc0268cdf025e05ec0718d5901ca4a3c3d192370f161bbc213839d10e101360268d5101c635640978d2d184210441ae878f0d822b8421140c182fa05ec0604089830205ec044924d06bd13862a786f2825f34b4097825700be31dc0c08d13002227da097c0e31ab2119c6078cde81c701346a8817f02f604bc66f836b18ee00ac369923701c500ae0bf818106d200ac6b281b91a5904be0268d51025e13841b480f31aca095c02f8c771a5a05fc0c081b9198e27d401544e1809a35441b5812f009a35442708cf5068605fc0c0817b10c2268c4df862e89c311640208652825f138467a804d1aa2) (ReplayFast.packedGroup 6 0x11942348f9485c314ac21880ad08ca11a41168f94815b3e5c23680e1015a4422162c46909b9086e49386031249032e00e80df0436032c16280f701e20a4c1398317064e0b840c4904f09da072472181ad11c2180c46e42f791f6180c47c42e18a4e14ac333846509622dac21890ea858b1194236852b04ee3ea41658431058212a40108b490c89032e10d80df01420074162827701960b2c16080ad01c23e42165c6030c0e24ea160c9990c1224d2065c2770a563e9c160846901c224ec8a68603086224d40658647091a2d8a162c0f1027643a2160cfa704d24282116c4ad11bd086e4c080df0142007410d88f504ee24b4302897d096221e406d8f908437086c00e8aa51f22007410d8aa504ee24b406f82690311086e10d8f0901422424043808112ba08b442b427f80120264048822d881e05c210dc171001204ba0d8c41b0b3905f64c08979083e262a0a8c83f0f9d04ee25788de81bf007411b40a7847e090c3fb40a1803a231405080a7117209dc45686091f42037612f8188814f22e413b88ad0c1243d2050c0a1116e231445c84f1003a14ac293864b01b22a9407b80f11152095c14984ab06020c5c333866f16d612cc4608603092a2dbc41a8a0b0f6a11bc87a84250f561d6c8cf82870c56091c82f40a1918a22e400e852b0a4e10dc21880a7014219bc45d841f01ba09dc613831681bb22e407b88ad0c124554865825f1f81029e46288b9003a14ac293864b0cce230c0538021062e03dc45682fd0c1219f4419883514561bfc06e85d90bc219dc45540dd862e22b44618493086e14ac06e85fd02c6220c06380df10c1029e4618437117214ac2fb88c10bb6180c05380dd0f0a03da06ed16121c209dc7e5825f1159029e078886104ee2c3c7e540a19172124c462869d09e20074004864b0cbe05e417b80a71182180c5b78833106a20e491f929d14161bfc4a888ab014203c44308277161e0a3407f40a185ce0a64063825511061764341817d0596137c3e180a1088a0fec02583bd06920f4c45940a7918a002432f817905ee1a7445c801d004217c445582c7014e1824456827704e603c4191832716c6176434181e3114e038c0828189004207244528191017b06c471340a78be222ac004865f02f214ac21b84311172007405380f7115a08d47d69155161e119c4309153015b191c1ba8b50814f192c46288b909e2002432f817905ee1a5441b87f1107217c4455802109261a7400e827704e6036455280f106460c9c4548b6309621a0c05681e3072e22d4053859512ae2292056c82102e222cc1fd840f09b62234422402d8be216d200ec01d158647e200ed1f9017a17c4010852b0c42180400485270c96099c016866f05c20c1415c8271022e036407884b102e200742d28099015a21dc0bd8971058225b44898a0105fe021c0b984410e4203744708283027615d447d8843197209fa09dc28312da244c04382ff0a4e1694245831104863baa06ec5270b4a0c140b7820906762efc47d848b059e333c2098eea815b002404c85270b4a0c140b78267117622e446288b51156139c45480ad14020c042ca88a506762efc11688a7117e21141678181010a0c7c11f8eea803b002400e843d0126055410040ad916a23141fd82090012149c2d2809911520c042ca8695106e1b1c20c8845010a18cc05640a9835a3c02016c26723f202f42f8852b0c42180400485270c96197c09d82ef06460c9c13783090b4a026401681791172231445a88ab115213c434a8595106e1fc405388a5041a1a1c02c8dae814f00840e5852f0a76029c45f402d804200b429f81ca805b25c40bd85270b4a17c40a88981129a25b449388e112260b1c141820d010e33042b0832108820b145bb8177022e046c06e88a3110205745a8804b003602a4016885c82a305ec34e875d105e05440ed821a882708fc3b5421b91fa2324271821b042624342ba88e283b7021c2ca8f1482a3250448d88d3120a08342b0413b817a197c8fc85f1004214ac31086010c9609c406c813b02a205ec4b881db08261a74181875d107220bc390817700fa309410084a310ee0bb40b7820909c613e44a0856111a5138e48085611191104e3008009129a25b449388a311c20bd416382ed05060c442ba843d1226026442180871dc10c464b6817b02aa263c55e844102ee01f404382011225076e0a880bd23f2008429586210012192c0ed896d11460bb40b78bbf0442055424589130132021c78a41db92e214ac310802104e2036430083030eba20dc41c87f10e4205dc03e8a3509460bb40b78bbf09da0824116848b02c214bc31886890aae16c442d808312c905468fc80bd0be2008429586210c02002432581791172231444188b511560bdc27882ed0d2a05bc4178151114a2efc110822d02aa026424588a9108a021478a415184121a7417b8561030226941888845046222fa09dc52b0c4247e4010827101e2036405e865f0be21804004864b028e05f4279869d082613c40a881db02f20bdc34a882f0276035a0edc6010c960c0c3ae811b1072250439084f902ee240403e8c25040104ee25880210bde2e74065813b0a7222ac45288bf043615820a8c64b0c02036420984f104ce0024160817905960bdc34a8833247e13b40a884e309be22cc0ed88b689e702f4295862123f2008413880f10962)) (q (ReplayFast.packedGroup 6 0x1dc20c87f8831b002404c80790dda020c0298e7280b7007402d812189422bfa07ec0bd01a709841318f8a817b22b4495808711fd02be50080ad120902a624f8bd880b70074250801d031a15d4175805b015209ec10f81e3057a0532054c01d057a00240498201010606342ba848b1e29016e0c682eb0aea0074295800900b6089c0e5829103c60c94010829d0d060af4077809301ea020c30d85270b4211642458f491dd63c047ab8ecd0ad63d6202dc18d0aea007407e822d00b60c9410786830c9249dc15e801d0012024c100848b024202a202dc01d06c608b407e846f017a05c4004805b00ea27a40c6857505d600cc00e82cb01920dbc1fd800900ea122c019801b0122012c32591e10572031c087810502de09c41048223062e05ec3518311015e1b94363882f08ba24ec49380d312990c464268733063e2802165c48d00650a2e4488092845b06342ba801d0a4e0af42ce40fd831a0bac2ba805b00960f3442388db043a0a2c10f81e30aae1a0c2bc822d11a216142d980fd0fe201f407a89f9141a0c1c93b83108517236c203821d114a192c464808101561b94417828b08ba2382116c18d0aea229402d804b003a00242ab822d1192080415e8092845b236c423808101fa163c15e88d2831b05c420b822c817b002404982010642063405e8df0845b078402d822d041e002403a81398a56149c33281390ccd02a62a082bd015109ee00e8527057a1682116c527078e15ea115c51b0039016e02d81e186c60072091c47902e1016e02d8575045626a44f586b105c6149c295866d001204f4091801c8107020c45a88550102241202dc1e50a4e15ec17581e1066a0cec00e805b02c705c421684a50d21016e0f2833b0a4e15ec17581e117de0c9c02d846302ba058a0c6c083071624120b1c527003a14ac3378123826a035a02dc3fb03ca0cec293857b05d607845f78227066a08245ba8009031a02440ea801d0c960ef415e848b02c6016c1d38381024602a4090c0831e9208b478040a992360b2c436907c80b70af4004809106420ddc065805b024202a4041891b04f617aa054c0a91bf9058e24588a5108e234c46488e111a2236c22e808702c620da246c515020a0dbc244405b9c6241bc7458eeb013a016a237c2bd00390636175818c888b264c1d3441390ca204c46e43d3803a149c34181dd179a15f424f86f080af01544d98056877b149c2cf852b0a4e15d411582b50ccd0e5e22981dc871707d40c443898d0617e2190c7d10642411c0dc907c86ab0cbc0ff420f864629b2029c20f00a623aa19dc52716b50bb617680ce8597259c298896485830b2c160897c85970b2c4c0860512590c8671887a11c75014e1078053110d083e1908051041d0c864208055111d0c7e427823510a10c5e1fc896512662524491823514010c4646d88cd119e232c35180d2841f014c42940579d263a240d68de680a7014c02b8848815f02bc10e820f12190c0e11281fe860310442bf42ff882224fa17bc2270395058e36387f101560eec0b34085a2a6119c8aa406f82c613940374083810622a404288448107021c041884a845b06bc7754223915a2454454421b80120244207809883272bac0c990c508ce432a0c9c46908da42fa0b9c26104d22d1a09dc4af02e104967e082611f51038600481ff0402088c04940df81c22c3c43040cb882e150205ec0bd037206fc76f40bd9dce06b477e40ad83121bf478440a781ba24b2050c38102e1007605080ad13020c0c06f80cb12e205ec00e852b0a4e192c0c48261125a09dc06c8aa501e22424149831704e6199c3378943064e12cc09d80bd123a0b1c053817320a6046c44a84ed0192072421888d520aa08343438595243d02f61498317128609dc06c8c03018e17d444a896f09be2c32053c01d015a032c06f818904c224b413b80f1052609cc19383230a4e14ac18b8667154a24240508981060625c432580a7048e15d40f1897b0b3e1a0c2c69134815b037c06580a112e2007429585270c96062413080ad04ee2a940788293062e09cc33382ef06460c9c09d822d04362d8c2f885d90d06078c05e82f7024a23f41808b14824b0364053891711ca0b240b98125233e1d5c27681c91196064c35b40a781b206240bd80a7048623a40b9812505fe231c180c4ed03910bfe1068687032a16444e540a7847e1a740bd82cf0416029c3b581f516f50bde829846520a902f60c4817b11f6249c16784ed039223840c88d170179086e078813b01b206244b8852b0a4e0bfc18080c704360b1c0b9811702ba13b4064804b039217ec344855706220c7c17b820b03b21d04417844102ee2a3403e81f50716117442e431f8aea0d542a083888623244c301890e82e705cc3b382b286030bfc004813d05fa046c451860311350bfe4a6860312950bf67f884651fe508b65a4822c85c32e943b5422d803a02b413b8aa501be0b84301891301e20a4c18b894d0d4214ac21885270cce13d45b58273064e0bbc050817b0c96300c276821b0392032416388e1045a228a170c01d0a5610c4056827701e20a4c29383170cce13d45b58273064e0bbc55280df014205ec325894b1332243c34e8b49180613b410d81c901920b1c46e889b045b08342b0811b174902b606f80a1003a03dc16582c100420b842548645045a0bf45a480ac85fb) (q (ReplayFast.packedGroup 6 0x14ac219843705e116f600e84cc8b6b439c56685b30b6a16f4721801d09a214c42e1437b86f605c22e1c1610c6a235a2dec4bd098640122dac52b104d16ce00e90f68b6310dc1ac45ada4621de22cad0ef15b23fda2c9c61913a618822c8c6710af5163e15882388af3106c04a4575803a30622b2c41117f9158e345865c8a7714ec874455988220e1229dc9ed1fe114e623984f88a630dec3ea40d78cf6035a28dc01d0f3913ee00e86f489f30d940b8447b88f605c2225c44b03b913de2a489ca881f1e6420744f38ba6209a210c0110841093e21b824e89cf3c3c4fd8ff289cb075c74e44e3a20e137e9438fee89bb137400a800f1c55137674380111bc906e60dc8534898306b4556407f9cde01fc77042e981620ba2258caa10f722dca19ec465102104be3df91df037e04bc19e44a38a9e1f4a24ac46f0e7112362a784d488f3286458b446f807e20fa231c03f07ba2952230c54914be0ed45ed445d87ba2cca220c44d07490ebe0fa89f10e6a2792189c55b17e905a600e816885a711041d78a870ee6282c51582d30c5a0c4c143867f0bd10b4e2f385e305a619fa220c69f0d42178a216c01909b110864f98bf6881f1e0c0da4405860e2eb2200c34515a50fee250848887a7154423043cd808a28921dec62514ae182a1bbca951fa10cee0808a0c86432b5c01441d183a2285a18cc5370a6a1a8431585ad06310bb613082ec863f057c2604317a20215342af43118456074c39643058a92157a180c2570c410bee0d782ed8cea30ca175c261045d0b9e2a487d28193097c06442df8022391216cc4bd01690b2e3808f0a857f091c11542b9803a0d142e68a4084f71214276422f80221f5a116ce7b1d2e0ac4754402580b20094133404f8ac6013a115c1bf044700440ce421b887e17220c2c041030908562a68a26841f0104600420987c6267a0f0c54f160506c62a789d080df0b6403740c1808203020d0c041153106362e58a9a82f7006453f4175894e0afa0b1c04d1abd016602c8d5881c7038c66f41398056354209ac0190c9d04be00884fa81fb18c42e585f705ce2a82076c1e5044e3362070c419005e2ca206ec46713bd032613190ba818f401c12f8fe8818731247fc405b8c42110c30d405783ae2fda028c30901dd007600e84a100a1015600c89b080a32d74237805100a7149c2ce405180a60154028805b003a05c41e98411001204bc10088e3120a240c4868563018e0d941b78121001201dc46488e31206015c425405382e200240f680c90132014c028805b07a6104400480c3083201da064c05303da05c4204840f00b6002403b821b00a20f4c061cee11e2629ac737405383da00740298171057a02b629385a10836020a029c0ad0716014402d800902e20f4c061840f081201dc02980811d45030e0f68419010502d655c8426815b0e2c82d4055803a0af402a407f83ae3c4a02ac0c300fe07b40b8821b00a2016c1e980b5003a00240908411010601dc77080c9015a163c477873300aa253a064cf5114d63a8a061c07f02e202d400e8ba103da086c45f82bd12ca021c308836d06de058203fc05b018602d4028817107a6106403f40c78c220f741f1918080ff086c45484111096238c0d4800900ee240c02a8ea300fe0de41bb816080ff01544d98e711d123a4c756807f07ee00644e740c3816a0024100812f02e102d600e82bd02e2149c2ce85a5001202d45b489f9045d02d61f681b10515014600e84a1057a01442938171082e1672057c40d0b49014605a8051015e08ac0b840b5816a0cb402d852701861a2420880c8818702d419280510526030a05ac01d00a202bc02d80c7064e0cbc080827301da11f40b880dd0d1202d206ec5270b860c02063c05100b600742958527018e05bc18286670d12058c1b180c9882e15fa063c051015e0074191827101da0bb40288323003a09c407680c3815e02d609c80ce815f14ac2938bef051e108412a82e70ccd014600e82bd00a102b61c58e6e815708840e4832503fd02060eb912c80a7229c040884880a3016c00e852b0012149c028820101c2024c19183250c7a1a240b1841b1839014602d80090132014c08b80b5015e02b447188a9120a23fc425817b05f613dc200821502ea1c7c22086c70156014444480c7031a23f4167827d0ed6334c6628247197102b605a805300b6192c05682a50012026477080c91e2d02b600480991dc2030c0568117027a04d407e818d01de037476040fd922e246c45580fd11c90636172850a826b22b4473892b125203f627b82c90fd903260048099015a160c18540c781de22a447f886901b63b02061c405015902be090801c80a70074057800901323c24029800901323c5406180c9115223fc11a88fd03123b5c12f811b1d82222406380ee81933c5c77082470b060624770831b0f92068412f91df1d82067407780110ab1030e48089410b263c5c1858ee0816b0074057c1210105014e02d801d015e078424580090132030c03c80b50106014c73740c380120b7c15c815d064a01dc33b841b0a3605c2057c05b015e0cbc16f81e1031902be15282b9064a0c9c33b820903c20074004809900b614ac293818d026a0574064866500ee03bc3448419018615fc2e3853906ea186c057823701fa160c775830b1ead0826004809900b6035c06a815d03c2) (ReplayFast.packedGroup 6 0x6b412ac2610b4508de0d685a283b710dc0ee41c9951e2e7a0c4c3c9184105f60048b0482ef1f4c3e482f10e5e1efc21b8ac5155905763e982f10e5e10dc556823d154105160048343020a003422a92a1175e00be06a82e5005d04ee4c88d2882530f940fa851880af1b6c02b41238d261e8a090c105142104565d38a3d1b6d0406196925681ef08f421b8aa081bf002443540bd86ba2ce426040b7939e47fa055c5cf181502662408c0a803b10dc259801c810f002492d40838a9221c2029d1f90952164a017c06702b90076240842e8013007420b801d0832014c01780091786080424580831e29014e0178052803b04ec0b884ad003900b62a784bd0e0d008651a8032803b00742958c090bee0354348828f01de2ee405e861d0131007600e802d02e212842958619024603dc16084af004100760b8801d06461a14229813b003a0c8c34285d9005a002435a802f001214ac250808701e202ac5a683090c4202f416080b7082502ae193881501e214ac30c8277017a0b040558412819726340a2402f881605c415e88f5005e09dc29582bd025102de7c68f7b015606bc1c18fc281573e347bd81ad1c1502661608fa0810f0c9419381c90706072a017c2bd08162b0c0b882c1095e14ac3108021817a3e82004c1890b660404010825504be0264043800907aa07b400e852b057a297429d83eb158612bc30c836080430264043800907aa07b40c48101003a0af407b80f104ae12bc52e83eb0a7500261b68021022a06240d7809903da059439b87570012234c00e802f11a21334597402f8b6610440ba8171095e128401780a798c20352017c1890202029c2d9400980420264043802f03f2062408085b303960a4414e8009014f03cc0554009801205c404c8087005e07e401081cb053a0a5c4ba4009810e00840b08009016d0086010802f0a4e14f42ce4021805e040400e852b014e0084065810302e20dc42d784a10c3214ec06f868115c608da053c099010e00bc0fd8009012610640b880a704e609c423e88f4815716d412a40a782020074053402f81320404043801d001200bc11283030612024c20d85bf02e2029e1b881210b5e029c29d402f8132021c004809302ee00bc05541778202076c0bb8189020216cc00e836d035e06b408a8541095a05c41c082fe82ef236c470858b11a5045608085b3003a3fd4158912a813304042938099022a168424581da822b007413f8177099604520bbc10104fe037c1ea8321010e01f400e82f3042205f42c283ef0a76132c0fb85c70e9e1fbc90e872108be05dc45d417d820209fc06f8321003a076c2c685890676132c2058171094e05f21b6c1010b6600741bb433b88b2040406f85210f52171c213427f810e007413f4321803a0c84043827f8a5616f43a88433093e09fa190c099003a132c2e389828463097c0564099810e0c8419d8009013202445dc8171020214ac30c823109ea03c412a836184ee02f2118c52b0c3205c40808087003a08c41f7853b014e23d413b4231846216fc4b583f08677021c5b28321801210342bc42ff965638420bcc6a1048e090c55d4123986209da080c01d02da040429585bd0ea21722080c4a102e2106415e80870012024a06fc5b3003a2bb47f940bd961e037c43c40ada4520692043c0ad010e02f40c4810101e211ec1f94101810e0af400e8087017a04042d9825f0b7a14ac3a885c7126209dc29583f3024604a65618618820316f400e816d04aa04044a241158b8e242a05ec40b010d02b6043840b0275021e05e808701f216cc00e8129015a2a5415881891e361afc1ee89ed095e05c41b6836506de138c3f48b2b00320c82056c129010e14ac0bc84f502e202f4043801d1dae0f741f1853b03b6219c1b780ad13f204520bcc129017a021c00e8ff30b8e3b5c7e886bf07ba14ec13384af08b205c455583650032138a094c01d099a04a44af80bd1ffe195c4b6412992be02f409488b4814f16cc295862101ee0954053846708da447a05ec01d099a00740b68941010e251405e84a502e20e4417f40bd803a05b429584350b91021e00e816d0a4e021c0bc85a5017a250453c85bd128a44e42618ff882f3149c100805106c102f629380bd0b4a076a05ec5b3003a06240bc82b11e362d6405e41799dae0e2c05ec3e31209021e00e816d001202f436e8087099a251206dcec107ba3e52043c009003a05b40bc894101b624040438f1b09863b5a06dc009003a05b40bc833b1252036c080c01d1eca130c7d140bd8b8616cc00e810104aa02f419d818904be22b40948fff0cae24ea05ec5b30a4e02f415886571dae1694489838b1ff102f612a85b30312097c259801d1e363ffc05e812904ee22d427f83dd0a7509562d9801d1eca0ac47d141018b86040476085bd12be22ec12a80871215095629382010b3a27e42a385b3003a05b421e891f018a0952080c01d099a04020edc5b3003a3fe415891388203149c4af887b1176036c4988101141a262c2d281db1215170e00e84d102da170c2e4c9450b8f00742e389b51ffd171e261801d1385170e00e84d10b66170c15891211f463c6c25f815f1175170e0c4801d09a216cc7f98fff1eca3b5c25e825f12be22ec49880870202275a2dacb0f04be037c52245b38b66153c2da85c31fda287c87545c38b6a16cc2a785bd209e)))) (q (q (ReplayFast.packedGroup 6 0xc0c7f7450f80320bc41c9850e86771064815430386760c0c7e8449b8a9a1a3c24d831a88c3471c23040098012494a2e1c00912a916fe00486528b7b002462a45b580122be2095c009025516ce00492788b5f002434d45a1801246ea2c9c0091481163600487028b1700249354589801237322bcc0091b95151e00492508a5b00245e7452b80121e7a291c0091795144e0048ac889eb002452844cd8012329a258c0091715104e004852c8607104c181446190323fda209c42f086e10fc0ee8ffa81cf039c5cf436d8fca1bec3bd83d50f8e35040aa433f886e2ea217fc6db05fd0cee7f9833b00121bd41a38617067e3fbc21e8347076a3fc47fc83db08250cee19d80c2867f002437a8ff6867717446064135876a152400c84b1086e118409a8671064308f458940c39fc2030c7fe4241886e26aa090c6d10a25030e06181211fa2090420e83210bae0e4419f87d30eb60cec27a87d30eb60db40d78523099a157412d901c8a47148c2ae836b1c41148e1b58e1289eb1f4c3ad836d035e1f2c8d38bff099b2b2c806433f883a175c1c887d30eb60dfc19f8e210aba384a19fc7cb234e06b48da8ae306d2400a19dd00f0aba40da190c32106760cfc26684bd0a9e13d40d784a30f9221c436087bf240e069429b8607085513d670d901b028a1db47b544cda01e407c816826108ca20ac0d780ad0f4626dc3e5433b86d60cfc70d8e230676384a12ac54f04a90cfe19f80090686115495083ad12ee078219fd00f04c22b5411b432186d20c842668465067d13362a782d8867f0cfc1bf8e16867f153c11b8ae304c2400a190d01f0642403c0d68776813b0cfc04e89c886470eb495042419fa2030c090824106462b543e591a7099a2d3c3e9875b200e30cc81544cd84c2401c80683e9835e2b2a1c8cb53059e132a191c12101863f441208323204e4084802833b8a9e06bc12a432386fa0482120c369064609048139025200a0c9e2a7833a84830904190854f06fe385c4ef8459099a108a190c37f1c4509060d68011089a0c8425186d70e5e00a4120819c864300440d6900f064240da191c37d204e40142a7827306fe386217ec46f1db90b3e00483431481030e7fe81211fa20b3c19180c31fea06bc7fd82ed1fd9030e004841d179631542a187cb23660bf41b580c285fb0bf470843238646048217ec7cb234e14aa167cffd02423f4419182cf06fe0c9a061c2fd01863fc2193c391064e10f419d8fec872300241b48bcb18aa150c20e87cb05fa3fc43798ff8864f40c4710900d0a9209ca167c34302fa0dfc1678e211c26157413082470ea60c6c8d3854d07210b3e1b481ad059e0bb480e832708ca0622167d00d1c220b3c7f64327a01a388474081ad002200ec4e791b48647017c7f942cf848e0baa13fc7a3136d099629c8198849b00241a1926a82433fbc7fe800904fe0c8c20e8fd1003204847f5872b0a9e096c7f285210f2e142473c812b1daa00fc5638fe282433f4413f8323024209342a784bd094621c43ad920704b6400c13089ab1b6210ac11b8437047a11a470b80d5020a3da212dc54f09e9093680f8ad515c504867e8801904fe0c8c12d8fff0a9e12f43e484a30a42477c8e386c10f2e142409083e9049a06bc8fb81d50fca0eb41da846f127104862a784a30d821f243df91c723be093470887e5075a3fd40d78be323ee46a429a823d03aa169c09081770a4615fa126d1df035a09348da812f200d048600c811505e204847b7425b9ffe153c1ba84a30d821f248ef83270bb23844126c1ad046e13045fb91b50f5e096c13282cf049a082c67f8cfd24d914f622c842a8a5706b48da8fec8a4f283c7fd44f588ca0b62267c54f141d0c8e1918ffc87a7075453983d28997153c2a4903287d3148453a9028871f219c24083e9173e1a9c1c7400d801200321c8c48b1c3d0c8e13f8fe107222b543e9875b06463f42245d1a1073f07b4286439195aa3f441c88fd109163fcc0048ad50f96469c1a385cf0a5a290423d839f237a39ea245c2611fd902ae24080aa88f70edc38391c1040510be00c829c883310fc14e4413801221cc4e386bf237639ea1cfcb311ff10e6611e84c084ff09fc7fe429d9452133c3a483a3104509fe13f8fe1053a3f4420983992022405480084650a92098418d87cb10e2168c0ca91b3240e13641cf835e873310bc2e683990a4a3fc4232843d10e2481c20c8fec887b15247fb441388263fba219c39d23a9104e209842f9fe211947fd8fed087e091c32a44139fe2104c7f6441984c21fac3f94413883a077443a8437054a1942190c26115bd0bfe80d901d2006091c5f1429d9fde3f4414e82ff07323fb47fb8ffb04c20c8404142ff868e0bfc811439980121e742a1839185ca3fda19dc24704c20c6a13fc27f1ffa3f847f7833b1fa10db6803855d20550cee00c834506763fb47fa8ffb04c206bc0be836d1fed0e2e22c8b9e86db15242d14361835e168a19dcfed1fea0b061308247035e16da13fcffd1fde09fc1608fd11fc20c9e7fd843f00320c8c3ac8399107d0c8e7fd855d1fd90b067fe827f05823fba190c75718650b061608fd106073fdc17fc54905cb29d429042c189f63f9c7ec9025200a091c17583751c310af601a8086853b13ec7f9427f80120d140be87031fde3fe47e88ff7076a26248e387e484e7) (ReplayFast.packedGroup 6 0x188c30f46338ba2151a084c31b032a168a056c10901e203bc22c82570159177e13085de8c5b06b428c462b84be119c54146299d0a003c7134627886e07743894617896243ea308c26908da02b220fc5951f39035e21b841f01ad0b7e00c82de8c13098455345e18bc23a92303c0150d5e1b440d684210cd62872302c78d1a5117f611191048bf7394c2ae8e508bf344142ae91028be3005473745ef803206b45eb835a8bd743ac88f855d223917a60d78222892f3c2424b8f168bcf20fc3ac8f191e12157478b45818b0244922f1ce45220214f478545e183ba3a822edc039007a39ba2e5c247153d171e2dc8b750a19109653784248a8b151438d45a9907e1ce488581af236a444a2cac03d0d75160601e80b68adb006487d453d802206b44e783f68a4f006400a8e9884ff1194415826104fe02b228fc46515ee0772287c2c905c113d61d0839b19090cfe19f81dc89e706b48da4215818a08545a444cf889e077224ec03b1cf5126e01f83dd09350b6623382d88937115495083ad1789085622c84b3042912361318a42805f11540048145254210441c68109005e1a5a242c465155510f66318520872700444e5438b848e0c6a19dc5d501310c661238a8a8607153c17fc4e10a420f543d4853d04cd0bf61db875480cb01942c042f9807e1232157c03500190a0641e8cb314c909f600c84d504d729541c9875484932adc6244241807e272a115c5a90d55084601f84d4836b091c01f8aa6832f2ef43e5414f84c62a9a07bc3ad04824a8204fca5f013e17a2063c257063500a60148fe081870d0c27a4029836a107417f80c30c02053c0cb84d100523f4456a80c7035e1f2c8d380f71fda1df443892070eae1f2c8d38fff085611641088c3304ae2e7c7b242119ede1cfc0d240f7818e1f248ef87cb234e06bc0b084f3034a068c07b8303097a05b41088b4281ef0be467f8cfd201e403470984bd04562fe413e824904161db413540c79fb640ac8169007048e153c25e87c9063621c48ef8257018e481c7b5842708b22e7c0ae8e1a8053065c0a782ff01ee030c0148281055e153c5a9900f206e1ff41b58f711c460c0c548801105fa1cb2157c2af00510c0e81b82bf1c450abe1b587c923be3fb47fd82bf1c210a0606180f705fe06d40a7819700520d0c7e98fdf0a9e1f2c8d3836b1c1e331c12f8f630c5200341ea803509c100a67ed902b205a401c123854f0f920c6c3678257018e3dac1b589971c3603e40d680110051065e0da80f7018617441268281055e3f440d78197087a1f2c7f88223a34e46cc2aa81a50346095c0f68149111616920cbc5d1049a180424285210f2e1f2c8d391b3035e3fc411181a51fda095c12f8197173e270418142af85fe3fd2140c0f701860d0c0b480c301ee0bfc0a785d1049a3fd47e8848506d61f248ef81af1fda3fec15f8e1d05a2387a0a7c1b50186180407b82ff0b96126c19d83430826150c2ec8ff51fa206bc3e58871234e1f1c903814f059e3fb47ff84bd096a10ac21b84931526165415482af0a6e069401582810631084611a822b1c21053e1a185cb0826150c2ec8601029e0514108414f835e3844008814e86770d0c2098543049a16f47fa8fd104461f2c8d991a71fe23fb43be8145032f065c7b6422384463fdc0d787cb0f921b448d391df1fe22d3c0d1838b06760be412c8e1f1a0e06e224dc0f701860bfc1a185cb0826150c7fa8fd10f961f1c8d381af09363fb43be8f6487231eb48fc42238f8e1f2a108c391035e1f2c43885a30f8e481c12b8211085611642674211a03e3dc41119034832f31242338f64829f1f2c29089cb0da21f1c237803b0052009c29a8537029e1ba40cb41b9835e00441158029037214dc24e821102f113ce801901d1c2e132e36d82be890b15342a4902e8677402c19d9008873311fc1b388de872b07d43d7438b835e3fc419dc3db0e510bfe7e880c301ee0cec1c58ad51fda3fec12387c905fe477c0ae438b867603f61a184f5149e115407e856d16e50cee1a185d102d209341b48ff1087a14843cb87cb236609e4181cff71ff23b5c1ed84b1147239ea17fc37f1c21088e1ed8a2c836b030c07b84f31fe503de0618303036a03dc24282231faa40648099001202e153c3fe82470f9221c47b3831b23be481c12b82bf08560e2c70a4223844600641cc833b0996153c3e487d305fe471c5bf85c5072a0d32265c1af201e40dc80f843f048e143c28f439980320e6426544cf8f5a187224dc7ad101d121606181b5060603dc7e88fff0a9e21c49038ff5085611640d7854f0b960c042d14461890a2de45fd4399897a153c00c87cb0a42469c3cb850907321184237849b0efa3fb224dce7502563aea230ce7d08de04ac76c43998c520f5415e84e0844710747ef86b9099e3f7207bc0f71fdd05760d682228207153c4e540f7836a0c0c06180f715aa3ffc25e852681ef3f4400c80f715aa11843e440f787323ffc25e863115aa03dc08181a902b903de31885cb15aa3fb47fc8ff1135603dc24d43999ffe2b543e484b523be10dc1ba8aa107323842265c419206d0e1e01f8386836b3fbc7f985c70606030c7e885d309963fdc43187930f92471c00c834708f606d22ebc007081d06d60da8e7b0b421afa2e3c0c31fa2171c7f985c31fe23fe42e4c3db0315171e3178ff28607)) (q (ReplayFast.packedGroup 6 0xc162ea830485f7020c06d821900320bec2ea88270032176c04383b91f260ebc88042fb8baa09fc2ad82fb02e1028600c85d506260f7406083e702be097c37c84590862112405043e78baa209c7c943138baa209c1ba85da8433118c04180db062600f435791a70d6e1d5c10c83e7090e107c01e86af234e165220fc087077200f435791a7083e097c3be8580883f107c7cc4595a2161df47ca448784fe0414078848322250f9e1308afd236a0b9c61981af07ce021c1dc918b099e461a1f3d17b099e45f2189c46306250f862e390fe8627030418943af87c60eba189c03d0d5e469c35b8757068e0c4c28289f106ea443c2c69110862717541a3803d0626272a1dcc5d513410d061a3816881b7020c06d831f0682439a18fc3dd03150c1656683048627152459285931f350c161ab84ed16da0c4c22c825714d1036e06d8019010643a419c90e685f70de487c40db81b643a404180870baa43b42ca89a121e109fe24084ec81b70dd487440c18baa156c050408381063c3c04180c10022036c6f8420988ca039440b40db860a020c0608209061e0d5c00c8001097e33040b1837f1e2206bc13f82fb0f9a168c3fe83db04ae036c1dc8f1484ff0d0c2c1827f02d23c62187c0191e150c160418f0881ef03dc45842fb91621f343e589ab07fa0f648d984db06ba116c51842098106030400c8f0b06d63c320a2c15f0fe9020e04180c1002239240608083028a006487d830507ba0c3c88d837f04120bea187c1f5075e3e5c187837f222d0c160608083003243ec1b5910885f716d488f420987ba0d5c88b81af0c223e5c1dc8257034a488c13c4145a1d6020e0608083097e0c141ee921f04120c7c008811707c2487422c81450b6a394c2768fa0828b00447278f9d028a2e7c1bf913504ae0bec89243e18182020c25f830507ba487c18f834300220f8424383e702d2394a243c5b51f410f9e1ab83b904ae0dfc13c878f0d822d3c87643e187ba09e43c4879316422cda1dcc555173e12843198486863f004400c83dd097e1fbc90e84591c8a13b47c9430587ba1fba0a9c0010f9a0f9c3d740e58f561d6c3d191a7236a06546d840838b5a030400880e501060d140a985bd02d20c1418f836b1ca50c7e1b587e905da3942182c36b1c85054e0418153068a05a20a9c0190c8a441487e81af05da0c1415c91028107155400c800121f20c7c30085d101860b3c87484bf02c6356c8859111221a1ff40418549101a481c4d587cd07fa0ee440b843b07c2054a18fc4bf002243a4889910b035e0bb47239111022e444c0a2831f1f29039606085e906d2004400c80e48c8b006487345e98022006487c837f1c8d16b606082090b59176e00c90f8860b43e418290fe8b5b004400c910f22020dac7274597a21e0dd47274209897e2afc0fa83e30a9a1e443cb82090fc622bc2cb40c18182176c787457184ae4684206c1ed107616941f9c40d07e5125e6088520867f445c8758661223d0c3e0d785ad0a323924099c45909d9030618785db00821abc24b80c1026613642a685491ea217a47a341338ba201045bf87ab0d5e0d6426c84370a9a07740998223049a06bc19f8f3082673d2479386551ead030602086b70e16030441f87390e5a2dfc3d584bf090a3d3466b81af169e0594545819b1e56096412e820b048608d42b888170ed604cc22f8b7a892f01045bf87ab0c8a125c32685d10a86152440b854708b23ccc44b818d1ea5193602084d8892f17441268041107e1d645bf88010f560d6421b81dd092e3c2a322c041097e121478c45e788ca19322edc463061d0c6612b8c0e861f0c3c02083190b6313dc88c45a98572447218cc30f063111861a285928633154c0209109068a146c2d9866a861f0c3c18c86630082272a18cc30f06310cfe44b8f4a8633154c78683450a36154c2d981170d7e179a187c30f0b620c6401e80070f322afc19f84f7007a448c89681af151616f4509433f807a13dc01e883f0e72448c87f90ef035e000c8da8f9b08c244c218cc03d000e1e6455f910f0aaa0cfc87485a92216030c0d78319222116c62d88369007a001c3cc8abf068a176c4ea865721ce17ee8818375048e2a7c72245db807a001c3cc8abf0d6e481c87f912d112e163489745b1807a001c3cc833f157e0d0c01e883f0eb2443c2de81690cb90cfe01e80070f3244344ea90f8861f176c2d885db067e17ec01e84bf0d6e481c385883f0e7219143368675061e06bc33383588ceb43f444b91268bf716c401e86b7240e0d6421b81dd2222225c87c433f867e0da42a983450b66146c01e86b7240e20fc3ac873906ea19b42fd81ad236a441444b913a8cdb43cc44b90e6867f0cfc2d8c3c90b624a8219fc03d0d6e481c35591c721f2225c19f91108bb7176c1a1811700920032335c83f0eb217aa333c1a5151608f411a80d68ccb17441264661835e46d2279d151230613cc730465da1d244442ae91128ca30eec3284657868a163488046498a9a272a2edc5db0c9243e22e3c5530b8e440232ac1af06310e562a683948ca7115c06a46518a92141a327c26115fa46d48f28db10c1e06ac34345db8bb6192608b8049010d191e2a684d48c8b0d140be45dba212176c35b80070f32481c322889713aa3ad475985b103b919162ed82fc8c7b005c4e544bba222443425d90e88c6b) (q (ReplayFast.packedGroup 6 0x149a015c0e9023e01bc04e808300520c7c1a1802b07463c3c746857508b2092478a402b868602bc130864b23ea1f4c2d1831b0d8206ac12191a105e60acc0158cc106c902be78785d5015d0c7e0418343063e0abc1a181510747150c2d98f18863f192c18f8ae306df0e8c1d0921e81d30dbc08f806f010600a40748f0d1e323c4433281af0cc63c4c3e9872f1696144c73740e9813a0dbc08f806f010600a41308f11035e16dc176823d1e2e11545c480e886df01bc08f83691e190c7e130883f0c121ce43ac8243236a46848f281ab13960bcc159854d03ee1d343b2411f88c6047c037809d010600fc23787390eb20dbc003864b00560ecc33283e7083e091c61989e7151609640d581af1ad20c7a20fc2e7225d0f9e60b8522876700fc89481af03a22a2c89b82470b7a44ea1b7c64b04c218248da91e52342090c0d581af03e20acc0158d6906cb1d8c2b0411f80de027401f808308de1ce43ac811f06ca0dd41a1836f182e16ca1b7ce530a7a44dc2c685cb22750d9601f800706860d4688985d10b160b9c886411f8686192c1308609236a2bf42ae91e52342090c0d581ad03e20acc01585970ec616346bd856080df01bc78580830052047c1a885891e1d02be057858286a339bc787803b076e2b948f0411f853a10dc21f8f1703ba198c5f48f1281d3192c7378f17007601740ee8f1280df020c014811f01d201ba0ecc58921f501be289806e81d3020c014811f013a03a4237872d03b200fc0228351047a091c0ab8b89086e1d241d6807903aa47dc0d7911717ba449a074c11f013a020c014803f0d5e4a3c35586cf000e1e3c237873903b20d4411e824706ca20442f784591d1a392488e81b3020a173407c8f97153603a488f4365848e144c8848bdd22210d4601f80070f1e279c0ea8279008a2e441d68749086e4784043910883b300fc23787590096192c0ec823d05932e2421b829c83b3001c4f38a8b154e08e417381ab04ba0b240ec874705650c7e8cf823904ba143a169cb891a0a2df208fc11f1d3200fc1698e9d0baa175c27d8ea085a700fc16984631d350b4e003878305a62e9c75242d3868a146c2a184d4823f00dc04e80830c96017408f41559c9a0774728412da2220774886411f813a04b43ac811f21fe04ec037c46321f1017635586d9000e1f842a483bb03ae15a44f3805d048e01ba09dc3450aa605f42d985f8823f00dc0038783076e1f9204ec083005202743228343099a005474b409d9e12027416940bf87c612cc532409d9e1205540418029013a43b405f813b0ba20b3c87587bd023d04ee87590f50baa131474691e108b204ec879856b1f222eec226811e82770ae4225811e817f43b40d78b210dfa1eba04ec09d017e17441a882cf027643cc20c90e682770ae408fd0e7063e43a205fc15521d90276041802902aa43b40d7836f21ea047c879809d027643a204ed0f521e618941a284cd1d2e0454873836b06ca058472180bf0139047e15c81dd21d210dc1ee811e86df43b41a8c6fd092a0592195d0f50c66439a0aacf0902aa0b4e01f84f721dd0556195857506de43ac2dc85530aae14bc32583e70c0217442a3815506c63c246a590e707aa43cc21f878704361dec3fd845b08be0d441d982d287cf3c242dc83e707ba43d487984650436439c1bf850d1c8607b431643e78aa6077434185bd086e15ec1d690f521ce28ec19e43638aa61a0c0c683630af50dbe19b90e886573c2401f8b2113950c4e55b833c80f70f6c03d43058a661daa17dc0410c910a061ed89d88433116440b40db87c6153450340af8b26198a050c2151e69020e05780190142020c2ea88271e1502be04180a1015e01042ea8827068e0864060883f1e6a164c06d4219808217541a380c1107e175c10c85930cc6148210cc4fb1ea105167008df30d7a46d206dcf330a921482060c3db0a9a0a02057c0a10106175406081ad00223c3406d833b008220fc0578739028a209c78e877d1e6105167618ec5236a0862057c349008200440d685d5107e2a7c2eb8739028a46a417d80af08fe014c21842fb899e2d2423f8f54828b17547618145048e133c76742198a063b4206dc0830142030406d8f0c828b010476285d71d95036e2ea84fb06d200440208f0b0bae3c4a060c0c1003202840418347028a036c00683b906723cc416581af0b061eba06dc0190baa036a0a2c0190baa036c1b48f0a81b7209c79740c18142020c0608df70082036c35e833b1bd61c746f940db808217541b484fb1bea175c6fd40c18142020c2ea80c101b6021c13f8035028a3034057c219015e20fc38e8759035e14147a542199d863b2476882c11d9d05160418129889e0dbc19540db9e3e3cf402081af0e3a3b1c08280f109063d0c13085b7047a091c06a844f1e81030604180a106ea17544138f1f1e5e01040608ec7107e175c3ac8f3f0a0a133c7a040af9e563c8c76181af139e46a2050c0830baa209c05082df010602842ea8827015e13ec01e853d0baa15d42f185d7225902be2ea8827007a13ec72285d71c99028604180db0432006405082fb060a051456683dd0baa02bc0af825f0df211642188b4900a645bc3fe9174815f0f747d98fb7035e0c4c22c8475025214640b88fb503da1554057883a862717542188b4900a505161ee83570c0205147c9844d1935) (ReplayFast.packedGroup 6 0x20c053835102aa048487d81ad022e04ec87c82b31d320e6c1d181ad0a4208dc3d789c50f1a095c0f68c1b1f250e8e5e3854d0a920e847c9910121fe02b40a6439b835a2a2438e81ed06ca3e4a159c1ad007629dc0038a890e3a1ce43c781ed1f26069412b8c1a8277192c0958e990076017441f90ff0eb204ea090c08300560e8c0d6804705663a741cd83ad00c21f9411e877b024206ca1d1c0830056011c14e86ad086e10fc15985e107362e241d6823d00c105567228e49053a10dc21f8beb02a90d4687380a721d6020c72180bd06a10e6e0d68157172201d40ea809b0cf22fda05ec02b017a3a5c159c03b0c0d02f60d682b303da0d947c884670cd20c8c05e4365808e2d3404883d5016602b40b8436387420e6c3a24351810600ac19ed0e9055b0d1429541e5a1ea088c87840a78056020c0538047001a43ec87381e500763a641c180b1026a20845d141e5808e021c87c832b0d6e3e4c233825f049e1b3209ac04702ae294a053c02b01060cf40538047010e442400681531d3a055c1c180b1134601d40ea83ad078e0ab488c81051f2e122412f8bdf223a04d488f827708da24ba053c33d010600ac0f2829d086e10fc0a9835103ba0d8c4e285210fa6200c3ad80a710323e6a053c105014e2db21b1cbc70a923e6c750835982ae2eba1a8cea501622e2435a89a3021e49da0f2c33d0056020c023800d010e079474d8157070602c44d1807503aa0eb41e382ad221a04147ca848904be2f7c8888135222609dc234892e83cb012c01d83b7150a04b42ab81e4825b10dc21f812c867b00ac0418047010e43ac874833d1d2e055c1c180b1134601d40ea83ad078e0ab487781050a9227147c8433da1d60cc61db803b0e9213dc21b843f21de0774879432b95a213b2191c437171907960eb81e4862f43a40958e9682a70edc01d87548107054c041802b062e1754413802b02a6020c18b83470b42149a18bc0150ada0d0c0d5c5a11d39054e0a9805f02a6020c0148041107e1d643248343223616340b485ea82a70c5c0d58153005200ac1a385a10082001c06085d5068e0c7c1e882e707c10c7e2c99100862f06ac0a98029008203042ea85d7062e20fc3ac85d5068e154c2c985b321e244dc1308c33099e44d218bc57522590ace0d687a7034608f40c787388357020c87d8029010606aa156c0b10e4507961e881e511d906ae02085b1008243ac15682a70b72091c0d5911c855b2c7426a42a7800e1e0c1e989e68357154c0ee8683086e0cc42bd4153866e00a40a9857505f6443a0a9c0832211048e0038799076e14248e08748811f0d1c0064083805601f404780150022020c1a1837f0ebe0032041c08f002200647228029011e020c159802b041212fc00c8001220a3554293804d237a0e0c0919103048e01ec880814d21fe1524406830b0f9a26ac18d815309b60ec415682a707b210ec12c81ab0ee90536448814c824718c48fc84590246205a159c08f03b300ac093c01921f204ac293408f810600a40478127097e01041a181d916fe12143cc82e705020dfc15981692276172c72942b3a26e1744126912c83b301041a18007107e1ce43ac837f06d20d44300855d09e5049e0478029068616340208359000e10dc3cc81dd097e01041ff83230751023e0418029008212fc047812716fe0d645c0883f090a0b9c22c8759013a10dc0ec9103048e30cc54f82571c8a2e7c7c941d983ba2f548b8409d80822dfc3c1878f16be1362047c083005200ac0ec85550082027404785fb21f1023e25f808f16aa11645c0408f883a44444508247087e27842dc808f075a164204ec555097e173406f90f9056616e40ee868301390ace87c84bf008228bc88641d983b20acc18b90f88567010415986471c9e172c89a42b3897e09242a68a0f06ea4442124d10f226a04ac4f083b71d4507662e685d90082076406f8543000e2c9a0ecd0f9097e443c2a68a1b135610dc09640e98b9a037a044c12b1bd1020e01580830032005487384b11d2d020e014802b008202241a48b7f01061eac27b84370cda077487740af945e43ba04ec4370dce15ea044c4bf0082439c2588e9706d243a424286510656154c877408396fe1e0c5d4402b810600a40158051011214b4187408980a217c40154051815e020c014802b00a214b400a8be11d39014604e802b01d2020c0148051015e14b41a180150002192c0448e9f1d4e06bc1ca811f82d23a8a074c0af0056020c014852d002a0044072ce9b018f0dac6f140af815e00ac00a80190106031c01440af813a02bc028802b0022006400080830052192c072808907ba0d5c87e8e45220a06bc1ca91010aaa10342e881570c5614647c98459020a2ebc8fc81b30be6014a044c3dd08ca0cf490f80890f161e3c25c875710121b0432740e58a4e00aa028c02b010600a4028852d002200541bf8de280a300ac041802900a2005400c80c783b23a62028c02b002200647228083005200ac00c80e9013a039400a8e99220a0f7402880c7145a3e4a063c157020a2ebc0d98437047a281422c80c7173d01462a68549220243fc2dc850d06c607b43158f93020a06cc0288bef03f9039600a801901ca119421384b3190e3a62074c0af0056004400a8083005203a41b48e4681d30d0c1ba84cd1d3502be0158019010600a487c806f8a26))))) (q (q (q (ReplayFast.packedGroup 6 0x80e7c7809d1d7d038e071820315e214842378ef2836b06d40f5420388c2173c0f581b503ef439404e8f0483d73bd404e90ac836b098c0f5904d1e0e06d487141eb84c6153c25185210eb611bc76f8c331e05038e82290db05f23bfa05ec0bd06d213ec2ea81e50052010484a908d01c63bca0f2d1e1086e42548468ef3076a00fc3a440538ba2014a0edc5271051075e22381708343010424e417b82f613720c7c29705ed05de2a781a082cb004c0c74153a12602f61b480bd0902099c5bc83f500ca02f204fc673013d02f6779862f02a6422c01f83471efe426c81c908d04c62a9c12390990b9e164c05e41538c5e054c77a8ebf1e0e3b7c7828f010a9e098c0f5831b08b2091c0aacb491e05054e01f903915e204b626a908c824f153c08fc4c30ac5045613187b081c727ec20740c1899a3a1205ec5d7212902b685b831d1ded027601f810280cb12040328266810715948e5407b89022de41fa886680cb0dc451f4063808212fc532406180564142026d05500570134030802b068e005400c805f01010136030801500320134056802a80c300ac030857900c9018603d806300c2020c014804100ca030405e8609013902f6032807b0052010403080630106091c8938ad1169102768948341224901ee0318083005601941a381e5221604ac02080070baa272c173854d017a209c17e90fc80cb01ec031c06300c200ac03e8065068e038c04e4065805604540d78061009a020c03e8163023e01940148047001243ec093911f067e098439c84fd0b45049e2e4911b035e088c1b687270ef60edc0ce834f06463a72032c04100c9047e0d79109023e04ac13083df0da6168c2728247163a16a488c411fa212447c0958a911d3a2c7401d89ca822b018c0268f9681cb0d1c2d0406380c2097c369823d07be07540d7871d006a1ff4026802b008200ec01480e500c6055c5ee8ea481cb447474e8b8913462e44229845501660f1c1e540c793fe446a056c6171d390186030802b015a0d1c057c5a11d2d02b61a3802b03ca175441390e700720edc52340818b423a6203dc04d0106445a030c04d21d5017625f80f6809b00ac026801500ba02bc0308001068616842958029041212fc753807b023d0136057808100ba0d0c015807d009a0276032804103c9020602e800900c201741a18083005600d40238b7f00521e6425f8281090a44940b4912880c301741a1802b00c2005400885a101c90186026806100ba02bc015807d031601960d78a8b107e08fc121872d0e721f644ff819b02ca0694105825d03ee1d2c182406180ba0d0c041802b00c2005416f40618056020c057805d001200d40238029170211640a8854d22162d54892405d80ba006405780830056049c06381af00c23e4c12f84670efa042411884330e7101861ab87770d1a441488084d7070a12443b7405d80ca01840d7805d015e00ac74c808121f205547c9809d008200a41b281ed110a1ebc0ea854907422e4487f80ad078d02760d7883f0d5e27fc0eb4081825600aa032c061035e01740328beb013a0a740148437087e17845c4823d155a1c9c39691df2366200c5af87c880cb01840d7805d015e019412f8003053a1ff42db85a3005210dc11e854905921782032c06100ba00ac040812b1cee01946f186ad053a10dc21f85e080cb02bc0d7802b010e011c014827b14363a9c7508261022a154c2db8ea50bc208f43418b8300c90206030805d00563a6c0d785a10a520204096829c8103155c2a481770975018604190fd00ba02bc0418081013a055414e80291f3210dc21f8e9f224e055c5c481dd175e08f48918e4b076a0182040c02b0106017474f812b221501760578083010200ec35791a70efa2a04123864b21fa449c1db8003150a01741984081807602045bf86af02a606bc13e8a1703af20ac2fe910082a7020401d80831f3243f4303832b1c95020601d80af0102054c72290f90b9610844e583452206075c2a685cd063e43fa040c08121f206161b9860c810300ac01d83b701020acc0c2834516aa11641a6877f240e205c0f24185825a2a12040c0af05f606bc1db802b04060d140c2852b005216ac25f80811046076c1244185876e00ac0c282ad0051080e1db910f0a9a15140968202866310dc0ee912285f700ac01d80831f32442c87e8345076e0bec8928a912252184c8938a7102fa448a17dc02b030a079216fc5a11d3d062e01a8008817b3ac475b84611d7102be16f80af017a0d0c01584b11d2e005401d818b03cb14ac014418b835e12fc17d848503ca1aba05ac465016902f687380af013a00a400c833100563a5c0c580bd1c85027600c809c8663439c00a833085bf020c876418b8b4202c45d183d50315076600c8f92818f006487e40af805602bc00a801103b20b7c09580c685bf07641a180af002a00ac2d08e9a83b30764057c0af21d200ac2588e9700760d0c2958029107e12fc4ff8aab152e43c2057d0e700560c5c01580af067a00a2057c3b7007612fc4f08823086e43cc0ee80ae8567152438d40a7975607da041c02b014e15e40414155978e271209dc03b1ced029e053802b010604860238008814f029c16f80a70056020c00c8001024e149c87d8157070602c409a9265075a0f1c0ea90ff0a921f744ad8ae3116219c41ed9105096606dc88040a78056) (ReplayFast.packedGroup 6 0x153c89f401d803a173c1a28065057a272a03dc1f5034d01962a18412803b18bc032809d003a01ec04c8b3b0fa61b041208f2b1e463b8c64b8ec2813302b40978ac104810076032809d013200747958f231e5a3b8c79481af0a9e2b2a00ec0650132027401f80df0106007483580e320c5007608181af003a153c8b291631b6e1f6c3608d33071d00763e4801d0f7e45246db914682074564071914481bf00fc06f810320d5037e06f81af0482153c7d79165092a46a206fc03f0206456204cc065013a0264240808301be07447778ee71dda1aa42768dec83a302740e881af03ca091c0ce872723be1f1c3e48db70a9e3d820f2c09d1ebe09547ae41d1813a3d347a783271e95037e06f8145848203e62a7906081bf00fc06f82470482153c07c86d304ae0e3a07cc609231d037e57382408133027404c80ad828a02b42a78f4f1ebe1ff47784099807e161404c89cb0a9e3f3c7be8fc505823f3204cc03f04be2a0453d846f0d5e0b1c39c880b251e2e4c4e5871d034e153c141820d03e2026483f9089210e189458b860b08d61fda04cc77d048e4632032c0f91e12026407c806509fe12cc18e85d3172e037a07cc0990ba6037c2a18333013a09040568ec081330ccc04e809903a203e404c81d1158202741208ed11d9e3af412382eb06ea37aa0e8c099013a074459d82411e563b8c134823706ea37ca0e8c099013a04bc0e8854f171d0746056809c825f097c01f80b71502416c1238b3f1395026604c8f910132027409781459da23b3c75e83271da504be0328099013a00fc0978261028a153c7be8fcd048e0bac1ba8e0c828b1f4c360848a825f0da47bd8b3d054e3eda04cc065013a02640a28f2b1e5a128c360812e828b019404c809d007e272c2a7916508de1ce4097c39f1889026604e80650132134c056c25f025d026604e846f0e72097c245406583a201942e9809904063b02032c06503a2027405683d703ca12040418521100607dc104814503d63c92104cee910323b920fbcf5510323cda0a2c7cb234e098411b84ed028907967648ed11d863b3c7658ebd1da618943398710815b01940e8809d007e080c43383d5010607dc0f280ad003a418c8a283e9228d07de12085490a9e07dc8c49193210645cc1238bd2840709042a4854f1f8d03e67d58ec31f5e3eb41f181f50b310196032807b06d22b740e882411d9a3b2c75e8ed31d8a29d4603406580ca074404e80f91e5a3c944d3837506d2200c6f98c051e3903e60f2803f0406095c7c8848101e60dd41b480f90a42007436a90630aee395a101c03f04063dd400e836920c5080e01f820306ea0da411b801d1cad02b68ad80ad2291080e11b83751c0d0196317809d00ca098410482031ddd082604e806504c209040fbc5490a9e4652032c1d103ee0f5c10480651d79082604e8871046e1d5c1ba8c331bfd080e7ae8f55048e0dd41b48e011e6e301451084c083ef027412085490a9e464c841824706ea08bc73340ad876a02b20e8c62f03a107ae1728f1c83cb15242a7915c83a302740e8825f04d243d20e8c681048204bc78441b5807600fc737419986ce13e20aac54f2139054e3d28520829f1a2c1de412f86363c5c1238ee081c7153c00e40d38a9e44aa05ec54f21ed0076290880310ce0f541a7801d0f9902b649b834c8157001c251909c813b027405587bd005201040698ef51dbe02f477e883f0e5a02b477b826506d604ba069c09d0156034c07183992079038e3de8029008217542eb90450b86074482340d3813a02ac3de80290082034c0568399213d034e04e80ab0f7a00a4020847f169202b4237875908fe034c61982570291034e1cc90b881573bcc055809d0baa034c81e803f13961524126904481a7027405580d3007e074400382e704ca42dc15c90b481a702f404e80ab01c61754069909f007e001c173824d214d034e01f80d302aa4382069c03f0baa11bc0e880070eb20b9c0a78c330dbe034c12b920481a7034c7c082cf1f11053e85c90dd059e435a071c03f2086429486a90b301c6434c22584f7219d038e01f80e281573bcc81c908b01560d2404e82110a9215340cc8b4908b212040a78f8903ca054a0ccd0d90572437a0a7c1dd0852190a055c09d015608442a68087215102ae0a7809d015611cc240909908de1cb43ac82bf186606643068e048333183459a415384c6282401440ab8baa00fc05540878772021a0a7c03f013a175405e9043214a43540a786470bae434415c90ce829f00fc05e90d301c7091c0a7833b1f0d0276317809c815b174c23f80ab886210dc115409d82a6027407190e520963c14855803f015643840568155848e42ec188836b1c7d02b6782854f015a412a071c09d0902054c07181550a9e413478390bd215a00fc1b581991c82438c123831082ab038c0a9809d09021f4c39782411dea3bdc76f836b033204be6f782bf1e05038e0a9809d01c612042a7904d1e0e42b401f80ab21c6091c18884ed1c81038e0a9809d09021f4c3e4875b04823bd476f8155186604bc12b8b9f1bdd02b601f85210f2e200c43383d5175200741d5409d813a152405682411d7d02b604e8549015a090478240ad836a173c5a4844f08b207ac131831515520c6a04ec20301c602740fb81b50b9e11842e780c5104e12cc056409da1b6027477f40e381c6)) (q (ReplayFast.packedGroup 6 0x3fc0c080228113006401581851cda153c25e85210f2e11bc28480891c01045600c802b068a098408a81ad046e46d42a78739107e010401d8167005104560c28345029e010401d8114829f00ac0c284d50a9e395208acde3099a3842000c0e9005604548bb854f030a00041a289cb008200ec0b08028822b03a40c282610056037c11b8e44800300ac000801103e239742a7818681d30614003834501d205542af8521005238d426680eb03a503a68468185013a001c08a854301d2106484c4115830a02748468007068a157c2908029099a1c641db814f0229059e2668ea882c3133475740c7807618f2027c041107d009e00881bf17f229240138535009e1d0c0b34007803a415400e80072122061472481612232144c74e803b002206b41a285cb0d5e20fc88e91a7236a447c2d780c6838700ec26a4161803a42440158aef030a3924003851300ae3a72003c01d20aa00a400e81850082424472485cb005606b4008911d09a244840b68aef000e1adc26182b1103e1d5c32d8b4323ca163c33881610642447a0cbc31b038602320c3c109139505ee1dd81e0829f1484401808d174e10dc0ee8e9480c3018406f4129897e0104458834b0f75049e55881251f09048e2c99058810704143484025841a1a1a00ec08306e2009443383eb0039020e0918083004a120447a8bb4824709fc012411f8032005c74141178a9a425a08acd8f15f50096317802481d700ec74740bf80763a62043c33503fd01ee2a78ea8804b0cdc0128f91003a15e4012801d017e2d5422c8345211643b487a8fed04d2010404390f701d602f426190e714b228bc03d90f281d7007429c8b54814f005c0914025830e007405f8b5508b215d40758115004a3e7c7d08f99163e098452c4025817e00745aa84590aea03ac08a83ef04be00947fe913f056207aa012c02508b2161403e80a701a6009422c858500fa029c57387fd01f1045684c8f7f2126426c0aa861481d700741f7802516aa11642c2807d068a173c2c98681022a03ac7b28fa103b23e8a075c25f014e3ff489f87b12261029e12f91f5032e168c290831b0f961a8437b91a701d6468417a820d014d045684e8f7f1fc2426c08a9094817f045c7c8908b21ea09a487690f1017e2c8402f90f704ca1a2c1de90f2822f02fc00e8121022e02fc08f91371ff2017c89c809903b1047e08b81290a9a049c08f8202824f049c7b2411f8a9a053c8958ff50562047a0a7c54d04c212342d181af06ed04a619c80be822f425c7bf80bf2136098c1be8339029d02fe05f90f1030e02fc00e835721ce3fb44ff8807062d02fe05f8f9d030e02fc7d08f7f04c23d942a68a4305623e8c0158f72817f045c84b801d0af202fc015905a822f061c08b812902f6426c7fe913f0a9607920bdc1170252098c0a782630a9a07bc104868b1fea0ef47fd414f829e4272094c01d02523ff42a6804102f504a6325812903df098c2a691f50b4621c43e5831b050648dc8d382c7172631140f981ef041233e417042098082153400e817b939604ac0ed4129a132424c8468fe10baa00742a680410c2a1164095843519ba3a3c25986c8822f061c08b406180c2423208bc54d022e007409581a102f6272a08bc129022e426c101cffd227e079612f8a36822f04a42e7801d0256045c01440bf9ff244e489b8099017d07462bc8fec830f15e400e41278a9a3e447d08fa305621a2c26185dc822f049c08b848d152a11ec1164127822e138c883812721cd053e2a590932136053c84c40c9a3da441205fc2b1091901be39d815e80a33edc00c8f7a803b01bc19c801d019207940378087003a09fc02881d1030d014600e82030b1200a405f801900a2423205fcf73017e40e2101c1db003907de81e80151d2101be317806e83e341cc0088e5e83d7153c521406f80de09fc04181e5803a308c0afce450022414204ecc37013901be0af836b00de3b84037830f0039061e76f80191ded057e037801d0106057c6f680191be9057e00880131dc901be00e806f02be3dd400c80111f4a0dac703415f82be061c7b941d9856247d20c3c0190022061c2a78e0d06d63ee20c3c01103b2061c084c2610211057e0af8f72830f0dac705415f83b20dac0088e048193191482740b78b1200a204ecd01207901be0cc801d016e0324873905104be0004883806f0139032605b801d0032413c00c80f920be076c1a284cd00522a548fa409d8052057c158809c816f007400080b71496452c831854f002a3aac2c4802909c6057c2618b7110c502de00e80b7030e032400081db0b1200a4271815f0a221c320c3d105003a061c2c481da830f098c014816d09c6057c71c8af30ea614049478b0b160e180c07540e3802a3aba05bc28500390276261870c811b061c1a7407ba1de173c2c9401d813a00740158ee1007e0274071801d0056175403d847f067602347bc8301016d02363de8029007e00ac0af86b3249202340f29066811b00fc1f1808c83cb1ef4014802b017f0ebc82d407b813a038c00e802b007e175403d81e51ef642145dd854d017d0796015904f007e09840f2407b813a038c00e802b007e01ec13481e5816e416a03dd06900f642120e8c02b1dc104be10682f3014f0b1c14180a6820700ac82740e38aea007206fc54f220d02b61da820e813315342a7913880cb) (q (ReplayFast.packedGroup 6 0x540ec8ea88297015c2a88acf079206ec2dd845082733a7400a803b09b104a60da81d922720e5478d40af959e14b421b8bb30051015e02b834902721a040c580f70f921f4c43886cf23be1efc3609207015e448c8779133223244340d7877d04b62d3c0d1842b1f36095c12e825908b206e45cf8e4c815f015c34085210f2e1f248ef818b01ee0d0c05791212212445c0d78b4b1d3a168478784cd02963fca057c68100ae21c490387d30d821f248ef818b01ee0d0c0578a4f075a03f40d78b4b0252059c1a182af03c104a63408a4f075a104422a8183071a12bc35a81bf008200a207ed10b025203740118f98815f1a0443892070fa61b043e491df0686057407e81af1696059c3e491df035e2d2c43892070fa61d6c36087c1068612f40a78b4f05b220c412b80af04b610ac22c8b9f02f23e7a057c0af1e11053e87491110aba30cc0a7911282cf43dc754877d169e3e8c12b84cd173e08647ff40fda21644ac25e812310620b7c788405786fe1a041a1805702f644ca02bc681031603dc1a180fd2212392424b805703563c3a07ec6810f9646cc1a1815d01fa059c69481f5227d059e72390e904e6444a0aec6810f92477c0ae819d02ce07c41a181f5855e07620f8c343227a395415785ca82cf0d0c87b84bd0b42059a0cec19d15c61f243e084971e3637c478b8f19097a053c11b419d892e3c220aed1111c8e43a4123815c83170da407b8681030a062c0c1c7e90f92060c8ef819d06a6293a0cec1f1002a2d2c509819c83e3378c74b84cb1d49062e0c2868101ee062c72683930a26299a0c5c18501ee02ac0f88a4f075a062c0dfc1e1037d07c60c58521030a14b40df81f1072639443828e1083e3074c72141bf872639520c1ce4b2246015c74f40e784ae039a094d12b02523c42073c37901cd05ee006803503b2446207bc0f9003e0d0c29586b920aa0d0c006803501ed05e67d0814f84ae269c3d4867309d6109c11a8459029d059e0918e9680470d0c01141458242007a094c03f02cd048e01d89cc823f17340f840db807605ea055c01d037d022e28a80aa8107010c52940638aa62d6a029c11f03ed00861438178803f3b840ff90390042414c041812900a6061400f905b00de00fc1f1854d00c600a43598a650f2612cc06d8643190e048a00fc185007e293c1d6905b03ea0f8c06d81450f221b848d3808b07ee007c7134145949e0eb401f8a5b01b504a60c2805301060ae42de806f04a60902041c0f9028a04a47e8808300a605140948fd101f2060c5274129830a144c314412384124142029c02120a6014c09190510e260614713809b80260a72041c12920a1014e041854900a6416482e8185209e1994713836920be1aa482b4083849a00fc1b5827e80a7418412a90530043048c82a903900420a9c02983dd0436126c04d803f07ba0c4c041421b84a6026e28f905e810741c4166908080a7413c0748021054e155406183dd00a6094c82881dd08c6004c21b8e27140a1bac22c84ed1ee5014e074805309661d84152843d096e290a029c555007e0f741ab83ab0d861e4422c91a70ae20522010c123050605f481c904f07ba0af41ee8283057e03a4091808300a6417428690510e2607b4231801304361bac1428e2708b23dcc04d8149020a0082029c3dd20a2118c009905d0e26389c10d86eb08b2014c7b9408384a6125a029d1f90292014c14a8082857f0a0c091817d2072413c14183dd05660af682e85df20bd0ace1a1816901d10a9e1ee803f09c241820ffd0550247048c0ff4285807e0f7404592490f1209e2091c12300be03e42204123803a414c14185d502450a0e07c8496824741441a380e907ba00fc166812284ff18a44e5427b8172268a133c9c506de29841ce89bc84cb00f47f742558a9e00fc17f424d8abe09320b3c3dd02cd094e2a49058849b14b40144249875a472a08cc3dd007e10f408c87cc847f00fc1ee84bd0a9e299211dc2470b1d052e1ee814a84631ad42858b8884571d5c11540a59066196c91f80a482cb08f40b2422f895e0e32115d207041f0ac40f48319047508365c484ab036508261db83b51d11080e129815a83ff007482940e38032038a0f9c4bf005107c6128838883df295c30741eb87b628e20f2c3c9149d0176020805c83b312f407b40d78f2a1c2c06b41bf800e43aa0d8c03b1d2d040615d82db02010606058803280c70f8c031417d809a41020b3c1b1086e0e920b0c10d08fa03c20a7c6350bc904562d08e8481ff004c3e591b306ba466404640c18076030401440e98d1a416a055c41510422f0a044c467135900be01d8e84804714ac0174001804600ac00380010a9e44fc2a7802b011200440d682eb236a08f439c87370f5220fc3ab80410076479456a82a505a601ea044c02b0111000605580230002001c0c58393005606141818e6c815700040c58187004703a4000802302aa001c055818b060502ae1a28f070a56157c01440238046004401f80ab01d300040c580e900020da412380230622424a074c02300020da484c834502fa16f48499095212e06fc1684089830a3952011c1851c690006074802b000e0d5c0008115011244fc00c829d087206b42a784bd0f9208dc29088710f5e1b3c8ef825d04be09643d4881d09822fdc2158243046a082c2ee865909e211c43db85ed16ae) (ReplayFast.packedGroup 6 0x19c78d40a186fa028204ac00713bd019e0328ef2801f272c003c00f00ce001c05b8155022e3dfc847801d0572424484c8095211a19941b480df2136424c7f0908b08d212fc1318479084d025604a80130831003e04a800f002602aa007c06702aa4234007805f2121003e03380071efe05541a18117016e05a484d846d012a099c00781891d1d02ae1358363012901860ce908e800f001c0308067022e055405b80ab029a4242055c09500260452033c067209e019c01580bc800f008c08b80ab023a008c05b80f901b206641e48343000e05a40d081a3211d02ae01180b701f20f0c06c80ab2121047604a800f004602dc07c83c91d1d02ae0b88477015503e695080d9004610dc003809500be00a481c9091008212fc0088424818f08a40484007818e001c0338154800f025406380f90022037c012908d025e3bcc08e80072122423c0ae91e0825f031c012809501f2004406f908d023a15e4848411d804a045605b806f0539037e06380df01f303e4012903881bf031c06c8025022e031c06c8025012a00441a181690002426c84780df17c2424206cc34903720552063c0bd209e00ac84540c1851e1c5205bca6303761a0205ac0d904ee428c7f38efb02d6432a04ac095016a00ac8278095004a02d604a8067017902ae2ea81d70861026600c801e812b045c71a8099212205542a49095012a4234037842f2071026e05880430515026608b83470a92425408e8154812b0254848805f02a902561b5908f02aa16f484c8549212a0b3c2e8909b211611941bf9093012a3bcc186801f031206aa04ad09b08ca0d5c1a18095102e14ac7f04095a13610743d18805034901be21b843f03ba4262023c047012900be012806720c221c4903802f20aa12d4215843708ce3dcc011905100de287c0638fd106b23a12017c01f00ce0d1c011802f139616840ed402f808202dc017406fa0a201bc13a87de804b019c04c802b013641540748d1706ae01642aa8585003e01f432587cb10e246cc903802520be174411180ab04ae097c0a4861b1ee611641af842707aa12cc2d280ef0ec206dc0fc82a1080902ae3e591a7148602ac18d402590e21d5c3e591a704c202d423291f5236a36c48d084b9004a07ba055c12f2341026e2ea834700ce00ac00f802320a2029c08a40998056007c325819d0132026c82d8b5508b2008c82c80ab030a0d14828806f076a2e040608754813741640c2801f004601bc3f3812b005d026601581851c4e02ac00e802320a2189c04d40678a9e153404c802b00ce067482d80ab04a60ae40c2905d00464144037841880cf0264015825300ce026401580e920aa05361a3811d8baa164a033c067013200ac0bb4067813206ec20e802b01d2007c1a48627053a076c037811d20be053482b8067105a06a40bc8f72829b0e0c0a641bb8056094a06fc36f08ca2f0204cc1b901f2006404c854f222a13d413e409981320d14003854f00464184000818503761a0406f85af08322b9a0e4c0231e7106fe1548243047106ee01580190022008c72f41b98046037a0d5c0151d1d069658b825704c607247bf41a38bce426a0ced053005644520c6c54f143d062e7f08f7f0006423207ec3ff0a421e5c07e8f011df20a0476a40fd83e603f20c1d0bf219242c45f38efa81fb0ffc290879701fa258c860412d87fe00a4102812c81db03b403b417ba39a102c1f84179820a06020bbc02320a105960d68165098100c63e591b3234e46840f6803082cf0c2430d415d886e0f74125414f80861e020a5c1a10af206d209cc483031904a600e90e88207120c27640fd87ba2e6a07bc3dd07c6459a073c017107d00b61db802c81a71a142be40c3898e280a040c0811e15029e01d80a6815f008c785407b8162268a01ecec1007a3d9201bce99006e3c2a033c5d100ce095c0a4861b08b2188c3b4835c80cf06942ff873108b21efc1c8404da1f2008e011805f03320134011802b20a50136026810300450136011802b068601342c680e8809b008c01580670a62013482e905f04c21194302880b162e415a033c02300560aca032c02b003d01260bb88250b1d008e02484b1159a008c00e806701f201948e583c3075a0dec1c684a1084612cc01788b080cb01940114067959a008c024844d003a0d0c298806723960f0c117852b1621019e5668531015d01968e5841100f501260338acd004611348e583c3159e007400480490a6201941c680d1094204dc2114067803e008c2988acd00ce02bc1e291ca80cf2b340118531003e113403280d1015e002403391ca815f1a040c1407b879e472a032c01d045d015e00a803909b1008e29880f700ae01ec0f280c300ca293c1d680d3015e026429087c90fa603f43c680e70f7e1b040d785350efa008c7ca8f9d0f8a0d6a069c1850fd2061404c834301a614ac0d081be81a7026409440c395de04e2032c5510186293c1e183ad03ca02bc0a580d300ca06bc3bb8bfd16c1052e0f285510186066452783ad015e14843e980fd0f1a1b043be80e700463e546948fa081cf06d40a740afa1ee00b474b407b80ae039c03d809910e2481c057815c81cf14c407b8aef222e43ac88e81af09961ff417685a31c923e5c073911e80f714c407b83430296057457380d3017a01ec12381af002a0abc545415d81ee0d0c157814f89b2)))) (q (q (ReplayFast.packedGroup 6 0x11c1c0853f0bee018c0388a7d09a21cac4c2898710fa25cc47b8859042e101c04d4063868e002c02580ed00c613443958953130a261c43e897310b2100c10e809b851a12644cd4047831e011a03bc08500620d1c2948345001614541f884ad0136129c01986b50d2203542508383005213242fb81cb031e2acc03b80f114fa042a04dc031068e0d0c1a28525017202c425383830d6a03444dc80ee810f0b2c85b80f70e2d02160428b41010a0d1c0438109066a00c429483450a4a026c14b828f00660e9c353861d094e0e0c7bf81930d6a03444dc80b5028201b42bf80fc81374a4c042c0870212026c0424109801627d204dc34706860a6c04d865281df0504036857f01fa060a042c031068e0d0c1a2800b0212071c14b829101c215640d980d50992115c076802901de021408f872a821b1344395811482171cac04240f3833e423204dc343068a0a7c150863f0c822fca042cef313fa3dfa018c08500620d1404d817b16da26fc0bc4087864a021a04dc031010a03cc0b0809a81e7032c0184085810a0d1c032801f068a03cc085810d22a645541c39164821b001c1a38343068a00fc26a9141229611748a1410b868e0d1478f8f211e5a096c79540f3800e007c0798211010a3c64003801f01e60064018810504c2065a079c3431e16001c042801f06860d1401f80df092e45a206fc007030d032e54e84ec810b00c4042826f16d9021601880850196037c0658085006203cc086816e81e700c4136810b052e0e9c079410d820a0d1c1a18529065a080c34884570c6e11f430c40df820a056c0b7826d01be0a8a065c085006213b423e810506860d145f980ef04da072a042c031017202141138c14810b02e4042803102c204340e280ca821b02e4005807706860d142ac40d3800e168a065c343068a002c1198077082e15642e083ca810b01940188343068a002c29281fd065e02e410f8221044a00cc03b810d0ab210440f380d3079501461a18345001602e410f80478ab201da01ec0070f5d00c60238325065a00c40288065022602141478293007a0d1c0d984d0807b019400f800b01960aec014803d022d044e00380470062037c0288065003e0c941a385290016047430e84c70802044c1d381a90b46097c065812f007e3c2208ec047051e0a4c949804705260a44084c033017605c2042c08501bf0d0c1a2829f054218ec31c8bf2810b0d1c29483450c3a1224252849f088901461a38529068a014406f83fb0c39014614f82a1030100c61a38345091e09dc018808500620d1c13b8f97000e0d1c1a2848f00a23e9c7bb82610056290c18d8fbf10e20a94158823d240e0b4c014405188ca0494497802b048900c67d08007068e09dc1a2848f008e00c4084915320ea097c1b0802b125e45fc09381c7021e0602018c007068e0d0c1a2917922aa45ac83c825f09aa00c401f8f44808f001c1a383450286123c13b8051008e3e8408e917922aa097c018411d868a444c084c467125e097c87a4047800e04741a38143008e09dc1a2848f0686021408481251f4e3ddc7d8826105e20c8c18d412588ca24bc130825b1f5d04260038051068e050c1a28fbb024a00c2042c347068a09a4162892e80a30d1c0a1804704ee0d14247801f00a224bc0848085029211b4234914c82930d1c1a28ec3029a3ea2084c007068a049c084814902a211944e5803f1d8d05461a38f968293001c0848347068a11b423482411e75049e00383470686049c0a48f45042245aa0a4c00706860d14233916904223d0a093c347068a3ef47688fcf070e3f02028c347068a01440a4826104be049c7de8ed10a3a3f3a0a4c347068a05241348cb7024a05367d3845d1f5d05261a3834522aa454c8b283871e5501461a38343068a05cc042825f024e3ef47688fcf00a208fa042c347068a02147d6412f868e00a4268816d022f052408b411d800e0d1c01480470686010408e9055085a43ea023c065008e27dc0f6812e808f011c03dc2b70799011e032807b0162077c0a88047043e078c1748411029905460328151081204d20a8c06500f6077c1a183cb026905361a183cb05d1050e0a1800b029a09c40ab8c1e829b0d1c294805b868a016a0a1c14313ee007c032814d068e1344014804102da05260a88149128d0546003834309c600640a8414d822e00a20a4c007068e0d0c26a873c828707b40a1812f029207f407a827a82930d1c29483450612059c2218620828707b41a3812f0292050c061830706aa0aea0a1c347001607e40fd84c702de05640a1814e82930d1c29483450056052407481fb04e2016a0a4c34520a504be0148117068e0d0c0128041023a43ec7cb81a70032415208ec16d068e13441a184bf128e03642714117868e0d0c1a2804121d6439c7c8904f21d212fc00c8aae822b248446c819111ed03e600384d480ab42c402a90be81bf0a4c1488180812302c400580df1632024206fc299052e060206cc007143d02f61a39090816f001c24b40ad800e054a055c0070fbd029600387c88143001c29040679e12001c05582b1098601040338585003e3bcc02b91f510c61ec43e685dd0e12206c12e83d90d32029409840678082019c05b8215014202b47ad40b7800e3bcc00f804100ce3c5c4318793016e1c1426a81c8816f019c79689ef1e4d015e00380568157) (q (ReplayFast.packedGroup 6 0x23c00d80e90046149c05c408f86fe4232031c035011d0096031801d211e414c0128b9501be444c2e980a70099009600e802501e60244002853a80c703bc031809901d602cc747409980c603d40638e3480c703cc031825f005e011c012913d0146008c02d80a10052440c15280a9079a3a92029c053013103d607980ef01ea004400780eb008203de0028fe081eb097c058802e80bf017c84e40f39efe03cc0118f9281e703bc07c813b00820352076c347004614ac05b8f0a818b0d1c006844f018a04dc5d740a7803a029c74d40b9817e0222031c0ed06fa031400284b303b6001400e83470a56052c35980b90f26018c07983b71e160f7487c40f3803a3a6c1ee8e6e81db03b401480bd01dd03c600c8041011103be00e9039005e414a076c37d20a20df4014908d21ce3e4c01580a3220d039e044909481a70a9402d407984be01e40ca80d281ab0014014409d84c2034a010c2610041014e04e801b00a5031e00d80d0818300146f040b3802a003a054c03b01cd016602c801d02c5028e1588090812f2edc052402f805e413a045c261008d0006000802b004a413a03dc4dd001d0006002800100a601d6075800e808b2e5400740018cca0114011814500ea000484740758046422a022c02301d900162c480f3000a03dc0ab8171015223d42c4800501ee321c0b8820d02ae144c11e80a909660354022843709522ba407d802b01e9011600280f7172205c429683cb072e083411882db07990016002807b011500160ab8045000a162409e82a505ba0aec0328075075a2a8c04b84b3027d01d603a800502ae0114019851680eb00142c48157008a04f416e82bb00ca0a9409f84b30146197c5518097075a01d4077841b0af6078a04bc0630f26422c5b39090811716240794005808a022c1718097018205bc00280c6812f14b4022815700360f34080858901aa022c11e812b012e05c407880fd0152077c015829b0c3e03d204bc01b0a2a02cc274807508ae10241288005012d03f60228157027e006c1e681010966162404582e302e203c41cb8231086e03ee039817c81e31a9429680f081e7131c643408b8036055c0d980f30116495c5a88335065a078c08f82bb01f5022e10681b302ae011409e810705ba0aec15a80ef011605c2079c52d1712162407940fb8b12131c5be40f7934610545c840f5a11e422c7bf80fb213503ce5c381b281e30f2c077c157008a01d41148b9081db0d0c29580d081c31c1481c40dda07203741b4908c81bb005402580eb05f903560ab8045183e09c4149828f0365034605b8ef2800f001c0e140a7800e029a02ec00700b9033e0038118819b001c07f40cb800e0d82046c007011902f600385868177001c18940b9800e299205ac00708f502c600382368137001c1784093800e28ca048c00723f9022600384d8810f001c56d4085800e1eea041c0070b3501f6003850680f3001c18d4077800e0c2a039c007135501c600388b080db001c438406b800e218a034c0070e49018e00383a880b7001c5214055800e1712028c0eb01f1011e003838a8067002c2664031800e1f4a00dc5a10017149400d800b006201f42d2859d044a28345b6800b0a5200cc1a3803100fa149400d85a50b3a0894506805a806300c4779800b00d100ce0188347068a032c7bf848f04ee064c49780332142098c8624033800e422c06e8ab08017002c00d89f7068a14941f9859e80170f5400d83470686002c1f681f90066055c09a83cd00c60f2c263809110420e5c2b94033806200a41a39091000e01041a184bf2116062c099893c80170f5401981fd0172002a019c00700620d1c779801f03da0d0c1a28309060e2db41e68f7f00521b8c02a8019011242ba005c3451826002c0fe80f500a201cc1c082c2803700c4005801b020a3dfc01980b1008e0f540494047808e00c400d81051efe00cc034c0b11745011e1a38031003604147bf80330222011c41081350991011e003801b020a00c41a38f7f0066042408785290a4a018c0148041008e2ec445e87950e1601a40a38131054a19bc4ee908a80d30d0c041814f113210241e5811b03be0c1c4a3406380163202023c4bf212100ce1a2801f1de60fe410080330032011c05e89070652081c860404787ba0f8c860403384020d141fc8ef306860b2c07b890680370d1401980b107f200c41a38ef3003e02e405d8077010a0d0c025801b01c20e142978063008e0eb403680cf01a208f421b83cb08ae155c2ec82030be617d40b7854105de169c035807100d2084c03c8a23010e21fc4ca889f02fe0a2435082d50381021e1a382d7039e227442f9091039a2c2415540799126073c4b440719de62a8c043406b868a0fe4779801f068623c44f180f680c7075403580cf01a208f421b80f2808f00cc03b8345016203841fc8031068e3bcc00f808500162e4403c8029008e1a4403181dd09a205b4395894712c227745114063868604b2023c3470686033422b8047179a04b2023c347021900ce03b808506860d140058033008e072c2ac8c5c808f021403b80331742011c01883470686002c292804b003614fc038807501da055c2bd84570d06134403140718066021403b8ba102ea011a031c3470c861cac4c2898710fa293442c4047806600c41a383430a520d14005804b00361ad4068869101aa) (ReplayFast.packedGroup 5 0x3a3c00a85570ffe003484680db213a16f484c8069048e422a01ac0271d1e037484990970aae1ffc2b34027801a4234050812b1de600fc1b581d31c690036004800d1d1e424406c80f6801b0d24029800c80230044060401784ae034a009d05300263a6c00a80448027423c0118017002641b200bc01701a9004e050801f003638b40098005009e3f5a012c0071d39008601181da803b00240119090802f02f487c4009801202dc00e4009803a00ec013800900ce3b5c00b800500fd005e077803b006a007401380310e5e019c76b8bf71be200cc737801701d90076094801d006a013401280210d8a10dc241801d00c200ec0778b492222091c04f4021804e00d403280208077002400e910d004e002478980ef006a00fc00480cf0ba643bc06f9130806b007484780d1004f0394013803500763a1400b817680770394013803d0076022201ec0230a4d00ee0728579034100d6004905901ca002475080150076039a013c0e5006a0d1c2958fe121160df484c802701c2017a01bc01b1ca900d60049095211a005c7474021803a444c0109052804f002484a4017802e00361df80aa80130034094800909f60074847905321f2006405080212226174c05a846f1d360394786402180da1d5c012801d04c2479402380b10a7644440628e46801b03bc00680a10f1a008413c8f08804300340e8800d004e002407890e6801b009c004800d004216fc2e785d32206022c882402180c603e2006c027001200d40068059035e032c01e8031014a0974165872f0f7e006404d809517c6066c29b84930416008201ac037001a449402a8f10804f0024845908d01421e340138043212e2ad4779402789f642740368757037e02943df80a1100600c439786d70aae16142a880351c6a009c06687e52126173c1d681bc806b031c0284009803a0024011908e8013008c06884fb001200d484e85791fc2130c124807080eb01047f6405789623a3a021c075001b15e404680e9068e003401a80430052023c1be8056811f037c071800e811b02340748579004a1b1421b8483004602441a385a11692015e02b808e8123026c7f7408f805608b403b8ea4811b0094362808d089a4232046c0250d8a10dc1a3808d002e1684747403780ea03a401b801900c6022202ac3e500a901d63469096806f03a404780370122423471a84b1002201d2048c08f01d202440118e45035a02648818247012d02660d6802502720274882403781a202bc04780d10122008c0448265000a00da048c02302bd023e1bf908d011e0094074802b00460b2c04884e302060322048c08f004603a4019803701be00940819104811f))) (q (ReplayFast.packedGroup 4 0x3c6c784820f1d810056000802b002a009c72a4015802a009e02080ac802b01ac3c9805918f601044ea80328007005400880f9000a00a40018074802b00040028031005215bc03c90e68023002487d8009003200c40088e4900360014273401180621cbc05081650001002e004800b223e028487d80190022392400d846f1e1d0046004800100621b040d691b521d5002e000802b0016441c89f8019014243dc23782611e3602c401b400b8016063406a400b8096441403692070022002c040803f070e10ac2708bed0025004600080310d8239140d691b521cd00360118001801a009c0088d3100b24254000909d002a00ce0369207096a0784270842b09b613bc1fe84930ee61e6c1e0800e802b0054013c0092122009c019908b1fc20ac403b9099006a3a3c01c845525420eb40248083010e024c11e80d6806b00340f290948067422c7f08027031608ac0364027a13a00a402e84bf001a4254846806f00e5005600280ea80230024848400d8012009c84b801500260034846909101421e5c0f582811d1e3f84258803315460044324402780120054848800d211a02843cb8027213a00d425881211d1e3f841dd8082806b002400990911de602ec2da909a804f002400a80132122003484684bd070e048c02b8ef2802b002401a9091004e) (q (ReplayFast.packedGroup 3 0x4152001c00300024142001c001004640e2000c00d0002000c05f800500f500060058003000200ac00780071d2e3aa407c806d0162481c12b825f0856303c09d400f8016001400180010056378c0168e54800b00040018005001e000c0d8400f80160004001802b001e01b40c28013034206d4008813b08ce20b412f824e80230024061801716d9003e00080030009002e00e800921f6000c01240058042003a001c0010046004400580010056000c883806d000a481c7f781e908b23fbc000802b00621d6c88390e709be08ec02d910304ae2d12001c00100560044036920700621d6c00c8003000a00a404280150036) (ReplayFast.packedGroup 1 0x6004c000802f2071000e0028003000240e400f82ad02563f440108e85076e01f2002c0090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37078 : (runProg 6 (evenMask 217) (s37078,get4 s37078 0) p37078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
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
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h79 h82 h83 h85 h89 h100 h101 h110 h111 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s37078 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3849,(R Z7434 u89 89),(R u1 Z4 1)⟩,⟨(R (R Z1197 u83 83) u85 85),(R Z4928 u79 79),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2039 48),(R Z5746 u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,Z6746,Z2999,Z2999⟩⟩,⟨⟨Z308,(R Z4118 u127 127),(R Z7559 u82 82),Z308⟩,⟨(R u32 Z1420 32),Z5083,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,Z6004,Z2230,Z2230⟩,⟨Z3184,Z6943,Z3184,Z3184⟩⟩,⟨⟨Z590,Z4378,(R (R Z7648 u21 21) u85 85),Z590⟩,⟨(R u32 Z1581 32),(R Z5262 u79 79),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2460 48),Z6322,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3436,(R Z7103 u83 83),Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4690 u127 127),Z7787,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u100 Z1863 100),(R Z5507 u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2785 u114 114),(R (R Z6488 u21 21) u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3639,(R Z7322 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z158,Z3873,Z7468,Z158⟩,⟨(R u96 Z1232 96),Z4945,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5813 u127 127),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3051 u115 115) u127 127),Z6790,(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨Z357,(R Z4185 u127 127),(R (R Z7579 u83 83) u89 89),Z357⟩,⟨(R u96 Z1458 96),Z5140,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R u100 Z2273 100) 112),(R (R Z6054 u21 21) u85 85),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6977 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z627,Z4452,(R (R Z7672 u21 21) u85 85),Z627⟩,⟨(R u32 Z1642 32),(R Z5298 u79 79),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6368 u82 82),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3465,(R Z7121 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z941,Z4733,Z941,Z941⟩,⟨(R u37 Z1887 37),Z5561,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R Z2836 u115 115),Z6564,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3697,(R (R Z7341 u21 21) u85 85),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3978,(R (R Z7494 u82 82) u83 83),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1311,Z4977,Z1311,Z1311⟩,⟨(R Z2158 u10 10),(R Z5859 u127 127),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3094,(R Z6817 u83 83),Z3094,Z3094⟩⟩,⟨⟨Z403,(R Z4242 u79 79),(R Z7601 u83 83),Z403⟩,⟨(R (R Z1517 u85 85) u89 89),Z5184,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2314,(R (R Z6123 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3328,(R (R Z7056 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R (R Z667 u73 73) u79 79),Z4522,(R Z7688 u89 89),(R (R Z667 u73 73) u79 79)⟩,⟨(R u96 Z1658 96),(R Z5362 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6432 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3527,Z7142,Z3527,Z3527⟩⟩,⟨⟨Z1014,(R Z4773 u79 79),Z1014,Z1014⟩,⟨Z1950,(R Z5585 u127 127),Z1950,Z1950⟩,⟨Z2879,Z6656,Z2879,Z2879⟩,⟨Z3761,Z7381,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z276,(R Z4054 u79 79),(R (R (R Z7511 u21 21) u82 82) u85 85),Z276⟩,⟨Z1375,(R Z5058 u79 79),Z1375,Z1375⟩,⟨Z2201,Z5934,Z2201,Z2201⟩,⟨Z3150,Z6853,Z3150,Z3150⟩⟩,⟨⟨Z531,(R Z4310 u127 127),(R Z7630 u83 83),Z531⟩,⟨(R u96 Z1549 96),(R Z5205 u79 79),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z736,Z4632,(R Z7730 u89 89),Z736⟩,⟨(R u100 Z1796 100),Z5459,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2749,(R (R Z6466 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3572,Z7172,Z3572,Z3572⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4901,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1992 37),(R Z5704 u127 127),(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2965,(R Z6718 u83 83),Z2965,Z2965⟩,⟨Z3817,(R (R (R Z7411 u21 21) u83 83) u85 85),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3855,(R Z7439 u89 89),(R u65 Z29 65)⟩,⟨Z1201,(R Z4932 u79 79),Z1201,Z1201⟩,⟨(R u112 Z2058 112),(R Z5751 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,Z6773,Z3018,Z3018⟩⟩,⟨⟨(R Z322 u3 3),Z4134,(R Z7566 u82 82),(R Z322 u3 3)⟩,⟨(R u32 Z1430 32),Z5094,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2237 u111 111),Z6016,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3210 u110 110),(R Z6954 u82 82),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u74 Z595 74),Z4398,(R (R Z7653 u21 21) u85 85),(R u74 Z595 74)⟩,⟨(R u96 Z1603 96),(R Z5266 u79 79),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2465 48),Z6340,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3445,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3445,Z3445⟩⟩,⟨⟨Z830,Z4702,Z7836,Z830⟩,⟨(R u100 Z1867 100),Z5525,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2791,(R Z6498 u89 89),Z2791,Z2791⟩,⟨Z3645,(R Z7327 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3877,Z7474,(R (R Z165 u3 3) u36 36)⟩,⟨(R u96 Z1241 96),Z4950,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,Z5819,Z2110,Z2110⟩,⟨Z3068,(R (R Z6795 u82 82) u89 89),Z3068,Z3068⟩⟩,⟨⟨Z374,(R Z4198 u79 79),(R (R Z7584 u83 83) u89 89),Z374⟩,⟨Z1473,Z5145,Z1473,Z1473⟩,⟨(R u112 Z2280 112),Z6066,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6981 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z634,Z4470,(R (R Z7676 u21 21) u85 85),Z634⟩,⟨(R u96 Z1646 96),(R (R Z5306 u79 79) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2518 113),(R Z6392 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,(R Z7125 u89 89),Z3491,Z3491⟩⟩,⟨⟨Z989,Z4742,Z989,Z989⟩,⟨(R u37 (R Z1896 u33 33) 37),(R Z5565 u127 127),(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2841,Z6580,Z2841,Z2841⟩,⟨Z3704,(R Z7346 u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3990,(R (R Z7498 u82 82) u83 83),(R (R Z244 u85 85) u101 101)⟩,⟨Z1325,(R Z5001 u127 127),Z1325,Z1325⟩,⟨(R u74 Z2166 74),Z5864,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3104,(R (R Z6822 u21 21) u85 85),Z3104,Z3104⟩⟩,⟨⟨(R u74 Z498 74),Z4258,(R Z7613 u83 83),(R u74 Z498 74)⟩,⟨(R u32 Z1521 32),(R Z5189 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),Z6136,(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3337,Z7062,Z3337,Z3337⟩⟩,⟨⟨Z679,Z4538,(R Z7695 u89 89),Z679⟩,⟨Z1712,(R Z5389 u127 127),Z1712,Z1712⟩,⟨(R u49 (R u37 Z2687 37) 49),(R Z6448 u83 83),(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,⟨Z3533,Z7159,Z3533,Z3533⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4796,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1969,(R Z5624 u127 127),Z1969,Z1969⟩,⟨Z2892,Z6672,Z2892,Z2892⟩,⟨Z3765,Z7394,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z283,Z4066,(R (R Z7520 u82 82) u89 89),Z283⟩,⟨Z1380,(R Z5062 u79 79),Z1380,Z1380⟩,⟨Z2205,Z5950,Z2205,Z2205⟩,⟨(R Z3154 u127 127),Z6878,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4326,(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z5221 u79 79) u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),Z6268,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3394,(R Z7090 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z740,Z4644,Z7739,Z740⟩,⟨(R u100 Z1847 100),Z5478,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2759 u50 50),(R (R Z6471 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3613,Z7298,Z3613,Z3613⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4905,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2009,Z5721,Z2009,Z2009⟩,⟨(R (R Z2971 u50 50) u57 57),Z6729,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3824,(R Z7417 u83 83),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3861,Z7444,(R u1 Z38 1)⟩,⟨(R u32 Z1210 32),(R (R Z4936 u79 79) u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R Z5795 u127 127),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3028,(R (R Z6781 u21 21) u85 85),Z3028,Z3028⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),Z4158,(R (R (R Z7571 u21 21) u83 83) u85 85),(R (R Z347 u67 67) u79 79)⟩,⟨(R u96 Z1444 96),Z5104,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z6028,Z2242,Z2242⟩,⟨Z3232,(R Z6961 u83 83),Z3232,Z3232⟩⟩,⟨⟨(R u74 Z606 74),Z4414,(R (R Z7657 u21 21) u85 85),(R u74 Z606 74)⟩,⟨(R u32 Z1630 32),(R Z5283 u79 79),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2469 48),(R (R Z6352 u82 82) u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3452,(R (R Z7112 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z894,(R Z4720 u127 127),Z7845,Z894⟩,⟨(R u37 Z1873 37),Z5530,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2802,(R Z6524 u89 89),Z2802,Z2802⟩,⟨Z3663,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3881,Z7480,(R u100 Z187 100)⟩,⟨(R u96 Z1247 96),Z4966,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2133 u73 73),(R Z5836 u127 127),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3080,(R Z6802 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z380,(R Z4212 u79 79),(R Z7590 u83 83),Z380⟩,⟨Z1485,Z5160,Z1485,Z1485⟩,⟨(R u112 Z2287 112),Z6090,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3320,Z7003,Z3320,Z3320⟩⟩,⟨⟨(R Z643 u9 9),Z4494,(R (R Z7680 u21 21) u85 85),(R Z643 u9 9)⟩,⟨(R u96 Z1650 96),(R (R Z5311 u79 79) u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2646,(R (R (R Z6403 u21 21) u83 83) u85 85),Z2646,Z2646⟩,⟨Z3498,Z7131,Z3498,Z3498⟩⟩,⟨⟨Z995,Z4757,Z995,Z995⟩,⟨(R u37 Z1927 37),Z5577,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨Z2862,Z6588,Z2862,Z2862⟩,⟨Z3715,Z7353,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z261,Z4006,(R (R (R Z7502 u21 21) u82 82) u85 85),Z261⟩,⟨(R u74 Z1349 74),(R Z5046 u127 127),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2177 74),(R Z5868 u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3109,(R (R Z6826 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4278,(R Z7619 u83 83),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),(R Z5194 u79 79),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2347 u101 101) u111 111),Z6156,(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3352,Z7066,Z3352,Z3352⟩⟩,⟨⟨(R Z694 u10 10),Z4602,(R Z7702 u89 89),(R Z694 u10 10)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5417 u127 127),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2708 113),(R (R Z6453 u21 21) u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3553,Z7163,Z3553,Z3553⟩⟩,⟨⟨(R Z1040 u83 83),(R Z4812 u127 127),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R (R Z1975 u101 101) u110 110),Z5658,(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩,⟨(R u113 Z2930 113),Z6688,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3773,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z293,Z4078,(R Z7529 u82 82),Z293⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z5067 u79 79),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2214,(R Z5976 u82 82),Z2214,Z2214⟩,⟨Z3158,Z6896,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z4340,(R (R (R Z7639 u21 21) u85 85) u89 89),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u32 Z1573 32),(R Z5242 u79 79),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),Z6290,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3422,(R Z7094 u82 82),Z3422,Z3422⟩⟩,⟨⟨Z746,Z4654,Z7761,Z746⟩,⟨(R u100 Z1852 100),(R Z5487 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2770,(R (R Z6476 u21 21) u85 85),Z2770,Z2770⟩,⟨Z3617,Z7306,Z3617,Z3617⟩⟩,⟨⟨Z1165,Z4916,Z1165,Z1165⟩,⟨(R (R Z2024 u101 101) u111 111),Z5728,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z2985,(R (R Z6736 u21 21) u85 85),Z2985,Z2985⟩,⟨Z3829,(R (R Z7425 u21 21) u85 85),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3868,Z7452,(R u1 Z45 1)⟩,⟨(R u32 Z1218 32),Z4940,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z5809,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨(R (R Z3046 u115 115) u127 127),Z6786,(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨(R (R Z352 u67 67) u79 79),Z4172,(R (R (R Z7575 u21 21) u83 83) u85 85),(R (R Z352 u67 67) u79 79)⟩,⟨(R u96 Z1451 96),Z5127,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),(R Z6046 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3236,(R (R Z6972 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z620,Z4434,(R (R Z7668 u21 21) u85 85),Z620⟩,⟨(R u32 Z1635 32),(R Z5290 u79 79),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2483 112),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3458,(R (R Z7116 u21 21) u85 85),Z3458,Z3458⟩⟩,⟨⟨(R Z905 u50 50),(R Z4726 u127 127),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u37 Z1880 37),Z5540,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2813 u51 51),Z6542,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3670,(R (R Z7337 u21 21) u85 85),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3885,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),(R u1 Z199 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4972,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2138,(R Z5852 u127 127),Z2138,Z2138⟩,⟨Z3087,(R Z6808 u83 83),Z3087,Z3087⟩⟩,⟨⟨Z391,(R Z4230 u79 79),(R Z7594 u83 83),Z391⟩,⟨(R (R Z1513 u85 85) u89 89),Z5167,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u37 Z2306 37),(R Z6115 u82 82),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3324,Z7023,Z3324,Z3324⟩⟩,⟨⟨Z654,(R Z4509 u127 127),(R (R Z7684 u21 21) u85 85),Z654⟩,⟨(R u96 Z1654 96),Z5335,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u100 Z2671 100),(R Z6424 u83 83),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3505,Z7136,Z3505,Z3505⟩⟩,⟨⟨Z999,(R Z4767 u127 127),Z999,Z999⟩,⟨(R u37 Z1932 37),Z5581,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2867,Z6640,Z2867,Z2867⟩,⟨Z3756,Z7361,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z269,Z4032,(R (R (R Z7507 u21 21) u82 82) u85 85),Z269⟩,⟨Z1362,Z5054,Z1362,Z1362⟩,⟨Z2189,(R Z5872 u127 127),Z2189,Z2189⟩,⟨(R Z3127 u57 57),(R Z6833 u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z512,Z4296,(R Z7625 u83 83),Z512⟩,⟨(R u32 Z1535 32),(R Z5199 u79 79),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),Z6164,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,Z7076,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4618 u127 127),(R Z7722 u89 89),Z705⟩,⟨(R (R (R Z1786 u33 33) u36 36) u51 51),Z5429,(R (R (R Z1786 u33 33) u36 36) u51 51),(R (R (R Z1786 u33 33) u36 36) u51 51)⟩,⟨Z2742,(R (R Z6457 u21 21) u85 85),Z2742,Z2742⟩,⟨Z3560,Z7168,Z3560,Z3560⟩⟩,⟨⟨(R Z1119 u21 21),Z4870,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u37 Z1988 37),Z5689,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2946,Z6708,Z2946,Z2946⟩,⟨Z3799,(R Z7404 u82 82),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4098,(R Z7550 u82 82),(R Z298 u66 66)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z5071 u79 79),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2223,(R (R Z5982 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3179,(R Z6933 u83 83),Z3179,Z3179⟩⟩,⟨⟨Z565,Z4358,(R (R Z7643 u21 21) u85 85),Z565⟩,⟨(R u32 Z1577 32),(R (R Z5257 u79 79) u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),(R (R Z6303 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3430,(R Z7098 u83 83),Z3430,Z3430⟩⟩,⟨⟨Z777,(R Z4670 u127 127),Z7780,Z777⟩,⟨(R u100 Z1857 100),Z5501,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2780,(R (R Z6481 u21 21) u85 85),Z2780,Z2780⟩,⟨Z3632,(R Z7316 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z1184,(R Z4923 u79 79),Z1184,Z1184⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z5742 u127 127),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R Z2994 u114 114),Z6742,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3842,(R (R Z7430 u21 21) u85 85),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3850,(R Z7435 u89 89),(R u1 Z6 1)⟩,⟨(R Z1198 u85 85),(R Z4929 u79 79),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2044 48),Z5748,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3005,(R Z6765 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z309,(R Z4122 u79 79),(R Z7560 u82 82),Z309⟩,⟨(R u32 Z1424 32),(R Z5087 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2231,Z6005,Z2231,Z2231⟩,⟨Z3189,(R (R Z6946 u82 82) u83 83),Z3189,Z3189⟩⟩,⟨⟨(R Z591 u10 10),Z4386,(R (R Z7649 u21 21) u85 85),(R Z591 u10 10)⟩,⟨(R u32 Z1582 32),(R Z5263 u79 79),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2461 48),Z6324,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3437,(R Z7104 u83 83),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4694,Z7794,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u100 Z1864 100),(R Z5508 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2786 u114 114),(R (R Z6489 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3641,(R Z7323 u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3874,Z7469,(R Z162 u3 3)⟩,⟨(R u96 Z1235 96),Z4946,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5814,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3052,Z6792,Z3052,Z3052⟩⟩,⟨⟨Z359,(R Z4186 u127 127),(R (R Z7581 u83 83) u89 89),Z359⟩,⟨Z1463,Z5141,Z1463,Z1463⟩,⟨(R u112 Z2274 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6978 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z628,Z4454,(R (R Z7673 u21 21) u85 85),Z628⟩,⟨(R u96 Z1643 96),(R Z5303 u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2515 113),(R Z6378 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,(R Z7122 u89 89),Z3467,Z3467⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z4734 u79 79),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 Z1891 37),Z5562,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R (R Z2838 u115 115) u127 127),Z6566,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,⟨Z3699,(R (R Z7342 u21 21) u85 85),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3980,(R (R Z7495 u82 82) u83 83),(R u65 Z221 65)⟩,⟨Z1312,Z4994,Z1312,Z1312⟩,⟨(R Z2159 u10 10),(R Z5861 u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3099,(R (R (R Z6818 u21 21) u85 85) u89 89),Z3099,Z3099⟩⟩,⟨⟨Z404,(R Z4246 u79 79),(R Z7602 u83 83),Z404⟩,⟨(R (R Z1518 u85 85) u89 89),Z5185,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u37 Z2315 37),(R (R Z6124 u21 21) u85 85),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3331,(R Z7057 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R Z669 u73 73),Z4530,(R Z7690 u89 89),(R Z669 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5368,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2681,(R Z6436 u83 83),Z2681,Z2681⟩,⟨Z3528,Z7143,Z3528,Z3528⟩⟩,⟨⟨Z1015,(R Z4775 u79 79),Z1015,Z1015⟩,⟨Z1962,(R Z5586 u127 127),Z1962,Z1962⟩,⟨Z2882,Z6664,Z2882,Z2882⟩,⟨Z3762,Z7386,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z277,(R Z4056 u79 79),(R (R Z7512 u82 82) u89 89),Z277⟩,⟨Z1376,(R Z5059 u79 79),Z1376,Z1376⟩,⟨Z2202,Z5942,Z2202,Z2202⟩,⟨Z3151,Z6870,Z3151,Z3151⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4314,(R Z7631 u83 83),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),(R Z5211 u79 79),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,(R (R Z7084 u82 82) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z737,Z4633,(R Z7731 u89 89),Z737⟩,⟨(R (R Z1817 u67 67) u115 115),Z5473,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2750,(R (R Z6468 u21 21) u85 85),Z2750,Z2750⟩,⟨Z3589,(R Z7293 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z4902 u127 127),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1993 37),(R Z5706 u127 127),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6719 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3820,(R (R Z7412 u83 83) u89 89),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3856,(R Z7440 u89 89),(R u65 Z30 65)⟩,⟨(R u32 Z1203 32),(R Z4933 u79 79),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z5752 u127 127),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6777,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z4146,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R Z323 u3 3)⟩,⟨(R u32 Z1431 32),Z5097,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2238 u111 111),Z6020,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3222,(R Z6955 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z599,Z4402,(R (R Z7654 u21 21) u85 85),Z599⟩,⟨(R u32 Z1627 32),(R (R Z5267 u79 79) u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2466 48),Z6348,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3446,(R (R Z7108 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4706 u127 127),Z7837,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1868 100),Z5526,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2795,(R Z6508 u89 89),Z2795,Z2795⟩,⟨Z3647,(R Z7328 u83 83),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3878,Z7476,(R (R Z166 u3 3) u36 36)⟩,⟨(R u96 Z1242 96),(R Z4951 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2112,Z5828,Z2112,Z2112⟩,⟨Z3075,(R Z6796 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z377,(R Z4202 u79 79),(R (R Z7586 u83 83) u89 89),Z377⟩,⟨Z1476,Z5146,Z1476,Z1476⟩,⟨(R u112 Z2281 112),Z6074,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3317,(R Z6982 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z638,Z4482,(R (R Z7677 u21 21) u85 85),Z638⟩,⟨(R u96 Z1647 96),(R Z5307 u79 79),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2519 113),(R Z6399 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z7126 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z990,Z4744,Z990,Z990⟩,⟨(R u37 (R Z1897 u33 33) 37),(R Z5571 u127 127),(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2852,Z6582,Z2852,Z2852⟩,⟨Z3706,(R Z7349 u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z247,Z3994,(R (R Z7499 u82 82) u83 83),Z247⟩,⟨(R Z1328 u10 10),Z5007,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2170,(R Z5865 u127 127),Z2170,Z2170⟩,⟨Z3105,(R (R Z6823 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z501 74),Z4262,(R Z7616 u83 83),(R u74 Z501 74)⟩,⟨(R u32 Z1522 32),(R Z5191 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6148,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3339,Z7063,Z3339,Z3339⟩⟩,⟨⟨Z680,Z4542,(R Z7696 u89 89),Z680⟩,⟨Z1730,Z5410,Z1730,Z1730⟩,⟨(R u49 Z2692 49),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3536,Z7160,Z3536,Z3536⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4804,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R Z1971 u101 101) u110 110),(R Z5649 u127 127),(R (R Z1971 u101 101) u110 110),(R (R Z1971 u101 101) u110 110)⟩,⟨(R u113 Z2921 113),Z6680,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3767,Z7395,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z287,Z4068,(R (R Z7521 u82 82) u89 89),Z287⟩,⟨Z1383,(R Z5064 u79 79),Z1383,Z1383⟩,⟨Z2208,Z5951,Z2208,Z2208⟩,⟨(R Z3155 u127 127),Z6882,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4334,(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z5224 u79 79),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),Z6276,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3395,(R Z7091 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z741,(R Z4645 u127 127),Z7752,Z741⟩,⟨(R u100 Z1848 100),Z5479,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2763,(R (R Z6472 u21 21) u85 85),Z2763,Z2763⟩,⟨Z3614,Z7301,Z3614,Z3614⟩⟩,⟨⟨(R Z1147 u82 82),Z4906,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2010,Z5723,Z2010,Z2010⟩,⟨Z2979,Z6732,Z2979,Z2979⟩,⟨Z3826,(R Z7422 u83 83),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3863,Z7447,(R u1 Z39 1)⟩,⟨(R u32 Z1212 32),Z4937,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),(R Z5801 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3029,(R Z6782 u89 89),Z3029,Z3029⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),Z4160,(R (R (R Z7572 u21 21) u83 83) u85 85),(R (R Z348 u67 67) u79 79)⟩,⟨(R u96 Z1445 96),Z5110,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z6030,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3233,(R Z6966 u83 83),Z3233,Z3233⟩⟩,⟨⟨Z611,(R Z4418 u127 127),(R (R Z7658 u21 21) u85 85),Z611⟩,⟨(R u32 Z1632 32),(R (R Z5284 u79 79) u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3454,(R (R Z7113 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨Z895,Z4721,Z7847,Z895⟩,⟨(R u37 Z1874 37),(R Z5531 u127 127),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2803,(R Z6528 u89 89),Z2803,Z2803⟩,⟨Z3665,(R (R Z7333 u21 21) u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3882,Z7482,(R (R Z188 u66 66) u67 67)⟩,⟨Z1250,Z4967,Z1250,Z1250⟩,⟨(R Z2134 u73 73),(R Z5837 u127 127),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3081,(R Z6805 u82 82),Z3081,Z3081⟩⟩,⟨⟨Z383,(R Z4218 u79 79),(R Z7591 u83 83),Z383⟩,⟨(R Z1490 u21 21),Z5161,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2295,Z6092,Z2295,Z2295⟩,⟨Z3321,Z7004,Z3321,Z3321⟩⟩,⟨⟨(R Z644 u9 9),Z4498,(R (R Z7681 u21 21) u85 85),(R Z644 u9 9)⟩,⟨(R u96 Z1651 96),(R (R Z5312 u79 79) u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z6404 u21 21) u83 83) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3500,Z7132,Z3500,Z3500⟩⟩,⟨⟨Z996,Z4760,Z996,Z996⟩,⟨(R u37 Z1929 37),Z5578,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2864,Z6592,Z2864,Z2864⟩,⟨Z3716,Z7356,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z262,Z4014,(R (R (R Z7503 u21 21) u82 82) u85 85),Z262⟩,⟨(R u74 Z1352 74),(R Z5050 u127 127),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2178 74),Z5869,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3115,(R (R Z6827 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4282,(R Z7620 u83 83),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1532 32),(R Z5195 u79 79),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),Z6159,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3355,Z7067,Z3355,Z3355⟩⟩,⟨⟨Z695,Z4604,(R Z7703 u89 89),Z695⟩,⟨(R u100 Z1749 100),Z5422,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2712 113),(R (R Z6454 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3555,Z7164,Z3555,Z3555⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4848 u127 127),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1976 u110 110),(R Z5662 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3774,(R (R Z7400 u82 82) u89 89),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4080,(R Z7530 u82 82),(R Z294 u66 66)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z5068 u79 79),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2217,(R Z5977 u83 83),Z2217,Z2217⟩,⟨Z3163,Z6897,Z3163,Z3163⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4346,(R (R (R Z7640 u21 21) u85 85) u89 89),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),(R Z5247 u79 79),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),Z6292,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3424,(R (R (R Z7095 u21 21) u83 83) u85 85),Z3424,Z3424⟩⟩,⟨⟨Z747,Z4656,Z7762,Z747⟩,⟨(R u100 Z1853 100),(R Z5493 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2774,(R (R Z6477 u21 21) u85 85),Z2774,Z2774⟩,⟨Z3618,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3618,Z3618⟩⟩,⟨⟨Z1166,(R Z4920 u127 127),Z1166,Z1166⟩,⟨(R (R Z2025 u101 101) u111 111),Z5733,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z2988,(R Z6737 u89 89),Z2988,Z2988⟩,⟨Z3830,(R (R Z7427 u21 21) u85 85),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3869,Z7455,Z141⟩,⟨(R u32 Z1219 32),Z4941,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R Z5810 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3047 u115 115) u127 127),Z6787,(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z353,Z4178,(R (R (R Z7576 u21 21) u83 83) u85 85),Z353⟩,⟨(R u96 Z1452 96),Z5133,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R Z6048 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3264,(R (R Z6973 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z621,Z4438,(R (R Z7669 u21 21) u85 85),Z621⟩,⟨(R u32 Z1636 32),(R (R Z5291 u79 79) u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2484 112),(R (R Z6360 u82 82) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3460,(R (R Z7117 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R Z906 u50 50),(R Z4728 u127 127),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u37 Z1881 37),(R Z5541 u127 127),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2823,Z6552,Z2823,Z2823⟩,⟨Z3672,(R (R Z7338 u21 21) u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3886,(R (R (R Z7490 u82 82) u83 83) u89 89),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4973,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2139,Z5855,Z2139,Z2139⟩,⟨Z3088,(R Z6814 u83 83),Z3088,Z3088⟩⟩,⟨⟨Z392,(R Z4234 u79 79),(R Z7595 u83 83),Z392⟩,⟨(R (R Z1514 u85 85) u89 89),Z5173,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u37 Z2310 37),(R Z6120 u83 83),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3325,Z7053,Z3325,Z3325⟩⟩,⟨⟨Z664,(R Z4510 u127 127),(R (R Z7685 u21 21) u85 85),Z664⟩,⟨(R u96 Z1655 96),Z5337,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2672,(R Z6425 u83 83),Z2672,Z2672⟩,⟨Z3506,Z7138,Z3506,Z3506⟩⟩,⟨⟨Z1002,(R Z4768 u79 79),Z1002,Z1002⟩,⟨(R u37 Z1934 37),Z5582,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2869,Z6648,Z2869,Z2869⟩,⟨Z3758,Z7363,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z270,Z4034,(R (R (R Z7508 u21 21) u82 82) u85 85),Z270⟩,⟨Z1369,(R Z5055 u127 127),Z1369,Z1369⟩,⟨Z2191,Z5879,Z2191,Z2191⟩,⟨(R Z3130 u57 57),(R Z6835 u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z518,Z4298,(R Z7626 u83 83),Z518⟩,⟨(R u96 Z1546 96),(R Z5200 u79 79),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),Z6168,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3375,Z7077,Z3375,Z3375⟩⟩,⟨⟨(R u74 Z714 74),(R Z4620 u127 127),(R Z7725 u89 89),(R u74 Z714 74)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),(R Z5430 u127 127),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51)⟩,⟨Z2743,(R (R Z6459 u21 21) u85 85),Z2743,Z2743⟩,⟨Z3561,Z7169,Z3561,Z3561⟩⟩,⟨⟨Z1121,(R Z4875 u127 127),Z1121,Z1121⟩,⟨(R u37 Z1989 37),(R Z5692 u127 127),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2958,Z6710,Z2958,Z2958⟩,⟨Z3800,(R Z7405 u82 82),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4102,(R Z7551 u82 82),(R Z299 u66 66)⟩,⟨Z1413,(R (R Z5072 u79 79) u127 127),Z1413,Z1413⟩,⟨Z2224,(R (R Z5983 u21 21) u85 85),Z2224,Z2224⟩,⟨Z3180,(R (R Z6934 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z574,(R Z4366 u127 127),(R (R Z7645 u21 21) u85 85),Z574⟩,⟨(R u32 Z1578 32),(R Z5259 u79 79),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2456 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3432,(R Z7100 u83 83),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4678,Z7782,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1858 100),Z5503,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2781 u114 114),(R (R Z6483 u21 21) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3633,(R Z7318 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z1194,(R Z4924 u79 79),Z1194,Z1194⟩,⟨Z2030,Z5743,Z2030,Z2030⟩,⟨(R Z2996 u114 114),Z6743,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3843,(R (R Z7431 u21 21) u85 85),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3852,(R Z7437 u89 89),(R u1 Z13 1)⟩,⟨(R Z1199 u83 83),(R Z4930 u79 79),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2045 48),(R Z5749 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z6766 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z310,(R Z4124 u79 79),(R Z7562 u82 82),Z310⟩,⟨(R u32 Z1425 32),Z5091,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2235,Z6008,Z2235,Z2235⟩,⟨(R Z3207 u110 110),(R (R (R Z6947 u21 21) u82 82) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u74 Z593 74),Z4390,(R (R Z7650 u21 21) u85 85),(R u74 Z593 74)⟩,⟨(R u96 Z1599 96),(R Z5264 u79 79),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2462 48),Z6332,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3439,(R Z7105 u83 83),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4696,Z7795,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u100 Z1865 100),Z5513,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2787,(R (R Z6492 u21 21) u85 85),Z2787,Z2787⟩,⟨Z3642,(R Z7325 u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3875,Z7471,(R (R Z163 u3 3) u36 36)⟩,⟨(R u96 Z1236 96),Z4947,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5815 u127 127),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3054,(R (R Z6793 u82 82) u83 83),Z3054,Z3054⟩⟩,⟨⟨Z360,(R Z4190 u79 79),(R (R Z7582 u83 83) u89 89),Z360⟩,⟨Z1466,Z5143,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6062,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6979 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z632,Z4458,(R (R Z7674 u21 21) u85 85),Z632⟩,⟨(R u96 Z1644 96),(R Z5304 u79 79),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2516 113),(R Z6380 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R Z7123 u89 89),Z3488,Z3488⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4735,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5563,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R Z2839 u115 115) u127 127),Z6568,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,⟨Z3701,(R Z7343 u89 89),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3982 u79 79),(R (R Z7496 u82 82) u83 83),(R u65 Z225 65)⟩,⟨Z1314,Z4996,Z1314,Z1314⟩,⟨(R Z2162 u10 10),(R Z5862 u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3101,(R (R Z6819 u21 21) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z405,(R (R Z4250 u79 79) u127 127),(R Z7603 u83 83),Z405⟩,⟨Z1519,(R Z5186 u127 127),Z1519,Z1519⟩,⟨Z2340,(R Z6127 u89 89),Z2340,Z2340⟩,⟨Z3333,Z7058,Z3333,Z3333⟩⟩,⟨⟨(R (R Z670 u73 73) u79 79),Z4534,(R Z7691 u89 89),(R (R Z670 u73 73) u79 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5371,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2682 49),(R Z6440 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3530,Z7156,Z3530,Z3530⟩⟩,⟨⟨Z1034,(R Z4779 u79 79),Z1034,Z1034⟩,⟨Z1963,(R Z5597 u127 127),Z1963,Z1963⟩,⟨Z2890,Z6668,Z2890,Z2890⟩,⟨Z3763,Z7387,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z281,Z4058,(R (R Z7516 u82 82) u89 89),Z281⟩,⟨Z1378,(R Z5060 u79 79),Z1378,Z1378⟩,⟨Z2203,Z5943,Z2203,Z2203⟩,⟨(R Z3152 u127 127),Z6871,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4318,(R Z7632 u83 83),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),(R Z5213 u79 79),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),(R Z6252 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,(R Z7085 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z738,Z4634,(R Z7732 u89 89),Z738⟩,⟨(R u100 Z1845 100),Z5476,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2754,(R (R Z6469 u21 21) u85 85),Z2754,Z2754⟩,⟨Z3594,(R (R Z7295 u21 21) u85 85),Z3594,Z3594⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z4903 u127 127),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1996,(R Z5707 u127 127),Z1996,Z1996⟩,⟨(R (R Z2968 u50 50) u57 57),Z6721,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3821,(R Z7414 u83 83),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3859,(R Z7441 u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1206 32),(R Z4934 u79 79),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),Z5792,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6778,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z326 u3 3),Z4148,(R (R (R Z7568 u21 21) u83 83) u85 85),(R Z326 u3 3)⟩,⟨(R u32 Z1432 32),Z5100,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2240 u111 111),Z6024,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3226,(R Z6956 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z600,Z4406,(R (R Z7655 u21 21) u85 85),Z600⟩,⟨(R u32 Z1628 32),(R Z5280 u79 79),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2467 48),(R (R Z6349 u82 82) u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3447,(R (R Z7109 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4710,Z7841,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1869 100),Z5528,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2796,(R Z6512 u89 89),Z2796,Z2796⟩,⟨Z3649,(R Z7330 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3879,Z7478,(R u100 Z185 100)⟩,⟨(R u96 Z1244 96),Z4957,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2121,Z5832,Z2121,Z2121⟩,⟨Z3077,(R Z6797 u82 82),Z3077,Z3077⟩⟩,⟨⟨Z378,(R Z4206 u79 79),(R (R Z7587 u83 83) u89 89),Z378⟩,⟨Z1478,(R Z5147 u127 127),Z1478,Z1478⟩,⟨(R u112 (R u100 Z2285 100) 112),Z6076,(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3318,Z6996,Z3318,Z3318⟩⟩,⟨⟨(R Z639 u9 9),Z4490,(R (R Z7678 u21 21) u85 85),(R Z639 u9 9)⟩,⟨(R u96 Z1648 96),(R (R Z5309 u79 79) u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R Z6401 u21 21) u83 83) u85 85),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3495,(R Z7127 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z992,(R Z4750 u127 127),Z992,Z992⟩,⟨Z1924,Z5574,Z1924,Z1924⟩,⟨Z2853,Z6584,Z2853,Z2853⟩,⟨Z3708,(R Z7351 u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z257,Z3998,(R (R Z7500 u82 82) u83 83),Z257⟩,⟨(R Z1330 u10 10),(R Z5028 u127 127),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2171 74),Z5866,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3107,(R (R Z6824 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨(R u74 Z504 74),Z4266,(R Z7617 u83 83),(R u74 Z504 74)⟩,⟨(R u32 Z1523 32),(R Z5192 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),Z6152,(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3341,Z7064,Z3341,Z3341⟩⟩,⟨⟨(R Z692 u10 10),(R Z4550 u127 127),(R Z7698 u89 89),(R Z692 u10 10)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),(R Z5411 u127 127),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩,⟨(R u49 (R u37 Z2693 37) 49),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,⟨Z3540,Z7161,Z3540,Z3540⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4805,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R (R Z1972 u101 101) u110 110),(R Z5651 u127 127),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨(R u113 Z2924 113),Z6684,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3769,Z7396,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z288,Z4070,(R Z7522 u82 82),Z288⟩,⟨Z1396,(R Z5065 u79 79),Z1396,Z1396⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨Z3156,Z6883,Z3156,Z3156⟩⟩,⟨⟨Z548,Z4336,(R (R (R Z7637 u21 21) u85 85) u89 89),Z548⟩,⟨(R u96 Z1561 96),(R Z5227 u79 79),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),Z6284,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3397,(R Z7092 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z742,(R Z4646 u127 127),Z7753,Z742⟩,⟨(R u100 Z1850 100),(R Z5480 u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2768,(R (R Z6473 u21 21) u85 85),Z2768,Z2768⟩,⟨Z3615,Z7303,Z3615,Z3615⟩⟩,⟨⟨Z1148,Z4910,Z1148,Z1148⟩,⟨Z2013,(R Z5724 u127 127),Z2013,Z2013⟩,⟨Z2982,(R Z6734 u82 82),Z2982,Z2982⟩,⟨Z3827,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3864,Z7448,(R u1 Z41 1)⟩,⟨(R u32 Z1215 32),Z4938,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z5807,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,Z6783,Z3035,Z3035⟩⟩,⟨⟨(R Z349 u67 67),Z4166,(R (R (R Z7573 u21 21) u83 83) u85 85),(R Z349 u67 67)⟩,⟨(R u96 Z1446 96),Z5116,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2248 48),Z6040,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,(R Z6968 u83 83),Z3234,Z3234⟩⟩,⟨⟨Z616,Z4422,(R (R Z7659 u21 21) u85 85),Z616⟩,⟨(R u32 Z1633 32),(R Z5287 u79 79),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2481 112),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3455,(R (R Z7114 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z897,Z4724,Z7848,Z897⟩,⟨(R u37 Z1875 37),Z5534,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2807,(R Z6532 u89 89),Z2807,Z2807⟩,⟨Z3666,(R (R Z7334 u21 21) u85 85),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z194,Z3883,Z7485,Z194⟩,⟨Z1255,Z4970,Z1255,Z1255⟩,⟨(R Z2135 u73 73),(R Z5846 u127 127),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3082,(R (R (R Z6806 u21 21) u83 83) u85 85),Z3082,Z3082⟩⟩,⟨⟨Z385,(R Z4222 u79 79),(R Z7592 u83 83),Z385⟩,⟨Z1502,Z5163,Z1502,Z1502⟩,⟨Z2302,Z6098,Z2302,Z2302⟩,⟨Z3322,Z7006,Z3322,Z3322⟩⟩,⟨⟨Z652,Z4502,(R (R Z7682 u21 21) u85 85),Z652⟩,⟨(R u96 Z1652 96),Z5327,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R Z6408 u83 83) u89 89),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3501,Z7133,Z3501,Z3501⟩⟩,⟨⟨Z997,Z4762,Z997,Z997⟩,⟨(R u37 Z1930 37),Z5579,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2865,Z6632,Z2865,Z2865⟩,⟨Z3719,Z7358,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z263,Z4018,(R (R (R Z7505 u21 21) u82 82) u85 85),Z263⟩,⟨(R (R Z1355 u82 82) u89 89),Z5051,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u74 Z2182 74),(R Z5870 u127 127),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3120,(R (R Z6828 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4290,(R Z7621 u83 83),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1533 32),(R Z5196 u79 79),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z6160,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3357,(R Z7069 u83 83),Z3357,Z3357⟩⟩,⟨⟨(R Z697 u10 10),Z4606,(R Z7716 u89 89),(R Z697 u10 10)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5423,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u113 Z2718 113),(R (R Z6455 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3557,Z7165,Z3557,Z3557⟩⟩,⟨⟨Z1095,Z4854,Z1095,Z1095⟩,⟨Z1977,(R Z5679 u127 127),Z1977,Z1977⟩,⟨(R u113 Z2936 113),Z6696,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3793,(R Z7401 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4086,(R Z7537 u82 82),(R Z295 u66 66)⟩,⟨(R Z1409 u89 89),(R Z5069 u79 79),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2218,(R Z5980 u83 83),Z2218,Z2218⟩,⟨Z3175,Z6917,Z3175,Z3175⟩⟩,⟨⟨(R (R Z563 u67 67) u79 79),Z4350,(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R Z563 u67 67) u79 79)⟩,⟨(R u32 Z1575 32),(R Z5252 u79 79),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3427,(R (R Z7096 u83 83) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z748,Z4662,Z7766,Z748⟩,⟨(R u100 Z1854 100),(R Z5498 u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2775,(R (R Z6478 u21 21) u85 85),Z2775,Z2775⟩,⟨Z3619,(R (R Z7309 u82 82) u89 89),Z3619,Z3619⟩⟩,⟨⟨Z1167,(R Z4921 u79 79),Z1167,Z1167⟩,⟨(R (R Z2027 u101 101) u111 111),Z5738,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z2991,Z6738,Z2991,Z2991⟩,⟨Z3831,(R (R Z7428 u21 21) u85 85),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3870,Z7458,Z152⟩,⟨(R u32 Z1221 32),Z4943,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z5811,Z2083,Z2083⟩,⟨(R Z3049 u115 115),Z6788,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z354,Z4180,(R (R (R Z7577 u21 21) u83 83) u85 85),Z354⟩,⟨(R u96 Z1456 96),(R Z5137 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R Z6052 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6975 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z622,Z4446,(R (R Z7670 u21 21) u85 85),Z622⟩,⟨(R u32 Z1638 32),(R Z5293 u79 79),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2485 112),(R Z6362 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3462,(R Z7118 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R Z907 u50 50),(R Z4730 u127 127),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u37 Z1885 37),Z5555,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2834 u115 115) u127 127),Z6556,(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,⟨Z3675,(R (R Z7339 u21 21) u85 85),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3974,(R (R Z7491 u82 82) u83 83),(R u1 Z205 1)⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨Z2141,(R Z5856 u127 127),Z2141,Z2141⟩,⟨Z3092,(R Z6815 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z400,(R Z4236 u79 79),(R Z7596 u83 83),Z400⟩,⟨(R Z1515 u89 89),(R Z5177 u127 127),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u37 Z2312 37),(R (R Z6121 u21 21) u85 85),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3326,(R Z7054 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R (R Z665 u73 73) u79 79),(R Z4512 u127 127),(R (R Z7686 u21 21) u85 85),(R (R Z665 u73 73) u79 79)⟩,⟨(R u96 Z1656 96),Z5338,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u100 Z2673 100),(R Z6426 u83 83),(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3509,Z7139,Z3509,Z3509⟩⟩,⟨⟨Z1004,(R Z4769 u79 79),Z1004,Z1004⟩,⟨Z1937,(R Z5583 u127 127),Z1937,Z1937⟩,⟨Z2872,Z6650,Z2872,Z2872⟩,⟨Z3759,Z7368,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z272,(R Z4046 u127 127),(R (R (R Z7509 u21 21) u82 82) u85 85),Z272⟩,⟨Z1371,(R Z5056 u127 127),Z1371,Z1371⟩,⟨Z2193,Z5895,Z2193,Z2193⟩,⟨(R Z3131 u57 57),Z6846,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z519,Z4302,(R Z7627 u83 83),Z519⟩,⟨(R u96 Z1547 96),(R Z5201 u79 79),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),(R Z6244 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,Z7081,Z3378,Z3378⟩⟩,⟨⟨(R Z721 u110 110),Z4626,(R Z7726 u89 89),(R Z721 u110 110)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51),(R Z5453 u127 127),(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51),(R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51)⟩,⟨Z2744,(R (R Z6460 u21 21) u85 85),Z2744,Z2744⟩,⟨Z3564,Z7170,Z3564,Z3564⟩⟩,⟨⟨Z1137,Z4879,Z1137,Z1137⟩,⟨(R u37 Z1990 37),(R Z5697 u127 127),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2959,Z6712,Z2959,Z2959⟩,⟨Z3810,(R Z7408 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z300,Z4104,(R Z7553 u82 82),Z300⟩,⟨(R u32 Z1414 32),Z5074,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2225,(R (R Z5984 u21 21) u85 85),Z2225,Z2225⟩,⟨Z3181,Z6940,Z3181,Z3181⟩⟩,⟨⟨(R Z586 u10 10),Z4370,(R (R Z7646 u21 21) u85 85),(R Z586 u10 10)⟩,⟨(R u32 Z1579 32),(R Z5260 u79 79),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2457 48),(R Z6305 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3433,(R Z7101 u83 83),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4682,Z7784,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1859 100),(R Z5505 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2782 u114 114),(R (R Z6484 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3635,(R Z7319 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z4925 u79 79),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2032 48),Z5744,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2997 u114 114),Z6744,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3847,(R (R Z7432 u21 21) u85 85),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3854,(R Z7438 u89 89),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R (R Z1200 u83 83) u85 85),(R Z4931 u79 79),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2050 48),Z5750,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,(R Z6768 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z320,Z4130,(R Z7565 u82 82),Z320⟩,⟨(R u32 Z1426 32),Z5093,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2236 u111 111),Z6012,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3208 u110 110),(R Z6949 u82 82),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u74 Z594 74),Z4392,(R (R Z7651 u21 21) u85 85),(R u74 Z594 74)⟩,⟨(R u96 Z1600 96),(R Z5265 u79 79),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2463 48),Z6333,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3443,(R Z7106 u83 83),Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4700,Z7833,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u100 Z1866 100),Z5524,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2789,(R Z6496 u89 89),Z2789,Z2789⟩,⟨Z3644,(R Z7326 u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3876,Z7473,(R (R Z164 u3 3) u36 36)⟩,⟨(R u96 Z1238 96),Z4949,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5816 u127 127),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3067,(R (R (R Z6794 u21 21) u82 82) u85 85),Z3067,Z3067⟩⟩,⟨⟨Z366,(R Z4194 u79 79),(R (R Z7583 u83 83) u89 89),Z366⟩,⟨Z1472,Z5144,Z1472,Z1472⟩,⟨(R u112 (R u100 Z2279 100) 112),Z6064,(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6980 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z633,(R Z4466 u127 127),(R (R Z7675 u21 21) u85 85),Z633⟩,⟨(R u96 Z1645 96),(R Z5305 u79 79),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2517 113),(R Z6390 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R Z7124 u89 89),Z3489,Z3489⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4736,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5564,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2840,Z6574,Z2840,Z2840⟩,⟨Z3703,(R Z7344 u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3986,(R (R Z7497 u82 82) u83 83),(R u65 Z231 65)⟩,⟨Z1316,Z4999,Z1316,Z1316⟩,⟨Z2164,Z5863,Z2164,Z2164⟩,⟨Z3103,(R (R Z6820 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨(R u74 Z497 74),Z4254,(R Z7604 u83 83),(R u74 Z497 74)⟩,⟨(R u32 Z1520 32),Z5187,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),Z6132,(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3335,Z7059,Z3335,Z3335⟩⟩,⟨⟨Z671,Z4536,(R Z7694 u89 89),Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5372 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2686 49),(R Z6444 u83 83),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3531,Z7158,Z3531,Z3531⟩⟩,⟨⟨Z1035,(R (R Z4783 u79 79) u127 127),Z1035,Z1035⟩,⟨Z1966,Z5603,Z1966,Z1966⟩,⟨Z2891,Z6670,Z2891,Z2891⟩,⟨Z3764,Z7391,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z282,Z4060,(R (R Z7518 u82 82) u89 89),Z282⟩,⟨Z1379,(R Z5061 u79 79),Z1379,Z1379⟩,⟨Z2204,Z5946,Z2204,Z2204⟩,⟨(R Z3153 u127 127),Z6877,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z535 u9 9),Z4322,(R (R (R Z7633 u21 21) u85 85) u89 89),(R Z535 u9 9)⟩,⟨(R u96 Z1558 96),(R Z5217 u79 79),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),Z6256,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3393,(R Z7089 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z739,Z4638,Z7737,Z739⟩,⟨(R u100 Z1846 100),Z5477,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2757 u50 50),(R (R Z6470 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3595,Z7297,Z3595,Z3595⟩⟩,⟨⟨(R Z1145 u85 85),(R Z4904 u79 79),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1997,Z5720,Z1997,Z1997⟩,⟨(R (R Z2970 u50 50) u57 57),Z6726,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3823,(R Z7416 u83 83),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7443 u89 89),(R u1 Z36 1)⟩,⟨(R u32 Z1209 32),(R Z4935 u79 79),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),Z5794,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6779 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z336,Z4154,(R (R (R Z7569 u21 21) u83 83) u85 85),Z336⟩,⟨(R u96 Z1440 96),(R Z5101 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2241 u111 111),Z6026,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3228,(R (R (R Z6959 u21 21) u83 83) u85 85),Z3228,Z3228⟩⟩,⟨⟨(R u74 Z605 74),Z4410,(R (R Z7656 u21 21) u85 85),(R u74 Z605 74)⟩,⟨(R u32 Z1629 32),(R Z5281 u79 79),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2468 48),(R (R Z6350 u82 82) u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3451,(R (R Z7111 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4718 u127 127),Z7842,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1870 100),Z5529,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2797,(R Z6516 u89 89),Z2797,Z2797⟩,⟨Z3651,(R Z7331 u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3880,Z7479,(R u100 Z186 100)⟩,⟨(R u96 Z1245 96),(R Z4965 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2131 u73 73),Z5833,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3078,(R Z6800 u82 82),Z3078,Z3078⟩⟩,⟨⟨Z379,(R Z4210 u79 79),(R Z7588 u83 83),Z379⟩,⟨Z1479,Z5157,Z1479,Z1479⟩,⟨(R u112 (R u100 Z2286 100) 112),Z6084,(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3319,Z6999,Z3319,Z3319⟩⟩,⟨⟨(R Z640 u9 9),Z4492,(R (R Z7679 u21 21) u85 85),(R Z640 u9 9)⟩,⟨(R u96 Z1649 96),(R Z5310 u79 79),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2628,(R (R (R Z6402 u21 21) u83 83) u85 85),Z2628,Z2628⟩,⟨Z3496,Z7128,Z3496,Z3496⟩⟩,⟨⟨Z993,(R Z4751 u79 79),Z993,Z993⟩,⟨(R u37 Z1925 37),(R Z5576 u127 127),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2856,Z6585,Z2856,Z2856⟩,⟨Z3710,(R Z7352 u89 89),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z259,Z4002,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z259⟩,⟨(R Z1333 u10 10),Z5030,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2172 74),(R Z5867 u127 127),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3108,(R (R Z6825 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4270,(R Z7618 u83 83),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1530 32),(R Z5193 u79 79),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2346 u101 101) u110 110),Z6155,(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3351,Z7065,Z3351,Z3351⟩⟩,⟨⟨(R Z693 u10 10),Z4590,(R Z7701 u89 89),(R Z693 u10 10)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u50 50),(R Z5414 u127 127),(R (R (R Z1736 u33 33) u36 36) u50 50),(R (R (R Z1736 u33 33) u36 36) u50 50)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3542,Z7162,Z3542,Z3542⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4807,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R (R Z1974 u101 101) u110 110),(R Z5652 u127 127),(R (R Z1974 u101 101) u110 110),(R (R Z1974 u101 101) u110 110)⟩,⟨(R u113 Z2927 113),Z6686,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3771,Z7397,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z289,Z4074,(R Z7527 u82 82),Z289⟩,⟨Z1405,(R Z5066 u79 79),Z1405,Z1405⟩,⟨Z2212,(R Z5973 u82 82),Z2212,Z2212⟩,⟨(R Z3157 u127 127),(R (R Z6889 u21 21) u85 85),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z4338,(R (R (R Z7638 u21 21) u85 85) u89 89),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨Z1572,(R Z5236 u79 79),Z1572,Z1572⟩,⟨(R u48 Z2406 48),Z6288,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3399,(R Z7093 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z743,Z4650,Z7757,Z743⟩,⟨(R u100 Z1851 100),Z5484,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2769,(R (R Z6474 u21 21) u85 85),Z2769,Z2769⟩,⟨Z3616,Z7304,Z3616,Z3616⟩⟩,⟨⟨Z1155,Z4912,Z1155,Z1155⟩,⟨Z2022,Z5727,Z2022,Z2022⟩,⟨Z2984,(R Z6735 u83 83),Z2984,Z2984⟩,⟨Z3828,(R (R Z7424 u21 21) u85 85),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3866,Z7450,(R u1 Z42 1)⟩,⟨(R u32 Z1216 32),Z4939,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 (R u100 Z2073 100) 112),Z5808,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3041,Z6784,Z3041,Z3041⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z4170,(R (R (R Z7574 u21 21) u83 83) u85 85),(R (R Z351 u67 67) u79 79)⟩,⟨(R u96 Z1450 96),Z5122,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2249 48),Z6044,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3235,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3235,Z3235⟩⟩,⟨⟨Z618,Z4426,(R (R Z7667 u21 21) u85 85),Z618⟩,⟨(R u32 Z1634 32),(R Z5288 u79 79),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,(R (R Z7115 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨Z904,(R Z4725 u127 127),Z7850,Z904⟩,⟨(R u37 Z1879 37),Z5537,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2810 u51 51),Z6536,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3668,(R (R Z7336 u21 21) u85 85),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3884,Z7487,(R u1 Z195 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4971,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2136,(R Z5849 u127 127),Z2136,Z2136⟩,⟨Z3086,(R (R Z6807 u83 83) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z386,(R Z4226 u79 79),(R Z7593 u83 83),Z386⟩,⟨Z1508,(R Z5164 u127 127),Z1508,Z1508⟩,⟨Z2305,Z6100,Z2305,Z2305⟩,⟨Z3323,Z7022,Z3323,Z3323⟩⟩,⟨⟨Z653,Z4506,(R (R Z7683 u21 21) u85 85),Z653⟩,⟨(R u96 Z1653 96),Z5332,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R Z6412 u83 83),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3503,Z7135,Z3503,Z3503⟩⟩,⟨⟨Z998,Z4763,Z998,Z998⟩,⟨(R u37 Z1931 37),(R Z5580 u127 127),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2866,Z6636,Z2866,Z2866⟩,⟨Z3724,Z7360,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z267,Z4026,(R (R (R Z7506 u21 21) u82 82) u85 85),Z267⟩,⟨Z1360,(R Z5053 u127 127),Z1360,Z1360⟩,⟨(R Z2183 u110 110),(R Z5871 u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3121,(R Z6829 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4294,(R Z7624 u83 83),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),(R Z5197 u79 79),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z6163,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3359,(R (R Z7070 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z702 74),Z4614,(R Z7719 u89 89),(R u74 Z702 74)⟩,⟨Z1765,Z5427,Z1765,Z1765⟩,⟨Z2734,(R (R Z6456 u21 21) u85 85),Z2734,Z2734⟩,⟨Z3559,Z7167,Z3559,Z3559⟩⟩,⟨⟨Z1114,Z4868,Z1114,Z1114⟩,⟨(R u37 Z1978 37),(R Z5686 u127 127),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R Z2942 u89 89),Z6698,(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3794,(R Z7402 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4090,(R Z7538 u82 82),(R Z296 u66 66)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z5070 u79 79),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2219,(R (R Z5981 u21 21) u85 85),Z2219,Z2219⟩,⟨Z3176,(R (R Z6920 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z4352,(R (R (R Z7642 u21 21) u85 85) u89 89),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u32 Z1576 32),(R Z5253 u79 79),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3428,(R Z7097 u83 83),Z3428,Z3428⟩⟩,⟨⟨Z749,Z4664,Z7768,Z749⟩,⟨(R u100 Z1856 100),Z5499,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2776,(R (R Z6480 u21 21) u85 85),Z2776,Z2776⟩,⟨Z3620,(R Z7311 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R Z1172 u21 21),(R Z4922 u79 79),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z2028 u111 111),Z5741,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2993 u114 114),Z6739,(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3832,(R (R Z7429 u21 21) u85 85),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3872,Z7460,Z153⟩,⟨(R u96 Z1229 96),Z4944,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,Z5812,Z2084,Z2084⟩,⟨(R (R Z3050 u115 115) u127 127),Z6789,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z356,Z4184,(R (R Z7578 u83 83) u89 89),Z356⟩,⟨(R u96 Z1457 96),Z5139,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),(R (R Z6053 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6976 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z626,Z4450,(R (R Z7671 u21 21) u85 85),Z626⟩,⟨(R u32 Z1639 32),(R (R Z5297 u79 79) u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z6364 u82 82),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3464,(R Z7119 u89 89),Z3464,Z3464⟩⟩,⟨⟨(R Z908 u50 50),(R Z4732 u127 127),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u37 Z1886 37),(R Z5558 u127 127),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R (R Z2835 u115 115) u127 127),Z6560,(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,⟨Z3677,(R (R Z7340 u21 21) u85 85),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3976,(R (R Z7492 u82 82) u83 83),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1309,Z4976,Z1309,Z1309⟩,⟨Z2144,Z5857,Z2144,Z2144⟩,⟨Z3093,(R Z6816 u83 83),Z3093,Z3093⟩⟩,⟨⟨Z401,(R Z4238 u79 79),(R Z7598 u83 83),Z401⟩,⟨(R Z1516 u85 85),Z5183,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u37 Z2313 37),(R (R Z6122 u21 21) u85 85),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3327,(R Z7055 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R (R Z666 u73 73) u79 79),Z4518,(R (R Z7687 u21 21) u85 85),(R (R Z666 u73 73) u79 79)⟩,⟨(R u96 Z1657 96),(R Z5339 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u100 Z2674 100),(R Z6428 u83 83),(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3510,Z7140,Z3510,Z3510⟩⟩,⟨⟨Z1005,(R Z4772 u79 79),Z1005,Z1005⟩,⟨Z1943,Z5584,Z1943,Z1943⟩,⟨Z2878,Z6652,Z2878,Z2878⟩,⟨Z3760,Z7369,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z275,Z4052,(R (R (R Z7510 u21 21) u82 82) u85 85),Z275⟩,⟨Z1374,(R Z5057 u79 79),Z1374,Z1374⟩,⟨Z2200,Z5926,Z2200,Z2200⟩,⟨Z3141,Z6847,Z3141,Z3141⟩⟩,⟨⟨Z522,Z4306,(R Z7628 u83 83),Z522⟩,⟨(R u96 Z1548 96),(R Z5203 u79 79),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3380,(R (R Z7082 u82 82) u83 83),Z3380,Z3380⟩⟩,⟨⟨Z735,Z4630,(R Z7729 u89 89),Z735⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5455,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2748,(R (R Z6465 u21 21) u85 85),Z2748,Z2748⟩,⟨Z3566,Z7171,Z3566,Z3566⟩⟩,⟨⟨Z1141,(R Z4900 u127 127),Z1141,Z1141⟩,⟨(R u37 Z1991 37),(R Z5701 u127 127),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2962,(R Z6717 u82 82),Z2962,Z2962⟩,⟨Z3813,(R Z7410 u82 82),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z302,Z4116,(R Z7556 u82 82),Z302⟩,⟨(R u32 Z1419 32),Z5077,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z5992,Z2229,Z2229⟩,⟨Z3182,Z6941,Z3182,Z3182⟩⟩,⟨⟨(R Z588 u10 10),Z4374,(R (R Z7647 u21 21) u85 85),(R Z588 u10 10)⟩,⟨(R u32 Z1580 32),(R Z5261 u79 79),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2458 48),(R Z6307 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3434,(R Z7102 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4686,Z7785,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1860 100),Z5506,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2783 u114 114),(R (R Z6485 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3637,(R (R (R Z7320 u21 21) u83 83) u85 85),Z3637,Z3637⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z4926 u79 79),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2038 48),Z5745,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2998 u114 114),Z6745,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3848,(R (R Z7433 u21 21) u85 85),Z3848,Z3848⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37078 ok37078)
