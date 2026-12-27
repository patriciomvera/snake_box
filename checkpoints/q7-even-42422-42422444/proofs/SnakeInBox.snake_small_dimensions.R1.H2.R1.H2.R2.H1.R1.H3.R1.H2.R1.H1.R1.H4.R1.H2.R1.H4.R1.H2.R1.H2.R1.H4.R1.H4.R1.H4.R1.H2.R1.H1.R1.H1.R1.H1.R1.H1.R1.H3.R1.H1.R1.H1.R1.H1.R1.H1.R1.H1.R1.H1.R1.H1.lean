import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37214 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 119857706909712) (lf 891797393312727066) (lf 548875)) (node (lf 7583703087) (lf 927827290380009488) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158341) (lf 88520215658510) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658419772) (lf 1107962482066227212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 82209907356971112272592904) (lf 819744752982736926) (lf 135247849947172) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 6862972507520915324956) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961242) (lf 141303619682354) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440913) (lf 8781343811501069385742) (lf 3440913) (lf 3440913))) (node (node (lf 120409073885339) (lf 963877534318641198) (lf 1099005860212703282) (lf 120409073885339)) (node (lf 12819325111) (lf 9371927866530652176424) (lf 12819325111) (lf 12819325111)) (node (lf 893035) (lf 5682236760618164142088) (lf 893035) (lf 893035)) (node (lf 3391803) (lf 945840589646282772) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241161) (lf 8053653571) (lf 9076897093423981297774) (lf 57727112241161)) (node (lf 57729796874311) (lf 8855392020763685584954) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528305913909) (lf 107761266884616) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408241) (lf 9224065673668950442006) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1376393) (lf 819744752580083736) (lf 137449289236506) (lf 1376393)) (node (lf 168229171789875) (lf 94566053412880) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761367) (lf 1107974028549603342) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186634747998) (lf 9002893890470824935436) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 47830836387863) (lf 1144003926154002462) (lf 1071964470836232230) (lf 47830836387863)) (node (lf 4228341787) (lf 8043708243428550230044) (lf 4228341787) (lf 4228341787)) (node (lf 6241755165) (lf 1157562556476244038) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 1071934784022036494) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736230924) (lf 918833290969448500) (lf 135253084520516) (lf 85837127663781805736230924)) (node (lf 466993) (lf 8043591158634331406380) (lf 466993) (lf 466993)) (node (lf 13429788191944845393964) (lf 891787497707831304) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3293511) (lf 115454224154644) (lf 3293511) (lf 3293511))) (node (node (lf 7181017099) (lf 963883580894396494) (lf 7181017099) (lf 7181017099)) (node (lf 13758922892) (lf 1144034160575987784) (lf 13758922892) (lf 13758922892)) (node (lf 69826975031351) (lf 8560235080896750436360) (lf 69826975031351) (lf 69826975031351)) (node (lf 3424633) (lf 1098960780235423766) (lf 3424633) (lf 3424633)))) (node (node (node (lf 24740957921293) (lf 711654507528044572) (lf 134148203626532) (lf 24740957921293)) (node (lf 16376070325) (lf 7895918115857467949080) (lf 16376070325) (lf 16376070325)) (node (lf 135804116164807) (lf 1157552657650221078) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056889) (lf 1098955282677858316) (lf 1056889) (lf 1056889))) (node (node (lf 819742003801809042) (lf 92369916461096) (lf 1108013059601661990) (lf 819742003801809042)) (node (lf 4094124085) (lf 7600878300367170224158) (lf 4094124085) (lf 4094124085)) (node (lf 1056861) (lf 16510099574) (lf 1056861) (lf 1056861)) (node (lf 3178789) (lf 8560181040999756775438) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550765582) (lf 918834390481076278) (lf 9076743949046417866822) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 1080958476622889004) (lf 2105521) (lf 2105521)) (node (lf 140203773485263) (lf 7231817306008113594376) (lf 140203773485263) (lf 140203773485263)) (node (lf 3391829) (lf 1098986069003108372) (lf 3391829) (lf 3391829))) (node (node (lf 7315234853) (lf 981902379597906006) (lf 7315234853) (lf 7315234853)) (node (lf 5436465229) (lf 1080983765390327898) (lf 5436465229) (lf 5436465229)) (node (lf 113643749955258445145505848) (lf 639588116256112652) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3383707) (lf 7748524306153106620438) (lf 3383707) (lf 3383707)))) (node (node (node (lf 43433863553039) (lf 927827290380328988) (lf 14093533220) (lf 43433863553039)) (node (lf 135802505322647) (lf 711654507863588892) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385241) (lf 17247862820) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 1107963581577723918) (lf 3350935) (lf 3350935))) (node (node (lf 972865490711134344) (lf 1080958479508570156) (lf 1044943972181000242) (lf 972865490711134344)) (node (lf 16980091061) (lf 9298140884738121613342) (lf 16980091061) (lf 16980091061)) (node (lf 133056612024482) (lf 137449758998636) (lf 133056612024482) (lf 133056612024482)) (node (lf 3260715) (lf 9003083042754686468110) (lf 3260715) (lf 3260715))) (node (node (lf 1319069) (lf 963872585778118714) (lf 135255500439656) (lf 1319069)) (node (lf 116561924366530) (lf 927837188803641390) (lf 116561924366530) (lf 116561924366530)) (node (lf 132507191877809) (lf 882780298319020040) (lf 132507191877809) (lf 132507191877809)) (node (lf 3162467) (lf 1098993765584617492) (lf 3162467) (lf 3162467))) (node (node (lf 7449600047) (lf 1135039060579942512) (lf 7449600047) (lf 7449600047)) (node (lf 12470404365078758056002) (lf 891801246032773128) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140204578791643) (lf 1098955282677137420) (lf 140204578791643) (lf 140204578791643)) (node (lf 89620801110032) (lf 9076843001849941131286) (lf 89620801110032) (lf 89620801110032))))) (node (node (node (node (lf 1597579) (lf 8053612560) (lf 107762474844186) (lf 1597579)) (node (lf 3288670225) (lf 86866250678288) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045589) (lf 141296773939214) (lf 64327672045589) (lf 64327672045589)) (node (lf 139105067245757) (lf 76973062012940) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10403111059) (lf 89620801454110) (lf 1126035154961088548) (lf 10403111059)) (node (lf 12416639129) (lf 8043591149838238384156) (lf 12416639129) (lf 12416639129)) (node (lf 14698561690) (lf 17248583748) (lf 14698561690) (lf 14698561690)) (node (lf 3178773) (lf 882783596853886990) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539944263826) (lf 1080959575597277230) (lf 1108019656671526962) (lf 8043618172539944263826)) (node (lf 12819292335) (lf 783720897994670124) (lf 12819292335) (lf 12819292335)) (node (lf 16846282987) (lf 7231763262812585050120) (lf 16846282987) (lf 16846282987)) (node (lf 3440961) (lf 2550431764) (lf 3440961) (lf 3440961))) (node (node (lf 128104984289417) (lf 927853684363739212) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135164195684672269221896) (lf 9298140900131284402234) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104664576213) (lf 9224254817156718952456) (lf 139104664576213) (lf 139104664576213)) (node (lf 3506545) (lf 10066624534) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1812045835) (lf 927831143637172248) (lf 311332) (lf 1812045835)) (node (lf 33538661834789) (lf 981886979388424208) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003799) (lf 1318932) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711701987074490430) (lf 9002902897670079692812) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1252047977422454807) (lf 810740302842593320) (lf 945864778902454310) (lf 1252047977422454807)) (node (lf 67623924949019) (lf 9371927859933582409756) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604059) (lf 17248698450) (lf 8523604059) (lf 8523604059)) (node (lf 3375389) (lf 9529868302) (lf 3375389) (lf 3375389))) (node (node (lf 846764701413228684) (lf 954862082686738484) (lf 1107993268392394820) (lf 846764701413228684)) (node (lf 1564857) (lf 837764093523214380) (lf 1564857) (lf 1564857)) (node (lf 69826572574767) (lf 1098953083653881864) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539273) (lf 135247849373716) (lf 3539273) (lf 3539273))) (node (node (lf 7181131787) (lf 113260637388878) (lf 7181131787) (lf 7181131787)) (node (lf 12322920488879407095822) (lf 1080976068808933452) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 139654554599638) (lf 9003056017858387312648) (lf 139654554599638) (lf 139654554599638)) (node (lf 3539321) (lf 10066739222) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9887797121270329483274) (lf 783715955829489692) (lf 945863679390810148) (lf 9887797121270329483274)) (node (lf 31339772796967) (lf 7527046284777389129752) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108004270019068102) (lf 1157560354231730198) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105585) (lf 9076870017950147264524) (lf 2105585) (lf 2105585))) (node (node (lf 1253401) (lf 1144006675268616232) (lf 1126030756914511910) (lf 1253401)) (node (lf 4094074925) (lf 8043618172535514284062) (lf 4094074925) (lf 4094074925)) (node (lf 1777825) (lf 1044950569250865185) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 115458251046926) (lf 3309861) (lf 3309861))) (node (node (lf 105014031999119) (lf 963877534855512118) (lf 1126008766681940038) (lf 105014031999119)) (node (lf 565315) (lf 9372080991117006307372) (lf 565315) (lf 565315)) (node (lf 1144046262788374734) (lf 74769341120520) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3473751) (lf 1098987168514752532) (lf 3473751) (lf 3473751))) (node (node (lf 59926403915789) (lf 1135024764781297750) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 1144034160576233562) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979451) (lf 8559928838321111941132) (lf 69827377979451) (lf 69827377979451)) (node (lf 3539327) (lf 9224263832052555104278) (lf 3539327) (lf 3539327)))) (node (node (node (lf 43433863667727) (lf 963856087936163868) (lf 16375513124) (lf 43433863667727)) (node (lf 135252279746710) (lf 7895918118056491204636) (lf 135252279746710) (lf 135252279746710)) (node (lf 14564384981) (lf 141304022384676) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 675618011981463566) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 810743601377476654) (lf 1126008766681628722) (lf 1269787)) (node (lf 9298010295745849426076) (lf 6641602578033813061672) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129453998121) (lf 1157562559563251828) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506479) (lf 82465788182548) (lf 3506479) (lf 3506479))) (node (node (lf 160532187643941) (lf 102265521111098) (lf 16509747308) (lf 160532187643941)) (node (lf 1630279) (lf 9372026949020989390894) (lf 1630279) (lf 1630279)) (node (lf 1153054011731607728) (lf 1071931485487153160) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3309923) (lf 1108013059601661972) (lf 3309923) (lf 3309923))) (node (node (lf 131403519221903) (lf 138546787582019) (lf 131403519221903) (lf 131403519221903)) (node (lf 120410953392339) (lf 17248092168) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372081034555501134010) (lf 693631310845132812) (lf 9372081034555501134010) (lf 9372081034555501134010)) (node (lf 95668450738192) (lf 9224443976037650251798) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 1122313) (lf 734172511369134104) (lf 108861986488346) (lf 1122313)) (node (lf 11879702697) (lf 783720896249823248) (lf 11879702697) (lf 11879702697)) (node (lf 134704738771155) (lf 10805690382) (lf 134704738771155) (lf 134704738771155)) (node (lf 140754468946108) (lf 891789696731332620) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 29139004497941) (lf 963859941058854942) (lf 115454224252966) (lf 29139004497941)) (node (lf 833265998702641304) (lf 7600896313666168111132) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6241869909) (lf 1157560357318737988) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 78072573624334) (lf 3211543) (lf 3211543))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 8560181070686570725444) (lf 1286173)) (node (lf 17114325167) (lf 9297942734051098345516) (lf 17114325167) (lf 17114325167)) (node (lf 59930564993069) (lf 639585921125171208) (lf 59930564993069) (lf 59930564993069)) (node (lf 3547567) (lf 294932) (lf 3547567) (lf 3547567))) (node (node (lf 127555161366664) (lf 981896879892283468) (lf 127555161366664) (lf 127555161366664)) (node (lf 59928820162629) (lf 9372026955618059157562) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554908754100) (lf 9076689871766028861448) (lf 138554908754100) (lf 138554908754100)) (node (lf 3309941) (lf 1098960780235407382) (lf 3309941) (lf 3309941)))) (node (node (node (lf 221195) (lf 981874339165716504) (lf 134148203528228) (lf 221195)) (node (lf 64324987412517) (lf 5829873772398985314328) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 17247862804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310388927) (lf 9396125708) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100615582834835) (lf 92363809120296) (lf 14093533222) (lf 100615582834835)) (node (lf 138001528610971) (lf 6641602572536254922782) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376054815) (lf 17248878696) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 1098956382189010958) (lf 3490077) (lf 3490077))) (node (node (lf 34636696870935) (lf 963877534721294388) (lf 115462009143366) (lf 34636696870935)) (node (lf 1548473) (lf 963864884029227052) (lf 1548473) (lf 1548473)) (node (lf 13503521126143666798638) (lf 675614714251886600) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3539277) (lf 409620) (lf 3539277) (lf 3539277))) (node (node (lf 1342130966965354506) (lf 963886879429279828) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 131405666967695) (lf 1080977168320561230) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144050111280234678) (lf 9076870015751124008968) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 3309947) (lf 1107967979624480790) (lf 3309947) (lf 3309947)))) (node (node (node (lf 112160656171146) (lf 819744752848519196) (lf 13288128548) (lf 112160656171146)) (node (lf 30239992635415) (lf 8043618169236979400728) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 1157555956453589018) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3219847) (lf 78067741655054) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210772) (lf 819749701120606252) (lf 891820483057057842) (lf 84628054252200188107210772)) (node (lf 8389107757) (lf 9371783745845017919518) (lf 8389107757) (lf 8389107757)) (node (lf 876611) (lf 1157562557281550418) (lf 876611) (lf 876611)) (node (lf 3227943) (lf 134149948997646) (lf 3227943) (lf 3227943))) (node (node (lf 855771900802187406) (lf 1080963973643788342) (lf 127557442535506) (lf 855771900802187406)) (node (lf 1630403) (lf 8043618181331607306286) (lf 1630403) (lf 1630403)) (node (lf 1144045712696787118) (lf 9127100424) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3318163) (lf 15570108436) (lf 3318163) (lf 3318163))) (node (node (lf 103365905588364) (lf 1080983768276009050) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436416017) (lf 1144052852273938552) (lf 5436416017) (lf 5436416017)) (node (lf 13946306041455445884986) (lf 9224011624975863758860) (lf 13946306041455445884986) (lf 13946306041455445884986)) (node (lf 100066497421366) (lf 130851950936086) (lf 100066497421366) (lf 100066497421366)))) (node (node (node (lf 95668115988618) (lf 1080953531236483100) (lf 1098993765584617508) (lf 95668115988618)) (node (lf 3825655861) (lf 9297870667660967264284) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 127550328455201) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 82472901722126) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 837765192699297838) (lf 15972810802) (lf 50031738724379)) (node (lf 4228341791) (lf 783718702192640040) (lf 4228341791) (lf 4228341791)) (node (lf 1621357445551554600) (lf 630578717038575624) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227955) (lf 891795194289242132) (lf 3227955) (lf 3227955))) (node (node (lf 161631296618535) (lf 112163272884296) (lf 137454926381166) (lf 161631296618535)) (node (lf 1468220762757849154) (lf 9372026952319524274228) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16846332147) (lf 891787497708077064) (lf 16846332147) (lf 16846332147)) (node (lf 3178861) (lf 1108016358136594452) (lf 3178861) (lf 3178861))) (node (node (lf 130853696299150) (lf 702645106632753168) (lf 130853696299150) (lf 130853696299150)) (node (lf 133605361377491) (lf 1157552656710696968) (lf 133605361377491) (lf 133605361377491)) (node (lf 9372076526007534436538) (lf 76969169682444) (lf 9372076526007534436538) (lf 9372076526007534436538)) (node (lf 102265520603152) (lf 10335059994) (lf 102265520603152) (lf 102265520603152))))) (node (node (node (node (lf 40134926082057) (lf 878296495538143256) (lf 10335649818) (lf 40134926082057)) (node (lf 16174686377) (lf 927836086473162768) (lf 16174686377) (lf 16174686377)) (node (lf 118761551708356) (lf 88520216379406) (lf 118761551708356) (lf 118761551708356)) (node (lf 69827243728991) (lf 1107962482066341900) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1243039680132481045) (lf 1080953531370700830) (lf 135247849472038) (lf 1243039680132481045)) (node (lf 8254890043) (lf 837755300651417628) (lf 8254890043) (lf 8254890043)) (node (lf 6241820749) (lf 13288611910) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 882783596853903374) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 819754099167117364) (lf 127556503011396) (lf 51129237020685)) (node (lf 516153) (lf 7527082324569524437036) (lf 516153) (lf 516153)) (node (lf 68726792233005) (lf 74769206771720) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342661) (lf 134148203511828) (lf 3342661) (lf 3342661))) (node (node (lf 3154485259) (lf 1135019267223158860) (lf 3154485259) (lf 3154485259)) (node (lf 114912724033677) (lf 1135019264605519944) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 130851011411976) (lf 2023543) (lf 2023543)) (node (lf 3277175) (lf 10066640918) (lf 3277175) (lf 3277175)))) (node (node (node (lf 84671925944459) (lf 1134996726496591896) (lf 409636) (lf 84671925944459)) (node (lf 93091568025198314593222676) (lf 8043483061248158040088) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 141303619682324) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061708850118846) (lf 945832894810177548) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 118209782161559) (lf 963862690173468712) (lf 16778215462) (lf 118209782161559)) (node (lf 1126004373065261210) (lf 6862972508620426952734) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 778333) (lf 15973228654) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 8781532962685419290638) (lf 3440927) (lf 3440927))) (node (node (lf 52231030431771) (lf 1135006073083625524) (lf 134153707094086) (lf 52231030431771)) (node (lf 1515697) (lf 918828890037256236) (lf 1515697) (lf 1515697)) (node (lf 132507192090799) (lf 8559964864919107715080) (lf 132507192090799) (lf 132507192090799)) (node (lf 3195219) (lf 134148203626516) (lf 3195219) (lf 3195219))) (node (node (lf 3288702989) (lf 1080980471888609364) (lf 3288702989) (lf 3288702989)) (node (lf 130855844044942) (lf 1135023662652391508) (lf 130855844044942) (lf 130855844044942)) (node (lf 66528440295481) (lf 9224479997138087886856) (lf 66528440295481) (lf 66528440295481)) (node (lf 3473789) (lf 9002893895968383074326) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1171471) (lf 89620667236380) (lf 1071965570347876388) (lf 1171471)) (node (lf 65425170161703) (lf 6346391615862070296604) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901719) (lf 2105380) (lf 8120901719) (lf 8120901719)) (node (lf 3285391) (lf 9529622542) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507017) (lf 927836092177694764) (lf 1107993268392067122) (lf 119307280507017)) (node (lf 12685107357) (lf 7896134291938117009438) (lf 12685107357) (lf 12685107357)) (node (lf 1925283) (lf 1157562558757945448) (lf 1925283) (lf 1925283)) (node (lf 3522857) (lf 8781695092272004923406) (lf 3522857) (lf 3522857))) (node (node (lf 270365) (lf 102265520717882) (lf 137453047332946) (lf 270365)) (node (lf 11953868503918762827842) (lf 1080959575597318190) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 111225898279995991998988336) (lf 1098953083654012936) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3473761) (lf 16509747220) (lf 3473761) (lf 3473761))) (node (node (lf 3288719399) (lf 131952335061104) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 725157614459142152) (lf 16174948557) (lf 16174948557)) (node (lf 140204713140459) (lf 882782497342128140) (lf 140204713140459) (lf 140204713140459)) (node (lf 89620398407696) (lf 8560235088593331830806) (lf 89620398407696) (lf 89620398407696)))) (node (node (node (lf 927837191354310794) (lf 756694358199435294) (lf 1099005860212703268) (lf 927837191354310794)) (node (lf 3825639465) (lf 6862963500321660567580) (lf 3825639465) (lf 3825639465)) (node (lf 67626341195859) (lf 137449758998566) (lf 67626341195859) (lf 67626341195859)) (node (lf 3244303) (lf 693632410356760590) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 927848737299611694) (lf 115455969345586) (lf 87421711769747)) (node (lf 8523341879) (lf 927833887450136616) (lf 8523341879) (lf 8523341879)) (node (lf 1908904) (lf 8559919828922833928200) (lf 1908904) (lf 1908904)) (node (lf 3391797) (lf 1071939182068416532) (lf 3391797) (lf 3391797))) (node (node (lf 26940786663461) (lf 119857706909768) (lf 9076870056433054236754) (lf 26940786663461)) (node (lf 44535120453701) (lf 9372026953419035902006) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846315731) (lf 1071931485487251464) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 693636809342795798) (lf 3285391) (lf 3285391))) (node (node (lf 1450033) (lf 981868287690473488) (lf 1450033) (lf 1450033)) (node (lf 8929206034056095482002) (lf 882782501436162060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732019293) (lf 1044912086343516172) (lf 68727732019293) (lf 68727732019293)) (node (lf 113260637044752) (lf 10335076378) (lf 113260637044752) (lf 113260637044752)))))) (node (node (node (node (node (lf 17314627594) (lf 131952334995472) (lf 10335174682) (lf 17314627594)) (node (lf 3288703017) (lf 981870486713761808) (lf 3288703017) (lf 3288703017)) (node (lf 46734814781461) (lf 693632416597884942) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658288700) (lf 1125976880844144652) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 82209907429036952849072140) (lf 837759151492251678) (lf 137447141638180) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 7527055294175667142684) (lf 8120639513) (lf 8120639513)) (node (lf 12765696389844770185242) (lf 135247849472033) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3457297) (lf 9224065669270903930894) (lf 3457297) (lf 3457297))) (node (node (lf 120409073901723) (lf 981880387217866798) (lf 1108013059601662002) (lf 120409073901723)) (node (lf 12819325103) (lf 9372026945722454507560) (lf 12819325103) (lf 12819325103)) (node (lf 8255299691) (lf 639585916293333000) (lf 8255299691) (lf 8255299691)) (node (lf 3350935) (lf 84669643309076) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 138549404860488) (lf 9224471046013926146158) (lf 57727112224777)) (node (lf 57729259986953) (lf 8855401027962940342330) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727329169461) (lf 8560172030501967134728) (lf 68727329169461) (lf 68727329169461)) (node (lf 3441009) (lf 82465922514966) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11275534473) (lf 837759151089598488) (lf 9076870025646728658970) (lf 11275534473)) (node (lf 168229171806259) (lf 95662343831568) (lf 168229171806259) (lf 168229171806259)) (node (lf 52232641470487) (lf 1125988427059118094) (lf 52232641470487) (lf 52232641470487)) (node (lf 115457138711704186634747966) (lf 9076680866765797359628) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 47832447000599) (lf 774711505823563816) (lf 1098986069003108390) (lf 47832447000599)) (node (lf 67624193450011) (lf 8855419025868775440412) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369885) (lf 14093533217) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 1098956382188912654) (lf 3522841) (lf 3522841))) (node (node (lf 103914386186381) (lf 927840490224205876) (lf 137452107808836) (lf 103914386186381)) (node (lf 1056825) (lf 8855247897879028072492) (lf 1056825) (lf 1056825)) (node (lf 1957999) (lf 9126969352) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 127550328455188) (lf 3342663) (lf 3342663))) (node (node (lf 3959808011) (lf 963883583041880142) (lf 3959808011) (lf 3959808011)) (node (lf 114362968211596) (lf 1144052852273938504) (lf 114362968211596) (lf 114362968211596)) (node (lf 1684412239320891446) (lf 9076743914961557405704) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3449251) (lf 1107967979624382486) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143965709) (lf 878288799225069596) (lf 135247849472036) (lf 42333143965709)) (node (lf 16376103093) (lf 8043492068447412797464) (lf 16376103093) (lf 16376103093)) (node (lf 118211661586583) (lf 1157559254720086038) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056881) (lf 1107962482066817036) (lf 1056881) (lf 1056881))) (node (node (lf 963857191877664914) (lf 92367030345768) (lf 135247849947174) (lf 963857191877664914)) (node (lf 4094124077) (lf 837756396941819934) (lf 4094124077) (lf 4094124077)) (node (lf 106390194915959185433296928) (lf 17248993398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195173) (lf 8781541969884674048014) (lf 3195173) (lf 3195173))) (node (node (lf 87421577519247) (lf 927841589735833654) (lf 8781695123058330501190) (lf 87421577519247)) (node (lf 2105505) (lf 9372026947921477763116) (lf 2105505) (lf 2105505)) (node (lf 140203773485231) (lf 7305604282303086018568) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424597) (lf 1107993268392067092) (lf 3424597) (lf 3424597))) (node (node (lf 4094009357) (lf 1080981569252753494) (lf 4094009357) (lf 4094009357)) (node (lf 5436465225) (lf 9298239996915272777818) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955257345633878072) (lf 7231763265011608305676) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3441023) (lf 8560181045397803286550) (lf 3441023) (lf 3441023)))) (node (node (node (lf 25840603750411) (lf 954852741669879836) (lf 15570108452) (lf 25840603750411)) (node (lf 104465954168982) (lf 7526983236581629083676) (lf 104465954168982) (lf 104465954168982)) (node (lf 8120901705) (lf 141303216980004) (lf 8120901705) (lf 8120901705)) (node (lf 3416479) (lf 1125977980355641358) (lf 3416479) (lf 3416479))) (node (node (lf 972878685320454294) (lf 94568939716652) (lf 1071965570347876402) (lf 972878685320454294)) (node (lf 12684992669) (lf 9371927861033094037534) (lf 12684992669) (lf 12684992669)) (node (lf 1908841) (lf 141304022384748) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 9076870019049658892302) (lf 3309867) (lf 3309867))) (node (node (lf 1319065) (lf 981886984287633466) (lf 137454523727976) (lf 1319065)) (node (lf 116561924366530) (lf 9371873826633658515502) (lf 116561924366530) (lf 116561924366530)) (node (lf 132506789224625) (lf 891787497707978760) (lf 132506789224625) (lf 132506789224625)) (node (lf 3195235) (lf 1108000964973576212) (lf 3195235) (lf 3195235))) (node (node (lf 7449468943) (lf 1144046257687216240) (lf 7449468943) (lf 7449468943)) (node (lf 1522263958689046594) (lf 9127075848) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204578791611) (lf 1107962482066096140) (lf 140204578791611) (lf 140204578791611)) (node (lf 92369915805712) (lf 1107967979624955926) (lf 92369915805712) (lf 92369915805712))))) (node (node (node (node (lf 1335443) (lf 138549404860432) (lf 9002893898167406329882) (lf 1335443)) (node (lf 7583703081) (lf 918821190502694928) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 88520215904270) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754468946164) (lf 1071933684510408716) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14161207443) (lf 918823944785068062) (lf 107756703334438) (lf 14161207443)) (node (lf 12416622761) (lf 9371756723147742019612) (lf 12416622761) (lf 12416622761)) (node (lf 137453652033690) (lf 945863679390810145) (lf 137453652033690) (lf 137453652033690)) (node (lf 3277077) (lf 891790796242845710) (lf 3277077) (lf 3277077))) (node (node (lf 8043618172539944263818) (lf 1080971124630487086) (lf 1126034055449444402) (lf 8043618172539944263818)) (node (lf 12819292319) (lf 7527055302971760164908) (lf 12819292319) (lf 12819292319)) (node (lf 16779165931) (lf 7305550239107557474312) (lf 16779165931) (lf 16779165931)) (node (lf 3473729) (lf 3355738132) (lf 3473729) (lf 3473729))) (node (node (lf 128105521160329) (lf 954875282128011340) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877768) (lf 9371927876426256826426) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104664576181) (lf 108860778528776) (lf 139104664576181) (lf 139104664576181)) (node (lf 3539313) (lf 945838390623109142) (lf 3539313) (lf 3539313)))) (node (node (node (lf 106507) (lf 954852741401444376) (lf 127550328455204) (lf 106507)) (node (lf 33538661834773) (lf 113254932742160) (lf 33538661834773) (lf 33538661834773)) (node (lf 65427317907527) (lf 115454224113684) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204578889967) (lf 9076689873965052117004) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1252047979033067543) (lf 819747502097350696) (lf 1071965570347876390) (lf 1252047979033067543)) (node (lf 8254873627) (lf 9372026939125384740892) (lf 8254873627) (lf 8254873627)) (node (lf 6376087583) (lf 15570108449) (lf 6376087583) (lf 6376087583)) (node (lf 3391773) (lf 1044913185855258638) (lf 3391773) (lf 3391773))) (node (node (lf 103364831715468) (lf 954870335466537012) (lf 1126007667170312260) (lf 103364831715468)) (node (lf 1564849) (lf 8043618180232095678508) (lf 1564849) (lf 1564849)) (node (lf 62129856700463) (lf 1125974681820758024) (lf 62129856700463) (lf 62129856700463)) (node (lf 3440973) (lf 137447141064724) (lf 3440973) (lf 3440973))) (node (node (lf 1342104577880981514) (lf 1135020366734786638) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 100949364644900102929432590) (lf 9372026965513663807564) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654554599606) (lf 9076842994153359736840) (lf 139654554599606) (lf 139654554599606)) (node (lf 3187075) (lf 945838390623223830) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9887797121271134789642) (lf 783712101566103580) (lf 1044942872669356068) (lf 9887797121271134789642)) (node (lf 34638307680295) (lf 7822194189957278826520) (lf 34638307680295) (lf 34638307680295)) (node (lf 972895731106496662) (lf 891797397272313882) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162371) (lf 9076897039547911536652) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 783720904101576748) (lf 1108019656671526950) (lf 13745439023113)) (node (lf 4094074909) (lf 8855274911780210950174) (lf 4094074909) (lf 4094074909)) (node (lf 2105553) (lf 1098993765584617505) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 127552879132686) (lf 3326245) (lf 3326245))) (node (node (lf 7010483411371519295630) (lf 981884785264377910) (lf 9076870049835984470086) (lf 7010483411371519295630)) (node (lf 581699) (lf 7600878309163263246382) (lf 581699) (lf 581699)) (node (lf 1144046262788374702) (lf 74770146426888) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3359067) (lf 1107994367903711252) (lf 3359067) (lf 3359067))) (node (node (lf 103365905588364) (lf 1135024762163740739) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965261) (lf 1135039055815180400) (lf 7583965261) (lf 7583965261)) (node (lf 68727731871803) (lf 639588120148426764) (lf 68727731871803) (lf 68727731871803)) (node (lf 92369916026920) (lf 115458787917846) (lf 92369916026920) (lf 92369916026920)))) (node (node (node (lf 9961593105863934074890) (lf 981874339434151964) (lf 16509747236) (lf 9961593105863934074890)) (node (lf 1107989974287310998) (lf 8043492070646436053020) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384921) (lf 3355754529) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 675618012786769934) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 819750800632234030) (lf 14093533234) (lf 32437673631771)) (node (lf 1564735) (lf 8855211866882985787432) (lf 1564735) (lf 1564735)) (node (lf 66527500509225) (lf 1157562559697469558) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522863) (lf 82465922400276) (lf 3522863) (lf 3522863))) (node (node (lf 160532187676709) (lf 1135009371618508858) (lf 16778215532) (lf 160532187676709)) (node (lf 47834058006599) (lf 1144009971320422446) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445818464106941382832) (lf 1107960283042988040) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3342691) (lf 1126027458379579412) (lf 3342691) (lf 3342691))) (node (node (lf 131404458745999) (lf 139648916504696) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211795902611) (lf 945844441561317384) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372081034555501002938) (lf 7305604284502109274124) (lf 9372081034555501002938) (lf 9372081034555501002938)) (node (lf 107214061027344) (lf 9076897045045469675542) (lf 107214061027344) (lf 107214061027344))))) (node (node (node (node (lf 22541666230281) (lf 734173610880778264) (lf 9076689881661633511450) (lf 22541666230281)) (node (lf 16174686383) (lf 810742494416699408) (lf 16174686383) (lf 16174686383)) (node (lf 134704470319301) (lf 9530515470) (lf 134704470319301) (lf 134704470319301)) (node (lf 140754468896956) (lf 9395650572) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 46731190542357) (lf 963877533244899358) (lf 127550328553510) (lf 46731190542357)) (node (lf 1531963) (lf 7822257242551085383708) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 1157562556342026308) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 1071934784022020110) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 1135014320159031342) (lf 9076689904751377694788) (lf 15944730714125)) (node (lf 17114325151) (lf 6715425585324827770924) (lf 17114325151) (lf 17114325151)) (node (lf 68727060930637) (lf 8781289765007005958152) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 115454224138260) (lf 3178821) (lf 3178821))) (node (node (lf 127555698237576) (lf 1080976071694614604) (lf 127555698237576) (lf 127555698237576)) (node (lf 59928551661581) (lf 1135009369001230394) (lf 59928551661581) (lf 59928551661581)) (node (lf 134706416484532) (lf 115457848393736) (lf 134706416484532) (lf 134706416484532)) (node (lf 3342709) (lf 1107967979624366102) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9597722763) (lf 1080953530968047640) (lf 135247849373732) (lf 9597722763)) (node (lf 64324987412501) (lf 6346382606463792283672) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 130852689133588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153061709118619886) (lf 134149814779916) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 118207768879251) (lf 918826693899681832) (lf 884774) (lf 118207768879251)) (node (lf 104466222637210) (lf 6862963501421172195358) (lf 104466222637210) (lf 104466222637210)) (node (lf 8523604047) (lf 1319020) (lf 8523604047) (lf 8523604047)) (node (lf 3522845) (lf 7305793436785970806798) (lf 3522845) (lf 3522845))) (node (node (lf 52228882915351) (lf 981883685752750132) (lf 127556637229126) (lf 52228882915351)) (node (lf 1548465) (lf 981879282807144492) (lf 1548465) (lf 1548465)) (node (lf 13503584177088541343790) (lf 7231799291609604079624) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3359055) (lf 115454224252948) (lf 3359055) (lf 3359055))) (node (node (lf 1342130966965370890) (lf 963886881576763476) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 131405532684431) (lf 1144027563506466894) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440393833) (lf 9224443968341068857352) (lf 66528440393833) (lf 66528440393833)) (node (lf 3375485) (lf 7305793441184017317910) (lf 3375485) (lf 3375485)))) (node (node (node (lf 112161729912970) (lf 837759151358033948) (lf 945864778902454308) (lf 112161729912970)) (node (lf 65424633258023) (lf 7896134288639582126104) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 1157560354500165658) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 78067875872782) (lf 3227907) (lf 3227907))) (node (node (lf 84628054252200188107210760) (lf 837764099630121004) (lf 13153894450) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 927828389891997726) (lf 8389107741) (lf 8389107741)) (node (lf 23757406274) (lf 1157559260223012968) (lf 23757406274) (lf 23757406274)) (node (lf 3260711) (lf 135249460641806) (lf 3260711) (lf 3260711))) (node (node (lf 855771900802154638) (lf 100066497855542) (lf 14093746258) (lf 855771900802154638)) (node (lf 1728707) (lf 9297996778346138517550) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 945830694041714696) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 884756) (lf 3375457) (lf 3375457))) (node (node (lf 12617883788) (lf 119857707155546) (lf 12617883788) (lf 12617883788)) (node (lf 7583965201) (lf 2105377) (lf 7583965201) (lf 7583965201)) (node (lf 13946297033705294348346) (lf 76968230027276) (lf 13946297033705294348346) (lf 13946297033705294348346)) (node (lf 102265520676922) (lf 134150485868566) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 113260302033034) (lf 89620667629596) (lf 1108000964973576228) (lf 113260302033034)) (node (lf 3825655849) (lf 9371657643955939688476) (lf 3825655849) (lf 3825655849)) (node (lf 67626206978131) (lf 17247862822) (lf 67626206978131) (lf 67626206978131)) (node (lf 3293453) (lf 7748308128972945932302) (lf 3293453) (lf 3293453))) (node (node (lf 50029859659787) (lf 95668450951214) (lf 16375513138) (lf 50029859659787)) (node (lf 8523341883) (lf 8043618178033072422952) (lf 8523341883) (lf 8523341883)) (node (lf 1966313) (lf 630578717172793352) (lf 1966313) (lf 1966313)) (node (lf 3277107) (lf 10066509844) (lf 3277107) (lf 3277107))) (node (node (lf 161631833489447) (lf 113260637044808) (lf 135256305746036) (lf 161631833489447)) (node (lf 117661570228418) (lf 9372080995515052818484) (lf 117661570228418) (lf 117661570228418)) (node (lf 16443662547) (lf 9127215112) (lf 16443662547) (lf 16443662547)) (node (lf 3244397) (lf 1108019656671526932) (lf 3244397) (lf 3244397))) (node (node (lf 1071961176731410574) (lf 774702701744422928) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8043744303020015894674) (lf 725157614727577612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072701) (lf 882782497342259212) (lf 2072701) (lf 2072701)) (node (lf 10939334672) (lf 84669643391002) (lf 10939334672) (lf 10939334672))))) (node (node (node (node (lf 1188989886728962057) (lf 783715955561054232) (lf 130852219371546) (lf 1188989886728962057)) (node (lf 1080961229026328744) (lf 963864884028997648) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 134154915848402) (lf 1071945231530573838) (lf 134154915848402) (lf 134154915848402)) (node (lf 69827243728959) (lf 107761535320076) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1243039680132513813) (lf 89620801847326) (lf 13153894438) (lf 1243039680132513813)) (node (lf 67624059232283) (lf 9297996768450533867548) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369941) (lf 17248600134) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 891790796242862094) (lf 3408153) (lf 3408153))) (node (node (lf 85835946946058649289785356) (lf 837768497676632116) (lf 13154222148) (lf 85835946946058649289785356)) (node (lf 516145) (lf 7600869300864496861228) (lf 516145) (lf 516145)) (node (lf 13429788193594314408012) (lf 74769340989448) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162439) (lf 3355754516) (lf 3162439) (lf 3162439))) (node (node (lf 7181033517) (lf 1135019264605519939) (lf 7181033517) (lf 7181033517)) (node (lf 13960323268) (lf 1080977167783411784) (lf 13960323268) (lf 13960323268)) (node (lf 69827109511255) (lf 134149546344456) (lf 69827109511255) (lf 69827109511255)) (node (lf 3342711) (lf 945838390623125526) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1155085) (lf 1134990677303123992) (lf 115454224252964) (lf 1155085)) (node (lf 12617973941) (lf 6862900447727854010392) (lf 12617973941) (lf 12617973941)) (node (lf 135804250415303) (lf 10805755926) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105473) (lf 1044912086612508684) (lf 2105473) (lf 2105473))) (node (node (lf 100615985488019) (lf 981877088682983464) (lf 1098993765584617510) (lf 100615985488019)) (node (lf 137451571470490) (lf 783713201413275678) (lf 137451571470490) (lf 137451571470490)) (node (lf 778321) (lf 17248927854) (lf 778321) (lf 778321)) (node (lf 3473695) (lf 9076680867865308987406) (lf 3473695) (lf 3473695))) (node (node (lf 86441664234464075638292494) (lf 1144013272338382900) (lf 135253218738246) (lf 86441664234464075638292494)) (node (lf 1515681) (lf 9371864818334892130348) (lf 1515681) (lf 1515681)) (node (lf 140203907735759) (lf 8781325793804024987656) (lf 140203907735759) (lf 140203907735759)) (node (lf 3277139) (lf 135247849472020) (lf 3277139) (lf 3277139))) (node (node (lf 7315267629) (lf 116559172272212) (lf 7315267629) (lf 7315267629)) (node (lf 1071971074416623758) (lf 8855419057754612645974) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 66528306077753) (lf 639588114242846732) (lf 66528306077753) (lf 66528306077753)) (node (lf 3506557) (lf 9076680872263355498518) (lf 3506557) (lf 3506557)))) (node (node (node (lf 17043571204107) (lf 85766739353628) (lf 1098987168514752548) (lf 17043571204107)) (node (lf 65424633159703) (lf 6420178592157042720796) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 115459526115364) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 1044913185855012878) (lf 3293443) (lf 3293443))) (node (node (lf 119309428007063) (lf 954857689941966892) (lf 1126007667169984562) (lf 119309428007063)) (node (lf 16980091067) (lf 8043708244528061857822) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 141303216980076) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 9003056021156922195982) (lf 3162411) (lf 3162411))) (node (node (lf 270361) (lf 918836589504331834) (lf 15570141288) (lf 270361)) (node (lf 1459208065542299714) (lf 95665565270062) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 111225898279995991730552880) (lf 1107960283042971656) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3490145) (lf 16778215444) (lf 3490145) (lf 3490145))) (node (node (lf 3288719375) (lf 131949449314371) (lf 3288719375) (lf 3288719375)) (node (lf 131955422773452) (lf 74775447896072) (lf 131955422773452) (lf 131955422773452)) (node (lf 140204713140443) (lf 9395404812) (lf 140204713140443) (lf 140204713140443)) (node (lf 83567380201488) (lf 9002956946363166375958) (lf 83567380201488) (lf 83567380201488)))) (node (node (node (lf 9346855575561) (lf 774708756708950046) (lf 1108013059601661988) (lf 9346855575561)) (node (lf 3825639449) (lf 7527046286976412385308) (lf 3825639449) (lf 3825639449)) (node (lf 52232909905947) (lf 1318962) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 693632410490978318) (lf 3293455) (lf 3293455))) (node (node (lf 102815008792731) (lf 954858789453594670) (lf 1098993765584617522) (lf 102815008792731)) (node (lf 4228243487) (lf 1080956277062434856) (lf 4228243487) (lf 4228243487)) (node (lf 1925227) (lf 630578721870413832) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 1098960780235292692) (lf 3424565) (lf 3424565))) (node (node (lf 31338833174565) (lf 131952334995528) (lf 9076870068527682142312) (lf 31338833174565)) (node (lf 48933166964805) (lf 1144014369366933558) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007157) (lf 1098953083654127624) (lf 2007157) (lf 2007157)) (node (lf 3309935) (lf 84672461881366) (lf 3309935) (lf 3309935))) (node (node (lf 3288719405) (lf 711654505045000208) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 10805673996) (lf 1744981) (lf 1744981)) (node (lf 68727732019261) (lf 76973061996556) (lf 68727732019261) (lf 68727732019261)) (node (lf 116561319460880) (lf 1107970178647638042) (lf 116561319460880) (lf 116561319460880)))))) (node (node (node (node (node (lf 1204363) (lf 131948912074768) (lf 1098962979258777626) (lf 1204363)) (node (lf 3288702993) (lf 774706000279355408) (lf 3288702993) (lf 3288702993)) (node (lf 64327135158293) (lf 78073982910478) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672121417788) (lf 9395552268) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82209907429036952849072136) (lf 837756396606275614) (lf 1108016358136594468) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 7600842270470639566876) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 141303753916466) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490065) (lf 78067876003854) (lf 3490065) (lf 3490065))) (node (node (lf 6862900449933387776138) (lf 981891932828155950) (lf 134148204101682) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 1144006672785539112) (lf 12819325087) (lf 12819325087)) (node (lf 909419) (lf 639585916427550728) (lf 909419) (lf 909419)) (node (lf 3375425) (lf 1071941381091704852) (lf 3375425) (lf 3375425))) (node (node (lf 57727649128457) (lf 138546787188803) (lf 9224480053213180903534) (lf 57727649128457)) (node (lf 57729259970569) (lf 8855419042361449857082) (lf 57729259970569) (lf 57729259970569)) (node (lf 1675405039931916340) (lf 8781532959386884407304) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3457393) (lf 82466727821334) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1138699) (lf 878304192119652376) (lf 3355754532) (lf 1138699)) (node (lf 1482805) (lf 918829986595848208) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 1157562552718147598) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138711704186634616894) (lf 108861046964236) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 47832447049751) (lf 783718705078321192) (lf 1107993268392067110) (lf 47832447049751)) (node (lf 3959840795) (lf 981870488727535644) (lf 3959840795) (lf 3959840795)) (node (lf 6376087639) (lf 14094180434) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 1107963581577871374) (lf 3277083) (lf 3277083))) (node (node (lf 87971467575436) (lf 927840484519862324) (lf 9076743947946906239044) (lf 87971467575436)) (node (lf 96718788214909369626001440) (lf 810742498980167724) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69826572574827) (lf 1044909887320129544) (lf 69826572574827) (lf 69826572574827)) (node (lf 3424585) (lf 130849265991700) (lf 3424585) (lf 3424585))) (node (node (lf 7181131823) (lf 981897979403911246) (lf 7181131823) (lf 7181131823)) (node (lf 1695823) (lf 8855401037858544992332) (lf 1695823) (lf 1695823)) (node (lf 1684415537855774774) (lf 1044909887589253128) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3473785) (lf 1125982378402299926) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42334217707533) (lf 756694358065217564) (lf 891820483057057828) (lf 42334217707533)) (node (lf 134153036562613) (lf 7822176175558769311768) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804116164759) (lf 1107967979624341526) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105599) (lf 1125976880844734476) (lf 2105599) (lf 2105599))) (node (node (lf 963870386017198226) (lf 1134999476013858856) (lf 1099009158747635750) (lf 963870386017198226)) (node (lf 4094124061) (lf 7600896314765679738910) (lf 4094124061) (lf 4094124061)) (node (lf 1777873) (lf 16778535034) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 9076689875064563744782) (lf 3227941) (lf 3227941))) (node (node (lf 105014032031895) (lf 954863187500105782) (lf 9076843028238220197958) (lf 105014032031895)) (node (lf 9445588753034933305504) (lf 1135001672419835948) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 131407411798191) (lf 84671522357256) (lf 131407411798191) (lf 131407411798191)) (node (lf 3359063) (lf 13288128532) (lf 3359063) (lf 3359063))) (node (node (lf 7315234829) (lf 1080981571400237142) (lf 7315234829) (lf 7315234829)) (node (lf 7583965263) (lf 9372026973210245202010) (lf 7583965263) (lf 7583965263)) (node (lf 2056315) (lf 7305550241306580729868) (lf 2056315) (lf 2056315)) (node (lf 3473791) (lf 9002902903167637831702) (lf 3473791) (lf 3473791)))) (node (node (node (lf 43432789794827) (lf 954870333855924252) (lf 884772) (lf 43432789794827)) (node (lf 135252682408119) (lf 7600770212876601507868) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973286937) (lf 135247849357345) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 5682272792713718054926) (lf 3449251) (lf 3449251))) (node (node (lf 7969822190145161576584) (lf 1135001675037114412) (lf 1098987168514752562) (lf 7969822190145161576584)) (node (lf 16980091053) (lf 9372026940224896368670) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642313) (lf 1126030759531855982) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 9224443971639603740686) (lf 3326251) (lf 3326251))) (node (node (lf 29140078370853) (lf 981891933633462330) (lf 15972810860) (lf 29140078370853)) (node (lf 13691822274) (lf 1080959576134516782) (lf 13691822274) (lf 13691822274)) (node (lf 1153054011731804368) (lf 9127116808) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3228003) (lf 1126015363751493652) (lf 3228003) (lf 3228003))) (node (node (lf 61026049777679) (lf 1144046259834699888) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157712302146) (lf 10805641224) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 140204578660539) (lf 82472767504396) (lf 140204578660539) (lf 140204578660539)) (node (lf 92363473354768) (lf 9003083047152732979222) (lf 92363473354768) (lf 92363473354768))))) (node (node (node (node (lf 1597587) (lf 138546787147792) (lf 9076680874462378754074) (lf 1597587)) (node (lf 7583703057) (lf 963857187447488528) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400518164) (lf 78073983025166) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153060609606975676) (lf 1107962482066243596) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161240211) (lf 927831144039825438) (lf 108856349179942) (lf 14161240211)) (node (lf 12416622745) (lf 6863008536317934354460) (lf 12416622745) (lf 12416622745)) (node (lf 16779010202) (lf 1098986069003108385) (lf 16779010202) (lf 16779010202)) (node (lf 3293461) (lf 9529753614) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 95668451344430) (lf 1126035154961088562) (lf 8043618171440365453450)) (node (lf 17114325175) (lf 7600842279266732589100) (lf 17114325175) (lf 17114325175)) (node (lf 68726792478797) (lf 78074452492296) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506497) (lf 107756703219732) (lf 3506497) (lf 3506497))) (node (node (lf 101166882300040) (lf 954875284275494988) (lf 101166882300040) (lf 101166882300040)) (node (lf 99135754527527676485861384) (lf 1080966173204283450) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104664330421) (lf 8560181037701221892104) (lf 139104664330421) (lf 139104664330421)) (node (lf 3178869) (lf 1044917583901655062) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1812062219) (lf 954870333587488792) (lf 7248068644) (lf 1812062219)) (node (lf 64325524299827) (lf 927853678659469328) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426780905495) (lf 141302814277652) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578889919) (lf 115458116829196) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1252047979033116695) (lf 837761900606865448) (lf 1107994367903711270) (lf 1252047979033116695)) (node (lf 94905178124558541550665754) (lf 1144000075715772444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376054863) (lf 15570575464) (lf 6376054863) (lf 6376054863)) (node (lf 3440925) (lf 78072573739022) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 963869287243235380) (lf 9076870048736472842308) (lf 1302559)) (node (lf 1564833) (lf 8855274919476792344620) (lf 1564833) (lf 1564833)) (node (lf 61030076637231) (lf 675614713312362504) (lf 61030076637231) (lf 61030076637231)) (node (lf 3457357) (lf 107756703334420) (lf 3457357) (lf 3457357))) (node (node (lf 1342130966965370924) (lf 1135020364117164099) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 131405666967751) (lf 1135019264605880396) (lf 131405666967751) (lf 131405666967751)) (node (lf 135805928128694) (lf 9224416946743304585224) (lf 135805928128694) (lf 135805928128694)) (node (lf 3219847) (lf 1044917583901769750) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112711552966797) (lf 878297595318222876) (lf 1098986069003108388) (lf 112711552966797)) (node (lf 34638307680279) (lf 8043555118842196099096) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108004270019068054) (lf 10805788698) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3187075) (lf 9224470992137856385036) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301653) (lf 810742501865848876) (lf 1126034055449444390) (lf 31337759301653)) (node (lf 8389107765) (lf 837756400163045406) (lf 8389107765) (lf 8389107765)) (node (lf 1712289) (lf 1108000967859552338) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 9530343438) (lf 3162407) (lf 3162407))) (node (node (lf 720663361889681550) (lf 981891933365026870) (lf 9224444002425929318470) (lf 720663361889681550)) (node (lf 680003) (lf 8855256906177794457646) (lf 680003) (lf 680003)) (node (lf 1080995317913600174) (lf 882780298319003656) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3391835) (lf 1126008766681628692) (lf 3391835) (lf 3391835))) (node (node (lf 12617908397) (lf 1144031964036055126) (lf 12617908397) (lf 12617908397)) (node (lf 5436448785) (lf 1144046255204139120) (lf 5436448785) (lf 5436448785)) (node (lf 69827243630683) (lf 8781289767206029213708) (lf 69827243630683) (lf 69827243630683)) (node (lf 94568939282476) (lf 127553416003606) (lf 94568939282476) (lf 94568939282476)))) (node (node (node (lf 9961593105864873598986) (lf 981870486714081308) (lf 16778215460) (lf 9961593105864873598986)) (node (lf 135252682399894) (lf 8855148809891132719132) (lf 135252682399894) (lf 135252682399894)) (node (lf 14564368537) (lf 2105382) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 7231799294908138962958) (lf 3383707) (lf 3383707))) (node (node (lf 50029859676187) (lf 819750794189783086) (lf 15570108466) (lf 50029859676187)) (node (lf 4228341815) (lf 783718698971414568) (lf 4228341815) (lf 4228341815)) (node (lf 1621361844068098120) (lf 630578715964833800) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3162419) (lf 82466727706644) (lf 3162419) (lf 3162419))) (node (node (lf 30239724216359) (lf 1144016570873266234) (lf 134156391448686) (lf 30239724216359)) (node (lf 1468216364308684866) (lf 9371864822732938641460) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1153054011328954544) (lf 1125974681820905480) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3211625) (lf 130849266565140) (lf 3211625) (lf 3211625))) (node (node (lf 104465417232526) (lf 1144052854756982908) (lf 104465417232526) (lf 104465417232526)) (node (lf 133605361361107) (lf 1044909887320236040) (lf 133605361361107) (lf 133605361361107)) (node (lf 9372081034554964132026) (lf 693631315676971020) (lf 9372081034554964132026) (lf 9372081034554964132026)) (node (lf 98966985670672) (lf 9224470997635414523926) (lf 98966985670672) (lf 98966985670672))))) (node (node (node (node (lf 40133852274697) (lf 756694357796782104) (lf 115459056353306) (lf 40133852274697)) (node (lf 11879686313) (lf 837764092583575568) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771141) (lf 17248141326) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089087) (lf 76973062111244) (lf 2089087) (lf 2089087))) (node (node (lf 46732801155093) (lf 981874339568369694) (lf 130849266090022) (lf 46732801155093)) (node (lf 4094124083) (lf 8043618171436002656284) (lf 4094124083) (lf 4094124083)) (node (lf 8389369947) (lf 13288128545) (lf 8389369947) (lf 8389369947)) (node (lf 3293463) (lf 1107963581577854990) (lf 3293463) (lf 3293463))) (node (node (lf 51129237069845) (lf 1144009973803499566) (lf 9224263857341322543172) (lf 51129237069845)) (node (lf 9371806279240076607646) (lf 6862999537914772619308) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 68727060930605) (lf 9224011622776840503304) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260741) (lf 127550328438804) (lf 3260741) (lf 3260741))) (node (node (lf 1044936280432255112) (lf 1080976068271767619) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 12249052440094493409292) (lf 1144016568390189114) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1135041812513849524) (lf 127552476479496) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3211639) (lf 82466727837718) (lf 3211639) (lf 3211639)))) (node (node (node (lf 10403029131) (lf 89620399194136) (lf 107756703334436) (lf 10403029131)) (node (lf 64324987297813) (lf 6862891440528599253016) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 134148203487252) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061709118619838) (lf 135249326424076) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 100615985504407) (lf 927833893154439208) (lf 15972810790) (lf 100615985504407)) (node (lf 137451705696443) (lf 7527046288075924013086) (lf 137451705696443) (lf 137451705696443)) (node (lf 6375989279) (lf 2105452) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 107761669537806) (lf 3359007) (lf 3359007))) (node (node (lf 34636696870927) (lf 1080962877555081268) (lf 13288439878) (lf 34636696870927)) (node (lf 1548449) (lf 1080958476085690412) (lf 1548449) (lf 1548449)) (node (lf 13503584176538449985582) (lf 7305586267904576503816) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3457359) (lf 127550328553492) (lf 3457359) (lf 3457359))) (node (node (lf 1417261) (lf 981901277938794580) (lf 1417261) (lf 1417261)) (node (lf 130855844044998) (lf 9298239993616737894484) (lf 130855844044998) (lf 130855844044998)) (node (lf 66528440393817) (lf 9076897037348888281096) (lf 66528440393817) (lf 66528440393817)) (node (lf 3391869) (lf 107762206408726) (lf 3391869) (lf 3391869)))) (node (node (node (lf 918828892453707914) (lf 837755297094647836) (lf 1044943972181000228) (lf 918828892453707914)) (node (lf 65424633258007) (lf 9372026936926361485336) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401685) (lf 17247289380) (lf 5973401685) (lf 5973401685)) (node (lf 3252619) (lf 78068681179150) (lf 3252619) (lf 3252619))) (node (node (lf 84628054252200188107194376) (lf 94568939323436) (lf 1044942872669356082) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 981871586225750046) (lf 12685107381) (lf 12685107381)) (node (lf 1990891) (lf 1108013059601661985) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 137448483930126) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 1135007172595253302) (lf 130855977467986) (lf 1318945)) (node (lf 1613893) (lf 9371783754641110941742) (lf 1613893) (lf 1613893)) (node (lf 62129856946281) (lf 1044909887320260616) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408225) (lf 15972810772) (lf 3408225) (lf 3408225))) (node (node (lf 103365905588364) (lf 1135026963804553306) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448525) (lf 137449759055994) (lf 14027448525) (lf 14027448525)) (node (lf 13946306040904549089338) (lf 76968364245004) (lf 13946306040904549089338) (lf 13946306040904549089338)) (node (lf 131952334995523) (lf 135249997512726) (lf 131952334995523) (lf 131952334995523)))) (node (node (node (lf 113261375774858) (lf 1134996726765027356) (lf 1126015363751493668) (lf 113261375774858)) (node (lf 3825655833) (lf 8043537106642709839900) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 141303619682342) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326221) (lf 8781325797102559870990) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 918829992434565166) (lf 16509747250) (lf 50031738740763)) (node (lf 4228309039) (lf 9297996775047603634216) (lf 4228309039) (lf 4228309039)) (node (lf 16108036264) (lf 630578717978099720) (lf 16108036264) (lf 16108036264)) (node (lf 3309875) (lf 945838390622994452) (lf 3309875) (lf 3309875))) (node (node (lf 161631833538599) (lf 116559171977288) (lf 137455463252086) (lf 161631833538599)) (node (lf 13826056386) (lf 1144014369366540342) (lf 13826056386) (lf 13826056386)) (node (lf 16846348531) (lf 1044909887320375304) (lf 16846348531) (lf 16846348531)) (node (lf 3211631) (lf 1126034055449444372) (lf 3211631) (lf 3211631))) (node (node (lf 1071961176731410574) (lf 918817891967762448) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8929188018558074372242) (lf 725164211797442572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727732084845) (lf 891789696731217932) (lf 68727732084845) (lf 68727732084845)) (node (lf 4832387088) (lf 1098962979258662938) (lf 4832387088) (lf 4832387088))))) (node (node (node (node (lf 11275534473) (lf 878297595049787416) (lf 134150754304026) (lf 11275534473)) (node (lf 32439284441139) (lf 981879282806915088) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154714497220) (lf 1098966829294845966) (lf 134154714497220) (lf 134154714497220)) (node (lf 69827243663423) (lf 8560172032700990390284) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1237015) (lf 1134996726899245086) (lf 945863679390810150) (lf 1237015)) (node (lf 4228341811) (lf 9371783744745506291740) (lf 4228341811) (lf 4228341811)) (node (lf 6241820701) (lf 1044943972181000225) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 9529769998) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 98966985834548) (lf 130855037943876) (lf 85837127663781805736280084)) (node (lf 1056831) (lf 7822230229749414133804) (lf 1056831) (lf 1056831)) (node (lf 13429788193594314407980) (lf 74770146295816) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211591) (lf 107756703236116) (lf 3211591) (lf 3211591))) (node (node (lf 3959791627) (lf 1144026466477916236) (lf 3959791627) (lf 3959791627)) (node (lf 114362968211596) (lf 1144027563506122824) (lf 114362968211596) (lf 114362968211596)) (node (lf 69827109511223) (lf 135249057988616) (lf 69827109511223) (lf 69827109511223)) (node (lf 3375481) (lf 1044917583901671446) (lf 3375481) (lf 3375481)))) (node (node (node (lf 24740957888523) (lf 1144003925751349272) (lf 127550328553508) (lf 24740957888523)) (node (lf 134153036562613) (lf 7600770210677578252312) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441649815) (lf 17248206870) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056895) (lf 9076842996352382992396) (lf 1056895) (lf 1056895))) (node (node (lf 118208171532435) (lf 1080956280485314600) (lf 1108000964973576230) (lf 118208171532435)) (node (lf 137451705688218) (lf 8043564129339985739806) (lf 137451705688218) (lf 137451705688218)) (node (lf 1056863) (lf 16375881844) (lf 1056863) (lf 1056863)) (node (lf 3490079) (lf 9224254820455253835790) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550798358) (lf 837769597188259894) (lf 137452242026566) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 8855419034664868462636) (lf 2105529) (lf 2105529)) (node (lf 140203907735727) (lf 9076473698983914684424) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293523) (lf 137447141163028) (lf 3293523) (lf 3293523))) (node (node (lf 4094009381) (lf 1135023665269669972) (lf 4094009381) (lf 4094009381)) (node (lf 130855776862350) (lf 9372026971011221946454) (lf 130855776862350) (lf 130855776862350)) (node (lf 113643749955258445950943320) (lf 639588115316588556) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3539325) (lf 9224254824853300346902) (lf 3539325) (lf 3539325)))) (node (node (node (lf 25840603766799) (lf 918823944650850332) (lf 1107994367903711268) (lf 25840603766799)) (node (lf 93696104730989123407757334) (lf 6641539521041959993372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 141302814277668) (lf 5973385289) (lf 5973385289)) (node (lf 3318163) (lf 1071934784021889038) (lf 3318163) (lf 3318163))) (node (node (lf 119309428007049) (lf 963864889196724268) (lf 13288128562) (lf 119309428007049)) (node (lf 12685058221) (lf 8855419026968287068190) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 141303619682412) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 9076842997451894620174) (lf 3195179) (lf 3195179))) (node (node (lf 270353) (lf 927843788759089210) (lf 130857453863016) (lf 270353)) (node (lf 1459212463588810818) (lf 9298077843139431333934) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 111225898279994892218925104) (lf 1125974681820889096) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3514795) (lf 115455969345556) (lf 3514795) (lf 3514795))) (node (node (lf 3154436111) (lf 1135039058432458864) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 74769341095944) (lf 1728595) (lf 1728595)) (node (lf 140204713140411) (lf 76973061865484) (lf 140204713140411) (lf 140204713140411)) (node (lf 89620666875920) (lf 9076743922658138800150) (lf 89620666875920) (lf 89620666875920)))) (node (node (node (lf 26939175854093) (lf 783715955963707422) (lf 130849266565156) (lf 26939175854093)) (node (lf 8120639541) (lf 8043555121041219354652) (lf 8120639541) (lf 8120639541)) (node (lf 67626341195803) (lf 2105394) (lf 67626341195803) (lf 67626341195803)) (node (lf 3375377) (lf 84671925010446) (lf 3375377) (lf 3375377))) (node (node (lf 120407194837147) (lf 963865988708352046) (lf 1108000964973576242) (lf 120407194837147)) (node (lf 8523341871) (lf 1144006672785145896) (lf 8523341871) (lf 8523341871)) (node (lf 7449976939) (lf 9076428662987640897544) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 1107967979624251412) (lf 3359031) (lf 3359031))) (node (node (lf 22542605918217) (lf 131948912115779) (lf 1126034055449444460) (lf 22542605918217)) (node (lf 57729259987013) (lf 981886979388538938) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727597867093) (lf 1107960283043086344) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342703) (lf 8781343815899115896854) (lf 3342703) (lf 3342703))) (node (node (lf 3288719401) (lf 783712100156669968) (lf 3288719401) (lf 3288719401)) (node (lf 48933972369477) (lf 76973061971980) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329366109) (lf 1071933684510392332) (lf 68727329366109) (lf 68727329366109)) (node (lf 117658683621392) (lf 1125984577425555482) (lf 117658683621392) (lf 117658683621392)))))) (node (node (node (node (node (lf 1335435) (lf 10939727888) (lf 1107970178647736346) (lf 1335435)) (node (lf 7583703085) (lf 837756396002066448) (lf 7583703085) (lf 7583703085)) (node (lf 48933972254741) (lf 88520215805966) (lf 48933972254741) (lf 48933972254741)) (node (lf 114852675792886373586534460) (lf 1044912086343532556) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 82209907429036952849055752) (lf 878304192522305566) (lf 1126034055449444388) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 8043564128240474112028) (lf 12416639145) (lf 12416639145)) (node (lf 16779010258) (lf 13154656324) (lf 16779010258) (lf 16779010258)) (node (lf 3522833) (lf 78068681310222) (lf 3522833) (lf 3522833))) (node (node (lf 8043492070650799079562) (lf 1080959579020197934) (lf 1108016358136594482) (lf 8043492070650799079562)) (node (lf 17114325179) (lf 6641611587432091074604) (lf 17114325179) (lf 17114325179)) (node (lf 1007723) (lf 639585917232857096) (lf 1007723) (lf 1007723)) (node (lf 3408193) (lf 1098962979258581012) (lf 3408193) (lf 3408193))) (node (node (lf 89464347826477860678582280) (lf 139648916504648) (lf 9224480056511715786868) (lf 89464347826477860678582280)) (node (lf 57729796874249) (lf 981886981401952314) (lf 57729796874249) (lf 57729796874249)) (node (lf 1675407238955171892) (lf 9076680864566774104072) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3482023) (lf 891795194289356822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006739467) (lf 89620398800920) (lf 107756703236132) (lf 1006739467)) (node (lf 31339638579237) (lf 963872580610506768) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 107756703195156) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711704186097745982) (lf 891789699281633292) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1252030385236410391) (lf 878297596123529256) (lf 13288128550) (lf 1252030385236410391)) (node (lf 8254873651) (lf 9298140883638609985564) (lf 8254873651) (lf 8254873651)) (node (lf 6376087631) (lf 14093918290) (lf 6376087631) (lf 6376087631)) (node (lf 3293467) (lf 1125977980355788814) (lf 3293467) (lf 3293467))) (node (node (lf 103364831715482) (lf 954862087988478004) (lf 9076843027138708570180) (lf 103364831715482)) (node (lf 1564861) (lf 9371756731943835041836) (lf 1564861) (lf 1564861)) (node (lf 69826572574799) (lf 74774038609928) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457353) (lf 134148203528212) (lf 3457353) (lf 3457353))) (node (node (lf 7181033483) (lf 1080977171206242382) (lf 7181033483) (lf 7181033483)) (node (lf 61028197523471) (lf 8855419052257054507084) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204310192311) (lf 8781695088973470040072) (lf 140204310192311) (lf 140204310192311)) (node (lf 3506553) (lf 891795194289471510) (lf 3506553) (lf 3506553)))) (node (node (node (lf 42334217805837) (lf 774708756574732316) (lf 13153894436) (lf 42334217805837)) (node (lf 1499191) (lf 6641602569237720039448) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1107967980363235350) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105597) (lf 9003083041655174840332) (lf 2105597) (lf 2105597))) (node (node (lf 963870386419851410) (lf 1134999473396146216) (lf 1108016358136594470) (lf 963870386419851410)) (node (lf 8389107771) (lf 7896044219945569435678) (lf 8389107771) (lf 8389107771)) (node (lf 2105561) (lf 17249026170) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 9224263827654508593166) (lf 3260709) (lf 3260709))) (node (node (lf 105014032031887) (lf 963870386754863158) (lf 1071965570348187718) (lf 105014032031887)) (node (lf 1597507) (lf 1144008871808794668) (lf 1597507) (lf 1597507)) (node (lf 140203773255855) (lf 8559982879317617229832) (lf 140203773255855) (lf 140203773255855)) (node (lf 3424599) (lf 1071965570347876372) (lf 3424599) (lf 3424599))) (node (node (lf 33538124849165) (lf 117658683899990) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465169) (lf 1135026961187274842) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979483) (lf 78074720927756) (lf 69827377979483) (lf 69827377979483)) (node (lf 3506559) (lf 9076689879462610255894) (lf 3506559) (lf 3506559)))) (node (node (node (lf 43433863536651) (lf 963859940924637212) (lf 15972810788) (lf 43433863536651)) (node (lf 1107989974287310998) (lf 7822131141761518780444) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901657) (lf 137449758998564) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 675618011847245838) (lf 3482023) (lf 3482023))) (node (node (lf 972878685320454280) (lf 1144008874291871788) (lf 1107994367903711282) (lf 972878685320454280)) (node (lf 16980091037) (lf 9372080983420424912926) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642281) (lf 1157560360539963508) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 693636807732150292) (lf 3359023) (lf 3359023))) (node (node (lf 160531650773029) (lf 1080966176089964602) (lf 16375513196) (lf 160531650773029)) (node (lf 14228693186) (lf 9298239972726016966702) (lf 14228693186) (lf 14228693186)) (node (lf 1153054011731804336) (lf 1044909887320277000) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3260771) (lf 1099005860212703252) (lf 3260771) (lf 3260771))) (node (node (lf 91277957943850287122137102) (lf 138549404860536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1522266157846519874) (lf 9127862280) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9372081034555501134042) (lf 9076473701182937939980) (lf 9372081034555501134042) (lf 9372081034555501134042)) (node (lf 94568939094032) (lf 9076870023447705403414) (lf 94568939094032) (lf 94568939094032))))) (node (node (node (node (lf 106663500726410) (lf 139648916504592) (lf 9224254827052323602458) (lf 106663500726410)) (node (lf 11879702701) (lf 981871586225405968) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 9529729038) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153060609606975676) (lf 882782497342373900) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 115459056910483) (lf 954852741804097566) (lf 409638) (lf 115459056910483)) (node (lf 12416524441) (lf 837755297430192156) (lf 12416524441) (lf 12416524441)) (node (lf 137453652033690) (lf 1157559257807093828) (lf 137453652033690) (lf 137453652033690)) (node (lf 3326229) (lf 1044913185855143950) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539877081226) (lf 95665565229102) (lf 108864805060676) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 8855220876281263800364) (lf 12819226783) (lf 12819226783)) (node (lf 68726792478765) (lf 8559928836122088685576) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522881) (lf 108856349065236) (lf 3522881) (lf 3522881))) (node (node (lf 127555698294953) (lf 963882481382768716) (lf 127555698294953) (lf 127555698294953)) (node (lf 1679437) (lf 9298239979323086733370) (lf 1679437) (lf 1679437)) (node (lf 138554908754132) (lf 9002902895471056437256) (lf 138554908754132) (lf 138554908754132)) (node (lf 3277173) (lf 1071939182068531222) (lf 3277173) (lf 3277173)))) (node (node (node (lf 122891) (lf 963859940656201752) (lf 130849265991716) (lf 122891)) (node (lf 29140480991253) (lf 1144046255204073488) (lf 29140480991253) (lf 29140480991253)) (node (lf 103366625961301253300994070) (lf 10805411860) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204578824383) (lf 127552744914956) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 87421443301523) (lf 92369916067880) (lf 1126008766681628710) (lf 87421443301523)) (node (lf 138001394393243) (lf 9372080982320913285148) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523604055) (lf 15570313320) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 1071934784022134798) (lf 3473693) (lf 3473693))) (node (node (lf 17044242358287) (lf 963869282075697204) (lf 9224480030123436720196) (lf 17044242358287)) (node (lf 2105535) (lf 918828887084433452) (lf 2105535) (lf 2105535)) (node (lf 69826438094895) (lf 675614713446580232) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490125) (lf 108856349179924) (lf 3490125) (lf 3490125))) (node (node (lf 1342130966160048138) (lf 1144027565989544014) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 114912858267791) (lf 9372081008709192351820) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654554370230) (lf 9003083039456151584776) (lf 139654554370230) (lf 139654554370230)) (node (lf 3244411) (lf 1098960780235522070) (lf 3244411) (lf 3244411)))) (node (node (node (lf 94568470126730) (lf 810737553593761820) (lf 1107993268392067108) (lf 94568470126730)) (node (lf 65425170161715) (lf 7600878297068635340824) (lf 65425170161715) (lf 65425170161715)) (node (lf 1108004270018969750) (lf 17248239642) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195139) (lf 675618010907705358) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 878300894926897196) (lf 1126035154961088550) (lf 48929945346069)) (node (lf 4094009373) (lf 9297996769550045495326) (lf 4094009373) (lf 4094009373)) (node (lf 140751985574048) (lf 1157560358258262098) (lf 140751985574048) (lf 140751985574048)) (node (lf 3211559) (lf 130851414065166) (lf 3211559) (lf 3211559))) (node (node (lf 855771900802187414) (lf 1080963977066709046) (lf 9224480031222948347974) (lf 855771900802187414)) (node (lf 1614019) (lf 7896044228741662457902) (lf 1614019) (lf 1614019)) (node (lf 1144046262788145326) (lf 891787497707962376) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3539291) (lf 14093533204) (lf 3539291) (lf 3539291))) (node (node (lf 11812577420) (lf 1144031966183538774) (lf 11812577420) (lf 11812577420)) (node (lf 7583965257) (lf 9372081028500401651824) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 9076437672385918910476) (lf 69827243499579) (lf 69827243499579)) (node (lf 95668450910254) (lf 10067214358) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 113811198828687) (lf 981891931620196380) (lf 1044950569250865188) (lf 113811198828687)) (node (lf 1515577) (lf 711654511084814364) (lf 1515577) (lf 1515577)) (node (lf 119311374647448) (lf 115459526115366) (lf 119311374647448) (lf 119311374647448)) (node (lf 3178761) (lf 7305586271203111387150) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442059) (lf 837765199141748782) (lf 884786) (lf 50029725442059)) (node (lf 4228341807) (lf 8855220874082240544808) (lf 4228341807) (lf 4228341807)) (node (lf 1621361844068098088) (lf 5534653800828964536328) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3195187) (lf 882787994900283412) (lf 3195187) (lf 3195187))) (node (node (lf 1324087980348211239) (lf 112161125400648) (lf 135255903092846) (lf 1324087980348211239)) (node (lf 1468220762355195970) (lf 8855419039062914973748) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16577896691) (lf 882780298319118344) (lf 16577896691) (lf 16577896691)) (node (lf 3309929) (lf 134148204101652) (lf 3309929) (lf 3309929))) (node (node (lf 130854635831471) (lf 1144052856904466556) (lf 130854635831471) (lf 130854635831471)) (node (lf 120410819158163) (lf 1044923633363648520) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298289549712696230074) (lf 9224065668171392303116) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 100066497314832) (lf 9224480004834669281302) (lf 100066497314832) (lf 100066497314832))))) (node (node (node (node (lf 40134926016521) (lf 774708756306296856) (lf 127553684439066) (lf 40134926016521)) (node (lf 16174686381) (lf 94562832187408) (lf 16174686381) (lf 16174686381)) (node (lf 1098997070630109380) (lf 1044923633766301710) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827243729007) (lf 1098955282677383180) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 46732801187861) (lf 981891931754414110) (lf 134148203626534) (lf 46732801187861)) (node (lf 4094124059) (lf 8855274910680699322396) (lf 4094124059) (lf 4094124059)) (node (lf 6241869853) (lf 13288874054) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 78068681326606) (lf 3326231) (lf 3326231))) (node (node (lf 51129237069837) (lf 1144009971319988270) (lf 115461874925636) (lf 51129237069837)) (node (lf 516157) (lf 810742495758942252) (lf 516157) (lf 516157)) (node (lf 62129722466349) (lf 693629111150739464) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293509) (lf 7248052244) (lf 3293509) (lf 3293509))) (node (node (lf 3959808045) (lf 112161125761100) (lf 3959808045) (lf 3959808045)) (node (lf 12249124504285802504204) (lf 1080976068271767624) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 138554908508340) (lf 9127690248) (lf 138554908508340) (lf 138554908508340)) (node (lf 3252619) (lf 891795194289373206) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10403045515) (lf 83570937323544) (lf 108856349179940) (lf 10403045515)) (node (lf 93091568025198314593337380) (lf 7526974227183351070744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415315) (lf 134149076582420) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153061709118554302) (lf 137448349712396) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 118208171548823) (lf 954855490918711336) (lf 16509747238) (lf 118208171548823)) (node (lf 1126004373065261210) (lf 8043555122140730982430) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523603999) (lf 15972810785) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 8560172033800502018062) (lf 3408159) (lf 3408159))) (node (node (lf 52228882915343) (lf 98966986227764) (lf 130855172161606) (lf 52228882915343)) (node (lf 2105533) (lf 94566053642284) (lf 2105533) (lf 2105533)) (node (lf 140203907735787) (lf 82472499068936) (lf 140203907735787) (lf 140203907735787)) (node (lf 3162451) (lf 7248166932) (lf 3162451) (lf 3162451))) (node (node (lf 3288703013) (lf 1080980469741125716) (lf 3288703013) (lf 3288703013)) (node (lf 114363102445710) (lf 9372026969911710318676) (lf 114363102445710) (lf 114363102445710)) (node (lf 66528440393785) (lf 9224470989938833129480) (lf 66528440393785) (lf 66528440393785)) (node (lf 3416479) (lf 7748515298953851863062) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112161730035853) (lf 878304192388087836) (lf 108858899480612) (lf 112161730035853)) (node (lf 34638307581975) (lf 9372080980121890029592) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 1318948) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 891790796242714638) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 918828892922937388) (lf 1098986069003108402) (lf 101715094462601)) (node (lf 12685107373) (lf 7600977379558972555294) (lf 12685107373) (lf 12685107373)) (node (lf 1925315) (lf 1126027460996972648) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 1044913186124136462) (lf 3326247) (lf 3326247))) (node (node (lf 270367) (lf 1144014371850010678) (lf 135254024044626) (lf 270367)) (node (lf 46734412161093) (lf 927837185985019950) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129722695729) (lf 1071931485487136776) (lf 62129722695729) (lf 62129722695729)) (node (lf 3440993) (lf 16375513108) (lf 3440993) (lf 3440993))) (node (node (lf 1433647) (lf 1135026961187029059) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 630578723279699976) (lf 16174948559) (lf 16174948559)) (node (lf 140204713140467) (lf 76969169551372) (lf 140204713140467) (lf 140204713140467)) (node (lf 138549404860483) (lf 137449020801046) (lf 138549404860483) (lf 138549404860483)))) (node (node (node (lf 113261375897743) (lf 1134992876326379548) (lf 1071984262045827108) (lf 113261375897743)) (node (lf 8120639543) (lf 6641602571436743295004) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978075) (lf 141303753916454) (lf 67626206978075) (lf 67626206978075)) (node (lf 3211535) (lf 9076473702282449567758) (lf 3211535) (lf 3211535))) (node (node (lf 10404369013426501148682) (lf 927837191689322542) (lf 16778215474) (lf 10404369013426501148682)) (node (lf 4228309023) (lf 9371783751342576058408) (lf 4228309023) (lf 4228309023)) (node (lf 16108036264) (lf 76974940848136) (lf 16108036264) (lf 16108036264)) (node (lf 3326259) (lf 82470620020756) (lf 3326259) (lf 3326259))) (node (node (lf 1384489) (lf 117658683621448) (lf 9003056058540317540434) (lf 1384489)) (node (lf 14362927298) (lf 7896134305132256542774) (lf 14362927298) (lf 14362927298)) (node (lf 16577880275) (lf 74774038855688) (lf 16577880275) (lf 16577880275)) (node (lf 3244399) (lf 693636808537489430) (lf 3244399) (lf 3244399))) (node (node (lf 130854635823246) (lf 963853888912556048) (lf 130854635823246) (lf 130854635823246)) (node (lf 8929206032956583854226) (lf 76968230133772) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727732084797) (lf 9395535884) (lf 68727732084797) (lf 68727732084797)) (node (lf 112161125400592) (lf 84665751093274) (lf 112161125400592) (lf 112161125400592))))) (node (node (node (node (lf 1245321) (lf 810737553325326360) (lf 135250265948186) (lf 1245321)) (node (lf 168228903354419) (lf 1080958476085461008) (lf 168228903354419) (lf 168228903354419)) (node (lf 134154915848388) (lf 1098956383061966862) (lf 134154915848388) (lf 134154915848388)) (node (lf 69826975227967) (lf 882782500026875916) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 30238650343447) (lf 1134993975838007326) (lf 1044942872669356070) (lf 30238650343447)) (node (lf 34638576115739) (lf 981870486714122268) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389369933) (lf 1044943976006484038) (lf 8389369933) (lf 8389369933)) (node (lf 3473689) (lf 1044913185855160334) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736280076) (lf 98960878886964) (lf 134153572876356) (lf 85837127663781805736280076)) (node (lf 499745) (lf 7896017206044386557996) (lf 499745) (lf 499745)) (node (lf 13429734148749316948012) (lf 882780298318872584) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3227975) (lf 311316) (lf 3227975) (lf 3227975))) (node (node (lf 7181131821) (lf 954876381639639118) (lf 7181131821) (lf 7181131821)) (node (lf 13960323212) (lf 1135026961187029064) (lf 13960323212) (lf 13960323212)) (node (lf 66528440148023) (lf 137448081276936) (lf 66528440148023) (lf 66528440148023)) (node (lf 3408249) (lf 1071939182068547606) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42334217674763) (lf 734173611149213724) (lf 7248166948) (lf 42334217674763)) (node (lf 134153036562613) (lf 7822131139562495524888) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804250415255) (lf 1044917583901630486) (lf 135804250415255) (lf 135804250415255)) (node (lf 1056893) (lf 1071933684510982156) (lf 1056893) (lf 1056893))) (node (node (lf 118209782210711) (lf 1080956277062393896) (lf 1071984262045827110) (lf 118209782210711)) (node (lf 1548349) (lf 6862999530218191224862) (lf 1548349) (lf 1548349)) (node (lf 761937) (lf 17248977012) (lf 761937) (lf 761937)) (node (lf 3522847) (lf 108861181181966) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798350) (lf 100066497462326) (lf 8560235114981610897478) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 9298140892434703007788) (lf 1450145) (lf 1450145)) (node (lf 132507191861423) (lf 9224047651573859532808) (lf 132507191861423) (lf 132507191861423)) (node (lf 3342675) (lf 13153894420) (lf 3342675) (lf 3342675))) (node (node (lf 3020201997) (lf 981902377450422358) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 9372081014206750490710) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950812216) (lf 639588115450806284) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3359103) (lf 108861718052886) (lf 3359103) (lf 3359103)))) (node (node (node (lf 43432789811215) (lf 927831143905607708) (lf 1126008766681628708) (lf 43432789811215)) (node (lf 135802102669463) (lf 6862900449926877265948) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901717) (lf 7248052257) (lf 8120901717) (lf 8120901717)) (node (lf 3326211) (lf 1098956382188765198) (lf 3326211) (lf 3326211))) (node (node (lf 828750302635278472) (lf 981879287706239020) (lf 945864778902454322) (lf 828750302635278472)) (node (lf 12685058205) (lf 981871588239163422) (lf 12685058205) (lf 12685058205)) (node (lf 1597603) (lf 141303753916524) (lf 1597603) (lf 1597603)) (node (lf 3244331) (lf 1071934784022609934) (lf 3244331) (lf 3244331))) (node (node (lf 1319071) (lf 954865386523361338) (lf 134155988795496) (lf 1319071)) (node (lf 1459212463857246274) (lf 8855364992568851546158) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 132507192074449) (lf 74770146443272) (lf 132507192074449) (lf 132507192074449)) (node (lf 3539297) (lf 1071972167417741332) (lf 3539297) (lf 3539297))) (node (node (lf 7449468967) (lf 1135039055815114819) (lf 7449468967) (lf 7449468967)) (node (lf 50033618231379) (lf 74775448141832) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067032763) (lf 1071933684510261260) (lf 139105067032763) (lf 139105067032763)) (node (lf 85766403489808) (lf 9224317875248083648534) (lf 85766403489808) (lf 85766403489808)))) (node (node (node (lf 82208726765350394861289480) (lf 810737553727979550) (lf 134148204101668) (lf 82208726765350394861289480)) (node (lf 3825541145) (lf 9297933718055750565916) (lf 3825541145) (lf 3825541145)) (node (lf 67626072694811) (lf 17247862834) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 8559982882616152113166) (lf 3408145) (lf 3408145))) (node (node (lf 102814874558603) (lf 963865983540813870) (lf 127550597431346) (lf 102814874558603)) (node (lf 8523341855) (lf 9298140890235679752232) (lf 8523341855) (lf 8523341855)) (node (lf 8255283307) (lf 5534662808028219293704) (lf 8255283307) (lf 8255283307)) (node (lf 3522871) (lf 10334978068) (lf 3522871) (lf 3522871))) (node (node (lf 57727112241189) (lf 10939727944) (lf 1126035154961088620) (lf 57727112241189)) (node (lf 40136939708425) (lf 8043708259921224646714) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727597867061) (lf 1125974681821003784) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375473) (lf 9076491721079005593622) (lf 3375473) (lf 3375473))) (node (node (lf 3288719377) (lf 837755296490422288) (lf 3288719377) (lf 3288719377)) (node (lf 51132995625029) (lf 141296640294924) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329366077) (lf 1098955282677268492) (lf 68727329366077) (lf 68727329366077)) (node (lf 117660831105040) (lf 882790193923768346) (lf 117660831105040) (lf 117660831105040)))))))
set_option maxRecDepth 524288 in
private def p37214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0c19e84c701c5487690e811ea5270a0c2df80d525231e9c350c75d0d414a1e05c80e4a4df0bdc1924c758afe49ba621cc8118ea0cf41978c4304c64a1a947c4c30106199c3ac528d98c21d4a341c69d0f461d5a333c6670d0531fe3bf8c618f821ad2618c0d524f604823cac7ad0f292ebe8f2821e9757191422385a896db13cc0c74b498c92191c3228b6d179e145c5a44b6d8c921914289851916852cee32286491756191c5d78b6d0a2a49e459d4b6d98fe3184322928b16da08bc618528b867a0cdc11d5289a4ce05a2943c25116e9336e335868683ab0d043228647175e19245d5833703aa2cec28a8cdaa50b46a426945978c8e131c2c885970ae61062941c035024d08e611c86f90d354a061259208a4ff1c4c1af527d8ec2134a93dc6ab0f6e1a6a3c2c6670f0949e61a08337039949de046800e96f7170c1c68b798f4a1c9e3c38726951702540498a8a8db319ac36c4b758c9213cc322864916f22dec5ba84e5196149d6044800ea4e72d9c38d5271841a0f4c2ae526f859a181a936c2d30946170c303926b8f3e49a63db87b4a4cf1b2438bc7510e2d499633586a28e27134c38992638f561d8266dcbff037e318215bc337065e1b7c15b4c7399b6077c6395261854e479a92fc037021d1cee1f3865780061cec3bc86568cdf1eac337471d8d9e05d236bc6d70e3a0dba92ec2510ec9496e2218372a4b3023492bc037001d495611a816a94ff19142674a7994f20b1c1618a7e94f329e41688a9aa4a71164320827705ea167c928c3250b82493e3328708a49b4874090524b865e0542924c03500a5491e0b081268e83130c3a0840ca48b130c90687bf0ea5490e0b084cea4830d4c225523f95a6122291ec33924770ca40f6410b8ae21382084c10b000a04222b6c6490ad948e62ba85aaa46f1c1c192519b89a6466c0d752358aaa14c2569c3f307ea15e42464abb95a6018402f8aba95a72b4c02e8b5686cf0d3c1b35223a4460c92919c50b09c148c61288f28a45f00d4027522d8aea16a2915c45924392c16335875e8f4318f43208b048ccb19943d0521d89861aac3db87548237487408d47418eaa1edc3a0475b8cd21d6c2615229a0ba109c839472f8eba1cba913c2710b424896192920d24471c143dfc7c10f7d1a463d686908df31edc37c4c6987ba023a633cc6718d20d1237dc2390d5a1e8c37d52218aea138290fc2dd0479037e0b180de8297057c0a5521d8d620c94334870ca4370c0415946e18ef21b82072c16301c948662809064a42f1b4490ac7970cf118a631e84af0c51484e31585b0a4231424270437386a20dca907c63d096618a2906c63d0c51482e3db86aaa413190c2ad9207864a1e143c3870aa40b1e5c3d747458f821d12399c7c10e651dc63d58770a4071b3c0b847638ec6134a053c0a716bb1b4c349c7790d2523b632388ed16b91c863a88720a40300bc0ee81b2a3ff473436646e598b2070465a46618cc21b928fec65b0dc547ee33086d6a3d31b5c1b8871d8cc21c8a328c65106961c741b846778f5a19da3b2d1df02e91b7e19787650a12191c322833723d21b7a8edc25323b6474a8fcc64909e547de39087510da947d62b8858e8cb31bcc32c91f38cae000a8f4c32f0eca14243238645066e12242bc91e8a35b1c743d687388ecb191c3228337065e1d948d686df856617b2326c35f0e261934325c64b0005195636f81670caa1b12365c6610d9547c628291a487cb0d341f246db82d6473436d51ef96ce1cda8dcc029237146ee00191bb02d51a263d58688a3db0d342bf857d044247941f2473d8ea21cf23b3c4d30ece47ae3bc873aa35b46b424446cf89a61b3c3d68762a3d30acc2f451e7869a0f9c11191e58e7a1d4437a51e383ca05d28d6c7650c8e19142bc91ad0bd1478612991c389a6470c11151df8d9e19443778222a3bb044c04d51db82ea47668c886eea3af1bbc8eac6510d9e05ca8e9c253044547463b384d2a39f1bb48e6c7ab0d81472e8e391c309a5472619e8337047616428e3c231044119c63d58670a38b08cc269822123871d9c8d9c7790de5194e3cb8652961f46740d848ed8c92191c4768b0ea35b0cdc19782b2a31b31640bf8cb098a3194c00147658c8e191426a8c510eca17aa5b3c7ab0e252c4632284410b51245e019807491db192432385170a322d9a3b2c489065e0d040f784fb09aa19146278cbb0062077c3b288ed0b5216ac22082472316243e0ba88ffa35a1b3a476c645067a0cbc66184d32316245c48788ed0b3609ac22188fe8ecb1d9432a86df23660a9463e4b0f9622144c5874c51865e0d040f784fb09aa19141498c510b56313c65d8cc303be463436f86550eca134c476c64511da245c2ce890ea38313ec32ec4d30ed2196e32e865b000546fe0b491bd800646ee36087ab0c9546e6089804aa36f136426b91b58066003a8d9c031036546c61b891af8e3a46b6328864f8c9e000a628d19f18a146ae269837123531d8c8d3c7ad0e39314627d8c50a34b134c8cd81b2a32f1e5c36f4c51848e0a4c8cb8c51006246540d95197848e0a4c8cb8c4ea34719548d0c76509a5467e0ef8cbaa33b134c8cdc6df23331e5c3b2519783be46348cac17523271b748c8c7ad0d9d463e01881df0a0a06ca8c6c03103be06ca8c5c34b19350f861a683e0a3130f3c10584e90ab5) (ReplayFast.packedGroup 6 0x191431946118c8e1842306c6470c19182e323860a86cb0d3c1b24b0382c62c0a582c2230dc206c2387c32509862c14387476189a62ecc3b047058e0a0c9261cc3250e221c3a379c22303661b8637086f29863050c0394c2d87660dca5cdc03300a51dde01b8b9a83ef134c8cc877683e307c419581f6984b07941d386528a6b140c29a4c0986961b5a373c7c10dcd2d8e8d386c296b32d6460a49ef8c8e19144f7436da35e0db25b0c6450b5616a41238421173119ee3a8867a8ca700b43294b5b8b66168a3a4c7350f0e1d225a5cb4b0c8a2d8c2ce8b608f331de43cc4b5997e232ea578d19d24012bb65ac8b5b15e213945764bff86960dc48d386dc97e30e9c64d4bd186960db2360c16b09a6498c3604b018c8a02c45e484e716012f3e246808d090d2f36324864701622f0c2e48b848e3f0d2c1b88531178a1c7a5ccc34b17312f163cb877697671eac36081668f5f468c3d74b598c922d625d8cbb316c214a45d84bbf8832163a5dec34d0e392d6e27384e916b52d665b28aef09d62d625dbc0890286031a5d1c34b23612e7636781728a6b185c29a4b9b828601e23bac7ad0ee92e668f48174972f339c667869b19211dae3b584d296af173c2e580b2967f2cac2e48b3e945b14bc29580b0944b2894516806914152cbe26991a906d928ae5ab8b9d0a522e6a394cb99165e14545cb4679957628aa329c12f00da000c32986788d4703541c587290d452e5600a8205008219b25c8c58909c12e2e1718b4296f7190c10584e90ab904ae26482df02552dce173861096e30f541db455b8c86156a5b4c163016e054a5a4c2010ab1183e2c6860e968705840954b1185a61812581c0b905122a7257bc157078201a4573c4c3251a0502572c159058a03c408e4ae388b602840684ad182ba010c2508120955f08c411a8f2e95530a0c233868389861a0c0684a9d88d6038a4f7c5750bd11b5e36b817286c70e7c1b140b38c8e19145e880b1174613948fc80b319a631743238645067a0cdc4f74a578aee2c42343c6870e531c44394469d8126127434e49ef985a091411a8b728d0b1e242cbc75d0d090d0e10683d30105049e2b785a8816747e4323864517a227b44f780b10686131c19e83370b2e049c09580350166039c52b8ba309ca30b45f880cb24ea3102059c3370686165c0958127006a15ec323864517a227b44f780b10c76131c19e8011001e0234059808915ce038c54e8a570ade0a0c2c7841906aa2b422cbc6450c8e165c9458b728b2f191c3228aaf0af62f44058863b0686131c19e822504fa165c1aa8aa914ae039c0088ad197460f3c272846316f52aa6323864517a202c40488aa918592aae01a9276955313945d14a9d8c8e19145e884c7067a0cbc2268267177e2dd42cf80a518912a2e22180c294e7056c141846701a24a442e14a558f761ac63ae86b08d7f15bc27041d583aa2aa454e80f514e507560ea8ad101da2e2a335c66b0d7d28be273828113cb481c2ae46df816219145ca84e715ed075607880eb15c502c6324864506860cdc05881d502562aaa0eac0b109961b7c1cf81d48e13056438447b588be056414180930e13035493d811c8e0f0b4c251860324d616fa36fc0b106820cdc36f870717fd1b7e05886490c8a0d0419b80470dbd1c1e0e88b488dbf07445a146ab806e49d234ec15b18611a6e32384130cc715cc2c742b7811209ae01a800e81f30c940698709017b1e8c34e40bb8e120c92059c343066e03e409340b18c9219144f189e5179a02cc517800f011202c457280bb017a2dd45de85af0b3e314c63b8c850dbe0adc67582a9172102c632386450c922f3c19b80b313ca278c517800f01120d0c0938aab05a602c452a826b0af602745e6828308ce056c31d8341067a0cbc35586630d361c1c3cf80d30b8616fc00884e30b3206541328b0316ea061493746ab8c8e19143248bcf066e02cc4f289e3145e003c0448343024e2aac16984a301622954135857b0116056c01d863b0d561ed408f860301da17142458bc4945f1924322834306820cbc0198035181207b49258b6915ca0174517426b8c8e19143248bcf179a131c1a1833d066e022c044823f0836049c5b88bb7151615fc61c40b38c8a19243238bcf179a4a2c5b8857f188602c461e86450c92295494586470b22192432284c7067a0cbc2b7857304d611340594c098c8e19143248bcf066e0cbc019803518121b7c15c848d184a2e442e58bc48dff0ecc2a746b5a49e0c92354c6490c8a132c1db854e8cdb056c06a80870cd31a743d1868081672ef40518b7481634a54334809d0c9219143238bcf179a18ec0579297016602c4045808915ca2aac5de8b750b5e11642cf827705ee314c6678c8501da03ac8f68b910b7e0adc3d4825d0cd61bfa334d295013a00ec324864513c627941a18337065e003c01980352506492c5558ae525324a745ba80b9177a12c494d86470c8a19245e782d30946056431d8337065e047c35486b10cda19a435a87bb027a180c17885c505722e4294ec6470c8a19245e782d30946056431d82f7253a047c35486b10cda19a435a87bb027a180c25585c5091a2f1294ec6450c920cdc197929b81d60acc5c846fd8f821bf294cc6450c92191c5e78bcd067a0cdc2bd857f047e2dc294bc343066e4a540448126a5070d0c19b9282a52b)) (q (ReplayFast.packedGroup 6 0xfa424352bfa57e088299ac17f02ce47fe8ff817096030d346548aff8d3632fa57ac34d1952330c34d8af38b6632fa36fcaf30dbe2d5c5804af38c92191c5798b570b8e2e3c5c984e715e92bce3238bcd266a139c57f85c915e54cd63238bc70b922e1a5d0c337065e0ad25cfc6470c8a2df45d085c9173d4cce8d68370a6630df4597532f8a0a3152996c37d0a0e2cba995c19b0d92059a994c1e502e14c9e016865aa64b10041f047138e260d72991c8bd119214a44525321922a149c483531f83be05c232ac65503612ec66248685068528b651686490c8a2ec298ec1df02e94c6e2e387068a4b149426952bfa3ca0f928eac167233747543614cd991fe05ca650c1df23352dae3c287c496cb11c414985ea945b28b4324864516ca149c5b54c939962326c1be8c8898c73284649837d19b1317639a87c498ab00ac0d74761837e1d8230ec37d0c392bb69398bd08c3b2f4495f871a8c0f315462e8c6303be2bb22ddc20d07a60b4c25181590f761e2430286070ab215742dd861d06494c662a38638a62f05743aa87530cce02f4042832101a94c56236846b247d4c4e1878150a62310541b3530f8af2121404683f6a32b46548c7530d86124c2e1448264a5470a949515309a4d248da983c06101094c161298172a6070c14159530184b605ca97fc42107f60fd297ec42125f7121404692c0a5f3096c73552f786660ce411f52f585aa0aca979c25504452aae1a98aaaa4b30d4c92c52f18802161a977c253043d4bb61ec856ca5d7112406152e988023c9a973c46d01c54b9610b8568a5c71e6436952b188524ac2970c42506dd4b7e1eb8374a447488c3134049838a012296ec3e325b710841bb52d988420dc296bc6610ef94b562218376a5a70f541b052d18af20fd421a84cea59f46f40b352c9a5920142933d26702cd09b64a3826984da0ca413452cd854a474a965c17724054b2617181cca58f10841b752c588260d9a698c2531a614b0e8e692aea58315e41fc52bf96ce0d6a95ec3d70ad14aee0bb92ba8aaf14242ab52bb8aaa13c295cd243020d4ade10781cc8cf719ec37152b584aa4a32959c3fb07c94ac612d80ac8ceb19d438c45ed85061c3a2f5c5ed09aa17aa957c17d02cd4ab60f181aea557078c8cd52a987aa0d92953c25b02e94a9634880aca547094c37952a18d7a0c9294fc6650f854a760ee8174a5371cd43aa5299a50a0dba94bc36708d2133a94ac701246d4a4e1a784e0a51b08c410f528b839a239a941c26524f70a24061527787f60d9a93ac17d240549c62d184eb02e547be8f78366a4df07740d7526d838205aa931c37d06dd493e170861295a72b4c26951ada35a0f8a926c65b24971bd410f5227828601c28f7c3fb07c546c615791b0a3db15c428485f10bde18bc3048344a3d3087c04a83e2a39f08cc10f51b185620d128d7c2e7168546a63cf92690c05468e3ab86eca33b0dfc1b7519988021014786504da09a100c78c51898306059a797c17702cd339e172861299a708bc5ca4ccf880a08cc5d7cbaf07c532161d2837498eb100c5544b95843e2d668e7816a960b0a945824b49806a0d3c0074557869e042a0ddc5570376147a57bc2fb15ed2c463ad87c695c70d340014ad38e7a0f8a554c3e323de0d7a539c351056d28be1a6865c8f8308740b547b785f2489a351c4650d451ed61058a2e8f5b0564926411b82b2046a3d5c3d117290d8e1a783628e0f18fc38347a382b62aa23cbc63f24d91e3e32092928f1b0d4c56947878a462d6234ec4610d391de624e87b48ee7190c5a4476d8c8229ca3aec15b15c51d4631f8b108e23190463a4703850e098a1afc34906bd170e32085c28b8319042e045bd8c8216f208fc159023d04760ac811c8243056409046258c7a1892313c63d0c4d188631e86208c4718f4311407f82ba01fa040c15d01010d661a4835886bb0d241ae435b86920d6a2dfc6410b7d180631f860086df0d2c1b7408782ba021a041c15d01051576321855c81ab056c06a40d182b60342069c15b01a5180e31f86028c0f18fc30346058c7e18122acc6430ab11bae38886ea8d671c4435946bd8eba1af2001c70300051bde38186f68d2f1c0c34b468f8e061a3a33ac7030ce91a9e3a886a68d2b1d4434a468d8ea21a32339c7510ce51cd63c387348e5b1e1c39647478f461d1a3a1c7a30e851c963d187248e9b1edc3a647018f6e1c023a5c7c10e951da63bc878e8d4b1de4352468b8ef21a2a3afc7970ee51d663d6876c8eaf1eac3c644d38ed2134a261c75f09851d563ac84c28ea71d5c261470d8eaa130a385c75309850c9638683248cbf1c2c19240038cbe000a63bc6490c8a15221f1c34d07c50f9e1a683e698a70d3c8da413b82ae04ea09ec157027904fe0ab813e810b0574042437186960dc20a0c15702812dee1e78b7a8c1f191c3074b738c8e2dca54ec16315390d0e0ae834295cb125c5724c498c8649c2621c28b243d04960b0812482530584094415382be054a0a7c15f029d15ae324856a8ad319242b445678c92159a2b2c6490ac90fd61a983f487e70d4c1f94c418c8646221b0c34f06c10dde1a8837686eb0d441ba43f786a60fda1fcc35307f1039e0b180e681c3058c07040e382c6038a309c6470c2518e63228638829b057c0a6415182be054231bc6450c6d18d632286348c67) (q (ReplayFast.packedGroup 6 0x1d8c8d3875909da32ec63b8509198e02c465f85f50b66073462c81c1168902c607f8c9b09de330c65a850123161d8c8d391910eb20e041d2851b09da32ec32486450a9e02c463b8509198e075c26987172342465c323858f07f6147c05985130a2a0d640d68c8905262d5c34d8487173d147e0eb8cc3193631b40ba85a106dd13b665a80ff0aaa02c605884ed0b360dba28dccb50c92191426a85490ec632ec3ac855509da02c42d98617197e15c466344ef87020e9464d8cb50a02462c07f86490c8a0cdc19784ef0a3613542ba85770a921d8c66382b5090e32ec3ac92bb0dbd146e32292c70b5113be65a850123164a121c0c0ff196a140464d918b165d06ee15391c281ff192432280ff23160e040dd85090a96075c65a8c9b18da14041c18be9098f4b2c01041bb81fe0d0419781bb09960ed465d81ef145903fe07f8cc709de192432285090a960ddc2108c770766075c2638cb50a0232a460a834d005e146a277ccbb098e32a41a68c85196a13bc8d08bc5246a077c63644ef89fa32ea263ccb50a02131c65a81bb0a3e32ec3248555190a276c8d08763178a1d643ca8377246a13bc21085a302da31b228fca571985146e32386450ed6474433091eb03662d941f344c78c92191428484c70a910f861a683491952322452b8af4837706ec1ba80ff09ca138c1a0833d031e13ac3248337039a2bac1f081bb065e131c0f78aef0c0e070463944c78c9219141a0832f076614240f6854a87c30d0419e8337065e338c0e08c668377191c0dd83810aea472427184c707c2324c1f6c41b06cd0f8632281bb070215d42d5864707c211c42f5833707da4c3c90d43ed837619141c085750b520fac26583810c8a191c1f08471037615d42f38509076a1394271864906820cbc65d851b073e46dc60a81f30f0e078c5af438181fe331a0ddd18b09ca02c407f84e30376338c6318ceb0a020d9c2d9859b07f6474467491eb0d360f8c66841bba3160f8423884e50162191c32285eb052606ec2b883ed0a02330c2d9859d238632020ddc64707c211c432285e71936142466184fb070213942dc83e12316118c271927d0ee206ec28dc365192506ee05884a90c760e3c65a8bd31976146c0dd851f0c3e1254168870e87e31e743df862487c30f8465a43ed8ae215d466e85b319bd0f8627280ff0c92191c28083e113be474493e91eb0ee2146c66384e3071e0d9432486471786324c6448357176a0ddc21083e907da32a21f0c50109d60f841c7851906ca32241a4876b0d96059c62c43e181fe331c27284cb07e20e6c1b383fb07c232fc580869b23a24ce465443e187f619142bd85b30afe330c2ba85a908421514654834d0ece0f822a2c649067a0cdc1f4823f16dd0fc607f8cc709ca138c3248647132a2e9c8e8836523d6324c644837708420fb4654857914ae0fa42c788ec87db191c1f0932507f647d465f40ff8c92191c26585c50dca02c465a84ff0a8a171c2fa80ff07e217e41cd8ba7090e0fb43318cbe87db1924265839b132a49f45b38ba7090e02c432283fb07da4cdc2d48ba50b360d7c64845f986ce17e465f8b0123a247ac1fd83550d3617ec21083e1195117ee05886490c8a2eec2cd812707ca2e5a2fcc5c515fe121a1f8c64909962f044ec8ba9179e12341cf8b49073503fe2a286e5016217242e2864901fe2e845c640ff8a8a1b9405885c70b8a0cdc19780ff01d2123415c8bcc81ff32d427186e5071e15141b280b101fe186466185f50c8e131c6498cbf14ae15bc5df40ff996a0e3c2a28365189e2f4c23183c90bf218ec38680ff241617143728cb5016215142e385f90bf60fc424385f509c6191c6498cbf0ae6163c99b837687e30e3c3248aa306ca047c1c98c8881ff32d42a285f908c618ec1e4870b18c21d6c2fa86e50162171c2e485c50c92131c35480ff090e2f3407d8cc315ba186c2cd813d1776027422640ff8a8a1b9405885c70c920d4c04683f101fe04044e8800e87e30e3c65a85450bea1b9405885c70b9217143248647179a0d94661859b17060fc499b858f17020d5c64746a98f4e1f1c05885c50c9216642df831904fa483429186a9090e04041a9857712ce48ca354c649067a0cdc11d8b6e8a8b1b942e286490c8e0cdc1978545090e2f0c5ab86a8955b056416780472439278609e866b0985151632386490dca2f2c4f089dd09c62ab42a284e10ae623b65798cc28a8b135432386490dca171419b832f0a8a1aa615a8b8e8a8b191c32486e513c2277427085c50a1632d44ef84ff16ae49f45e18771091a146c28e86a9036a0e3c1ba8545032e23b2354c6490c8e277492c8341065e07b43544aad8c8e19242e2864514ae15dc2d48ba1171e2d5c5e1933706ce324a372c4e50b8a138c32384cb066e0cbc3728c9319120e6c1bb8aad175a0d5c5dc9337178e2d5c15a8b92955b32d428a851324f22ce2372ccb509fe2f4c27283cf0b8a191431d84cb0dca14542fc85fb0bea144c9598b01197e2d1c59d869b23a20d9c1cf8ca9090e47ac1fd803b009a2f24556847f08f2047c1f1920b08ae1c32372ccb509fe139432389e924fa1dc41b2838f0dca1482959ccb509fe171c2fa8b01197e1a6c65491d123d64acc1b3534184a62e6299fc17f02e14cf6071801ea3fb063c0104c55a3fa315299dc23502d14ce68f583e4a66f) (ReplayFast.packedGroup 6 0x499461c813502620a8e1a1811301a10a6e0af815505360a8c52180eb15be2b84507919915b9467e0aa816102c62a545538aa5140628e4551829b0546466631f828308ce08341e98c3921c31ea43c585bf0bea15623ccc5c5065a1d9c31a85990c6e0cd430884e305561e625bec0eb09462b82521c15f02c2058c52180eb14712cfe320828308ce17e42e047998a46057c0aa816102c62b245148b89152a29445c3863f09460a0c23385c10f4a1e9c3c28bc7170a14ec5bf84b5078e1d6a3b3c3350b8a18440af815502c213340b181d50c7a1e648708ac914522e2454a8a51096e128c8cc8205041a07fc59f8b850ece4b9429f8b8716fa2dfc233801507a2017c3aa93170cce044c040519982c22a5419a85c50c222e2425182d302be2b2425b82ff02c62944514863d02aa46645be83d108ca1c3a8ccc16314a20a0c5c3518d867e0cb40f7518b8cce197a3ccc15f02c2173c2e48798a1c3057c0b085c70f0f1e1c56750d5866a0cfc0e6504d83be4a8a675d1992099059e0df816699d300bc9374ce382b6055c21380a899bf0d2c1be929898e30a345f6c46d01cd2f766388bed02fe2f72638c17d030631c266ec1e30a0a14c2632cc8304623192668c0fd0251331e31a8b010c71330e05f814e997f115c25684c2997701345a14cb5805a000a20ac415057932c60e08bf0995300c400146db8db606c264dd255046a134c287c50f0b0d324e16e823a86b30d640d94c9196d211ac05b832901c5323e1eb856a8d1747cc34591b3013603c41104c89839e235a642c50509a532061ea857925822d2c1fb4c7d881e0d9a63bc68b0d8d31ce1a4927e98db2fa419a833f004a05840e6804e98cf07bc03846518ca21ce2631c1c902cd186e19d815f065a058c060861b018531663158548947b057c0b18a3d01462b62627c42704a2333a61ec17709f130560178c1097e32d641104b53811a1a6c5a94a8b82be058c0458a8a97d300ac5fd4be1817a02ea5e9c4b705fe04fa5e7c2d30c052f3632c822296cf2d9c8e6835d012a05a25e5c3a500e528361c2837d17c127de1a4865a89ab0d241bf84d483a7283404f89f6839f073c19981d2979300241088074978f08341e9855a9787136c2c7859305c20a2c15d4bc1861e14f431c46698506119c069866901092ef602e82fb02812eee14185be97730d248874bb588d20dda5d6c30d0b4e18e2307c2e10c1d2eae21383e297533aa487883a721b92e9e1898150974b15fc7d74ba18bca18d25cfc31126312e5e2f585f10ae2184a5c9c5490aa2084c2b64b8fa1c20dfc86a4b8d888e03125c1c3d507712e061bf835a96eb2d0c0844b6f88063c2a5b2c2d90202491a5b0c30b017e054a5afc21505ae0aea5abc73f07c52d56017800296a70ad40824a5382fa05c496186cc9483057c0b18a5313ee017c520476f87ae14fc109856a89e30df42788bd10e421dba5a6c0ad06e21a5c3914b4b88d20af20ddc50703752d2631585a8968f032412380c4968b0c14081814e967700cc5cd8b3980a22cbe1719246956f145455b444d88d20fa42264b018a12042a57fc08b088a15dc1fa4af585da09c491b4af38946011c28c811f14aa1812577c0b501c52bae13e857f0b7d2ade103855895670c342d386348a7314e42b44a578ad228b6308850913df042c3094995888e0dca2c5c58b05c213842848610816302c48f6490981624a5a478c0b1257123b605892d0899f02c48d843458162490a15ec0b1099d0aee058834484870aec19382bc8483090c19882408f5f036400f47998c322b823c3c0ed15351dc6013865a8ecf2d4c5aa85c716a1174e3d785d28eb31bdc11046ffa5120d72372c3490cb91b7e46288bd0a2a228a36bc2ff0c4d1aa611985b88d37023424281068d0f296455b80f1156519ee1f484888cc7047c324c3430cce1aba323c28308ce1704322c55b0c771e143d2461f8ab61a14042454f8382059a26ac42d04b61b5a265c251043d0f869238050868319840d84337a37a4aba197c5b30aaa276a058c0b106820cbc0f784cb01620cdc1d98373084231dc27d81d718da1354661854f24b630f412d81750da646443cc876323f2168c1f08cb08a9f132c0588337076631dc27d81d718da1924654834d240605dc27a918c89ab132c0588337076631dc26a84fb03ae31b43228a570b5632a41238bbc83ef00dc61840b18c9207dc058433d86921daa0fbc33703ee31b48cf86490c8a1bfa0fbc64903ee02c605884f3196107de65a850106ea153c65d833d074a32d43248555246a24240fb454f866e1924322854f0766132e058833da3f232c219bcc6d196a0d0419b832f182a07b428081dd067a331c15a8c7d054e23c4578433d8c7631f46368c1503ba0d0419781ed09960cf426a850919760ee430f826504c62eac64d8bf116c118ee63e8c15005e31b40ee8cb50a020d0419781ed0c921914265833d0a9632ec1dc861f048e0994379829313dd187e322861f2472330a30fc64904a62d2c5ba85271699186e22382648c332e240758aa68c0f110c1fc45fb8d0e0e2a2fcc6650ea514763af851c8a6b07dc29a45b9a3a215168d9821e8a3f499c1ae451b805e01aa277c12d03ae01e2276c6cf23c50e061a5865c86b319ec03640ff802a19b2059c5ff0e1d02c68c58cb50a02326c1c083a509de330c3238341066e)))) (q (q (ReplayFast.packedGroup 6 0x281c0b08a5f065a138c08a86390b3217043d3823f1585045627180b302be02ec51a8a9908ce0a0c0b08a5f092e220c443829b022e1e1c16981330af615fc08a8abe8273133419f853b0ad104d60af80b31106221c14d8161066a18f431f8bd503aa2b3c2e5861282631e64561411586760cd412240b381762a640b080bb01da02cc54b84f3026232b2079c3350a122e5a059c15f02c202cc0ea863d022a02ec076885710a612ac51a829b099a0cfc2b4856d0a46138c08b86270f0e17ac3e187c70f9212546708665153205844ff81550506119c2e1875b0bfe0f1c61c8a9103fe14fc54040b3822a058405d80ed13fe215c42984ab0536057c0aa84cd067e03cc54b8569058a14ec29b811715022a4403b81390f0e07fc02e83c71832308c31f862b1602308460e8a990b6a16dc05940f3822a02ec09a816f1532148c0b080ed13fe2a0402e83d3041a190c42a80f3095628d40aa846705421d6c38586e90f1231840f3855b177a139c04f8cd88543058419a849515360a84308416f817603b40b0832d02dd04d605d80ed02c20cb409a816f8c7218dc2cc8a9902de125454d82a18bb204e20b7c0bb146a119c141816101da27fc1e9820d0c8604542558155066a0cfc387875b0f4e16fc2bd8613039a29e209ac0ed095628d4291854302722a6423381348273058442b8853066a12542488a9b15262e44309413582c227fc1e9820d0c8605543ad87890ab604c62728a8e822b058405d80ed13fe21540798a350536057c18d82ff026a04c417d82f703aa2a0454682c5152e2a641e986690026196c36a816f231a31e431585388177057c0b080bb159204545c2813905fe0bec0ea82c516a104e60b080bb152a057c564896512c6133419f8115170a15a408b861905a6128c291816314a22e1c2338283054228a414d81550272075425b86270f8e1f243ad8c39078e07fc5bf853f16a104e6266833f0ad228a40af8ac902aa0b1429d8b5116fe07fc25a83c70e1d04de25b86d6826746a42e14117866a28b208ac163017629445c3846705060a840b08a951452057c5648155066a0cfc09b86190c22184c08b8115059e0734595411792c625940af8ac902c20bfc2e581d4822b04cc1e9820d0e1e0c9408a81170b2e1a841a1812f01a104ce1068132826f0834233828305a61d9c099c139026e04cc19285970d420a8a3b3c2d309460f4c106846705061c3c26181350262336c1a181130f450a8605d896312ca057c564829b02c20cd431e863f17aa075430c85d913dd08fe350859708ca1e6205dc15f148608fc07580bb08ca2b5205dc15f047e03ac52180bb05062b7a05dc2a1017514e619d832d04c90b16266833f0a7a15a205dc23f01d61d9c0af8a0f053605540b08335099a0cfc05d81ff041a2af456e85390ad2148c29f853d15aa2b6c0ea8b9707a212cc308862716fa2c4205dc23f01d6057c5218a0f02aa1d9c16280bb017a0c942cb879915a921be28a81cd0d0d1e6600a83d101aa044c043476782be190456f45f7802608245f080d4847f0cd40b0823f154e184c0af8a6b05e2290c266833f154a0a0c23387670ada2a8c2fb82c321aa29f22fbc1611406083423382830c8215ec0aa8c390f5217dc2e1476782c22a9432083350c22184c2bd815f14d60bc4501886f10d60554266833f09c62c042e185690f522a8c1068c390586073453e45cb865a176435f8cc6847f057c0b08a6b05e2280c52184cd0be60b1c552828308ce172c2f5876709c608fc10281ff041a29f45438aa30a7a4b9211fc467050618fc0b0833b02aa0cd461c87a90b8615ec2bf823f15111d9e2f9828308ce172c2f5863f02c2280c0aa84cd067e0cb42b68aa3041a0f4c61c87a90ece170490485990a4618e23b3c161067e13342b68aa30bef139454f45cb8c7e0584501815f14d60a6c0aa84cd067e0cb467085cb0c6a075425b85f709c615b4551820d0aaa488a2fbc15f02c229ac25b863f140605542fb8aa3041a0f4c61c870f0f5217f42e145f782be058453584b70c7e280c0aa84cd067e15a429186270f861f1c3e486651872170c0ff85fd150e1d6c29f83c71541172e31f816114060a6c0af8155099a16642e584e30b821e743d487bf187208140ff820d14fa2a1c55192e50a7a148c31181d48b97166414d8ce10c7e05845018155099a0cfc2b68cd7154608342738515187229d453e87a90b7e2bac2bd8c43151111f60b1801e88ef1d4c3a3843085371d9c19a85c50c22057c0b0829b08ee03d407885cb14e111de2e2832d0c6a166431b816115321e6423b8a3b01da27fc1e983c7152e14ec5484477946a119c14183350b8a18443c3863f08fa11dc0aa8161099a0cfc59f875b09c61e9c2b685bf0bee1c3c56680ed13fe083454b4acd82be281c1068aca8f330cd42e286110f0e28d419686370a4618d42cc8ae10f312a660af8161159a03b454c478782be05843c34ae182c228ec07682fb13fe2a041e9853d152d28ee0af8a0707a60f1c565853b158928d60af816102c628d40768a3a8f330c6c18c831d08fa11dc0af815502c2133419f8467167e1d6c27187a70f1215b42df85f50ab22b2c0768a968537171419687670c6e148c31a8599066a18440af8155099a0cfc0b187990ada467c14d8ac914522e245288b87170a18fc169828308ce08341e990e119b6) (ReplayFast.packedGroup 6 0x2ab61528220954f087c552c0a301312a8e262841e95430c3c2a84a9f8cb2088254dce6b054a399254cc05105c6014a54bc41f07e92a365468e5f045e3ac254ac2d700ad2a4e0b485458a8a1b1a548c3110c6d2a3e5e9866b0f5116163b48584951b08c411a8e549513468c2c34a878c5616aa538c50514e12a0621a837694fb2ce40294a7586fe0d7252eca5d06ed29c62808ede94df05fc12d817325c62d6a536c23125dd29ae21c83f494d32bb41ae4a678a023b3252ec421141d1c5611884ca8a23111c1bb450f84a216e2286ca670a1a0d7c38c87150d961da4287816a8a1b1444286816b14ba161a533c34923a21dac63987690d96161c28c816a94c322143b54a5f884e337a52ec7690d8d296e1538cb094af00c41528a518cb2471a521c16d03751bfe0bf837d0dfd28ee12385ac946b0dfc0be86fe94630aa423f92be945b141c32e4a29842607b2098c15b0261283e1a68ad28f6f18f43db40f982b603e20f9c15d03e502ee0ad80ba81e705740794359805e0d62503c4a1155923c601a88f08d47056c35147b58c821ed223dc2ed08f50a5e0ae82969407056c59f49ff806241324f7c3c3197d27961608af4809300ac02440b1816602c23d5c4650f551e8e32087a28f1f056c3c745b5841a16d21c6c201071922161a5800290df1424910485785a22bca14dc467053504d61e981348327128c5e7419183260ce40c848438a1231623ccc4671775181e04586068f0f0a2457747678aea484a3a8c57516911c0e25187508dfb0c2438146e98616330a36bc2e31975188618986348c330c4c0a945ff86962ee22fbc307174117b697084252359172e1c2835c8b770a3c071424585aa09122dbc32b0672098a2dac3d301061a1409a458b885a0dba2acc46309ca170229cc2e10c19149610781ec897708042ad447b858209c432f438d8a56156a162c21105470c240f642a186720ccc11d425d81a6097437e869885370a0c2e042978586081461c423f817a034a07cc467050603e20f9c20d07a627920eac505194105be8d0919719d104e62bb844107f104d610685588263119c2f641178c2e169208ac34f0735042600a8b2881e709fc2fb40ef884a4d02059c15f02c204240598c4c81770a0c23392508167057c0aa8161066a058c14d80bb016603d40788a3113f603bc536864307a604d409c8523022e075407982f30c22189c53887bf092a045438541178272148c09a8161017602cc07a815f01e227ec0778a6d07a6190c421883f02aa0cd40988117178e1e243ad8495092229c453386110c2617645c84117817602cc07a80f102c2057c0778a6d02c2057c08b8a6e827304e40b080bb016603d40af80f1066a184c53882c7092a04d44fd80ef14da0f4c321829b02aa0cfc098870d24d221bc3024139826a058405d80b301ea057c07889fb01de29b41e9864302c628c414d81550af604e45388495058e180c3dd81150eb504e609a8161017602cc07a815f01e227ec0778a6d07a60834321884302c628c441f8155066a18442b881390b1a29bc53384e10506119c24885d90eb607541798297064904e619a813502c202ec05980f502be03c44fd80ef14da0834321816314620a6c0aa84cd067e0cb452e82c104f604e40ea82f3064a30e42cb87c90c4e14a452d81f300b20d0c01d839f03a2298c0228686827305840af8a5d066a18444fd83d31086058c518883f02aa0cb431c85d90b322e445338a6f092202546178b3f0aaa30ca09ac0bb016603d40b0815f01e20cb425284a908f6129c53481d514ca05bc0b080bb016603c407a815f108620fc19a8135058e0b045388a5d0b16184a09ac0b3017603d4078815f02c212a40ea84a714ca151c52d82ef0a46058c5188a6f050627ec0778a6d07a608340aa9209022f139453040ef817602cc07880f502be0584266833f0ad203bc25484a703aa14ec53240ef817602cc07a80f1026203bc0af8161108620fc266833f0ad215b408b8a71058e125431f84e313f6058c518829b02aa1d6c3a987bb0e4a180c5308015071a0d54537857b02be0584264857d083e299a098c15f02c60584518811588ca2982077c0b302be02ec07a80f102c227ec1e88a60816702ec14d815f02aa058419a84cd067e28d4059888714be281c441813515320a0c07784bb07a60f1c5658ac50ad204e429f8a570a46075455c878705fa07fc169922281df02ec51a8a9908ce0a0c09a815f02c202cc52f8497140e0a6c0aa84cd067e04540ea84a90eb6130c3e38cdb24ca03bc2b485230c4e0c6c09840ef817628d454c846702aa057c0b080b314be125c09a811503aa12a43ad87890f761f1c0778a07110a0a6c19a8acb0cb60a8411f852301e6189c3108611062e16cc3018786854314945e3423f82be02cc50380bb146a058452f8a9908ce04d424b8155022a07542548acb0eb603bc442829b066a08fc30891c1172d08fe0af816103aa1e1c2f585bb0aaa339208ac135017628d454c846702be05840598a5f092e055408a84c324ca336c1418a07047e0b1455c81ff026108fe0af80b3026a02ec51a8a9908ce058452f849702aa0454261926519b60a0c5038acd0261045605d8a9902be02cc2538ac502722b2c08a815f15861394656416f8c7213341da844119490456059815f0176129c5628139159a28d454c84670506)) (q (ReplayFast.packedGroup 6 0x29762828a5c8c9b00ac32653ab854a4eaa4ffc50513fd478e12991e2a75b23fc8f153ab84a64a5a5ddc4fd17754ea62828f54a74f3f3c0449018a74b032c05553a39ff202247cc53a1891202ca9c9d393273f13f48a9539d854e2a7a9cdc56f26d54e4e006800b272613ec270857509fa45aa9ccc251272f08bc10f86f726994e560158dc6a72729749c653918a0e45628b5c50722d54aee20091c70dee4aea9c7c1e303654e2e128938aa71b13f47a9538b854e4a129c4c74508654e1e117934d19d31b2c37b816b19d20882518c22f080628c2578c50715e11d663ac934ca70b077c8d24af1854e2bc29b0c6f7054e0882952cfd70a063f4290ec17719753d7e35a85be97132e240b444fd8a024d4427e4ad583be070401881ae94b7078c75344fd89fa0f7456a92388f8309549b0450f84a2095485e44fd9ebe43ac7af93850f824a941a4822f14b6487427e850f216115162a28cba94b71f049c292a51ebe0034005822f0382296c669915904aa21bc8ab4f5f9ebe1f029c2d25d15ab1f04952834915a94e0e3658c208f831f0479853819ec6022c77e537b805a04bc9bd91f2a6b73d5c2b88f5a8f834d6c3e083491e3e331c28091e10ed619748fd81a3254d1f063e08f59254a002c00684e10ade15d47ad8f5726ff08c452d47c19e3e13ec952834903821f041ba816f1eaa0ecc72c47c183be46843b1927d232e46448e681ad0f8205d2352c02d025e1a948f9535ba6b64a929bec58f05c208ea9bdc69301594de61538d5ca6ef3f44044901aa6e73f340449016a6cb10a456792f2a54b3c4495293650692419c1ba83b326e63a329bac56f0b254a969528f10a6e72d549a6537182824dbe33587c8a6db003400590f510de43c2952d2a526c94dae20c8592a6cb14049b2536987660dd29b3c76304b6464498e4ffd854e3ff29b2d35123f149e62d692790b514d8e183863895eb13ec57a53619efe09447fd5195854a09440ef9194a6bf0944487535d888e1104047535b86922b229acc08920214d5e119905a95c7111c61645cb8806172c5718718a6ab05fc971419fa69a1bdc11086cb02d6067c52e53538622151c31b535186922bd27afc50114b93be67af808b1df14d3e1498222a69b100c95d534b84a249329a4c25b1e754d1e01882a5179b09445e6465383ba194a9a2c50522c94ce609782a526714d0e28286e4a673078c2828358a64f17045bccb79071548d627e9234a64b07040d752ab8a024aaa91bc1b5246d4c660658098a35b05dc8d652e588820dca93fc50124fd4b8e47f9328a5bb0ebc15e52d986560732367c6cf25394b4624485ee8a67185429945358a0614d2025c1c900520e4c089804b06bd4aae0e092aaa59f18dc2d552cb86921932963c2a704451a9635280f680db0e940364aa798ea0d7c38c868f0dee2a9a8c7c2a5231d4b0e0f6854ca5771cfc96e52b98e7a4b72959cc99140d4a9627e8a5d88062972951c25123c54a661528ce4a52f07743b2528583be1d9293fc1c117c149e61868636a4df12242f8526d84320082933cfa9011643aa92ecfa90112400a928c305029d490e0bf92cea47343ac0469002a46f0e3c5cd52338e660ea2370c5010dc1330e661876a8e571c94395521da2aa023480d46e183821b82634c0e9013a31a290dc6130bd11b861528be10dc2471a909cf8901123fc28fcd061011a3fc2373c6e703cd47d60188380a3db100c50751e5895a11da5f0c03117c1476614d929101a547267a7808d1dfd3d760b5819f04413bde7ae808b1ded3c06332829a9dcf4724780808b1dcd4726074808d1e01331e77f80891de519d60978cc6809719d402551c1805606fc8dd4f019dea022478051b7874a4b628d8cbd502fe1b348d6d1cd1975468e31585f0a33f466c7965105846a44128cdc1bf24a92ce61a58b38a33300ac1c0518d8d121bb2870c2170ad9436e15281bf17e141361178de0a01f31040c386d90f153c0e014865a9cd71c548ec8bd49ccb11b400f4e558dea0882674c19d0005132e11984ca99cb077492e4ce18a0206c266fc17d19af466c65d4c2586963092663c42d0159330e3658cba997f078c3294cbb845e05a2658c17d195b466c0b44ca1850a08ea63cc02f0cb91c7e1d3871e98ef48540364b5b874a2d6a62cc6f515591a2e018868a98870d2c9934ac98a0207045644c33a01e0a9486d4c2f854a08bc6584c23845e296a610c22f24d92f560bf8bd498334a943774be1854a06c25eac25102e52f3e23891e6815302a4056827501a92eee78180891ded2ee6064809897430df46aa4b97a07a06048124ad58a0208bc56a4b85846a10145c24b8998ee02625c3c23301311a2e001868b0e7e0f925c2c09918ee4cea587c403161d2dfe1bf8bd08b7716ec0104b7d81be00725adc1d7122d2d46213837094c300c45304651884e19445d54b498be6179a59fc30f029d2ce632b8baa9653100c1be8b0f86ba49cc1b7c42706dd2bd6654876a81bf008406f4af3a48e013a577c3d507352bb610b805295c30b740e64adf838200c48dd4add82c2013a56dc469083d1d7e0e08ecc8a4305ac290875f0d891c4e1a4871295ab49f48e6926c95a72d8c5e84acfa3ca0f8a566cca9159714143b54a2d806228b2564c031054a2c3a562c2a519612b0e18885aa957f0b6c1594abd86020aea55cc2d9248d) (q (ReplayFast.packedGroup 6 0x2fde0e081c517ed221e4418887001d2f4616c82b294d349ac2e147738ee6322c615840b19951dce3b98c27080a32323b9c401080630d2397cc9d187e109c664461d85be08ea278c2e30576085400e439785124ad21b6c289250d00fe0bf837d0c3a13c49788bd114d21c8c24c91fb02e20db401f83cb072e1cbc3c481df0ee54bc630e851709e14ba617d813e957b0a1455e52e1869a196a938c7952322469c212825324e24b82326c3930c994ad62359286a3ff05f48ff8168a5674024944d11708fe448a85dcff120da11fc83050a3a4523e4a84ed0b321360e4c7024f21a16242e423f8ff89e3b3c8484e90a3080a3c72790d0bb25d23c8285dc40b080642ea909c37508a12d9e0a780708f2f15fc3cb4279858209e438246eb8666491a337c6eb0f91006e337817d16ce006a8f6c57307ed42be18482130575420607380c0a0bf15cc20983f4a0b72664644851513253c0e27c8ce389e608640c64ccf86160992650c5910b5a0b7c6504c9b850a1642634c243056a0c140834c1985aa08ea604c28703192eae14584f896af2474491836b12590d6e944835a96a34b7c2794b29920e232c28a8910961f070499a4af7804e4eb256ac1df1d5d1c861a4842384a21c848168422959f0dfc0be8c08954f12d457b47b7895e1eda552c50115a92a3e1a5865a8e770d3439d41f38c8607ca1b6c34b06d90e361e2838c94c31e4464d471d83be141438e4897851a08f23a7c1dd005e4d7a390c65d179a06949af46b1854e42ba345c35123691a2612a86888cb3075c8d245a388063d421ffc349256a00c432e837b8a0242ca1b7c2d705650c760978880849b04bc44b403d863a00f492e837b007a0c741b7824d080608ac9d1842507c61cfc37b8acf25dd0dee18e803d198d0936006800b049a0dec91043fda76602a21bdc03d063a331c27d833d0d964e9c610921286df420418e803d0ba10c7618e836f08063cc21b7c36f00620c7412686e50a0a4db4442842516ad0dbe84090dd063b0c7401892190dc90c7618e822f08060d24345431d86923c445648f52821700c432c92cc81534644781817081330d24566403d86de100c0548099063a093427d8bab0e7a1cfc085803d20710dbe798831d8132109c634836f07fa100c5948b0f0ca22eac59c837b0e721cdc39f91eb0d221e548e686f720b641ac12a8ccf06390ff678f8099015209341fe8401001a002c7ab8b0127510ff6128902d16710dbe005800d049a02a427d92208153026421391ed01510c7612a85a50b46087c056827d00ca2a3c2e140a98132109c634824d0b8a0d2450791d109a619741ff83fd0d2647ac3908ce307ce2d441b784a707860dfc241874f0e964994335870b01520c74032813e884709443b1865d238646440d181748133420486e908120a24e4c211822f013211e636486f51eb9108e211908120a1108e9c98403069208bc23c4099880608bc5538c6921021a3438b873d0132026c1ae83e3019e0f2421180a32566334a01ec7910d961a3c2018c69049a17141a49255046a326c978809b05a2128c30287bb0d62047c01e80028217002c006810b21e51a2660c92f2849b298412686891fae02248104689849a43dc3448aa508062ce45d591eb0e6e473482d824d20d9416e1a4822f23a206840b54239847203527a6c37d02fe3022552c24d1eb51a26840824d20be0d24840824d1e9a100c117936708f349f450785b90d122a92126ca6108f24974153850708f20934530833d0dee0884567c22f24251bc62128acf23a517469ac8fbe88f309342018479084e174482d4479a6ca416c12686f108f1481623485ac8de3100c21385d189f6283a23cd08120a2416c27d824d080629841178aa7054e088495f86f50dda1bc423c868d0e2e4734902809901360d740b585d12761416e82d824d0a0e100c9b28427141d4d9684090dca0b70934201905b084e47162838a0ea0b709342018a6121020a9c9db905b26ca44ea82dc2a70a0e4204006800b06921afc8e2905aa76f100c840822f154e088495f86f50dda11e43468717239a026404d835d193205ac9d8c0cf0792281a126ca61198e0934798437987b243a2126d393084e141c5308349054e06ec26991a10ed6283c12687210d2a1cf49028b5507fe0ff41b78ce307ce0dfc1bc84790ba2130c932866b027e02a22e8c63d0c7e17429c9d0811e8943a610c856894c343a41a48a6122d714048b5538d884a0f8a874d38d210243a47a6905f045e2b148a4538d80624e1e28386e4a6cf141c89e535b88fe44f2840c3dd21014aee2b79278a10313f404790eea05b06a40d38764811f023c9cf4f0382ee13da57ac3491e0508ae7ea8089203d023e57a8403205a4e4c1a492bb013a094404780e904564e5c840422b84a210a41f187390e7e1a448c887950dee000c95880ab254e05cc2d292ef25e6055c17880cd00c607f431e8bd304564a8295dc349270e4204909934d0dee4b32840c4fd21014ad61a493469edb0a1c1324bbb862618e257ac34909fa40b49d88af5271a4ad412881bb17764d9c7b64bbb9eb64ed47ab4af5a76240b49c6825317760d24006800b15ea138415281bb25764d6a9c6d3931eb14d9e2829366a56b10a42008acf256940b69c684fd06924e1c81653b5801a002c58053b38aa614c29d8c4fd1e2d4ebe8d9850523a1) (ReplayFast.packedGroup 6 0xd941cc81b0899b11a422444cb83ba0d62264c4c9104a1db44b444c9889a1b640cb876d11c5113640d876d121910560b891f706e10cee4b7897109c1012602490ae866b01245a5432d80922af215ec04909e10aee02492dc83eb012420a41d380922f0a0e1c049190106e60248b5e8363012448441af809223b20cac049099d058e0248a7e82c3012415d415f80920af20aad2b109de4a9a059c44106ed01de061828901cd012603b816115ae0124266839e80932fec0b1801f17ca43540248163003e2bf403d8b7702c606bc0dc81548093058c00f804917e62f6457e816321aa300406581c2809301dc01b815f02c202cc0248106816701dc50484cd08e202cc1b48077006e057c03983b5074a2bf4636819509920cec19693a10896098c3b381b08093012403b808d099213346458362816702cc96d8c968167074c03b815f02c202cc0fa803717d21a6c19a40b38166074a1f7c44125f502ce0b1801f182a435403b8335011a121457e8b7701650cd639d8ca483a74ea486a8163003e01dc9d0808d15fa30445bb80b303a62fec9788adc83a7058c00f8be515fa2ddc03d89f3037e315a059c0770992057c0b084cd02c623c451c89f9149a01045fd4077816607d4608807719820cd455d8c4d005a193c3488cb50e4613341db8077099206542278c9715fa057c0b18675085a162c0e98a41002a007c5f241f580662bea059c335157601241f781f50cb61b2405984130c350fbe0fa80b307f60cd41f78c9683eb00c40fa43ef80ee2bf46668335157647cc8f583e3194902ce1f793b101650fbe03b84c9032a0cd42278049069e48fc2448049099a0e7c1f74335866a0cb49d18077009206541bb844d06cd0cfe28093448573184c2f3407797de01241b38335065a0acc05982b9032a0cec131815f099a0cfc33d876703de0ddc1da8077032a01246368abb0cb61bd419d832d04c62bf4209867b0baa301c6008c0b099630721f7c3ef06c1175665c84cd07722bf40b18a3d15b202940508a4e83eb00ac5fa4049899a0e6c02441c3835e055402181b9808e27ca0aac16102c606bc519804513e1012664381b902aa01241c98cb282ab00ec5f440498baa055457e804921aa06bc0e180a1013e31341a4815f02c200dc34d8ca503ea31ea0e1c7b1038506be0b081630f6e28da024cc1121aa0d2462891970c9619c465981c5035e012402e81c28f6f058c524804113e91ec60af81610f62298c0208a0a8f63057c0b08047008a27ea2eac1b921aa05846148cb302260e4c0e28a7a8387057c0b08ab514b2010c50241b982c2435402b8bfa82ab05549d041b1999a2e8a0aac335065a0ad4059815f02c22a1415c810514124bc45fd8c7b21aa33145088c110a0e0a9c57e80b318da11c40aa84cd0cb61b8c37a87b1036206cc96392f3044217540dc81c303ae078c3db89fd144e330422083b6961707744654afd832a30ea57dd0d515b92b5e86a922e958f15d42d64a9384622a4a545c17d02d12a0e1a588ff91fe05c2515c0691745289e0af8b4f158e01745134a25a5c21b524fec15f02c227f45128a2b161601045414a2b80ba018456b447da53a48020cacc7b08fa06545458c96941300dc5a9447d98da0d2c0ca808b02be058c060824708f919e60f685508a8b08bc2a2461b97f630a465e919b18ad11f632d86f5043e30a41178c5680d701ac90b817083eb1cec32d84710dea4d3c05941958c360da45f7808925d64e840af816317de022406082470c360d2c0ca8c6f08fa2fac62d817d18da33620cac15f02c6022406080c30b4e10841238369099a0cfc5e78007001200d401b886f076e15a41cf816309e6007c1b28a09099a0cfc2b5833b032a0cb40fa8679180e306c5ec8c171456060457d852715f92b0629f81ee8c372b0430d52eb8992057c0b192ea8c37186c64b53b1866a0cb41594bcf82be0584082810705262f3a532c1bf045e233250cc105091128461a48c86940314dc27949fd82be280450c89fd008e28140348a1093fb057c0b089fd00d227ea50cc15f02c2011402f804314b12806500804314c928060b08a19008e2802542c00515094ea615c803715093336213842d19992dde5f280cb18512b6626683b702be32e45208b77013e2b62504ca09190d32e664b83a719714a768c9929c950b0ae45a993a094cb057c0b08a8500ba29929d3c34902dd0ae619a832d05714e8619a832d056a121c0594bef866a0cb45f74b5382be058419a832d16a50ae615c848d01652b0619a832d01122fba51ec15f147a2b02956c5052559327e0ee933497df0acc9d04abb8696325a511c21d02e919e60af8678941b07740b841af8a0206ba504ca0d17de0dfc64f4679957619e45118069141119e60af8678a7470acc0595393851e2a729b2c46d01c14d6e071935988d611b41fa52f1806a123295ac329250f0c9c11d526b861603140a65225896618f410685272449332e062814e999316b431a4c9d8bba1882646c28d01c5322e1b284188bf7118c00b84eb0bf6021262fd01126b644c261fc4930e9b1c34241c74d090530d6144826287570dac1d54c2b8a4e156c5b5cb6b0c4d2ff605a8152903b0a1c0114819904a1b6640c881d001d061e0c386d90f512fde5fb8c5f037e2ff240ec817032e206a40cc819032e2072412c823104a003a613c3df0901))))) (q (q (q (ReplayFast.packedGroup 6 0x315a9d9c157078e017c9d953b787be129423b53b3896a2b9a9d8c0eb0962281a9d7c30502a54ea605a814ea74700cc5cd82e300a12a5616c8a94a743168431243ab895a0eaa484c3d312114df69be9057038a37d29bec1c1037e389a9bcc46b02bd4dbe1ea839ea69f02549a2c3d104f603fa1a2c3d506894c3616a830302c14bd6207815ea5e7168447e52f182da23a2975c81f1066209c27485d49edf33ac7b787d8a463095491852dd9fe63562862d0c504624252963c3390ad934c69328d311a794ac6105820311c14a7647b89a70a5226ba935cba9043a2bea40cc00b000e2062932cff304b635f263dcc7b1041485e29e81eea40331fc0a0461f86720ca491e81ef00b2148c30f50bfa17e060c81751f7997220828f7c94f17621fba8f4c4d90abe15328d1c4d90abe15226d7cd571b5e35e28cdcfd31f1208c47d44daf846236ba882c25322033e9c2128faaa1ab1cd41d450d19f623e4c1188feaa15f1f8c83fc015115d412645988bd0fc6001c02988a3008a145c67d503d845e35527f9c25504a235aa696cd2d1a713e6e7cd86871a5b34b40bf8d2e9f372e5c7cd8f831f3b060c7ce4f9b82fa3e6a7e1cd5b1a922e84129893e9f370604129907a972f2e5c0be818321253dbe00b88269e2b3c240c08f149ecf0e3c00381b502ca011428c80531bf53cde0e68052933b235c4ce89989e2f05fc6a84d539a9e356c6aa8d5304a61094938873a9e1b35bc1be8d709c0705fc6b0837d1ac537a60bf8d1a9743353c5d08d4c9ab333346a54d29916a22bc1b588b899d7004c00c87f299b333645c78ccc99c70a9c6b64b8f971e0e0c1c290d099b3352c81b8383207933366af817f1ae933169bc8d4a998303ac7bc4cbd84a2094c77e4cb99156006449f4cb59156028c45c4cb391b20dac46e4ca5994a251c04f8890994b02840518880992f3ecc7e183851a69321e42c886706d6217a431c0950122218a640cf971f4610947cd4c7b902a05b440d4c6d853a12dc6364c11850e3042637c21908d60a3c0af855f031d31b615282a718d304f49b7862498b712c425b89cc98af160413e85be98ab0c049854c4d884e45e261dc00b000e090c18187b6985309444754a299452152260ed36f2419306e1bb843d0575305e15092b503dd30561448c11861a0992605c46908724c3c0a74c07928e0dac49f4c01842207b25fdc375075a057a5fac00b01864c340634bf382fa2a0a5f7c1bf18a92fae1e6849f01061814934867e97d30644003828f01b2063c0af821517cb0f540294bd9832222a25e7c097012a204253fca7f11992f0e4f389bd0b0224e25bbc4dd04820a349be4b5f8016001c4b180ed110d2d4e1ec84f2969f06441478ce296973c247868d191e2a0e140c088ae96832cdc5a08d4d1a9e0df459e4b41966e06048138385167b25fc273897a966f22f446084e5115d2cd600f8835104e20542758d55002e1f62599c21503192cc64d4836b12fd2cb6935815096570b6c15a4afda07e41fc1198f1695f725b429788ee95bb18841898445029d28165028de895b33c5c0e28dd295af33ac824907108163c4a55ec2a515770a9c8104ab58a7618da542c2351bad29fe46d8097108d29ee7ab822f21e529a6003836100aa387c720840b1bb9298e1178f5294b329641178235220129667b382311e692956231871184fa1c442bf8a68949f0b942aec21703990f2e1e5855c949b29341179104949b3cdc1188f6e9493001c51e4a41839e228a51ec051039d28e61e083a8946f083c0f74a3385ae0432513c4dd0b2a3c9a510d3af0441287e0ee817d114928760ee8b28940b00ec0e28a04832729540c94a1b8016001c16a8c68942f07046fb4a0b93f637a2504c2a51c2926764ad899d0b9228240e28a0a941328240df9082942328444fe8a1593e23902508c96b0a32256a505c1c11c05282672282a71c2928164fd8ff293fb25ac4b4857d12bd27ee0df81c11bd927e6020804311ad27d610b81ca93e7129c1e08c3e93e306fc8324971860a4bd23d1cefb1e4e094479c46a38d460dda392c1911146205c47188db09ba23342c98581012a19c478c81831ecd1a8e235843d08762354471881704d2234400f8191114613ac00c86879ace36ac1298d7487170a0427385c08213114c0ad8421021202445908b171646129432184c30ea62c9493286650e4a0a0c27285590f46034c216838a82131a8c34389f108a6056c252897109861acc5728109142925c63218b408d0f114c0ad8687094a25c4261864306462cb4078870892e31acc9328ae501aa09ec58a468788a62cac5908b3d04f61c2406a80e901d61a7c343866702a2016450e8909841a0212351c45302b61904141890901aa1a8405e87a70ea612945998b3d09ca156421586a29213108422987a382b624244b889f1092e12944f986410e1a482c3d18091162e005450947a38f460274050811d01d2053c34349f3966e005451049f19666005450e497192e22cd41e98a1692e300541e78a1e92132cc400a8a1a91e34aa40af48ed8286030a3dbc10705b20ad23d8c17516ba02b2276c50309d91cee377873923d11b6621286f50e7a47ba33ac2e7248d19c630d8d4b1ab208cc68c461b8c3635ec11a8d1c8c3708c41178d288bab36a46aa82311ae9162e2ba8509234513c61b283d5036113be24683f8899f) (ReplayFast.packedGroup 6 0x1acc66d811f0102048602c8ae880fb0b9417081211642042403e83d51636129c58b8a1305b62c541738a7701e2125c32184c5077e05641938b2508c613943ad870b0f121d2c5e385230a4e2c9c31b85c50c1204c203ec2e505b60b8458a82e714ee048459080f1092e04241df82bf064e2c6403e84a509562c7c5588a13162e010c106811f0cc61abc02c866716d2021c00a8a4680fb0b941708b1905b62c541738a7702422c8407884970c8604241df8159057e2c9403e8ab11426010c133811f24562c7a133c64302b2010c08f8663241601643868c9108ce291a098c48107ba106a090c109098a0b9c17282e114ee0b6c58a8b250262171430485db164e0bcc1338b190942048458f83e90835099e1df83d514262c5c58d820d09ca12cc61541318c160b9409882e7090e1234209922f074104c617282e105ce29dc58c84a10c16162499b82e505c22c943218109098a0efc46682db162a233c15f8327163e04845938637199218d435f85410a862c6c58384ad05de080403e813115621e1c523412188b2190c08483bf05ce0b941708a7702b20b6c58a82f3241e139458b410985c20b9459282e505b60b8458a8121164e0bcc1738a770212127458e8335163e128458c84c109720afc199859b02be11b452384bb16464bb413384e30b8a0fc414d44bb962e2c7c2cd8b1505e613949de42678c1607d41cd412185ca0b841738a770212125c590849d163a2334467832702be176c2368637162e2c945238121164614dc7804121864e0b9417082e714ee125c59085db0c6e18d42cc8523093a2c7425f88cd119e13943238201160e150c5c8860a8213057c17282e102122c742298a9d164e099c58b812116460f3c9e182e714ee05641938b2509ca12ec3ad84c30e161e9c3c486b30e9616f458f85d70c6e18d429185990ab60c842e045d785ce0b941708a7705b62c542e285db164203c461345bd85ce0b941708a7705b62c5415f832708d6291c5028ae50b7a176c59044bb85ca0b8454e8b27064e12ec29186370c72176c59084a5094e2c7c9e08b1a89770b941708b1702422c8c59284e502122a74593826705ce29dc16d8b15057e0c9c25d8b1f08d6291c50285bd0bb6175a2dec6351ed6166414d879f1e6a482c154811c89770b941708b17164a139422983cf064e129425684b116422c6c55885db0c4218dc2cc8547160e12ec3c186651e8616f2084c2e505c22a745938b1702422c8c1e78327066a04242368b1f164a176c52384e50c6e18d429185990c8e280c10084ad160e151c58d4a9d85ca0b8458b812116462c942728a9ca78310ec1da4a9d82be0b941708a9d163a0b6c58a82f3162e118c0908b23079e4f0c1738a7702b20afc9078b1f08d6291c9e084b715624f24589859d277b4ef405d53c182624ef61068a12a41f12bc2cd875b0f8e1e9c31285bd0b8a3d0e2bd860a953b0b941708b1702422c8c1e7833502be2c7c23684af0b36280c52345d7962a29dc5908b23140a2b943578785178e284a084c2e505c22c5c0908b23079e0b9c53b82db057e0c9c19a810884cf04842794109963e11b40848a4682434f0c17282e1162e0b9c53b8159119a0b6c58a88cf06620c9c592846302422c9c9e285230a6e14f429d8b0716360f0c13385d7163e3c0459084a7277a130c55886b315ca281405b8a9c9e03176c31a86bf0c15175e1e184ad0e161ccc1d580611425099e17282e102422c9c9e282e505c2233446785371722182c2eb84e082430b941708b2505b62c5419982f302be15b42b484e30a46048419a846d163e291c257859b241a4a7c14d412186660b941708f43163215a4291856d09c6057c78082db162a0bcc58b8b2508c64f0c1738a7702b2048458f84af0b3649141e88a1282430b941708b1d05b62c541738a7706620afc193846b148e2814090859d1626099c55880eb278d099e05f826682430bcc14d879d0f3e1efc905920f02422c6c01d936e9e87057c78082e505c22c9458b82e714ee0afc1c793c1096e12bc5588b1f066a11ac58e8a47140a0d5c9e48b130b3a0d847a153c98dd203a49e3ca13002a1de29e0c2e505c22c5c1e4815f05b62c541798b2508c64f0c1738a7702b20afc261870b0d661efc9e28523241a166c2ce8b1f16260cd423593bd140a2ac408e80e90dd13c060af861505c24f049e28f0126ea15bc19a85a8a78b0ccc2b44f0189c6166417282db05c22c541798615164a148c30585c5245a188c23587c31e02291a9e1c2e105ca190459253c1866615b29dfc011002a039c5234ae981d22ba203ec2e505b60b8458a82f105ce29dc075832700fa128424b8b1916420f641ea8b1714262c8c58d84e500be04fc35d8785178e148c2938b270bb618da03ec3bf05ca0b6c17082e714ee19040ac807d18c24efc385407d877e19040ac807d24161c349dfc463162d01f658a82f101d604fc1df8641057e047c3878a47026201f450953bd962a03ac3208159057e2c7422f870d0986482c335811d0e1e28129ddc59b0c492ba607581511561292e1b383a28e1f2c5417880eb066204f409f809d01c62a742298b25163e2c5c0528b131426190402c8b1505e203ac0ab82bf00ba0f44583870d2416047c03e870f05020b145744a05940a291c0498b1c940b025c0488a4a93f727ec50253b980ba07fc0424c5788be)) (q (ReplayFast.packedGroup 6 0x2dee00c827f09d22dec6a38d751b061e241ff86a101a5488e1898078a28733e40898d469e473dbc6964f159a0a35a41d38d629bd337a47918f1490e321c464388591092217c29584e92285484602e8ed8a41f04b42108ca5014a2082311c4b726e2188a8e3c42904b6251a8d5cf2d1b0605fc6b04e918536119c714d29101a1389e1d3850323552a26544822096b32d648e34dbd9b7a07147484e11854a37ae1188a89238d1b866f58e291c22389c3708df4a40330c411982311ba5464e2bb83f8a0e30a34973500f89d2403a5e2c03316cd2b1e108830903dd16be2238ac70c6e16ba396d31f23261cb2368c02f264914c61d3932903ca1b445e285309fb700941c04b3f80e62cfc03a4fb983c64ab496b92349e4705f40c18f229deb41c4119903a9de33bc49008efc9ddf3bbc77d8fb908063f6a777ceef1dea102c7db4f9183062962774cf911f0a08cc7744eef880a100477746298b4218a2905c36b00be3b1237dc36b192d047613d82cb01221bec08e5201884a3bd2384c2cb04f61c2251fc15702b61dcc51f51ed855e17a28eec22f046a3eba569cad30ce1463631e9244a31305947a1504d99d637a2049c0910126249a825cf6f0ce1409e10c818e9feb32f47764f6b89b22e4c2b24f439e5a2e841c2837f20a92c2610181fd16113cce0fe8013260d3cb66a6904b0302409a6f4cd251bd23462789c33316853c066788cf902fe33ca70bc367073504261e484990211291631e922288bb11742328a449bff3a240be8d089a03336c85f8d6899b705f40bf8da695f32ea45c78b9715f132467998f3908023cb263fcf131ec208c4799462985f218a2618cdff209a385a615ca171c61309e31e84af0b4249120c9c2ff0c49047e0c9811e97f3210c5c8c3d902bd1e4e8ee85870d1e1e4a5c0c37d115d2de60bf8cac96d3104c8f64b278696134a592c5ab16470c1c31b4b2185420cb258fc005009d2c761b384f307b207d23cdc46d02bd1a5e34b879a963710d40af4b1999fe341c1ff8d00962f00cc0274b1584b61ec23bbc777236e2eda589c57906a64842583c4c5076d2ba60968421018d2b9611790fb0806435a380c2c1043a279438082ac95a73c740be8ad6949711b42628a4a95a309d405180d095630c0c0dc432d85aa0cb254ec4ad08b6056c1e1836b14ef1c2c3a2842e948f0f540af4a1386ee23c61b3837508d223c2502c35109c1195e32b83e293df087c8c69318919f0c9c19981ec8ebb00bc9c7474b8b163c823a1c10f020e0b645a14741846206fc5ca4731842248ec0c6472d83be4cba393c28504ca0c9c11e470f87062b4c8c4470d84be16b2359d19d24e62e02357c253159d1ab60e485208d074bf4836435b86fe05f41ad467f8cde3f54221913a8cdf11042228fbe8cdb0c4c0a74649895e4eea2ebc4af274116f63ae82f10962028434c8c610279162610c828702c1150e31585090a950eae1e183aa8a6f056c24e80930d0513062c0807c830f139c0c3838a83cf483433781e6897f0a3c0c6438d871a01a417d9200897b12a417c859d0c4a4a7c2e0411f89460b4c08f44bb802a09d423280d2897332f49188eea894f0c4431a4481845e08cc7fa440d97a631fc5e3435584a6335a191c353090d099e1e88465002a09ec048866c82632f1c342890882430024618411b8d02199c05e87550646034a084c45d06ae1d02057c4e516f2156203ec27d0b85015e17282e114260b841728b17064e0afc19882e705c20b9416d8b15021201f4057805714ee2c7424e83bf02362ba408e86ad0d5e19943968121164604c458d83d51632010c1ab839482630b841728327096612b425384b5164e2c7c5908ab10bb62d8431a8b251626166413b855882430afc17382e505c229dc03e8b1d093a0b6c08480af064e2c5408d8ae9023a1ab43a1833100ae099c1eb83d916362c6425984a706ae2c9c590840d0bb63d0a08dc327057e0cc417382e105ca0b6c58a810900fa02bc02b84bd077e29dc0ac805902422c6c25984ad094e2c9c58f8b210bb62acc31b8b251626148c13b82ed02622c8c1ec853d16322c1c021848d03fe03a408d4131841a1394904412187aa0f5c58c8b2300861924568405794ee099c58e849d098a015c0738a4702422f6c00a8b16824313141df815909861acc08e8ae9162e01649df931680af29dc58e849d077e056400880571646190c3aa84c30cce1acc48481210239015e58e8a7707b22c5c1b08b1900ae0d5c0218dd8815f0c9c15f8331162a29dc1338b1d093a13141df8159140a038c0738011015e2c8c1eb83d9162e0d8458d8b1900ae0d5c1aa804317f204c426140af940a0cc426280e70022038c04e82bf162a099c58e849d077e056432180af00862c641ea8b1716360d54385875518c21d14393870f156202dc58f836b0712100c2174355895a12d458f80b7156102be1068b1d093a0efc46780870cfe482c08f80e901d603c45588b21016e02bc91f4267963a117458b407d85ca0b8458b807d08c62c9203ec2e705ca0b8453b810900fa2c8c1ec8b190942284c0218b17098a0efc16d8b1506620afc19393bf02621cc413383550729099e19382bf05c20b9416d8b1505ce29dc08483bf00fa2c8c50983d91632010c2508331098a2c5c9df813107ae2c6c0ac8419164a190426189ef094e2c7c1f48b208263) (q (ReplayFast.packedGroup 6 0x64c1368a451692002c06180c705120994193832b084a07345e98007188a40fc87c81bf25f62bcc70a4c45800e07040e2903b1be24bec5794bd391ce166c4714b49885a3ea2569c59b0b3e255a558c9eb0b42254a522c37721b909b60c9922d09ba002c26c826d148a2fd406380c311fa0a2491585e912c20ddc846819703be237463290e2948b09a44a3837714573e9c12d908c93db137400589ed018509b64e68193245a1374005826d0c46030c9ac89ed88da03645bb89b106ce2d3c496859315a622e2450d2f91d2d09b6136922d17ea3ea4916826d17ea09a44a388a1247a177c04f80e3105d09b645089cd0326177c62d922d0b8a23f4136806313d909b617f8e9703be04dc3e386bd0282027412d826c93db177c51588fc914327340c9922d04f22fd4311c269128e16744e34279800e01c2113c28b0489064e0c9922d21e9064e2ef922d0016089c13c862315620a4c00584dd07ea316c2e2826913da255c4a381930f8e1af44508bd3148a109c1bb92972159291694b90bc9143316c2e2826912ae0bfc4f68293001613741fa815709be03a445090bd20e646543b281d9148a246491f82d5248e252c0768850914300c4149822325c21bd2311d22d0016091c0638fd504a242da13cd22d0016089c2ef8279048e031c3118961014a3f52311c21d1faa027c052882f16ee24b213cd22d04f245a483581c1172909e6916906b045e3d62113c5df18b6137400584d90b8a228411385e90c46031c4ab894703261f1c3e487bf0d7a24f4636920f20e2246416082ff0c7a055c1528bd300b24b9c137828f247a30e40ed82788c47136426e82270be211c445083fb0bbe48b400585c504d202745fa80c305120994175832706562d2462282a512da23bc0ef81dd0c45311681982a5218607340e088d29693316c0ab8c69027a273448a896d13d61ae4630864108b219943a3843107ca1cfc37b821f058209f438285bf03b208c48194227a45a002c1138ab1a4f6031a113c2931142177c62d8157245a17141348957128e18f417f81930f8e1f2435e89ed241e41c448c8ab117a64a5c02c90331ff6089c11482b1187207e40ed81ed11d52ac6450922d04d2177c4a3920f20e224645588ad1a06608bc7944ab1a45a00c45584a45844e08a45224ab184d21f445e649ed98b609a44ab81930f8e1af417f8fa318d20504074805903ba2ac447548a18bbe055c916800b048e0bdc0638ad1139a02947d18249188a2d240748c8311ce27b486888a1127527b67c981c1036e311c2e2857b18aa27b416893090c01320e7d1800706de0c0c48a81dd00e239da62acf9305b60acc7f1832b03824a2a5a4c293139a0fec62d8f7f027a4bec35c8fdd0cca2d242bd8c8313d52d267c984dd09b23fac86892bf1bd611c45a44c4589ba13642f4896d043a315449d4ad187f6316c26e84d90b8a064c3e18665188a3e8c7c98c6915a2092463685e912c217cc7088969190711642df4c45813e0294128882f206641c4997892c95a3316c0c987c70d7a0bdc7d18f9318d20504074805903ba2284558932f11d12ac618188cf0565228616a82b30c930ca411d45dfa45a171444888a10c9209a444082f90b42175c3e180bd19064ca42ef8813194a116c13a8ad101a63e8c7c9817d045e21e443f828b1831177e91688a10bbe223c3248c83265222442e2826911020be42eb87c90b4218f4838887f26e209a44408271188a3e8c7c98229187207640db817910fa21ec43c828f15614dc64488269110216841289033265f08bc25c5329912209a444085a121e9320e44885c5114248b4324826911020be42eb87c90b42177c447863d09ba002c00384d90bd2221c9948ca5102641c443f82c104e208746419043187206dc43d8a4f113208343f053298016001c443826911023ec410e887f18ab163412046498bbe228431e8891095e48b426e800b000e13642e2809d17ea031c061887d048e0a2417e922b0bd217c444384711136166c22c86490f861f2433287470862315484c81df032e441c43d8c65949e152a62ac3e50e7e1bdc10f827d058216fc63282311872076481945df9142224491684dd001613641fd83f518aa177c2f8889507be4ca4134927ba4f648aa994c8910016031c44085a121fa42f41288fdc98ab228491684dd09b217a444e83fb11221374005858f113615f42cd9329265e3154063532fa212432c1348feb04a22202994c00b0186204c1348ca51fd5177e00584dd07f60fd44488455114248b400385c50bbe221c179889b0b3619243e18665017a315c43f93290186204c1348ca50f320a0c7ee840501a14ca61fd8b7684f323a445282790416080c4838a4f119509e6477827911494c960cb891497a304045e8532191222234444929d88ae0dac1e193890e1531a662d82ff18d1146628b851913b92bf65268afc9ecf3d9c47a5189917a25ec47091891269278e94e93210a5e14ac4f153178abe4c5a7b3c8a511d2232c3f48f6712213b7e76f8dcd07263ae298cc2af09114c5e2a1884303da4c1e1d8815e94930dbc0808a48a5fb127c2508874a5af0e4c50b8f01002e1f9a5afcb5f01e203ac44a52ad9006139440352918c8619044ec527396ee164a922cf43248a060c0be909ea48b48d46c1523b86220c0c2f452359c062e82918c30502060542915c30104c9) (ReplayFast.packedGroup 6 0x8640bb81930d32138c313800b018e2a4c4a18b9f0a7623ac31c83bb05f60ca402c818d0282004411f86b895270dac7d38f87152615143b64c659fba094c7d54c5b83be39d24f6c00700e607c234cc4dd0b5903460ed83850c4e002c06384dd0b5a27b400f8191115621e4460881505ee11642cf82771a7a3ec47d18f9318aa1a643ce80d10b7e08bc2bd8241115131562588c610e8a0504219802f03ba2fca5dec141177a017c40d8b9f10512f76108807303d927b61c281db0c4e002c06381770f67008c0f0cd2d03c21eca313d20f194a204a1c2c1db0326002c1868385067209bc14382850512030c13485990c56057c0f784f908a615ac3138023017727b468080bb1a5a07860be8f9c81772f749488ad503fa077c0f08c550142226c43f889909ce424c11480ba98ab4a4440f88351066139c1c590930f5208a461c4ad590fa028440d49ed8f662b54050889b10fa27b444c4ad5906a20cc40d89ed89ce41dc0ef902a8f6734b47c181811f19189e43c8815114a02843138f8f03be3e0a313c8151152230459b8fad045e3a421c2c193061a137400582630186057c9ac846d01b20ddc5bb8367169e164c27c8203118222a445b88af0ce22b5c2c08a5915ca0e147a0420389ba164c1b3820315ae3d0c4ba42039bd213742c98367040624747c88670840713742c98cd9248a08bc49389370816100c275917683b7137400582030186076c0af935913d9076e0c9800b0406031c18680c30512099431581db11220c341328599138e189c47e82fb077e19040ab87b302c2063415f88b905022e9432f86670ffa25dc00b93b88f6723f43d98ad5117209e462a856309e931565e981dd03c642fa5e9cbd30302060c7424bd39d1e05f474f4ad5866623f444880070b1208540c889c30ffa01c446e8b5300ba263c0298517008a372a3d9c3330f6616243dec4f303211ece47e83771122001c45c87b30ac60f5c1ec8977134201e41b2923500d2343a3d9c8b9138e270c27a84e71b4e1ade0ef8d668c4f0efc123800703ae07c456381ef0426016403988b903f21ff44e18977074a0a042fd8463002e2e640c341db8326002c10180c7061a030c14482650c560b1c47e81db04f212062408ad51d2d12060ee81e32129076e44881930016080c063830d01860a24132862b058e23f417d89c70b8a12044b085dd0bca2c844e489bf125a1254166857f0956189c13e81da890300441df89c70c8222440ab829305e20a9414a819711ba324c496827d090205840fc865f0ffa199c9dc4481925a271c26e800b000e0b9417189c90b2204142bf84811e0d0b1e13681ee8407064c26e82c70406120e31682630b5909b610880208407271c1348947058e080c4b088910326002c00386b70906176c4df810f04da03d43e0448384d2251c4b084dd13921ecc4968591043a15fc24147b3939222441348947013e20bc4b084dd0016001c838861d1362163c08288670afa03ac3e090048d6f0b1c10189611122064c00580070f66176c3de86b70c3a041466088668d6f272426e86b712591ef6134894712c222440058007043a24b430e810510ce03ac2ef47b384d2251c4b088910016001c4df810f04da03d42efcf7704a63dfa163c89104062584178815703261374194833904de271c2ef882f0f6624b4142828b128e32942d688b9174a1ef416182c711ba2724527801d09ea3e6a5d2c1fd041623f490b89c28f7b119c3208c3901f21ea40088f9b09c609042bd85c28f67177c41789c70c820ce4194889104062584178819305821ecc13482870b3218ac45c81ef11fa07f405d84eb12ed1ece11285df105e271c1018961032613744a38ca50b5a087413685db13921ade2c88ba48bbf271c101896103261374144828d128e16b4496821d04da176c4e485910afe3ebc241d09704b64422136c9611122002c00389bf021e03d48038f7904b63fda101c1930bba272424182030d6e3294417826d051a177a136c483032617744e482030d6e3294417857b048a24b42c192e71361080e4e384831122064c18385e5137e189c25585dd139212542e28bd3128e329417b8277105e080c0ed82bf059a08ec49641db8c7e055c30187b30f7a318461c813f03f201640ed826c840718fc0ab828d051e24b445c82cd0c061ecc3de8c61187204fc0fe820300b223f429288dc97a717744e4863f060e055c13485b704c60a1c2cc862b065a07bc1378289117224b447e882f059a0bec0fe86b50f311ade2db832d0bbf271c2bf892c890722440c983070bca26fc31385dd1392177c24189468c4f03a407682b305b2219a241c2f7095612542e284828c47477477645df8bca26fc2ee89c9092a0c1c0ab84dd0b8a09a42db82630c560cb40f7826f138e24b42c888fd0afe0b3417d8fa10c7e180c7f287bd03be30e447e81f903dd120e09e84830d6d09b60b088cf11f9064e916819317a6273431185df17a6273417f826d18b648b426e800b09b2171404e8bf5018e030c47e8289245617a44b082a5032e04f446e86bd149e1f1c4e185290c4d311e48a859b121931164b6859b12d12f4e0c9922d17a609a45698ab097a7064c916800b17ea031c061828924560994193832b039a2f4c622859b264a25b2622c969032e24325a4cb49045e08c47a44b49a6ae3c3a522cc7f1dea08bc63f426da45a)))) (q (q (ReplayFast.packedGroup 6 0xc1c2ee838500d60efc0ed800b000e22544e989d502ae12c43208459058e264424f84c30ea619ac3328aeb12660b5415980e9020e04f409d861d05f60bdc02c8285247a23aa163c1db0326179444a84b113a601ac021838507aa0f6418b89ed01d71d447ea4043870a01ac1bb84c5077e076c0c984dd001613642e2809d018e030c186828904ca18ac02183f9058e17bc0758c190c7e1644178889513a624cc0ab84b108b22bac3d3875b0936106c4da42f1898a0efc24a82f1071a116422a831e871b055c24a84a50c7e1d4c9db8665063e2bac20d8926863f106c4dd42f1913621fc22c82cd15d615fc8d442c7800e0c341df800b0b8a1774087838d063e0f5c1de929109e611dc02c8071158e28dc0f782c700a60ccc30981290af611d4252831905e2222c44487e110f621e40228603802e3c0218cc49709262172178c1570ea62b9c332831905e216fc4b44475912a258c4c888df276221aa18fc38d000e002c08783bf13da01e423a8a4f00a60c7c44a89a512f220044c888df06d6017c0228dc4863f001c03c8603063e226c4458889111a1f84320849302ba4a7218fc477063e19044b48b3101ea312a23ac3bf2522001c03c86030016043c23b8475062e0c7c4458889111a226443e84930a5632dc94e431f82ae0c7c4ae898901ea0bc424989e0863f055c18f88ef11ea03d461f4475800e01e44e9889b121a0c7c4d4438d877e0f541ec8b5313da11dc948800700f2180c005810f08ea274c44d838d135111d600380790c06002c087831708ea222444688990fc221f4272836b00c23b0223ac38d12ba1fe447b89a712e603d402e84e51cfd0e3618f88ef0fd203d402f8e7c863f055c17d806915ce39f423a8ec8862f22544d2897913a20c7c481411190e22112075c4c5077e137426c85ef13aa279c60c84a50c8211642c880eb07aa0f644f6840081d722740ab899909264edc20d89bc8087064c00580c7061a030c14482650c5602741c2806b03b6001c2e285db0bca010c075838d062e044450c438d8e160efc1ea83d913da180c94884010f76055c3a3838d13761c444d447bb911e1f8424d815d26410e360ab8747071a26dc38889a68e8f25d447989730fe6126c17d93b2871b055c272838d11f623dc388c49b25390e360ab82fb071a267c3fc849b00ba2b9a200c89d13ce260c4d589dd12220c7e272838c862f1c2c00580c701860a241df8317113a26f443a89e71332055c25884990c3a19043a989390cca315a18bc70b0016031c061828908020c5c2588603113620fc44583d70c3a2264444887f0a26139438843178016031c0618289013a0efc18b80e909110c5e26e858f0016001c18b861d243e041402a89fb108d0c5e200831702ae0c7c44d888f10fe2bac2be91a88e17116422a89ba8c0712c4256888c862f18fc20084c30ea61d6c33586650f760c5c44d8aeb10fd0c5e09e831705e227f430144018936127c4c540eb898a1374005800709120414650841a8087064c2f285db0016031c18680c305120994315809d070a01ac0ed83dd25f62bfc021847701d620fc43a8157096221cc32083bf08621d143ce8aeb0e16213c24f8c71054221745a991fc81d713740038ca1024a2a8c1cc8a7c808702741bb83bf0802010c25880eb05e204f435c8747086211de22c845712fd010e0ac83bf113622743208459094611dc256888d07aa0f5c1de888b113222243f080590a2613940218bb088030564441896912d612c43208459094611da1c2c193001616641c280c7182a030a1c2c59906ee076c0c984dd001609a41c283dd25f64b041fa85e50802189c216894b153628ac8008881127a03ac4284a9b84aa220449e885101d640424a5d24706624b9a200c59908023e64217c2531f5110061348007110224f42008943173e23ac3f7807100ba2a6a200c88105e2100462a8a9a880322042588059028224fc35c845706d61d1c21743858b3209a41bb81db0326001c11f8a9311020e1420084251296250c0398c6c9903073c4684c6d9cde315602f87ee929709a40038b9f11d601c40ee8e6e880308fc13480071f8224fc1b58943173e23ac03881dd1ce50e163e883770802076a035c1db032613740058385018e01ac1bb815f26b216b411f872115261f441ef8401a38e10b421190de87bf13740059359047e2a4c49f846d06ce44041ef8f8b1f823edc1be8fd909f23bc40bb8cd687bf251426e842507be3ecc4a584010bb6163c7e2472189ba16b4005935906ee08fc23683670e423ec47c98fdd18aa3eea634c37f115d31567788b77080608bc493472188da0d9c62a91130e42439a62ac4dd00164d641a58427084643f211fcc81047e10a421690a8847f08fc8ab4bbd884e44ea549c25304b6440211fc4272159034664091051fa901ae1bb8193070a034434c84e303b6189c00580c709f213cc10c823f152611640354a93847e03442798193070a1a640ed86270016031c62a8a93177a3e5a62ac0d109e6064c1c281db0c4e002c0638fa7177b2cc429d83b49527094c7e38b31173e14ec48681df1fcd01ae0bb859f04ee3ec47d18f931f8e1704125879d18c22a4c409882709620dac0a08bbd005e07740354a938b821e9c350879d1d22034c117801118aa0634145887e847f0e1441089530506076c22d8881096224fc06884f909e6) (ReplayFast.packedGroup 6 0x258446e820d058619ac4968237128e0a1c14488b9004620bc27381650026355211bc2c3041a057410e847b13ca1e1437c8135038208da335c9c704de0a14145894711720bb4273920885e3093c0218bbb0a460c4c1bb84dd00161644142828d051603140118ccb09f2186497d80590e8e06944a38401117220bc00992dc834b002c06281a5118222ac40a859f01463f520d2c23f03c2069417889530cd6253a3a3c00b018a1ff43f787e30fb2028c0f0472f85c628f223ac9411326256c23a8920849f010c5dd8193049d1c460058007193a176c086442b93ba202c4cc842b11c91bee49c8921119a215c42744758c8609661768700849f010c1898265098a002c1278619018a0964813827d8042039a12cc00b00860c4c132824f0c3203145d392fb17760ddc1df825904fa253c4ec880304ee167c23a8b9f03da269c10888bd12f611641b5801709d64c9a23ac9d909b21534483897b08ea22f40b6865f89d6430223ac3d513260d944ec84c509ba063c5f482150542322c9b588e1126a26dc0228581186109f6132852309b209f44a988070cbe153448683d50b7a25fc23a88c1042a063a23ac20d02da09cc23a465f900e2e7c0f68211118225fc598802109d2005c6c645bd91c6201c4cb92490857011428b937d0717390c2128e3884fb131426e84d904fa139c2728b37031e085410888d50542153448e83d5255225bc9b5851715f909f6262929104ca148c1df84d90b7a1fbc0ae8bc70f061e14332838b0a9a0f541b28941127e10ac13e8281123222ac150818e885711642e185c10af6105c4a2849906ae1d542159110871711640f688cf0a4a084446888ab05020e2c2e1857b047a24640b2906f084a41522dec45904ee167c76e90c10b8207743d28785178e156c3f481f903d909669488523128e271c4e1827704b222e40c7821503f2084446e82a112ee1ff447e892d09ca05745e382f50592481a12cc2771386148c1df84e70416156c12c88fd02da25dc3fe8475802e403a12cc78124d21e2c0218ba70626149446e87fd04b2258414bc2ed052d096602185c50bba03ec4e488670a2a1c0a127c043062609945dd852306ee0efc02c83b1063e063c0b082bf071a2f0412c8947138e22e44e187fd04ee2e94273866b02ba093a12cd29108ea1bec4a989a913b2201c25682590b79093e9048131049e2e5a12cc15d041609cc4d483bf21aa197c1278259211d16f62de90b702ba082c139817f0302410c484870b8496462a37dc3bf0e221c2c4a186fb134d1c4614087ef1006167c273820b19aa430494091028e170efc385893f0df625ea385c20906d617ea37dc59f0cd7139c2ded0c120f605f409844759156230445a859f08e9130e51c8493253511d64578b3706d64512200c9c71172270c3fe81e109ce0044098438d87620e160038074863f0ec4156c00703d201d214ec04325f603a418982650b8a0ccc15f82af031e0a744a38961138e22e413b82ed0c822e9418b825b04aa0ab46359294862f42dc178c251208605fc881429d813a08fc0d2922903b609444a9893d1156190422c8281053a05fc0bc85c10e5e1ad20edd0e7084e43f20d2c09d238e10b45499053227e05fc45541938abe13ca09dc00717b903ae10881ee8177316c73440a5814a21f403087e0814b01a402f87e880d722bc37d88b48087010c1c2806b06ee076c0c984dd01d604ec052862d0c5616b40f88263050e09bc142828909f22b5401181a50142116c43c80bb07ae22347b787e111120dac0308d0a834b008c27c8815106a116405d83d707b220a41b28f6f166a209c1b58e031b19029609d80eb00860e140358377098a076c1348627034a0a3c072801105e2029449f87ef062e0f5c9058942862f24fc4a984f3129e063c272821121823b740ee88ea85e311dc440889b111209dc18b84f31132139417890c0862f0efc1eb9027111a138c1b59326834b00840d242f184a2440a0d2c269034a13e426280e506720cc4146923d05e202944758919039a23440b2903303ba3a52178c88110fa4b740b682c7a066060c860413b808601ac0c980070275069645580a510f103ae021806b0326001c075813b84f20c4417883b100e503ae0218385032603ac18881f103da1d442a382111f263e8c73b84f91fc205fc43c88b500be1f8a075c0eb00860e140358377098a076c09d82691f623e4c7e38fa31cee0c5c01788eb11de21f448682f704ee087415284b108b22fcc474813d0d72323405e80d3103504ee075804303b6064c26e862d0c5616b4131828704de0a1414484f90046078443c8815115a22a445287cb090206940cb82a50b7a08bc7c1816f1ccd03ae02183850326137418380eb02760b1c48683170b5a098c143828909f21ecc46043179f46077473b42c781d6010c1c282c681d7064c1838043070a09e407582f189ba18e40f785b70b5904ee021838502760b1e07581f08277076c22c813b094a01ac26c819309ba0c1c2ee8043070a0ddc1df82c705e20f541ec8b530a9a100431c84950b5a16dc1318287065a09bc14480230176205459b8a0285e3116432084a51332222c7ea88f5092a055c31582fb077a2b9c0348988858f076c22c86410276064c26e830700860e141bb84931faa18ac2d683bd04c60a1c14484f90046078443c88b5154e229209dc1930bca)) (q (ReplayFast.packedGroup 6 0x215e4c8896313a2145c504472990ae010439448578fba011442e480b985607144f8480195b206fc0e08ddc8fc31fbc10e87f08f9705744f947bb917a22ac45688a90c8611ea3dcc00707aa1ece03a86eb8dd607ba24ac4dd09b203f424a47298f0a1fda31dc177004213dc3d285190e52180c3fb45198a3218ea3d2ce091bf605f467d478593f2011c3f3478386ee073c322823902b2181431f84a30f06237446c88d5095a4a723c1c041185518160e7860513551dfe42288c5114627e4169877e8eab073c3aa8847008a30aa3aac1cf13f21d5461588e48eab073c3aa805903e22e9c074885711b201844654781800e01440e787f710ba32244fc8c2a8eb7001c02881cf0eb61e044238a7910ea01143bf4781839e27e43aa88e512d6146450489fa8eab073c4fc92fd05a61dfc47088d30eaa144c504477f840a14645f5475b839e1fa43f881970fcd1d5647088470e1b27e433147038fce005440b466b810e08340ff89068c8b211c643937c8c0b2724472823713050e2e03e862b00860c4c26e800707ae0b4403a861905e216d42d6800707ae0c4c31582d100ea2ff41c545b589ba1c322b3c4dd09b2235419d885910ae260a178c00707ae01d41ec836509b20ddc26e8aed042e08642b18239004210ac26088d5067625cc17888f28983005c7a18e031b29117e0e08da4885722e445188b5046e22ba1c5c01f031a13e42b342d1842607ba127c313000e0ce412f81ef039701d430c407d80860ddc0038bbb049e0cc403e83d707b2157c5e0855d0ea601d40298021174e08e497d8297138e263c4bb88b911ba1d6c275804519f101f60218313177601f4127833906ee131426c81cb05a201645d381ed25f615341ea84f306ca1d4c20b80211182090410142d1849e072c198833905a2073447142d1849e072c4ec838b00862eec2918343132e0b445a98bc712fe1d4c6208b368687011428b85b483970e2c0ae824f2522010c5dd833106720efc00580070c8a1e243c285970c0a0e3c260805907621c0c0e5845925f64b042ed81cd00a604a497e87548397093c1c586450f12165c30284c100b21c0c0218bbb07620e3c3c2929100fa0cc419c8377098a0efc003845f039600ec0298343036a19aa0e5c38f02ba072c309842b093e1d563aa84ad11b2269c02283428e070cc419c89c3068600ec02281cb11b9117e22c845f083626c2260c605071e19143c18665008601f41278377098a2e9c97d84f306ca1d4c20b8021048213041018459117113062798241040622a459b84c1116d1816322838b049e010c5dd833106720b4430281cd11ad18163c485970efe1ccc29183bf09b20f545a9854d247a016430287530e0622e2302c3310672082404180850076005c0e588d485a31e0493487890b2e0e2c0218bbb00fa093c1988377077e13642e2820505a20f542a6923d00b2020c01d80410c091d6e4bb801711711c0e45a83ab115d181602184dd09b2184c9be8c870252334424ac0fb0bdd0b460da80071326014c30989990a2a0b44381860510ba125466889908c8b0e2c0218bbb0a4619144e18bc709ca25da322c38b00862eec03e824f06620ce429186450eb607344708bc709ca23523adc3310a460efc102875b178e2adc272861313051d6e1df84d913260f545a9854d134e25ec91e836b00b217ec3a988bc8c8b0e2c127804306262eec03e83310672148c1df80070b8a0e3c3ad81b5040a011432280530f72184c3338519010604d4704805903ba07b4483475b86620ce433581350a26073430988e48cd70cc419c81cd11c119161c78007036a011402986130a3204d46fd89dd037a127c302463b91c2144c472438b849e010c5dd807d06620ce42e2838b039a1f9a1c5c80710060cc429183bf0716184c405438b8a2a0b4455b878124d218042bf82410fd901f6127833100860ddc003807d07ae0f645e0855d00a601d45d392fb04720a5c46e898f134223f4178c04500c2285c6e54297852e235446c88cb1966018475f429789b213749be829706760dac4c44297808a285c1c542398ffa1f9c3fc87f3046f0dac9be407d8af6093c13783310672010c5dd852306ee0efc26e800b05e2176c1fc81cd00fa1ff440188070fce1164103823709ce1f8c143828f0fde03143ec80a301a108de32285c280fb0bc42ed8043193a15ec279824f06620ce40e6800b09ba0fe40218bbb0a460c4c1bb866b00fa0a14146828b018a008c30c8059034901f6291833106720734335815d001613741fc929104de0ddc03e863b08b208e411b894f12ce238449a859f05820bb41028f5e846f19ac137863b08b24a441df820d0eb6167c2df87a50f521e142ad84e5046e233414b891a846f08340ae823711a60b041768c38846f08dc4ac475b91561d4e14786f9803e064231dd29112a627644b488e3046e24da11cc63b129e259c4708935043a167c0b2904280fb0cc419c81cd050e0a24011807d117a238449a883302ca004c6a8407d84d20274144828706620ce40e6826f0a46083411c863b126e25a447182c102ca01f231dc45909ce18ec2e1423980460ce41df84d91182205483f90490cd20f5402c92c280fb0a1c144802304de148c03e881520fe354203ec07d106a116c00982391ab2354c6a4407d88b2139c03e863b8c762f1a335c15d252209bc1df89c71386) (q (ReplayFast.packedGroup 6 0x2f4452491a300a21c1c32282370c0a10ac675811f0f4a413467a8cf101222b12122c17905e208e400f818d07b20d9426c807d098a137c26e800b048a17a42f38195083e48fa122c01f07b20d941eb8377000e293c309924f00a60afc173823708561c1c322827f19d61a745518671124d08e60bc82f107b20d941eb807d06ee131402184dd000e239c4848245149e184c029832705ce08e438386e10abe07bc03a8bfd02a216c497d8417052e11dc4bb898f13620d5c71146e187b2001c02983d706ee13748138021085616a443a84771c7a33f40c18e00848b2424473817905e20f641eb807d06ee010c26e800709b217a42f38305032a09145e88a49168a014438380b50dc216c423b8b571c3238041188e4a9213239c0bc82f109b20f5c03e804309be137400589090bd2179c44e8195234648fc813802117d92426473817905e20f6403e8043000e293c304890900a6217a178c21305e124261ec855d0e0e001c02984d907ae154c1bb84dd02c20c2c18785b10aa201d419f890902ee11dc8b78e0d1c5614c46e74909898a09f2473c17907b20f5c03e837700861374003833906620a2414781cd0b5211dc27c805308562394309885f0e0e3804706817f1c792396198832909ba13642f485e702060aca44ec4dd09b217a4182889c846f08dc41441819a021adc817818120ed237e3968674913b137400384d90bd2179c0819231260601d444dc33303dd225626e84d9037208542f482e502c1223e19392d88e5337f40e08e3e8e0f1ca438388d690bf137426c872d0252182416c85e88f97073410a84f68f73491c396c4dd09b203f407d85f08b7b007c0c886f907e300843e5881482f301f41bb804309ba13642d4817910ea11dc1f8854b0a920ec418783d503da149498984f304224bec8b08b37030e27642de89c687e3010c03e84dd0b5205e443a847722de17141f889e301d613d418781ef067228dc0f884c5000e0f6c01080e5176e1ee4027885f0e5a2cdc0c389eb0a4e2762396d0c120f636ac71e817d037e1cb242fc007009e217c3fc89731352269c46c804109ca38f21f8c4dd0b5221d423b916f06ee0e941ea83f1111701bc0f843f189e60d9423b84dd0b520fc486090a5215a0df44c3897b0a5223ca1f8c36508ee13742d483f11116413c82e837d03be23ca1f8c4f308ee13742d4910303be245447e890d120e23ac47984af04ee092c1f88558911713cc1b2800702fe2cdc147818f042a014c445937d007e44a40e28e229117239c4708529119521d6185930a88ef11dc55889c6901f441c842914b1ee21ece1178b568d33271c4d4893716622d245d4461f9a022d0483b41798b6a05e223bcad3139a16744a3438b86163db2075c30f01d505e6011807d022205e4127c18713b213a44bf418789ce13ac4bd417980fa008c0888f6f09ea13742d48dab02f220bc41e859b106905e66aa8d6702f20ddc6c684dd00fa16a46d58687077e010c0c389d9138e201c4a9842d0616099423b861f03ba311a0c3cdab00fa061c407859b0ff9061e6b38dab0d0e0efc02181871386251c185826904ca027430f866903ba23f20c3c3771b1a01f41df804315a610b4212830b0cd2368402c92fb02a1044627a84dd0b52232446087e31172205459b88af0b3600546d5407d8086001c189807d0b3218ac1c586990222093c3368ba7275202742da8187074a1eca438c2831d211be67b786eb9b2a3c5c6b246b79aae336c6b445b589e61be20c3c18700b20efc27a80230dd616d446087e3117a42bc10686688b6b01641df8ceb08ee201c40187f3255a082c3238059077e33ac23b87f30fd24ab435b447784fe082404286690d02271c05e847701a5061e4178835106620a422c806f09e6007c3ec881b0322083440a8b351ede0a0468081df030d093e088807d0d3218ac0218313092a16d40a182630b6e093c24a82e70399093e1738007049e21761ea805316851f2e1ea90af209108de4178827046e205a2dac111071601f43158377077a16d436b83da8f0723043f18815116622ec23387ca8b6b0444021849505ce01f430c85b525f6131426e878324920e64309823b26d51e0e0888043235e1252264c00b000e1322088c38b09e60442380c00b000e2172088c111039e1c04088869900fa18ac021831306ee0d941ea824f0c8a098c05a801f032210ac7b7878310e237a40898cf690e327ec6a18cb311a91e0e34c8043062601f4315824f04c6027408885990016001c3c1885d8bb617740864787802619a23c2c847119a024440b4781917a145c451475b9bda1e9450488ac8eab1e0428c87070eaa1e943f147078e521e144234701822201f434c838b0c561664021831309ba002c2e2870125f64b045d393a90bb6179402c801f03221e1c2bd8591182e0e843ad8997116621744b789990502118c3834787898a13740058a968e031a640218377098a1c0420b82410f0e007c0c8886b84061f8c45788a9102a00543384701898a13749b58699098a0a1411d84dd0c122efa088c07d0d320e2c315804306260ddc26280070b8a013c0288a3707aa2d4c1cc8917049e2e9c5fe92fb003e06440888701192613749b54701832203a401d921f19ce105c10188c1118a22a42bf811e8d331a6403e40f191c2234442388d30fce233446f8643041a0bb40ac80f10e01) (ReplayFast.packedGroup 6 0x214446889410783190425983c1140d069612081a488032a4c174cde704a2386211bc25103b5069611b81870086051c26e80d10286098c2d68639055a0694279818f01bd06960c38043028e1374068814304c616b431c82ad02c2148c02c837325f613cc0c7829d034a100211bc04301a2061c0a384dd0286098c2d68639046e1254156819502c20ba45e08917039d0e7659984f8846f1c041738612830f0dcc97d80e900fa057c068804309ba171411b83130c32061c23680d9016a0d9c5a78b77126613e42c980fb092a080c17388ab118222a445b88ad02c219043b981f904b1061e02182370c320c4c03e80d100160314132862b030e0e741508568885701f4150856a873b061c120800b008608dc30c80c501a20c4c13281870c5601f426e85c5073a163c38082e704750e76003858d03ea13cc30e82a11642324c00f818f009e0e743aa4187846e034402183130016186406282650c5607c404e837300fa137400381870af6164c0fa85910c120e6c38091af02c22bb4279801f0322175434c8909045e10aa484c19117522be466688b48d3306445a090628bab13cc0c88de9102a230459b876c85d712449db41878016010c11b8619018a034418982650c560dcc34c82eb09e6007c0c882ed1ede061c2ea456591521b7c57e42eb8016010c11b8619018a0344189826500fa18ac874800b008608dc30c80c501a20c4c132807d0c5613e42b24237a45a08da049c6450126207a11bc90900861cb497d807d02be034426e84d9199e24cc0a993af05d60c9c195830f0bd2252c4b982370b1a08f211bc07d09b2154411b497388de057a4a5c45308da1c844bb89b110ce27344d088fd02b212741e184b30a5e4632499c37309ba002c062846d01b20d9c5a78b7709f2164c10188b9115222bc45a8845116e0dac04b8b491921242602180d10b32333c23b40db8b3221d423b40d192124bec068807d01b624cc06e815e92670a3c27c8377051a057c236820281b7034403e815f051e22e414488ab1182167c06d872092130344194807d0086057c06d814e91cf218c46fcf6f0fc641fc40a489d80323d0c7c8881e90c713e433889371152247448d8d5909d60a946a3485f971e2e5c457480f923623340cb88e88f673c744af88db032e23ea3cbc6451bd2230445b87e3108a16040208de08f0313d438888b7137623ec4db84e714b240ac0ee8e8e8e232b5c78e8a59151a05fc35ac1dd114917561bb8d8d0baa2d5a176c4f90046205445488af166e1f8c00a85d482f3002c06284dd0b5a05e41768835103e20ac41085810c8a1e8a176c2ed12a624644a28581012a3dca176c0a31f463fd48688093109d05e600580c5138e251c4d8892d0b022f3c3d141119f8e43445ab40d1867201f4021800b000e044406885690ea20bb45e0853b02f20a1c06281ca882f0dcc11f8a9301463f1c7c98fb10f663fd2176c04311be23920bcc07d0672105c068c1110662010c0688613092a491a068c5b50af604441988339039a0ca403e804309ba002c0bc82850b5a031492392fb0e5a03ec31c861902be30b422982ed102a22ac45c8cb501a10bb619484dd0b5a18e4948826f25621b844e3882f128e258446e82970b86056c16182ed0d691b8600580c50c32069602c8c2d0a4613742d684f5003a06943a34297938e139c4e1417989ba164c1fd84f502220cc419c81cd00fa001c0af81f508a62ed45a180230076014c8c4838f02f2205445188a9166e22bc3f18207002a4d145d0822f1ae905e601184f51ede05e46c18da50a0231ca0bccb411c062cf2088c3310672073403e804309ba001c0bc8297050a1b8447286130b2607d401184f90ada013c0888f6f07461c1c78046e1852e0a140bc807d0dc21c423bfc833102e145441c47118662184c0af84530672073401184f90ada1bec82586048df709bc46088a9108a231459b86df0f2d1b8603e8297050a05e41988339039a137400385910e02177401184f90ada013c1cf87070eb633dc7b7869d8f0222ca322cbcf10c620aa302c007009e233442788a9126a24e43f680410a2a1e922c4c671019637a2215c92311d222a449a852b1a01105e27c856c852f010c194800b19960a5c062815309ba16b40bc8339000e01d40f783310672073403e8007009e0e7c38383730086136427c842b0ada2e4c388863a852f05e400580c50652010c0a9801d000e0cc419c81cd009e016403e829109ba16b42e28241052e23942c7863903ea14ec27c83a30e8e1c1c31d877f11650a5e0bc8291048201f40af858d08dd08de2b4823684733ba411c9025238e40ea11ccee9148a08e48e38f08848b24b448c8a93047d08e677a8ee90466471c818423789b215341bb84dd0b5a11dc4f1880e82f3002c1458287018a001c1988339039a013c03e839f000e0cc419c81cd009e13742d680430e0e05e423b8e3482f313742e2866d01d21c4437d8591240230c45428df080fb010c26e800b000e131403e817907ae0f641b28239046e0ca419888e50aba184c029885f0e0e09142c4828b19964bec9b54245803e0ddc27c842b1ede3c0211bc1790472007c17883d9000e0f5c03e8377008606341228297149e014c11b885f085633ac3838cf6852f09142bd817905e208e400f818d07b2136400383d700fa0ddc02184dd0b8a17a42f3889d060a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ec03584dd09b2025c968809704820ddc02180d101b61d44667827b00d601f40af84df09ba002c26c830524a20dbc66580d908da2d3c98a84f90bce080c29d8564812f01ac0218675012e0c1455f409784820ddc02180d101b61d44667827b00d601f40af83df08de0d9c04b80d9169e13e4431820310be22ac456821d11510f7e13d806b00fa057c02184dd001613641e6c46d018a19b4937427b81b601ac03e815f01a2010c26e800b09b20fd49ac84110ea2333c0628ccb0cda4944193921a840f2d248728aaf206d0696120882f106a207c4138839105215fc1b58b4921c9036e1bb80da82b30a0c714879881b7010c103831300d613742e280d100fa057c0d280db0b5a4ea40ac827b106a11bc413801f057a13e440a8de909d60e7c5cb822f04663d0c0fa9078873f40f46ac427b808601ac2e280d100fa069418984dd02be036c2d693a9013a114c13d82ef803e0af60c68191043213ca13dc599004613e415e897f115e3dbc13d42bd844a137415e80191bd219c413d80910b2219d443942bd918209ec00a87e284f709ec33880d30af61a843d3879882b3010c103831300d613742e280d100fa057c0d280db0b5a4ea42cc809d08a60af41cf8159126e207c48e828305de034c35087a70b82138c275801f17b10bbe00a87ec82b301f40af8043062601ac26e85c501a2069406d85ad2752166404e8453192608ec59082410542305c15f82df05c215ec0fa83cd004613e4215929102b20bbc4bf88e3118227644f3851516f50bbe0ad879905061e7c3d387a924d21a8406983df0dbe2ca400c8b0912b20bbc61c43df8c02260c4ee8b7b1189056641a881b104e204440a883310461dfc0ac83cf05de1ed21e6c18f078315a4279439f853a249a15ec043040e0c4c03584dd0b8a034403e815f034a036c2d693a907f611ba14bc8cd032e246a103c5c50086034403e815f034a48b406dc4dd0016333c5dd80c506ee4d6423680d916ee036c5a784f9040622dc46088ab117222a44648c5705f24a7c2eb41a5808601ac33684dd029e136492885f1064e17a403e815f09be002c244923f0822184a06fc94311d614bc4ab406b80fa01ac06f83770769037e02182070e5a0c4c068839f0286098c3b38059034a0b8c0b0821503f2125436b8a4f01f64bec07485c509ea073c01d8c9301be0af418b874708ea0f3404186670f761b840f08f6f128e0a5c9328d66873f01ac03e82ac847318ac132420780d601f41bb83b5008601ac1bb839f0782081c03780d10472333c0d292fb09ba0f7c380853b0802324c2c84401803e2ccc27c921f05da1b840f0882f0b1224b21efc4d90baa152a1e0c06b01a201f4021800b028a050c06283bb0ea209921cfc1a501a2324c03e815f06ee069497d804307be11b426e859306ce05140a180d90a4a2d3c27c8203116e1c4445441a580d601f402181a502860ab61bb83b6834b0ddc0d2429d89ba090411d86090b1d06960688043040e051c131806b00fa06943b383b4840f01ac03e83b6834b010c14e80d1199e11dc200807d02be11bc1fd820700d60e9497d8007009e007c0d2823b055a00ac20e839f1f263ec45328efc873f0e7c1e0441d9022205c02087d88783368c3288d90873f032c7b18b391e950ab61e08de719fa032c6f141a5834a10749b78364853b100403e815f08de010c0688ccf040e01ac97d80e9000e171418987010c3218e4027801f0a760ab40c684f302c21d1c1cf829d0ace1c1c67780150781100610392fb07bf025c11cc0d109ba120c916409780fa057c23684dd16ee164c1b380d10086333c04b823f0e4208e41ef80da812f13742c989c7128e219c4d8892d012e0ba62c087a2840f01f40af80d10086137424a820705d211b411d82458b26184a11cc2450472096c8e38c7f046a2b944a243c1905e2084200823e862f057418b42e980861cb418980d1040e058407d80fd00d601f40af837705d2050c131801f08de0ab618984dd240a18e429d84f303220ab218bc15b0fb10ba6068807d0086002c1dd86190b16333c06242ad80de086a103c2e70929061e003820f00e901ae0218187028e03440a1826325f603a403e815f08a6081c035872d162e0e7c17489c710ce27344d088dd0782263a0d2c4dd09b218248f6406b834a13740218187028e03440a182630b5a01f40af8639055a0584304858f08da01ac16ec01f031901ae03e81a509ba010c0c3814701a2050c13185ad0c720ab40b086090b1e07d40af846d06e6008c27c829d03c201ac45c4207834a13740218187028e03440a182630b5a081c31c82ad02c20b9416e8590840f010c0c3814701a2001c26c85d50a9228dc03a41a589ba010c0c3814701a2050c13185ad06e64bec03e815f08a613642e281a508ee081c44a921f062e17542a48a3713c6452c6268fe68bab137426c8a4f042e06542f4431789ba16b423b89c7128e27344d088b9125a09dc17c84b321a218943e183170cca138c2e042078086061c0a380d10286098c0d284770e5a01f40af84530b8a17544e3894710ce27344d088dd0c8209dc0ac82f909660b3c31287c30f92199461c85c1040e138c7b589c28bab010c0d2872d030e051c068814304c64bec074807d02be001c174804f073d0ba61b984dd0b5a08fc23b8453000e01542ea870705d117564a9894312ae) (ReplayFast.packedGroup 6 0x3d32095c6991922236a07fc4dd0b5613642a8837509e6278c0c8861f1156230459b88c90b3a45ea04bc4f303221e9459b8e3a8053010c01480b72726025a06dcdfb1c2a08c47204097808611ac026c02101c100a601480ff009a0b7c92382410b1a1252026c0ff00520b7c32480ff00520b7c3dc8367003e03fc215819111be00a416f822501b6010c26e800b0256302c98783f702be025c094814f02a2176c133803b15fe016431c8fc3071a0ec429e83db030e013436f824f158a351a095c01f01fe10ac0c888df02561bac1ce409782be2fec04b8bbb088e054a1cec36702be099c0c880db115e22dc22e839d07b222cc1ab8d8084cf06446ac8d75115e2cdc96f8f0c82570d9c00f80ff0856064446f822509ba099c2c785f3025635dc6b78d591a96070445788b70a020d5c290442b97563c0a095c02901fe0b7c06d812b04750e760c888151156230459b8283085504ae00f819108a613140218421000e0ce41378ae10ada04ac029838f073a205445588c1166e10ae2c58d66873b37a41278d8318ea3682133c24101fd09166df8dc104a6373a0c3c01f08563dbc127868723dd03fe01484dd01fe0b9c0c38244842f13cc3a94187808600a40c380ff066a1cb418980fb05ce036c10b8b4284b313cc2de83da842f03a4173801f062e001c2e2825900a60f645a9929103220a440b081f90df2085a12cc01f062e293c0e6820f252213cc0fc8215042e3dbc6f4824f073e359c9788918842f22ac45482591159061e014867501ff00a426e849501fe164424a804308d20494267841e81ff007c26e8595248e2ae41998331031a239a014c01f01b61374003802900a2013c13380ff030e165423d8217039a4bb4198839c88f7024c23a418780861374234815f0732164455140ff84ce001c014804f00a200ec00f80db0086136452782e5111e07340fc8215041e13dc07f833507320f541ba81870a9a054438089e30c3e2cdc8ae40ff89ee007c0498de9102a22ac45e88af0fc6117413a83cf01fd099e0038029009e0a84570411f89ba163c1204029823e099c4b8801f08f600a40da80db080213e415092ed0e0e285c3ad4475803e13cc07982cb83220a42133c475023e010c26e800709b2099c234815f07ae0f641b28c8b0cf6107c2c88609260617c43368ba7088a2f0403a42678126200401441d18f2e22a2079c01f057a13e46f482ec8053073c0e8811f003e036c46888d50fce211c3818465005211ec451822511aa03cc27c88e309d6450a079cd171a3a34645628d268053211c3c288cd1a4e345c6768d1b1a3a34645ed82cb0a0200a4125821d01e619520e8c11f01b6208424188270fb20f44408801f062e01040e8847b102a3dbc139826688f70a2c150818c83a31f644088041040a06d441383d1003e0c5c40f81d11ede205425e818d06520cc40a89303106a016441186410106199c23d44bd8666084498188188907073c40b441d803e235446687030ce1099e5eb851483a316bc678822f19d9047e00f80db08ea120c2b382bd03220864198828b09c607442b4811f12fe209c49f88590fe6247402080910d3219146ea411f81b611d42418567003e0af4145819109c6086419881d10ad2047c41a880710e6137c49b820504cd047e06d801f0b8a03a423a84830ace0af4137828b0322138c10c833103a215a430083170c82118c2eb86a10fb2107440f820504b2208c0818831097a20f4380811f0afe20e2350c0150fba1fb404886990c8a37540df8f088d33375c0df8f0a8c8b094412988708c0320843f78851123202443d545d78baa16bc2318641062e162c3ec881107a214522eacd49037e33ca2d7cd4b037e33d22c5c25104a647622b4c01f11a2238c46a8785119a205c3818d191a36347411882510ed9159e00f8317118222ac45788150fc621143208283002a0f445208515859e0814020808719e61c2c67a4483803e05dc7b784f91e02120c26f84eb10b21fcc02081cf11a9137e40388730082073c47144bb92a613ac49f4483803e05dc27c8f6f1e0211d42a980db1aaa06fc640801f02ee13e47b78d671ab2036c021842109ba1a1c128816d0b5618ac79183130d6e16bc0a185051b1a1c7c687447581b61002215c01f09e6064445588af102a1f8c59b88bd002a31246b38d750f12094435084ba8803007c2798191039e1004457881511461f8c59b8845002a010467c4401839e13cc00f8f6f25623564780841d049e359c6d281c511c61f3446a88e111a20f3c1298647038a00ac0ea43df840208343f443cd839e37343948b0b1c15024e3228093109d0dbe0228a170f49047e41c811f102109ee18781ee81b7010c37480bf04d2169c396830b04c60a2414282870046239419880e90b6e2d8400385c509f201f40af809708961214987861308260734068805504f60f5c1f8870701b509ee003805509f21c1c06d88b50f421e0a06dc1e11ede37a46ac8cf919e646c467840d1800e013c1d04097875e0dd203ec4f909ba11a421d843700d7164c4354043812e010c06880db0ea2333c13d806b00fa057c26e800b09b20dbc304930304760f342c9436f89ba002c2c7859108da08ec1938cca812f010c06880db0ea2333c13d806b00fa057c04b83df1266491c33a82d906dd0f7e26c866d1542053a1b7c27b00d6137426c92d0812f)) (q (ReplayFast.packedGroup 6 0x241c47a851715fa1b82164c1e303be36fa10dcb2905920f2a04bc08304e2010c02080a500520b7c04b820502be0f5c10d4205801611ac0608204812f025c27c8c8e812f0d9427b824f04f21c1c26f8df91c3a381c6e48097069200bc0e081d485bf0104014800707720642041c0410052001c04182df03220f841dcc071077114b630982cc877313cc1eb83b887c308440c6832903dd0b7e0218041055e0f5c27982de85c70774817405d90f601743f342df8106007c1478f13031d0b26479890d09ca241a157c15f052f11ac00f4083808209c40528029000e13e4789808300e20a5c16f82e71ece4af412784df03c60b8a14bc2710082029401482968107137426c808303dd0a5e27c800700e20ee41eb8259049e137c38f861305c6078c7b34271801600a4021804107aa057c23580c108d2007c138829d057a237c27c807d0ce221fc48c88a9103e027c7cd42718052001c194833918ce2e0a102c46908d609040498421004613e403e8de9115619ac3d14041805227b40204083864e184c91d4041814a00a400380790a5a03a436b8297119621f447b88eb0fd2055c17b84b5078e081409f86bb18c2199c041804110920abc38f88e9059209c43828c1f181a08c460242af801603040df85bc852f1b5c29680e9000e00a403c80a507be0f8414b82af0e02225c491887f119a1fb425a81fb078e4ba435d8667037e020a380c00700f20f7c24083e114e2002c0608702852f001c03c83df07c2002c082870b052e1c7c06087008e3f0b7c44b471183be3ae2385c8d1032e24f2381c7010fa216e2380c00700f2120405d82511d3916f67428e8707be30a473343e1890208c41f043df87be3a4a1f0c3e11dc114b6014858d000e00a403c80a50e0216f4003802900f20294381852d0e16232c43e88f711d612d417b815705860a9473d8e79180604fc12481b725411c2e15281df1cf514b63e988ef12ba14b40ef8ea323963a12381ce811d263b84152823104421f4c46988ef2366066c8e847019d0e120446581c11d591b8612088e88daf00a42c645bd805202942de86e085c71b5c17188e88dbf001c02a80790dbd1b8600380791572015436fc58d0e0e371a2dec6df0052010c2de815f08d2385a2dec3d913c60c1c1598b530b7a0ccc198818e8dbf001c01480790b1a3b3a35bc8e9124601a443f46a184a609547cf46859102250c03488ea8cd712e479d8f351e163bb45378f1a87832ea424088f683f3077c68240a58052001c05281d700e2010c0fc846b003e131424f84f911be0f0430090e1049d18060ee8d0e8783010c0fc846b003e127c46f84f91ace093c02181f908d6007c24f84f9098a4382052c04303f211ac00f84c5036211a422981cf007600a40528601042a0f040c84601803e06d427c88df0c02360c1a4866b0c8b223c51b460189f2187c107856b049f093c59b40a5808607e4235801f0052001c24f80a50d0a180430f824f0a7e01cc3224685808607e4235801f093e237c27c8d948cd713e446f801f1aaa001c03887e911e623ec40d88a51a1e0824017934f2375029602181f908d6007c24f84f90052001c1d280730c8a2294052861f0a29191626e84d90a4a48ec3178a4f0a91187e479890d09d62292300c8b5114a14fc59b449f83222ccc27983310ab90f7e0ef8e848797241c3f488f507be0f2c342866a87c3077c75141f983f2293c1f082e50f950f860fc82e507c208540e643e1911e0f8451b81f9149e06d424f86010052008414046018052001c038802102be06041ea860117a6078c3f4801711e518061b2800700e2093c28a8d671b0614149d340af88c602ba1f0c1f905ca293c0e78029000e136444785670a4a15342a584bd02c60f541f04567a60e01ca24fc1f905ca293c0e7803b0fc64adc45e83d3041a00a443c85c5114a0174041867d0f7e318424f85dd0bb622b445d84ab01ea4ba224fd323026e2322171ce9f03be3b620fcc1cf000e057c0fc83d915da4b22140c00700e607c40c0856717a61454681817f1a0907e60af8029000e223c0fc83d500e614941ea84d90a9a2d4c30082150ea6063a0fcc1cf02be0efc01d8029000e171402882e3039a07e419c8215041e1a8430e8280859b137426c85e717a217a2140c645000e01c426e84f50b22127c35b82810c3e265c49084e70dad0a06948889913b2200c49a89dd02ae0bec1408083059a462a30fc4dd0b22187c49c89370a26139c76b461f8dae139c403861f13cd1b5e7558e8f04623b6a35bc8e9120e24443f4861f11e9127e26f81e311d2241c48888f5121a23cc127849f0a262952350c029000e073c02882e3039a083c10a8339111e057c021800b09b215342a183ad00420994324d081089d191643c87e3114a231445988bd1152017430fc2cd0a262faa300c5bd09bd175e21d815e8b7b008427a800700e2159c2de88a5117a14ac45a45bd849e14522d7c33901cd1656279819105da237c6ac824f25d619c47808da91aaa359c13f891d126e1d04232858a8b1b029444687f900ba23da2b4c8830fe201744774567814a078c47b451597a6343a26fc4f70042137c1278d0120ed137e27b800700e221e43f188a5166e484225ec0290016001c2ee85db021d125626e85aa890718642d5447b8a32262a1cec3310c25099e1288eef124e08744af418784a6) (q (ReplayFast.packedGroup 6 0x25e3098083008e137426c85e716ca17a2041c04701a20104052802900861084005862f0c56304404b819506720cc4147828b052203040af84690362491c25e930f0106484c228853b0a8e0ecc27987b30572287457e4195808601040688047014a03cc23582ee825704ac5e1857d126d03ce00384d902be08f42b08333042221742a64097808218bc02382d905661774068822717a20a4c3158c1100860294014842109ba002c0798339051e0a44060815f08d206c41fb8a3f0106484c29d839b15fa025c23d40f3808218ac02180d109ba002c26c8195042208642a682bd003e11ac0af8bfb07aa11241b28adb07ed011e06880410052010c26e800b000e0ac416f80470c5e18ac2f2821b1822041c23480c105660fdc07983312426063c29d84f2808f0294068804300520104158825905be131411381b108d2131426e800b000e013c00f841d057a0a1c06085ab0746011c166898a84b3001c26c815f0ace0b2412c42df8562034402080290086001c26c846b0436159c637854b05930c0c600421b81a201040528029008618bc315821b02bd0ac602182b1059e136426e85f10016001c0148105014a19ec1648488859f034402080290086057c167832706660cc41489317031d0b261b384c5086e10e41cd82690482001c02a82cd0592257a166c00700aa09a412082df008e234447182e91199011e13482410d3212e448c8851008e4802164c8db124e251410e8698856300a40688041014a010c317862b1eda086c0af846b048211d40218029014a0104068862f0c56086c0af853b0a7a0ac215cce5b1cc2394c72f8e4f14de3942158c46906ce0e6c36f429f87ee484a079c24106720864079421b800e13641df82910666158418f821103261534027819107aa00443838613043636ec400805c852313147b6800b047a0a3c0608bfb089d08f60c9818e81a3090406842058c7e19044f3413783c24b7404f8b97106a209c12a82510cbd04ae2c18bc281a300a4021813701a20ccc095802102be06c4234846b040a237c3388082840b00a40218469040a4c3c923412b81a20ce409b802900161314010908104790346021812b08d60344198827c81a3010c095846b01a205840af80410c5e1364167830304b3152c0e1c3d70aa1034609b812b04b20104021846b17f600a426e800b000e1364194826f01ae070c0af844901a2107c30983e906ca17bc1cc87430565034600580410a46029401484dd07ee4c3c92382b3059e176c14880d107b214f436f40d186ce13e4431885f077e001c948824f231203442b280551bd24ac453f855b17ee28444fd878b05860a7c61c429189f2001c1eb83d5049e1814383805514b237e212cc04308d608f20e1c4dd150d04ae09b82910046002c01480c10082010c09581c306ce058411e820500fa074412c8375086a0ecc5cf853b0f02020a12cc12b026e0a440b080430052002c060823d040a0b6417384f9004601f426281c306ce0294228930f10c615b42b28de903c222740658826847b010402184dd17f62a1c22741d185ce0b320e1c0410086002c234841f08362fec1b283e903862fe4227412b826e010402184dd09b20c9c31781d1025611a420d83e90571074601184dd09ea093c2d5847511be0bb41cf8687123104ae020862f026e13742d580410c5e0c9c0058029026e030429180430b8a04ac92382b1261e0c5429f9212826f01042918029008613642e284f9026e0744193862f0612152c2a883d7066a2c0c0958023248e4c3c435423987aa0f5c12c41d180862c0c01181d108d2107c1b2815f07b20e642ca41d180862c0c0118041026e13e4123842106ce074445488c1102a22dc33880950b022d2c7938f49159e3d020e8c043160604dc6f4820301264c3c33a9247059a0cc411c413797f610ec21e826882570d9c01184f9012637a45a588a9115e21e446487a1116e211430d8a59070e11740ab84b7026e12745884041814a010c020823d175a04ac1948339050e0a240e882c9059a008c0af833508a6024c27c8de90ad61bea164c39d025509c6491852f11d1074609583310c2600a409583290086010414384f90512008c2628331175a08f405284dd000e136416685e9009e0acc34d841b01261c946f481d08257010c0208bad047a091c052842109ba001c26c82c906560ccc2db8265017210fc222815f07720a4c30982cd0bce11c420d809304e23d3c02a836123ce04aa1dcc04100862eb41648333059f137426c921a85930b2426c84dd00820584180921a828312dc0a042c98082010c01484dd0016001c26c832704c6099422282c905b60b9c50c85f08593010419382650086098c22284dd09b2179c98c85e884e30f64079423d8086137426c92f7050a1c9c196823d0b4e0b842f44041814a001c13880530081042611a8ae4812f0d9478e8ad7192231fc16f8cbd0462220449f91e7186e12ac08440838016030443f8919124e207c04f8eee8083171402180a504e2020c02081f100b21c1c1b28241012e06de56d81b7124e29a450b8a7e836f480461882351be1025e120870706ca375c6f08ddf1ba6376428292010692474446687ed123a213c4908769059e07040db835717d6161a020c0830086010413880a50052025c16482ae85bf0904490894105d2265a164c3d704f21c1c1e682c91196) (ReplayFast.packedGroup 6 0xd243264137869a195a094c255214902960189016808f08bc7494043861e0c24060404184820b2a014c4dd00861084020804708d211ac2c98129074a00a40eb8c1705424ad414e85470a7e07b41458bab050a16ac12783b30046237c6d58d671aea4d046c6402980821374021804708d2163c3048593014a11ac01488cb047623cc40d828b1756008c452861f00320ae2014c04109ba010c02384690b1e18242c98029012f0a2c11d405584ea0a0c4a940298052010c023846b012e114c020857b014a13e40118291087610f4351826903f60ac4948824f00aa04dc43c88c1102a22ac17d82830b86027c3d48f8d037a30e209bc047057207ec021846b0052060409b801903a10ae622f8d54826f09a44098137104101561588047008610ec21e826908d6137402084690b1e029426281b1000e13642a5839b097a19d402a84008563011c02184f909ba01042348593098a0a842b64291808e04a4014800700e22c1a0e8c043008e4a44014846b012e010426e84690b1e114c2bd888912f625fc41382fb0a520a0c2e189870f52177461c82c312b104a602084dd0086011c234858f0c12164c052802906ea13140d8846b000e01cc00f842b0322237c02e858d03a234440e08d0280bb48f411d4047814a00a4003812900ba011c029880b048909660e28c2a848b21ec46c805f0fcd011e5c8805d0522210c09480590052163491e84d90a9218bc13280470086002c1ba80210c910176094805900ba011c05280430842001c0af83d707aa014c010824503e2229446588f5120e1fa428b80450f4909161ea836507ae13dc010800700a60e941d68245114623543f388e111ae491400b84e925ae3692122c4f70042001c029937d048a13dc010800700a622bc3f19049082a01ec1c18e06848b4df41b2824512de0dbc3f94245a48a3d0c1bf837d037e33e2094c05d008e0294003812902be0f5c1ea8053004213dc1b28245075a0ec4068424587ae13dc010824503e2229448388f309d21452122c3d506ca0f5c27b80210576091445188d509821f9a122c021000e014c9be824504b222f445787e3116641241c180451761091627b8021000e014c34e824506de145c401424586ca137426c833b09821fda094c129048a0a4602e80470052001c01084f700e60a040f888a484b327c43d242458252017402380a50052001c0af802107b201cc0f881b6825304a45c88129071e011c020802900861084003884306ea008427b856708924b141278d0f1d821acc75b41298052001c2b3804702be029426c80070a4600a41df8259108615242a6862f247a233c1328053043621ec46c88d1096a435412282f70d761c1c09f80e90251086e10d8dbc84b3001c010855f06ea0d9402980d181a2074410dc1bf0382372a0e8c8a311aa14545e99234836f001c02988a5119623d41b787e880bb011c0528029000e13640eb805d03a201e410d854d02be00841ec837506ca014c0db421b8436057a11ec9e31d9d089e11d85928437001c01481d703a201e402e83df008e029410d83d909ee0084140875f1145086e003805306ca03ca0e8c05d03ae011c0528029000e057c13c83d500a60d9407983d506ca0084052800700a600a413c83ad036f034476680a50382228c686817d1d3903467448dbd1d16340c1bf88d480bb075c02380a50052001c26c80d102be16341eb83d500a6152c01480a500ba00840eb804109ba07740cb85d50ad2237c2ee858f18e21642068c1e3010502c6767808383ba42d202dc1e305c5011e014808303ae057c13c80a5008e001c02d83d500a60d94079805d03c61ca40df81c520f9016e02380290106029402d80d103ae09e405840d183ae09e443d88d900d214ac767405b8052020c0eb815f04f20294023800701a2016c1eb83650b1a014c079c3df0ebe235c76f80f183be3a7202dc1d704f205dc003889911c21f544c9805300b6200a068c1d704f22e0c1ec88e1016316343af83de810702940418047005209e443e88cb01622e0c2c6875f1d1902c63f487cf119605dc003805311ea016e0228729008a285c6e58e0900b64b8a041c0470052001c0f8821103de0ca40c78073257a13ca023c029000e1364023808302be159c1eb854b042248f45b64083808e00a40af84d90a9215440038567234648f48134047805218bc3158047173e04ea023c15f09b2011c2a691e90ea6409a023c0290086057c13c80a50c563044317800b000e14ec1ea83ad00a6112422780c1051e011c0b080830e0e30ac46888cb00ba0912041c04105b2049424280b0808f0294003805306662d0c199800b0052304406080a5000e010c02085c50d360acc3838333051e001c02984dd0476164c1f480f114162d7c42b883f01ea214a020c0a50086001c26c804101a2011c120808303a2086c113815f06720864079804f0a9a0f543838365036d074604180d1008200a410881d1044f020c06880410052010c317862b0522057a10dc0d10106010401481d08107010c235801f010506564668817012a236a04bc15702b6204a041c00b0052010c2358041010618ac068862f1eda0304023824108d2024c15e8191066213cc923853b261e484a041c0470482010c234846b0126065404183290a59020e021846b05de0342023c0470106065404b41d184b20b3a0cac32703a1)))) (q (q (ReplayFast.packedGroup 6 0x104c89c860b1e8a17d43eb8c531c4a1aac808812506c1033600f80ab88d602ac30483cb069602ac08b8e25019a0d9a08bc443272502ae06480af0796015c1a484210bfe448c22184411f6a44849b4911d0bf6045c34b80aa815f0f2c05785ff0692033e220912108863ed40bb85fb0ae2411a057c3cb07e2110c9c9801f07e20f2c21a836302be110c9c980570826182c05780cf0a420e5431c86130c7e17ac0658b510a3a20dc2d991750bea45a231fc83b002a2612309cb5100ae367c6cb85f51b3a184c6ca4639901a1f6c2f580cb1b3e17d46cb45eb9f9e17d47eb45219da2366c719852100f61f6a1cacf531eb6376c6918e590bea0e521b1c3f1019e0d8a290cfd31b36032c7ab451da2c6456c2fa915e899f20ec4f4880d130a277c00a84e51b290d8e317836287e30d9c1a580cf019a38921cac07b101903361a5913500ae44f41e58413227217d47a284d106ca0e3c82881c9046a1482057c0cf0796015c1a5859908821114337913d226a38941b38413071244e43058f45272600442fa883b130a03340bb834b09a241444f481c918c602bc28e86c486c3044c43b40cf8796015c1a4834b07e2110422284370cde443c96280cf06c20e261a58d8b226a44f489c85f526ca182c2f58f44819f0d2c1e58441226a015c89e84370692443c96291390bea19bc222803b002218fc1f4815f0c163d149c983bf0732275c41d899b130a033c24983890e560e521f8c3cb06960fc426786390c92414432684390c1318240af464d869644ec0bb8fbf06963d1486e82550a8919262219393003d18e61e58177069217fc890911b208e110c7da909b04b607048ea44cf8692133c6c046138b6627a21f8c34906960fc4267910e8bdf182c89c8f450bea17ae065883a87e30d241e584cf08863ed489081770842426c12d93010daa1a541f845e3869215941a5834d142644c22aac34d06960dd489843cb869a0d2c898834911e2159202bc34901ea15945098056873f077458740f580ae10d45fd80f4865f0cbc4ed898109d2230a197c32f1162139445f432f89d6139c4be40f580ae10d40af839f00ae10d40af844100ae0f2c1ba83d709e60d2488c911d223e4484197911a80af03d41e5834b0aaa3d14828834b227244d411a85e30382015a2f1c5eb052617ba2aac55506960d2488783e906cd0d861b0815e8aab0d341a5913081eb0d341a591310aaa00a407a930f090a11a40af85e316264d8c31c8bbb064e2dd207ac34b0af20d248878555005218fc23483e902be178c07a86131776142494945e386960d24304910e81eb0d2c8088f450692443c0148e25024a044c43680f510aa178c949463f86960d241b3910e8c270d2c1a4910f08d2057c2d3860987320d922d3c34b20223d147128125022621022aac62b0b4e16641a6834b226219fc21b855502bd015e02b86128bdf000426881c10db515561a58349221e44dc89a90dd06ca0de41ec90a7226609442aa89508ae33cfc2a290d2879718241e58029155619241a4863f201218242ff84412242110c7da84210ae23ad409785ef21a515c631f8609079615c401485ff0b1e0fac34546498cea0d2431f90090c1217fc220912108863ed41e5842121a617fc014834904aa19240da8b1f0d163ad409785ee8c9300042688b048c7f4b1430443cb8c124b141e5462fa5a60dd21e5c6090692446c2ff8443088244847da8e1b0692411c0e490d304aa0f2c5ca4609869a0d2c89883490c124c442b2456d84b615b2304c60906ca057c30dc3d506e918261a485648c0b05fc1aa45fb8692095486945f1869a38b46c9807b1d9117be15286888bd310f40af45d5a3563cb42ea8183213d179e901927d03322eca2f2c6350cf1177e61982ab054e3ffa2edc2a719c917560be8f2c8b87341c0ee8d5e8b7b34cc6a092991a1116560e281c11be5160e11791c0830b0a0c06940d588ce199405e829b030a03522b6c12f03ba1ec22b2c34d222d156e2838380807f00fc38744058aee0d4c35f8127140249e2166c3a717fe0b3209bc425080a04da23ec50704a60a9c23e4537825e2c52296c34919d114ae014886e86c30e641b04517816e053a28ac457184d13d645388a5001d137e1a89240898312d409e44bd895a0dac22b8a76891300dc03c40ad805e4d2a033c02f03ba23fa032c02b0cb9018e1a580630f6202b45a6869300ce47ca031c34b00c61c8c1b8806900ca243a031d1fb110a018c0ba447b8c4211d6243810e88c300043b581a9835206845f8441d84a6107222ec17f08b9117e280911a88bb46f465d4455944a4cfa21dc34d15990bee0e082fa883b475c946440184a632c21f8d3a51e7d04a6128812887bf00bc8f843cb9e7e08bc823437989f20de427943c187821c4474c43c183ba078c85043b987d2322a09acb6b0269083e1078af2875b02ac5ae817487470a9c2fa8a88873f4aa41ba41e785fa079a1cec4610a6d0e1e0158bee8237056c08d42eb88aa0baa12ec27504b90e0e0ae922486df0ef41e0431f87ae0fc2174c2e90bbd02460488708862b0d2c71342fb805e3ee2057c3cf015d0bb61e885fa85d302743e0412b87f604aa171c5010da10b7e1e38f3282830bfc0a042cf87b20e6a166c5050eb90b2e18593a88573084c56042b1811223b214ec6c914c10a4604480c283f7073c10a92c883a3) (ReplayFast.packedGroup 6 0xddc1de438982be0edc235837680bb233c02e40ed80522aec07a4069881201a2058c3890a5e0d1a034c029091a002c003802904860fc4443895d016215c407684cf11de01a426884e781e23b3a268c46b02be13642a68c6f23d20f64456802117a60d941ba8959246a343a267c00b000e221c4ae81f10a7a0c442918967027625a427c84e70fe103b6058857108d600a4121896312ba002c00383f1110e12d44b684d105fe07c491e851d0a4624f426787c70d7a03b407144cf8052090c90684c18b3a25a2076c09d119e0bfc0148243098203b426745718052090c4ae8961001613741fc896306e6317c1b5895889cf22b402f8bd309ce04c21f8c14d0052090c197896301620fc45d3896d09ba02dc05a89610b6224f42d0901f22ea11fc8ab43f189ba002c0a680b707f102c6014824309b20fc406185550aa210244ae88ef15f602c22b2c1dd1d9d155600584d903e2010c51440c38052002c5d380c30a432acc060451d89b207c4467923d00921522268c0290486257426c88ef0aa22bec0348ece87e300a4121800b000e0fc4204882509a212344b144d18052090c4ae800b000e053444384d111de01a4238851d127a027c738451d8052090c4ae800b000e053444388ef00d213741fc84d91566154457d8ece89a311c400580070052090c0a68887119e0fcc49e809f1ef62d7c267d24710a512f607a82a501ea00a41538f80882700a41538fe8881303d40148abc87e716dc15143f1829a0f2c014848f01ea090c005800707d6258c44383f107e611fc7e585db1d910fce76a812f1fad0fc61e580f51ef6339473e43eb80020f2c07a8029054a0a9c7c0874f1d050f2e014848f01ea090c7908963054a3ff21d1cde91a4a34845c08d1e832f301c4a14195832a075c0cb88190743257c04a891a872b13cc00f8191049e237c6ba4389939a0dac4c343638b3a42621a6c4f309f214fc00f83e0869716747d8434991ea23ec1ab88f2868f23dc47e836b11e50cbe014848c81eb000407a85070ed632a480141c992ba26bc2e489aa82ab081c48d412589b215441b74119965a030a07ac02921ed00162148005234e1a448c88371074a0552067c50500af1974000c34900ae434c1a480572136033c26880010692015c07a86f30696443c12982512242045e2888fb481eb0d2402b85e3054a0a9c804912301ea4bea089c22f1e8903c60f180f0819f015c1a480cf03be426a067c34900ae44740678eb503ba426a067c34906964da4887405780ae0d92066c029162501de03b80c6815f2a045fd40ab8e5e073204dcd0d03ba359202bc057069a026c1a583772261026e1a68057068e02bc055811307320f6427b802122a2364c2f880cd0fc9015e02b809b068e02bc08c80ab02260e641ec84f70042045c76880cf1c65045e209862e819f457c6cd807b022d015e08c80ab0af6015c08980cf07b213dc197851c82330ddc04d40cf8af6026c1a380cf0c5e044e0d88346819f026c221843502be182c1ec84f700424d94267409b869643741a5811300ae44f489a8347019e023404d8b6922720d2c9bf905082270d2c89a834b068e033c046809b16d244e486e8f4504660fcc1fd92fb0741026e1a590dd06960d1c04d92c52271026e1a580cf090a44f41a3838f09a2026c89a81b10bea0e648288e2504621ab204dc57b0392033c0578b710696326464a808d01360fd42bb913b04aa3d141198124813715ec0e4834b019e121489e80af16e232641a3834d07f64bd47a28399046644d43058e25022617d43c88985139626b43468b870136028c08c8a9c83930d8c1a3834b226a06c41cc90511c4a07246698f4486c70d2c1a380cf011a417c89c8f45239e08cc376875706ce044e1a580cf090a44f41fd81130b0d04961a68241124a24bc48f89290786102425e41138bea44d2067c347019e4bd41b340cf819e0d2c1a383991c4a0f5480880af1d7e3d14092811310c21f7c02f80610b4e4c4c42540cf815e0d1c96a8377029a02ac02b81b107b213dc962860b065e3b2c80b8fcd0a3a033a1a3c3490696443c30d839a815f02bc1ea839b068e31f452380ae868f02bc1ea8349069a0d2c898856503620dda057c555015e0d1c1b18389081e0e541cc815e87430e8c89e43958696437420991391f7e38941a5839504a2429a1cac34b0e8241421c4c367015d0d8e1b18372868f0d8c1b980af06c60d2c045905f2272437464c8c95013a0d1c1a68389077e0e6489a8e2503ee40443c683fb1e8a0494089823310c221a442d87930bfa12f21c4c08b02be103c1fa878d09ba495a1b1c389088602bc055834b0042362c962836287130d2c1c483751f7d0e261ba80af07120e54962834b226a015c89e91390bea182c3eb9258871302ac02b841300420e221cac39500ae06c4262848d07ee15dc227439587d60d9a057c3490696443c86992e522420e5422183a11f6a00cc12a80af24b22cfa1cac34906960dcc88743638696015c89e80ab226a44e430585f5101a261400b88c686c336440658f4a830709444f74117900a1fd42728808819f04bc44f40cd83064182057c2690fa102ae05583490796033c2ff40ab815611a41b340ab822e0d2c1e580af019a0d847df8d8b0156015c962834b226a17bc89e436185760dd208bc0af0796015c1a3834b0886022c89e913506ce)) (q (ReplayFast.packedGroup 6 0xf644ac895b065e258c24984c30a2a11944b080b71045004e0148243002625b4253800700e201a2009c06904f2002c00380290486221c0348059013e03ac49e8269013a050435c80bd06122fd47b680b9115a20944b48467030a004c3f840eb8052090c260409f8002002c00380290486221c17f84b70132148c034805901ea48343e386bd028204fc04e8269127a094486780310a0e196413c409980d2046c0758029048608e4319809912c23114000812d047200a4319811b0486257403480f5013e05241749023230a421401885070dca134c8e5912d0d4e460496280f708fe45e2174c96d15f6149c1688966813f08e401486330486046c4ae809f1fce053c1878afa8473166401482430236257404c806900b21374005800705d225b42d880eb06160d5c05a882507d62b1c16887f1115a007411c43eb8052090c034811b05d225b404c896112ba12b402c88ef15f60bf490687c50e6a0eac4ac42e98052001c31b8a912445046e04c802909ba49e40148243023625a404c8961127a167c034800b05d2031c03788ef013200a426e800b09de0ab41e543bf88da2dda114c641046208a47af42e9800200a4121809912c2046c49e859f013e03d41748fa31fce00c495293848237027c01482430132258403480f50016001c1df806f06160d5c47787f10c6e02d40ff896d104a18f417e811b04ca3db414288ad003a25a4622891b002603e41148d5a823700a4121809912c2001c00583bf06ae02d4412845b00d201bc477830b0c6e25b417e84af0fe207fc04f80590b3225641e88015010a19f408d87bf0e8a189421883dd08e6122c4b143bf848e027c014824301322584034805901ea13740058007110e12c41df863712da0bfc0a086bd0f8e0f3c2cc920d09de4a141e543cf80164a0c13443bf800e01a41848070813f00a4121809901ea137404e809f04a224f493c826886af09a426e866d0b5103ae00389ed00f1027e014809909ba002c27783ca813300a4121809f12ba02644778a9112da01a402c800b000e2cfc03987f1029203ac05b82d1004622b4412823992ce004c293813109c6060204fc09f02be0efc0148243013223bc548896d0c7a01a402c800b000e0f5c1ea888b091a25643f8896712b6221c4b1815d041a124c25b8239251e118c4b4423992b6011432288d2813f00a4121809911de2a444b680f50016001c229846b104a25a44ac8283047224f417c825d06ae222c1a687f1003e221c3b780150322027c127858b1a5d0d5e0148243000e002c2358825013223bc548896d047224f417c825d09ba16ac2349213091a0fda11cc0290486026447783090dd208e44f64099813201a40eb86e904f108e6235823904d2098c1428287063b008c03e423988d211ac03480290486306c21f843904ca3db41428023115a13e4101409983ae01a401482430132208c235823904f2145c0af8313063908e601482430132208c49e81d700d203d40038251047202dc03840998052090c49e82f500d203d426e800b0192026406081490c6e25b412e815f063a094c2d582ad83be45ba12ec09d01ea00a41218453087a10fc21c846909160d9c4b4895912c6167412e8357055a4034897847f22490d5e809914f08fe4502156c27506fe0df42c5425d84ba42941bf90ac813300a4121893d01ea002c00382ad013e094412a88870cda0f2c18e815f08d210dc1b382e9218e0264852431d8052090c4b681d7216a2bec294895d07ae259a156c0f504723e7c1568f8301ea08bc77542ad8002288211cc1df000200a47f48a2d1ef904d61ab895e8143002c00380a1104903b61e784e50c8d030e6528627105d01a609a8069018603b411c8069026a0fc407642398016010c292823881db030c0f880690a7e48f409a80f507d60f2c0769313036212f425583f3003e13cc15e88df049e133c69885bd16320c746a340ed855a01a2061c13500d2002c06183eb079603b408c84bd8bd20eda1f5c0690052137400584ef16360eda076c0c300d203d4014824301da094425e84d1076e057c21a83ea89a300a41218069018603b407a8251097a137400584ef07d512f649e84ab04d102864b080a1110d12ae1db85d706ed03b60148243097a23bc0ee8e70818704d407680c30955133e00f80290486002c00384bd1a6e20944ac80150fe112ae09a806907e3007c1eb80f5005213cc3de88df02a3093c69b8d671a1e176c6d640ed82a201a41eb832f01ea00a412184dd001613642a583bd01da181c09c8269099e0ba449e88eb09560fc2076c3cb02a200a412184cf01da23bc0ef8564899f03d40148243054a133a0a8c13500d2007c1eb815106520cac0c6838989ee0d0e46f824f1b2904d603484d9026a2e9c989814d016e0ddc1c483bd07ae152a09ac3431cfa04d401482430ad20d0c07644ab854e07747414135868603b409a43f181ea00a47fe413583e2148c034853f00524d4c467832f0486002c003888712c625b44b384ab05fe144c26887f1026a171c1f845138052090c034895b07aa0e22268c0290a260fc6308896a868703d40148243054a0cbc1f88b5f10a60d0c2b488cf248d0d0e014824301ea0a94034832f07120f5c4b383d512b60fc4267852316be214c3f88343165e234a267c1f111de15a427343f180d20e241eb84d9174e4c4c0a6854b016e) (q (ReplayFast.packedGroup 6 0x3ae09f830104c502f60758421074a10540bb802108420e9407584151732079c47980f510360064232815b04e601640098029000e01c43f4814707a2082404286810b2e02f4069825104ae35fc5ef8325057e0a6415a88ee83cf03ac21083a5005213749a981e7173210541238177004203d47b785ab1a61079e07b80f50362237c6b241b1869a064207ac397036103ae07a80eb023600a424390a7028310d415d411b80de004c005814124bd03ae07a802911e6046c07588eb0362206c0f383af0766175c319890d122a16747948fa3019635aa0f3c20d1ac506c601484dd08d603940af82bb089e0ca41d892ce823703d4014801f08d6046c15d88ef0d62423207ac0f701e9053e9be88ca827f00a40d8411b80b2004c074802908d6057c13c83d707aa051c08180fb120e00843f482b51206212418c828f03720afc38640f7803e4e4c01040f5823600a426e80eb01ea13141d883af089e079c01484dd164a23ba07ac0eb0052057c235814f027e10d407b8487028203d2106c0150fd106c6194833105690506014806f187504fe0af846908d603ac08d813f028224f209fc15f08d2053c23581b101d604fc0c8820d060608a2106c8f3103623ac64b825b06c104fe26e813e829f057c234846b01d600a426e85d70b564d4c0a088ea81d709a41cb814f0bae03aa100c33104c5053e1eb83af029d046e14980f7023616dc0ab820101d60f5c0a7c4f30f7a237c0a740eb840216dc134815700522acc0af8453041a03ac184834d0453237c15c814e841b09a42cc8013000e23cc486881b00e21fa4141814707a200541319327050e187a105c48724bd08062db801f02af11ac1cb828902be0f5c5b6802082370a4c07b802909ba055c235815f089e0f5c1ea8365023623ac0f3d3530b55046e000802926ce052412884c701ca046c279828f10bd055e14980f70292055c0af83b107ae0f541b281e704a243720f3c01f11d624fc41087ef07c2005445584f7246a36320abc29301ee11a40a088eb127e20841a6801f0fde1dbc0c88015029f093c6c6414980523e9c1538fc88283137400f811b11be064409fc42b069a23a42c98206823735c41288d3481ef004c014800b05760ebc21a85d7090e11ac134925f00de007c07ac8f3103623ac3f480151a6103ae26e85a90b5610fc37e40d5917a232429388b480271024009409f85c2047a04cc271127501a600383d700e9004e03480290486137400380990026027c06a863101d60e340af80f512ce14ec03c866d087e332207ac02904861fc40148243013e24f407a809900d203ac26e801301aa0e340af920500160cbc1fb83cb04a2258c321895f0c621664003815d07a62d9c175843f12c103ae009809901aa18c4014809f09ba33240148243013203542a3895d0a7a259c1e28013013e24f42cc852300d20164005800712d209dc0758887096a25642ac92330f3903ae0148243013e24f400980d512d209dc04c854712ba14f44b383c503ae18c42cc806900b203d400580070cda2b7407b8517013a122c3f88317104a19a44b183cb08ce42ec125822923fd035604f84950025027e00985990132148c034805901ea00a4121800b000e03ac18d832112d2046c55986e912da221c04f84b711de48340f587c30f8e199435e8141013a098c37e8289050a22b4412891b01aa08cc3cc411b81d6004c04c8029048613742d4811b26a614ec477820112cd046e009809909ba16a431880eb00d200a4121800702360d5c1318079050e14f4456820b12cd046e014824312ba004c04c896108b21664291806900b2027409f40f7813200a4121853d12ce08343f840eb8052090c005800701d625b4559896112d203dc16588250cda027422c801301321664291806900b200a4121811b12ba04fe4ac84ad06d60eac3a484328237004c2cc80990a4600a4121853b12ce03b44ac40f78052090c075896d00d2001c038809900d2001c2a3807281d7004c2cc80990a4601a402c80f50052090c26e800b000e185431e809f11de07ac4b485a90dd2221c0ab84b705fe48343e187c70f7e199435e8141013a098c1378289050a1c14412891b045a1e6204fc6150026166404c852300d200a412184d903ae0bf41c68551065e258c254920d0f8619940148243013201a4197896302be0ecc009859909ba002c00389690b5211ac0d8843712b220949598c5f06fa0a6a009c09900d203d4014824309ba002c009862112da027c477838d05fa057c229832f0fe2258c0ae81ff01d624f43748ccf12c213bc1378285217625a46228229123503ae0148243002618844b6809909b2027c034832f12c612a447787f103fe05741c6815f08a60bf42a5863d0a4603d40758253049205b490688ad0f861f2410c8665187225a42e085bf09c608b40c7828b123503ae0148243002618844b68099013e01a41978963095223bc3f881ff0a46016426081e6813f004c187809f013a053a04fc0290486004c034806f12ba1fc41e380590016001c04f887507162094456896904121e1a04fc0290486004c034806f12ba18844b680990a460164003893d167e027c0af895901d625843148c5d075503ae0148243002618844b682f90016001c05b825d1049027e0148243002618844b682f900d201bc4ae87f1078e0574259809909b2152431e852300b2) (ReplayFast.packedGroup 6 0x57c1eb83d509e602e4060827d031e05761958333056902e6279802901720c0400f82b503220b6416b8a95049e237c3838cf881b7005401484dd0016001c063830124560ad40ae85a924f20ccc16c82d705b6058c55a859107aa064c0288707031e083431d80db1151057601482d50569056e0958bc30afe26ea0a8c02922120a9c8c3413d860e11ea034c237047d01360009202803326fc26e86150b62251c014801912c2173c88690cf04a23fba00cc9bf0952137430a85b1128e0be400980e9005203ec0618c3b11223e8c09e88fd03be307200ac015009a0a3c0718151002a01a400c802909ba002c229935908da11dc2438b770e4225dc3fe89cd138e26c449689bf07a2057431e8c57092212a42fc415180d2006426e811b8b5209a2076d0f5055a30a2026c06900320054026808589ba002c9ac846d09f216a41b3826908ee1c8445c89c712ee26c45bb84eb0b2624b483d81091ed101a600a8019010a0c4c18380690052002c0098007021e13749ac848680d3006400a8069010a0ca401080e4810b00a426e8c35199101a600a801900521374147806900521374195830d031e16b411c84f280d3098c6644015802a0bbc034401580d2006401484dd06520a1c09f828b0b5a18d423b80850572007c3a984e301da00540ad8d7d1b7203d6153893c802b055c07a893f104200543f740f5862e03d441787d9106a208c0ff811a81eb13742d680f5002a07fc4bb897f12b2046e160925281eb1ff43f080a31f6103b600f8919123a207c3f6801502b5021610b806991be13e400c800b09ba03d41fa808501d609a40a88023005203b493c85a902be18c49a98069081e1044131824f041209043388dad054e246a07ac08504d20544011801906ee0e9426e88df0266046c27c80ed0b52057c034846f049e0fec6c68d390ca23682042c4f911be054402c80230032004c26e80070e8e03d403881470b5a237c18b80230052056c31088ab11d624fc4ab88211ab207f413f83d10c7a0bf40428597064a0afc15a8295127903d60a88023003200a426e935300de1dbc2d880c302b603d469c41518046006401484dd11be05440f8935307e614fc2d884f702b603d4125415189f2054401188df0032092c11481d902b612ec455422991be008c7918d2f0d6a33fa0a8c15107ae00641bb84dd04d20eec29d85a883b313742d886190185006600c81d90452057c235802309f213c446f81510ede092c30f802904ba34146b68d6104df00bc9c3425d8002170c0ee842319fd092e0148d0f1ace092c6ba415191be008c27c802902a20e52125cdad0bb634e2114c1d9000e13141eb83d509ee008402688df049601440e78228849707642788019098a0f5c1ea804d11be008427b80130052002c003824b153249240da825d111e054c29282b5021e0ee404d834884bb34246c18d61193e3532125c1d9098a0f5c02688df004213dc5c582298dd60c7a0ecd39303b1083628c905a83b307640af83d70b69076617784c5003213c4009800b000e0ca4198813f02a604145a1801f093e0e6c029415791e6083440d4019803216dc0ab81d9050e0b720ecc01904d216dc0ab80ed02be0c74142928704c503b627c802307620f5c05ec24f11be03b200cc019055e006405e84c5267903d649f88ab09d2253a076c0291ace35d46d68d392716369a00cc0f50452166405e801903ae00a426e85ab057a13e41258069049e359c6ba8dad1a72076463d8251271624fc4a980ed129d01a601480690a7615ac1958ab484af00046ac80291ace290c6d6424b817a0af407a88de845308a4125422d800213e4014815b115612ec6ac81bb1b5908a605e822d02be08a415e846b0032016427888df04ae0da40ad88ab03fa09720adcd3102b6357a12ec93f12a622ac17687ee84af0af427c846908d6004c26e800b08a20fdc07e83a30126027c11d424b8032075c13c42398a7618ca099c029090d02f600c81d7065202f40998229845a0aba099c02909ba16ac31b838d055d02f6194802909ba02f42d58229156a1ef205ec0f5017a20d4410813f10460ca400c81d70052137431a822d107a057c2ce8469105604cc145881f0b2608742c09108826713e463d8815058e35aa05ec13f026613e411480bd1bd222b445581e701ed08b626283af089d02f6099822901ea13c405e422989f203d4194802909ba16ac55a8342817b000405e84f9027e237c0ad893d115603dc21181e082b734c47f98d2e817b13e419484dd017a08242d58229172e32e40ad88c0845334c46ac88aa841313e419480290c6e2ad41d9824f10be35d20adc0bd005218d469888c901960d2a099c0f5027e0ca400c81d7005213740c8828b09c613cc0348ab502be16ac229846902b604cc0f3849f0329079e65e93491fe904ce198802909ba164c306813f04de254c49e891912ae25144aa82c10b02172424d8132812b00a41d08095123224ec49c825104a617247f74095843a02544a2415b817a03dc49e891b12be025425c40f7817a00a467182a71f4a032c79540bd9f2a357c0658f1a803300a426e81e711e602f407b80f51036056c475801903220824194828b027e243427988e911de2ad410e89150b560d8a104c029031a0cac19982b50fd223bc00a8ce31abd056e2db8c09003323cc005800709ea13e430f80191acd))))) (q (q (q (ReplayFast.packedGroup 6 0xa426e800b000e047407582690b6e04142d48ca102460c3412081a502c20a1c27c8023025607846f480a10b12032c07b8cc516ae36348d88d588257090400a8373115234a4103411d80260a4400a837309ba002c00380c30b5a0474082813f0bee11dc7e38efd1f623e4c1178c1916ad047626e85ad0186025c0098291002a0dcc01481010246042466483290476164408e814902a9047600a819716ae3ba431191dd0971044600a83730221042626e85ad0186004c148801506e6025c01484771f8e3fbc7d882a7039225641b5896081eb0c34100409f802a13740058469053d025e014812b02b6004c0058007012e2dcc0864097826604ac04b815f005218d430584dd001610dc9ac841108dd025e095815b002a004c01484dd09b2061408485ab03b205e4210836702be11ac1ba8097013a050c2aa8551013e03d486c8ebb222644bc89682a7059903d626e81090b56005426c8179030a057c23580130256076404b81430aaa1544014815b013a027c07a8ee304de461207ac4dd021216ac0bc8421030a076400a815f06ea004c095846b012e050c26c85550aa2056c04e809f01ea278c08e81df0691047600a84d902f206140af846b002604ac08481d9012e050c2aa855106f23daa07ac029219e42b47528315218d027e00a84d90aa200a409e8481013e065412982a714b6432204fc0150052250c410895312ae251449f83c300aa1904259839d16e6214204bc01506ea0d9c26e85ab02b6004c005921307ee11c407e80f50326047404f823b012e2eac011822d23ee094c42f411d802a0dd426e85ab002603a40148593012618340f382bf05ca250c410895312ae251449f891910a223441e180550c8212cc2c08207093a0e7408e877902ca13547a041938326025c0498f1e812f027c04b419389ba16ac01188df045903d62f990b703ea00a48219089032603d20facfd51eb2024c04f823b0516008c11680cb02fa20520bcc10908ee076426e815f03ea05e40fe8592803300644e641fd8052027c30841798052183429c82e702f107d601480f90c150766084800b066a07643cd80c483b3042419a847709ba16ac7ea8109066a11dc00a83730052183c26e85ab0256056c0ec81b1038e2d5c0fa9099206608c486541f583ce094488482352085076e00a8373005208fc84c90cf054e25820ecc01506e60fec014800b02be104423680c50362071c5ab81d91f6243f488681db2389076600a83730972087411790a312c1071e7e390ad04a2439a0d8c01506e624640cb8f4b21ce08bc82e4109830a04ac0ad8015002600a426e8247038e0cc41438289050a06c430683fb066a16a4134809d028615540af81f508a6104401188df0211071e26e826504c602fc2d441b18052137419882850b2618320cac9690b3a25b20c9c001005209447f78507054e174a0c2c029000e002c009812b02b62dcc082415b80522caa0acc13d1142095405d4047802a001c03c891901be1a14023413d922a24342ce88ea826b0954117891881db00548b78fd5013203b45689098825700a4193861081f31374236927281b7004c014800b000e04f2023c0471cb902e63578eb8808b1fb446680451241021e095815b124d01ae2268e5f03ba3c9a01fc2870579005605c8015013a00a426e803f08d611a400f806b032206c415e84e317560cc409f85930c1a127c407867102b6055c0ca84c880d7000400a80b9007e10fc014843901b608e4235801f087a11a4278842108a602741d284f911be1dbc035809f010e175409a80f91a9e4cb46ae41359ace36343438257173103e60008d59005248d40bf897f130e35b46b5859d0375021e46f84f9003e22bc46088150fc6229446487a1174206141e881ff05fa1a7c07c8667010e00ec0e389f5114501ae27c84dd00d500fe06d80b9098a005400984dd00160ddc01f82b1052203141dd853b0b520e2c66784f9258d042627c84dd0b520ddc01481091ace36b46ba8d8d1b56368415386f08213187c2e181091a0607746a4410989f20ddc0148109246a05fc6718958821322e44608815115223242a282310b36056201fc0b9002a0e9426e800b01b24d6423683bf169e0d9c2c984f90406230445b88a915ae3c7410385810ce2042452c803f1e81036e05c84dd001613cc06d824f0042064c1bb813526b211b41df83670b26080c45b88a914b22b5a09ac193002a0e9400982b1052204b409a41938002036c010824f09e602e400a802908d610fc1ca88df1b5a1a1c0dd41638f6e043a06dc4f3017200543d78190817300541d280130052137405c812d028a050c0af83d707aa0d9409a80b7016a0ddc66485ad08ee058c1478015002602e40af83d709e60e940968143026a0f541b280b706ee137405a85ad028a00a4664847702c62fa406d818f09b2085410887070a96390c71e8e491b9e0bec700416389e6093c010907b2182449c8a28dab02fa31a209ac4f30052007c1ca8191049e237c6b38dad1a1e180428382a706b102e6009800b000e02e419c8331027e04141a28f37168502e600a80130016001c05c810502be0d141eb84f301b600840738021049e13cc1b2800b0026001c087847100520a44060839511be10841238dad1b0649841538da112b2256c1f4813481b7005415e818f003e0ccc5f48b4281730054014800b01b6) (ReplayFast.packedGroup 6 0x3cc1a34079839e078c298814e80b70004014805a80bb000426e85b10032005401484d905e215240f889e308ee016e86391851dc62bc4883404983120082020c02909ba332200cc019008201ac03c805b003200a426e800b0b5a01240af863526b2036a024c04900b6137403c80190b5a005426c855108ee0174071828d01d9017602d84dd00f200642d6809708da03e45bb8087022206c486582512211012602d84dd00f200642d68049012e00a4005923d00ba038c973935b0b22021c253808506ce11dc16481db0362099c884407d84a609447ea407980b6137403c811b003201ac020407980320a24020830d04c601ae06c815e80d3086c07988ca808300643cd805b001613741fa801506e6006404b815f077e2d3c27c858f0081018e00a8013005213640a285e480b74de400c404980324de402440559876043a024c019002a004c26e80490b5a16a4144830d03ee098a024c0150026001c02a8049028e01e2024c05506120c440244055803201540248289199e0f3a024c4770091015601486348093025c0098bb700b6012400c84dd00c625844e3805520e2163c4d8857d02a101564e384dd0b220152031c013176e0064390815e80b700541b989ab1392260c4aa806313cd012602d8049007d018e1b5859f038d016e00a8384807f00fc00a827b13d9012601f813f0032025c00a80130052137426c804701d616b4024855108ee0c0c98682b50b220b6416b815f245e11b452580870e0e392a024c015002600a431085f718761222023c01503ee004a020c203025500fe014815c8033025c00a84dd008e0064123830b007e03ac13482630b320a1c142859102be114c020808708d22ed427c8023025606946f481e10196162449b891d09d6016a020c45309ba16442cc8015009201042348bb509f2008c09581a503c2032c2c48b571b1d01260148f391e4e3dd478c82a712d2208c456817d0f1d010600984dd0016024c08280fd07ee007403e8049008200a40318cdf054e36da031c01506e63ebc87290fb1af6109c065882e809300a482082a7210d0106014811c807f00fc00c804702be02fc237403f80520064009804104be057c0058007007e0904150832d0c3a1044243810c807f0064020825f0b32004c023815f08a6005405f83730286025c26e8591034a00fc4678049058a007c46f824f0ce2016a01fc0150032011c05f8373012e13742c881a502be114c04e803f004604ac13f8f6f01a619c434f892311d21fb433382de807f006400f803e80b700545ab8923126e247414183c3264d01060098047003202fc0a18097002a00a426e84d90c420e2c667855506720a142a8859109f2008c095856b13c6060200cc047012e0054009802909ba002c26c8019013a050c062815f084211a421f843d0b1e0d9c31082410aaa021c2a8804101f6049402d810502a204f415390cd03be460a02dc0291e4e3dd472f847d1ee5010626e858f0482021c0498a271e923c6479c8f411ee6061c0354019808e025c009802909ba006423880fd02be01042c8805b0b5a481421b8421010e024c7ba87a31e7249847b0405b8082011c00c801301fa2d1404b80290c42016c19a809301e9016e26e8591002a0dcc23b81a5022206c40518961138e272402ac92d0afe0542020c01902be025c0148241023e10442434019808e025c009802909ba002c00380410482163c0af841108d22ed4902862108ee3f5400c8a1b0219006623b80190c3a01a41458bab12a624fc01191f7115613ac6d54041808e016c187809709ba1644014800b02be0104310809f00c60152020c02909ba16ac2d686370a7a0c7400f84f300820af202dc09709ba1644023809502be0154902808701263d5a02ac45309ba164400a80290016188404f837307f211dc0d2805b00aa271c4e489cd10ce24b44df857f26350256023809709ba0054003815f012a072c2d54095805213740058621013e018e1fc84770032016e00a837309ba16440d284170361011e04b8015002600a426e800b000e13640318107021e30ec09f82d90c3a0ad42c88307060216ac2a880c101da005426c8551000e01e409e8481008e056412986b700b6078c8624063805202840af80630872121a031c0a102be018c01480c304d1018e00080a1066a025c26e858f0482021c00580c100c63c9c77d84231e71018e04b80a1066a057c04a800b018213742c78241010e00541ba8421002600a40498101020a018c061c437090d018e12080150052001c253815100f203dc08482a71f5e4394758825b00c5025600580c109ba163c120808708a6081401485ab018603d40828095023b4334084c2a7212d04161d08822812b05448798253012a208207bc02922163fb409a908681eb13742d5858f048200a407a81e712a6255449e8957123215fc2e48f7481eb13742c780291e4e3c6c79582a713f9030e120801506ea004c0808093018600ec07a81e709723c6a07ac015128625544ab893f10a20b4c25184b307861eb2061c0c3048237546eb920103ce2462061c02b00523d6c2ad8f448143000400984dd0522028407a80c30b5a03dc23b81091dfa379c7d88f93052600ac1178a9e81ef13742d680130052002c00385f7020a33241938b4281eb004c26e800b000e03ac13481050b5203d45a140a1812e004c148801506e6)) (q (ReplayFast.packedGroup 6 0x4eb2022c001037501060a08374805300a4801403f8d523bfa014d01506ee110c7fc800108463dea00cccd71dfd005e77f840b046a143480c401580020752009c1e300020f7a005c22f1711001e0038019003e010426285ba800f000400c8007001600fc1ec855f0ac20d9400b8053002600540148393213a411c88c85950056490a014c0150026006401f83d90016158400b81c511ad005600c803f000e0f640058561002e014c2af819109ba136400a87f71166180c19d40158026006401f800707b2002c2b0801700a6157c0c88365002a0dd450b88d511464b5c9224013803200fc00383d90016158400b8053005200548b5855f03220d941ba8012807f1ef401f4013802622bc4518d9713e24df41bf8e1e80270004023802900261e940158387234a0a9c841403f8032010426280e10711004e5cb8d588017002c01f84f7007e002c03484e307c2011c4838041002a004c0748029000e01743f4807502a618dc43e858d13c6103448a403f801601a40418047003200540098029000e154c1ec8563007e45ac47b807502ae0dbc0228f15002e06dc92488cb02ee01e410d4017800e02aa005c04700320054003819100160f641ba8365007e23dc3f488a511e601d400b923500b500fe00a8013000e07c4168814700e5002e0c88047008200642628015002600a4005800700aa060427a87e3116a22f40f8803f152201cc0a388ad119209ec51b82f3067216dc45180e511560b0c40a82750706237c3508d7880ab064402380150052002c003805509ea2a4406a40558322010400c84c5002a0a0402a827b0672039405e40558082005400381cb13c5011e00a800703ae01d40eb8019002a011c8f4848100aa01ec022807700d2010400a88df0b1a01740a94083802a0dd203dc1e300ef00540eb8019008e47a427340698082006426280e500c30a3c27c4055802a075c00c804723d2004c003806107b2008400f836502ee07ec064924900aa078c079406189e6011a02ac01503ae006402391e90902010401480550b1a04b49d78061082601a415390c880c300544ae80610fe101a600a81d70032011c8f4848104a2029c0b94055802a075c00c804723d21204020802901763a847728251054e477c0b9404783ae005426c804700d2153402a40698042007c147902680c716ec00f405580aa005424081d7008218644f1808300c602ea02ac01503ae0152031c00108463a8202ac58d09cd011e04d81910082006426280e111bd011602080291a2635a46d985db1a75010600c80550082007c00a801303ee01142af819111be018c04d804680c7011400a801300aa07dc020853d0aa9011e00c80550082007c022855f0322237c37588a4808b001c00a801900aa0f6400981f70082007c0f88045008e237c03188a50df2158c05581b680c7078c0fc4047808a0054009805503ee0dd40f8836f008e010400f8219031a0a1c145813f01be026410e926b12b9011600a8013003201540fb83d906ea07c41b780470082007c1b2802909ba018c924806904320634143828b066204fc1e68611133a01142c88edf0fc201ec6d740698082007c46f8d9880c7006402a800707b21cbc2ae805580aa011c0208015002607dc0f889e300c6007c3de84f680c707c400a800b000e007c0c8818111be1f8c45a84f500c2344a02ec32906560b72023c0290c6e0c4c02340558002010400a801303ee13642a6801f0e62237c27b8029049e0e546878d6715e236b2023c041002600a400585210521010600c801509b20104023805507b2008402e85490a9a0c4409d405d803201540208015000e01cc0f8858d07b2018a02ac041008e035c02a805c80c708f402080130052002c00386330c6e2c8c130810f018e1114243405d802a0f6c00c405b9d9645741d3913280ab001c00a8019002600841b2902700e6157c0f881fb0b1a492403440478082006426280130052002c003805b008e0174222848700a90176003801509b200641ec805d00e60d94262836d002600a426e80630abe158463785e5064e223c30892490b1e225c0438077048a096450a4077802a0dd40684063800e0054039836506ea108401481f106de18cc2c68e8d00c600541ba81f106de0d9406f84e706923a741298eba80bb00a499b8019098a004c005800700a9011e0208019098a004c0058007008e0156087813f01cd011e02a804703e20064262805b06da00a424383e9088a0d9c319805c80c73a846898ec301723b8a02ec01501fd015602d8041002a004c014800b000e13642a4854d062218d4222848700a9016e0208019098a002c03b40418032131402085af016e02d426e85ad002605140a181ed008212fc00a80b706e602d4014862100c6016c02e8ea51d423a9c74d8617016226ba02ec013028602d405b8041097e05140f680290c42018c02d805d0109016e02d805d0126077448a92f311d5024e6d88a1f2109017600a837301be078c48a88fd068e168489d405b802a0dcc02d80df024a094c76281df068d016e6898ee31d263abc0be82531155010605b8013028a02d40a184dd01ae01042d8805d03da018c0b0847700b502160008029212a3c94750902f219200bc117939c80b700541b980190052001c02d89e30aa600841ec817715320d948b5808503c601e41a390ac810b073c00a83731d8a) (q (ReplayFast.packedGroup 6 0xe62bc8039088a01ec54b9359023108f601680bd2366011c9d5823d01c645ba12bc1bf185507f601680bf232e07f4877403986ca31f41a9800f02be0e6401c41bd805a02fc8cb81bc845300b404182288203019c01680bf232e095c96a8375074a07f40804257805a077405f919705c644d2127d1351426446a033c0671d52047476641c98392093c3b38247043e08bc7a8424fa23210842d183e283c7078c8ae406780ce093a102cc430ef600b406583a703ca079c5d180a9048e10842a985330b6104de87a90f3026e3cc2033cc430dea1b8c01681fd00ce43bc10282a502ca0882127c257049e3b2212bc24f04ad08a60ee86d50dc608a212bc1db22a5093e1278ecd14ce00c40e092e10dc62f84754424f84ae093a12ec1fd22c909661a8800e84af0d4401692e10dc607f4877918f01ea45940719166820304047e7424f805a4b8437181fd226908f696680f522e507ce87581951e9d06f60fe8f5282130e94084417b83821404000818c823f06640b840478a0a04941d381c10a0a077c0178125047a037c03380cb023e011c0de82f70efa05ec33b8cdd03e6146a125c5010175028628080a0849309442138b98848b02240074151805606fc0a881dd0daa1b8c0ba81ab043a03e211ec02f03ba31dc05f4239a08a0ffc7c342378a0a0e9c1668ae9099508b60da8f2f004108a699f82e321fd086e2138ba316b6115210cc22f02b3094c0ac415b83be056a102c2a50409085e93b938c841b0e9c0f28b0c841310b42b64167854a059c0df8205844605b40d5420381b20462100c03125c21b5498f415b8a0a056a0fec1dd05c501360ef8505009907e62808056820b06fc08241978a02065a0fac2a502dd05e628281df02f1079e016804683c705fc033413b84a604ea0f0c03100ad076e28081c1024907661bf8b7f00361c6a0eac0830dc5061612981848397077c0a04015837e00520abc2a702ad07261a7809e82e746448d3862b0a1205cc0b8824703ae1d9c8db8550838f1b2c05d41bb838202ec3308ce0836f020c72a41af83820052093c1af1d0500662b781b70ade00644ca84470a82049a0dbc44724f106c6117821e835f03ac6f741a5812a029a0cbc0b9239a153a0b7c1df02dd000600085e6832b00042c1419380024cc20c8c0010ec101960008064831b000419b418980021172033c00100cd061e00091be830b000436741818002330a0bcc00124e902b600080ac82df00048f84007800e155a0aec00109d9056e000838682b300049264157800246920aac00704d5054e0008a5082a300043b8410b8002042a0a7c0070d15052600086a4828300049af413f80024d2a09ec007244104ee0008af6826b0004565413380022f32095c001268d0496000816e823f00049aa411d80022b2208dc00115e10446000937a8213000465f410780022b7a082c00124850406000865281ff000495540f9800246ea07bc001238103d60008a5681e7000465440ed80020a72075c007236903960008c8481c7001c58040e1800e0ada06fc00116a9036e000853481ab001c92c40d3800e4a4a068c0070d55032e000864e8187000432540bf8002314205ec00123e502ee000876a8173000493e40b180024682055c00109a5029e00087628007000400140a3800e29ca050c0010d81027e00386be8137001c629400f800e003a04cc0012385025e00091e080f71114045807b07f102563ba83fc8127001c1a992210aea4b5422081270b5a18b42ec8c9b04c5021e36a92a6810b18bc0d740838002196a02ec00123950106020837680ab094c02e4017800231e2005c00120063fe47f8800b202e05fc77f822f198632ec36481a90cb5002e7f880171ff2002c1b38a1307f640448018083203a08c402a8f7b084e09445d740559fe2400c041901d0462002c7fc8055002e0d9c1fd84e300220f7404281771dfe0fb466b933b170a114c12486c70b161612042c02301b20fb2041c01700ef2c741b240698002108a02ac00120063fc477f822f1a8a3fe40be8cc3237e069c8ff40179ff201a48048ff100ee404400b800b0ade400c77f822f080601540428247202e16b421083e30e6e46b427c4077a012002c01e90031dfe08bc2019399272e4d347bd82470d1e2ee45c640699fe201a4804901f1ff2400c129800b2022109403b8efe80ab000402a4077845e100c5d74069a0123fc480f8ff92006094c00593971dfd00a60008b9c8033001c502400ba02a002c0458f7b01063fe2005cff9202a006401490111fe201a4801857707ea0fec03b90171dfe08bc042900920be40740bf8e6b16f2002c5a38f7a810b1bfc7fc40778032405403485772326400c7f8807b203a28ec03b40838002108c801407b800e0d4c20286bf00f317840934069a03e3fc47fc900304a6000477f822f00ab087c92686ef232205d410f86ed239a06640b5403f800216e200ccff9007e405c02a90031fe205fc00c405580d23fe201fcff92006001c0008055203a01a480a901900ba406c589902109fe00fa03bc00104623bfc3548cd303424932034d01500d2400a03ac1df23fd01a61298251203e11147bd405d80021c7200bc0172039016e8ce8b63151501567f8901500aa407c2228f7b2006094477f8c3d19ad01560038001202a15cc1a984e109f6400c129876b23f630f40b940478002) (ReplayFast.packedGroup 6 0x434c86e84fd21dd01ee03d911681cf01dc054c003000f00f48694003800e00e401b80670005027603a80a9013a05f466b825102f23f42054cd2302f23d5203acf311ae643cc878823500e9000e0038003015200e2064c16902b102a698783fb06a603ac068808500d23bcc0ca8de4810b434c0428e12813b01a469b4003800600e40038061806e019a00dc0c304b9000e001801b00c2016e88b809d1b263d3c6538ca3045e100402d9152813b364c01c817d1e9e44c465d86c323224c7c9b4915480c343ac00dc0030036001c01c8d811e7e05f48698cd7048e09441298fb52242050c5db80c1087e0184073401b8006001c04e80e90b8a006c05480c302ce28ba061c17d0002069c0d08a528153348c5f38be303b9006e79884031ae605f41bf801b0a3e1b3408f80c2813b000c00380e90b8a027405481411a463d4c0be817a8153362c7a28c99192a05f420181191975027601c90dd1ae605f487781c1255e1b0c8c89369263e43c201ac0691f95000e00191171e9e43ac1178169006902560bb801d051a2df201acf4f045e00d2001c007007202740018e1b1e7e434c0aa822f006e01a47da8143024201c41d281d7006a06a40538095015214fc88e4035849e061a001c0070072000c04e803508060324112822f046a384c87981550332067c87a4199a73639949ba40c98806007c01080c902ee2e22077c0f9246e4b2a01ac09d006e376c798803502aa01a477981430f5e048403883a503ae03bc7ac8169044a08c49cd8f5682d314b4230409d83e6027479f819521a502760158035032a100c042c1d121dd00d610c8a2e8007171401b8169040a00d411780032262053c71640359c26053c86e4003806a00dc0748205013a0214001409d880602740a78c991f7e437464a825103c6492a04ece251c264e646f2408588060274042816a813b03a40ce8199013a053c64c90dd192a08840f186f4813b02747128e1306a214448ed81aa8007100c07c8003259606d41c78b9b269a38920b4c0f702b605a4117823d21b905a67a293691ea903d60b480858d921a345dc801e800f002c0038085019a00c4133408581ea001c04281d980163d1486e8c2f226903d60038209001603d401c405b82fa07641178cd706b628d402d82510722126420391e481eb0d4c075803106a6020c36486e30dea099c07180f503f243ba07ac0f5026e38ca133c33f0701097e1fa8421233909760b38056849f05dc01040078016001c01890eb01061b8c93f915283ab07545f042098412002c01c803101061b8c8c7927f226a4da48b24209a1a600e4127820884b330b433f8fcb15c6455a127d36921b908260058031067e1b920c6c0f52271001e003800b00620a9408e92e10dea298c1104167831a066c5f941378062059a025c23116b1001e0058039048a012c1a78031087643c4003852b026d012e01888850e323cc4869840314ea35cc104804b1c25091601c824514264372122cf3121a6437452e823da6d243c2116c14f1c3508a679f809b1bb508662808f528413100c97092cb0d920e3c1168b9a8097012c877419f884a2aa49998021071e0e945e48b9b2746073205fc501049d00d688780351c35011e1299271005240b40654039817e067c023803900160d3c76681f900d200941228e7083573f540708e34833f00e40058047017e3ad41048ec906a606ac6e380e1033d08266098c0f0b8a39640eec22f080614b40f18479067906ae0ca8e58833f01a47384141845e067a08cc1e30d9102fe0238039001602fc08c81dd005e020c37182e30282454c1a980e11f9d046601780830dea1b8c36a86c903ba046450681751eba059410e81aa83c71c5c39e835f06ba0f8c0f183e4840b09647a240bf808e02fc117802f02a2020c3648c2b02d5078e252849308ae0f243a64119805e28ba05fcddb02a2011a056c39f21dd019e1a7800e806b00d412c40479d52076c87740398072011c033406d801a3d547a8852b02fe3d649da841d1ead019e006806700da3b2c0bf80ad1d9e14ac76993b5083a3b42056cecb02fe148c72c8a71030101b6006802d040a078c295810080cf08a475440478072019c036808b019a02b4066808b0af20f740068c430dc602fc08c8046817f499c61290f080db022c03680cd015b3aa473891951d9d01b6066808b07ba00b404180bf0daa1b8c90a806d015a09749518fbf0cfe0dda036c02d21ba499c03690f0827f1b64977413d89f604f2036c375025e0794036407b807a4e7c8984039807201ec72c8e711d5208bc018813e81db4bfc931407b80ce0d4c01c807b1cb23b2c75480ed031101ee01c806706a63964754807b01db0094007407b845e15e404181591da601ec57f8ed107f603b4766409984a60a9404c40ad819646442cc91e3015902162bc80d30a12021420784f302be158c95e83748387142431581c30a85081601681f483fb465c8c741bd9fa22f548ae410181964644080817f260a06247ac41019ea208648b04047805a02f48d98047184a082438a80ad01c645ca056d16f04323d52023cef304323f5201cc1fd00ce040401680cb0072011c0f180ad02e606f40bf8fcd03ba05020dec4450ea102b601680cb232207749d5933f22c100e601680bf232e15e41a980e9047a00e40de822f015a038c08cc20504b902b607a80ad1fa5)))) (q (q (ReplayFast.packedGroup 6 0x9c04c4087a17245c471b80b3027645d2003c035000e020e84790f721e23aa40f280b321ea036c04183a524b63ea2041c25b02b9001e01a8083010e3a747388ed51d9e028c28180b3001602ec76982a9000d021e05980870129026685a80f102ad025685c917122ea3f5c12980a303ce002a041c03501063a7476a938b1d9d020e01a8082812708bc78f40838106021e2838016810701a485c4013854e004a01ccdf7205200ac0e54035806a0234045800b010a024c041844106e6042401c40838126022c04180859f12000c7cc408386d2022c046800b010a04641b98039074a4ce201cd11d09fa459201ac03907de002c2888087012604e42388149006a0a9481c4039a5aa024c041930f25f610d420f80950072423c0739038812b024c01c90ed211e02b481c4039867e024c01a906b030a40a201ac093007242d401a90b281273a7401c8e8c8107002c04392db0105021e7c480391f31021621080830cfe3ea49d58f988107044404190b704aa423a041c00320ce41ac7c481e50a6d01de119903080eb3c241188f2680db0a9c04b404d8666083a01ac02f01fd005628580d2800f1bdc8e9400587f62ee2001c007000600148a8835300ea00e47a88015011a065404a401580ea08bc0028003001602940418c58800b01b404280770af20d4c0268005007200540bf803101e60e0454180870e46066c01a822880db01340368ef2810b01b402680771de600e42bc80751e8a181c22180b3090a30b47ac800b13fe3d5203bc077009b01b401c8003000e01d40bf860519761b0c0428093009a46448d38cd703124cfc123803103ae002c3bb867f25f5024e8c88fd5037a05cc12c8fbe809b3f2c8ab804d22a902163658134809b05cc5719130800b01b40bf8075000e013477380850a0a042c00240859dce0a94018865503823bda026c06d02fe01d41178cbb0d8a1b1c8cb91b3009a0234556800a809b01d40038fcb0112002c966918f009901de0038f4e80db01a403a404d801a024c8aa404781d6383a01ac17f06fa03b428f401581a2002a003c015000e000c01a806902fe0034023822f06aa060465d86c72366088428282a5045614ac9bb4047998e01b404e81f4806b00540038003006a09447a8822f043e1bb48e68c2122b500d69b98f5100620a9411781b6802b00540bf80070072091401a80871c26027410d4035807a434c92e80f304021cfc10b936c802b000c8764007800e00540bf809d01062a0c9958056802b00d403a834f000600e40338095004a00dc041800b0d921b8c37a8136800f01d401a8015069e00e403380eb004a06240034015806a000c01c9133013638bc0158014806b01d4034809900ea00e4042817f013a00d403b8047009a032c8908173223900d604e817f006a28bc5418083265502760bf80010342069c99a403580ea05fc0cb80030072027489a80350b9601340808ef315c63d5201acd371a460d542888034813b01d401c809d029e37946ed817f06aa144471a409d82fe38940198205045e100c07a4085813201d400180390b8a44646578cab1f9a027404a8085006207747a8408589ae000c899801b1b2a00e404180cb017a1b9436486f501ca469c8f58f5d22ba021411891610392457a04ec35101290266043800300ea06547a8409581d638ba043c02b020902162128371074a007c01080d71792063a03dc031001501de116910e80eb000c876817f032e43ba00ac01526d2457202dd2b90d9100d689d814f1c69001e0bf8ddb04320642002c00d270214ac77c400380b6000c0068005000e01d404a803500f6002c046808900ed01ee00682a5006205bc0434035800e00140018035000600340038075012a001402d808500f5025606680938a56455a042c2a5001a0324043808b0a0a465402e8fd280f703a402d8075000e0014001807b031a022c066812126ba0dda03ac007000a000c0858035801602340448034800f001402d8003001a0f7401e800700ea284c049800b0112021403b852b22e608ac6278f5880ef01dc04e4093801a0a94018843b010e14ac0a99172810f45b48b7813d00b901d688f8231223607040504007800a016c0018007142601d404286d9027e29b453d408580d2174203aca13007a01d436c92cc80eb44e415280bf00b9001e129803d223e08c422f803e800b016c001800d000a01d400392391e6243cc11a810721dd01d629590f4800f001c02d807507ba01de1b38e650835001e02d8003007202a491c8f3121e6434c0188235081603bc0424005800616640038a13000a01dc86e40058006001c509803921ba0d9c1fd938d0e721cfc00280f324b9001e2cc8003000e046403bc087019a43aa02dc0770126047c073800301320254071800b011a016a04ac00301ce047c049809901c6002c8e4808d011208bc8ab8fcb04a232b404a819881c7003407180c90116048404f84fb23e903268aa850523e90266085800b2392023411780c9222d024e08f80030126284c898808d03b1024e08f80e700060034071807b01160234005814101260cfc04c8120828344dc8ca8fbe824345bc8ca8fd4823f000c0738077007a0034071911d0a0a446c05880b9014e465c8e69191154a308498e8251198d039e00180e72472003407190f1006206bc8774087a47243c4018926721ea077c54780868233) (q (ReplayFast.packedGroup 6 0x34c48b8071028e098c2d581350c56025209ac00d00120c8c09a4133805a042400684db0012000c099891700e2051c13183230b5604d609b863707620d3c0b08b7d042a0e6c5cd4133800600b41a9800d001204cc1318301061611d2099c003005a003426d8009090604cc191816282670d4c26d8483000600b4006800908ea0c1c2d5402d8212038c08c802c81c7136c0048bc500e204ac33685aa805b02f41a9848f001600b412182a50266259203bc353001a04e403b402d869e00b40718ea88267022c1a9834f0dca4a22084c13300ef042403b81ec8213136c084413383ae0d4c0068133026a04e609c813b027a051c105413d80fa07ba09dc30311360ad209cc353001a00240f481eb090e058409bc12314662c5a09ac4db000604d4009862b03d6098c2d5413586a24142099c08b069e0d4400580bd00f60a940d986dd0dc604cc00182390006464426d81750026091c543413380160d4c1a7848f048625944fb9288825b0a2440e401d851a0a2c00e412b80120c24185807081ff03fc08f412581161b92015c02b022d02ae04580aa823b3aa408e80d28243022c7ed40bd8116016a01cc08b038202f401c411f81160e02018c031022d046600180d2822f022c02b40a5a162000c830408b814a0dea041c08b0872080a03ac20700ea020a088c4511e3a08fc4d9410b937204c43fd41078066050c2b340d5800602b2067d04500064452036c50700da141c02d4083a116424478d90990106424a066c1fb00a502560198095014e489c48b83b507aa2cea053c0a70041025604a8917019a0ed204ac07d0129029e1088095806607bc193830f039a01cc5778b9a80fb0ce403bc21116f9016e02d8039a1ba00e481c80a700361b946b98001005205b4083404782fa0dfc957851f0d860fec8d3825e8073005c75490d321ba01f401c80cf008d00e601c90ea808f434c86e80bb110a00940334029849e00a201cc0770216011a01bc0370ae6050c01c8566808f0d4c04a90d701761b2c023919f206902561a990390006018407580d50016384c0df8365071e02ac04a8673055646e479e410ba58a434a084c3091585041e8c8824f02e103be01b807102862df206ac07b01aa03ba082c445257504060158e1a81ff00bc0158dc281f300ac44240f583860eda079c02b1c6503be017939481a7034c74640ed828a0582073c22f0a59039611880f902d606a40e340db8a0e036a071ce7107fe3ad2043c507010d036e15381ba81a7486400b40d18026416203bc08d00ed033e00580891f52109c93b8a0e819b131403140cb807a411a064d383049502fe1538507016502f601881d4816700ac0df8094816345346118f46815f01147b2409981160262056c01320a1028e046835301d5025e06c843f0561004e009809720ce40e40458f890146465481440a3811a002a009c01320cd00e62088a6a8027025c0518f8900723a3481c83a7002500e681c835301d600e2054c1df23b5025e83390610146025c823850501523e142138b6f141d02a60678025005e3e2421390291d1a077c12887b1049204b45e540a3814601ec04b9343208d028e0518505268600940178e8d028601cc03883a503ae064c83181a52051028e04b904680cb0dfc0324097812e419a04cc4452325025e81c809907ba40a404b8f8904a24e2c8ca931d20da002c8fc86d3090a46cc7888b69239e41a2009d339001600bc009868317450266830902903be025c7c4842704a20eb498e91910e763c4204bd029069e0da4832809701c203446fb81cf1d1a0ef40f881c50419025e051800a811f00ac6fb4087a6c202ea041c37d080617b2032c4030e25016e003805b21d6021c032805b20720264005835102aa020c7094087807a284c869408380b6000c04181bf02b643c49b481251d510196847805b9426019482380990016016c0548007011e0d440aa8df71e22100c0e8906480cb0264005805b0152001c1a88087011e055404b80ad015e0ddc22380b10a0e0a9c032822f0eb101960328dda8163000c7ad93991fad02be71a8ed302b64da48b740ad8006094c02293971eb5025e0018151023638da043c05b010e025c890408780b6026400580870153001c1a8911720c2023c001815522b24e4471682a702b600ac8aa813326d23f2c1bb8ec9088e06148ab40979e7e025c88c8377088e3ed41288c3d0a89025e79f91b1022d021e79f822f00b6000c891825325de1bbc37a83770f2a1cf421085a507ce173c2e6809680b702a404c800b000e0d4484d9029011e055470281bf1e3e021c201805b02d502a600390b08133284c04c807d80fa078204cc09903c1029690c800322d5028e03d81f48133486404c845f0a023d4c9a6822f0d961bdc7ae40a1a572100c788409d812e0aa48ac4099800e027400390b1013243ac8308007000645641548097000e0da4095811b04b23b2204ec50122a5026600391550a0a001c8aa90eb216207f40584095868202ea043c093205101de03d805680eb01d411780768107141c87b407d8a0243ba020c02b1bc9001e0208a13000d00d61288044800f02bc00340279c6e45ac0324007800e009c83390391bee3a3481480b3027641aa013c0350106001c0138e9d1d9e056c6e34027800e00d40438027216a02cc23e916e804f02cc013815d25aa01f2013c5031c0a) (ReplayFast.packedGroup 6 0x13e0458b26807f022c01f404d81160172024c08b141d010e04581ac8077022c02e80b900ae47340ce925480130024070402d81160192014c08b0175008603d8116803f42cc8148f1f0192423a00ec00901d5005e004800e801b00bc08b4009869e002426b804d003a00342a482cf00f9003602684d7003a005c2a6800d0c620d3c004926d00a200840b0818f1532157c1cd4017809a0034318801700b209b40f64017801a007402680171d3a007c0fb8063003e0074004807300a6003426d85aa803f013400e891703d60024039800d09b604cc13185ab0c5601dc336400d803a0134291801706a60d3c1a8803b0022003402c8917003e3e642288269047e268c4a487ff078e020433e87330052273c29e89c5026200b48468255215900b6045908f0a1e297c094402989660ea200fc04d003a003448b81eb03d2135c00f80d901ae05849d1802917221522014c00d009a007448b801f01ae036402c8523002e004429e806e801b0084021800d0052063c143805a80530074026834f0012135c136854d15da15841cd400d809200a400e804d09ae00342a6831103d90036021804d0abe01ac026855f0052010c00b8353001a0d3c1a88011009e017c5d380e900e2016c0628161089213340918453005a0e6c78e8241131a24ac416886509420242038c029001a010c027826516c204dc011405f801a00a4021804f018209940c58022809f0c4c18680c0808700a400b83531d3a00741a88451047e18644d1889300be1ffa014c017003a013426b85510a92233c10982a303da0ca41a980d306a208ec0148451047e024c4984029861e0d4c00683510086031c06c8448803b00740278029003e0364983804c80df0d4c1a78351027200b478e82411256042c271807480c7002c1a9862b091e090c7908965054a423a029c0b5003d013e1a88009076e0f5453e402980520074005806f009a005c1a8804f01c62c1c02984df00c5014e1a884d704c60c34029406386a6136c3b385b1091e3c843188094809f0074005806f009a148c00b835306a200ec008845104d208fc480804f00b2018a027c35106a608fc2288f991d3a04bc0a6889280530074005806f009a005c1a9835106520cc4159804f1f322f1474e814b025e01c4228802880e30d4c1a8807101ea123a038c3530e960252027c0d7003d0076027806f009a148c00b84db001200ec008809d00b201c49138147003a098c03185ab0c5604d2031c35306a2114411f87ff129207fc03f82f50dce19f200ec353069e0074732841880a7152c1eb83b680a30084147801e809f00341a88009009e0144087810d0246025c58383b707aa008400f806300a60a3c10a80ec812f0034027800900a20434091804d00de043c00b83b1244e051c0af8e65022a014c00e8161042a03ba00ec01d0266025a028c06f009a0d3c004809d076201c407e839b00a102761a88009013901f60668020809f01bc026804f0012135c03e8123014e014c056854b060e008400f828f037102b60048aed0399029e1a78aee809f03a41a8800909ae00ec182810301f61fac0278051120a213416b83d5092e0ad41db8059014e152c48585dd0cc60b4c48940a7869e0b3a03ec351001201440388b7080df01f41a88009061e01bc2928be5076d01f61a8800900fa02761db802107aa033203ec04d0a8e005c00483b103d207ac2b3810902c20074732800d09b6037409680c10b56025a026c351009a0ef403e834f014d01f61a883bd00120ed426283d51676489c031404d802e0d440268e9d03e2027405688f8809b002448b8073061e07bc02681f700f902b607890b4813b429c1d390b48127024c847409786a60d3c26d83510b26044204ace9d1f32052c126405b81ae0ce4194801706a600341a78351018a1124234802303a6062c1458f1d00ea24aa014c23f1125005e045805b002e0d3c1a88095015a027400b802906a60d3c24380970016090c15289652512022c9a84097812e041a056c0b70006027400b802906a2025c08380ac816f000c1a880ad00521ebc045809d016e091c005807b054a1bcc0eb81c302bd02de001809d002e00a41a880090256035421f801f016e159a095c7670159027600b802906a60d4400f80d701b204ac09d81430892027400180a520a241ac2128253129102760458353001604f404e9156827b04f4005813f1eb245d4518906a827f0d4c247835104a625244a6842518bd04f61a9834f06a2411c88791172242000c212848f2566270209dc353001a0d4422480c6825704ac132402d89b600b4113413986a60d3c20c4137801a035c14380c4802f034c04580bb00b60d3c00b8eb501ce3962016c4db0b260b842c74029805200b4099c35309b60d4409685ad052e112a016c35306a21144134802d026e00b41a9826902663e2c001806d1fbd04ce045835306a2114409d8fa71f0e094c4a4803f045e3bc2016cfd506a609a41a88451005a04f4873825102662522016c35322ad00a6045835306a200b4228826902723f5409f90fd04a200a209fc351227604f604584271292094402d413986a600b4134835108a204dc09c8fbf0277109421789488273022c1a9802d18ca00a209bc35306a2096c4a4842d085201a486f413386a63f548ab8351177904261a7839b274500b61a784db06a20024084802d0266))) (q (ReplayFast.packedGroup 5 0x92c0008661006705b4021400f8056005400b81c1003e000c05e800f00664dfc07980da8067039472640178056005400780071bea092c0478884802b003c00380151bf6014c82b4015803e003c05e8033037e005c0258231002900ce0078e30802f00cc00f80bd005e000c0098007009a44ac8a48017006e002a026c0bf0179012e05e80031c8202fc8be4033803e4b14526800f04ae459c00ac0bd0006012c07b805a801f00cc1a9800e8027004c0038015228e42ac05e80d1000602c200ac007002a007c05e8055227500560268577002a013c017804d0aee111457f806900ce017a034d2050b52098431b404d800e0132033c099088a0d4c0828079013d013606a801e8027007c00980bc806300a406f8ecc804700a409291fb0a5a068c5114013805e008c00f80130006047c0148031000205a401591fb0cc2039c0b28231009a01a4782806701460414723406983be4c7410e804280cf000c8b7806d22e1013600f80130046047c0b482310052039c8fd800d000600bc76881051cc2094c036931d1dc9008e00f80690026008c962802100ce0a9c02680f3023d019e00180268047004c0019123005e01a4033801300060a9c018804d00ae008c082900b01463882011c2a7009a006c6c280a9004501a60338013003e00340348d09078237fc0008bf280d3000c9628ed1151a00ec00d80871a55019e00f806b005e004c0018069078201bc04185df00ce15dc222810500bd019e3b2824704a63aec033912c80df01ac034802f001203fa035c01d00d2040408f406982420192017c01f009200bc0348d37003e006c7c44069800e3efa020c001022d00be0038fbf005e4b14042919b010e3f5a017c01f0082034c08c802f1f7a00d47364041803a00a40208884805f04940178169045e393a02dc2a71c89013e003805a807f094c01f401795ea013a002c005002d011e0028046806f001401b4061800a0182033c005046d0196002806680c70014093405f800a2a5a00ec0050039003e002800e809301a405e403d8232398a01ac11b0179008604d8005803e001401a8021007a3cfa01ac00500ba017c128803f01960082002c05f06ce0fec01a8a1300ba09447a29051036208bc37a86ed03061a348e68d8b243a001201ac05f00920082011cdb5258a361a010c023011a0082011c01f017a008c00f805f04a20294057402380be007c128803f00be007c052803520e900161b380050045017e02f80890041017e7e78f9900be3e240018fd718463bca01fc22f007d017e05e8f948093109c024405d817a007a02dc0bd2119015e04580b280a7022c8cc400181160002028c08b0301) (q (ReplayFast.packedGroup 4 0x1bdc08b8011004605a40058222802300940328e1a801b017400f8007001a0a9c0218057022e007c00380c319f50036001802680130044004805d000e007c0068029022e000400d866100260a9c043800b0089004e001805d000e34540108d2b01ce3622008c01f00ba001c001811700220004009817d007634aa009c007003e000c000804902fa34fc00c8db680230174003801f022e003e15380290002021c0228661001705940194003803e000c003c00701a600840478116800f002c00390608017411c007800900164192007c0a10155002e12580d301f237dc00e8f11005a3542004c01f001241446c5805d02fa01447a24009803e002c05e80d30012004401480e7001d004606780351d65003e0068e568017017400f801d1c4a414400180bf22790026008800f0012018402e800b20a2044c86d400f81a6007c75f81db22690026712801d1b15001e00f80150026003c05e8043000e003401d803c800f001c007800d1da1001e0068573258a007c00a8007002602f4021802f0382003c08c811d1d7a3a0c01580471ba2002468a4007802a003c00f81190026001c00b80431d8d005e00f801303b6005600780308027034c007c02b002a005c00f8003017a00bc02c8013000e0d4c0078043007200dc0314043838202f415380db008a) (ReplayFast.packedGroup 2 0x22e0174003801f001e001c00f8003049e0002001c007003e000c00280c31a55001602e800700060014064917f00ba001c01f801e800b0024002800a801300240064005822e0094002400b800e007c020805d000e007c01580290cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37214 : (runProg 6 (evenMask 217) (s37214,get4 s37214 0) p37214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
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
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h66 h67 h72 h74 h82 h83 h85 h89 h100 h101 h110 h111 h114 h115 h118 h124
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s37214 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4030 u72 72),(R Z7435 u89 89),(R u1 Z14 1)⟩,⟨(R u32 Z1210 32),(R Z4760 u72 72),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2144,(R Z6102 u74 74),Z2144,Z2144⟩,⟨Z3180,(R Z6957 u82 82),Z3180,Z3180⟩⟩,⟨⟨Z375,Z4206,(R (R Z7559 u82 82) u118 118),Z375⟩,⟨(R u32 Z1431 32),Z5104,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2318,(R Z6524 u89 89),Z2318,Z2318⟩,⟨Z3394,Z7078,Z3394,Z3394⟩⟩,⟨⟨Z654,Z4400,(R Z7720 u89 89),Z654⟩,⟨(R u96 Z1599 96),Z5411,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6733,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3591,(R Z7195 u74 74),Z3591,Z3591⟩⟩,⟨⟨Z999,(R (R Z4579 u100 100) u124 124),Z7849,Z999⟩,⟨Z1824,Z5734,Z1824,Z1824⟩,⟨Z2962,(R (R Z6840 u37 37) u101 101),Z2962,Z2962⟩,⟨Z3827,Z7306,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4074,(R (R Z7467 u37 37) u101 101),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z4810 u72 72) u124 124),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨Z3232,Z6998,Z3232,Z3232⟩⟩,⟨⟨Z519,Z4250,(R Z7593 u83 83),Z519⟩,⟨(R u21 Z1480 21),Z5167,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2363 48),Z6600,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3437,(R Z7103 u83 83),Z3437,Z3437⟩⟩,⟨⟨Z697,Z4434,(R (R Z7746 u37 37) u101 101),Z697⟩,⟨(R u32 Z1636 32),Z5438,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2759 u50 50),(R Z6755 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3649,(R (R Z7220 u74 74) u83 83),Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1052 21),Z4626,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R (R (R Z1975 u101 101) u110 110) u118 118),(R Z5782 u100 100),(R (R (R Z1975 u101 101) u110 110) u118 118),(R (R (R Z1975 u101 101) u110 110) u118 118)⟩,⟨Z3018,Z6863,Z3018,Z3018⟩,⟨Z3860,(R Z7329 u83 83),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z261,Z4123,(R (R Z7519 u82 82) u89 89),Z261⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4931,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2229,Z6272,Z2229,Z2229⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7028 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z559 u67 67),(R Z4302 u124 124),(R Z7621 u83 83),(R Z559 u67 67)⟩,⟨(R u32 Z1520 32),Z5250,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2463 48),(R (R Z6622 u37 37) u101 101),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3488,Z7139,Z3488,Z3488⟩⟩,⟨⟨Z749,Z4478,Z7780,Z749⟩,⟨(R u96 Z1656 96),(R Z5503 u124 124),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2827,Z6783,Z2827,Z2827⟩,⟨Z3708,(R Z7254 u74 74),Z3708,Z3708⟩⟩,⟨⟨(R u21 Z1102 21),Z4676,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2032 48),(R Z5863 u124 124),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3077,(R Z6890 u89 89),Z3077,Z3077⟩,⟨Z3881,Z7363,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z310,Z4159,(R (R (R Z7539 u37 37) u82 82) u101 101),Z310⟩,⟨Z1405,(R Z5063 u100 100),Z1405,Z1405⟩,⟨(R u48 Z2255 48),(R (R Z6384 u82 82) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3328,(R Z7051 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R Z613 u74 74),Z4354,(R Z7699 u89 89),(R Z613 u74 74)⟩,⟨(R u96 Z1558 96),Z5305,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6686 u118 118),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3522,Z7167,Z3522,Z3522⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4530,(R (R Z7806 u37 37) u101 101),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5563 u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2876,(R Z6808 u83 83),Z2876,Z2876⟩,⟨Z3765,(R Z7275 u74 74),Z3765,Z3765⟩⟩,⟨⟨(R u21 Z1163 21),Z4716,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2105 u9 9),Z5994,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3145,(R Z6914 u74 74),Z3145,Z3145⟩,⟨(R Z3982 u72 72),Z7386,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4039 u72 72) u124 124),(R (R Z7445 u37 37) u101 101),(R u65 Z30 65)⟩,⟨(R u32 Z1218 32),(R (R Z4774 u72 72) u100 100),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2155,(R Z6120 u83 83),Z2155,Z2155⟩,⟨Z3191,(R (R Z6966 u83 83) u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z443 65),(R Z4214 u100 100),(R Z7566 u82 82),(R u65 Z443 65)⟩,⟨(R u96 Z1445 96),Z5122,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R Z6540 u37 37) u101 101),(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3412,(R Z7085 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z667,Z4407,(R Z7730 u89 89),Z667⟩,⟨(R u96 Z1603 96),(R Z5421 u100 100),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2718 113),Z6738,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3616,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3616,Z3616⟩⟩,⟨⟨Z1034,Z4590,Z1034,Z1034⟩,⟨Z1840,Z5745,Z1840,Z1840⟩,⟨Z2978,Z6847,Z2978,Z2978⟩,⟨Z3831,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4090,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),(R u1 Z199 1)⟩,⟨Z1312,(R Z4854 u72 72),Z1312,Z1312⟩,⟨Z2205,(R (R (R Z6202 u37 37) u74 74) u101 101),Z2205,Z2205⟩,⟨Z3236,Z7006,Z3236,Z3236⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4262,(R Z7598 u83 83),(R (R Z534 u3 3) u9 9)⟩,⟨Z1485,Z5186,Z1485,Z1485⟩,⟨(R u48 Z2404 48),(R (R Z6604 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3451,(R (R (R Z7120 u37 37) u89 89) u101 101),Z3451,Z3451⟩⟩,⟨⟨(R Z721 u110 110),Z4443,(R Z7761 u118 118),(R Z721 u110 110)⟩,⟨(R u96 Z1644 96),(R Z5454 u100 100),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2796,(R Z6761 u74 74),Z2796,Z2796⟩,⟨Z3660,(R (R Z7225 u74 74) u83 83),Z3660,Z3660⟩⟩,⟨⟨(R u21 Z1062 21),(R Z4638 u124 124),(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R Z2001 u37 37),(R Z5811 u124 124),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R (R Z3046 u115 115) u124 124),Z6871,(R (R Z3046 u115 115) u124 124),(R (R Z3046 u115 115) u124 124)⟩,⟨Z3864,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4134,(R Z7524 u82 82),(R Z270 u2 2)⟩,⟨Z1362,Z4957,Z1362,Z1362⟩,⟨(R Z2236 u111 111),Z6288,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7032,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z565,Z4310,(R Z7629 u83 83),Z565⟩,⟨(R u32 Z1530 32),Z5263,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2483 112),Z6629,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,(R (R Z7145 u37 37) u101 101),Z3495,Z3495⟩⟩,⟨⟨Z767,Z4492,(R Z7790 u118 118),Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5508,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2834 u115 115),(R (R Z6793 u82 82) u83 83),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3721,(R Z7262 u74 74),Z3721,Z3721⟩⟩,⟨⟨Z1114,Z4686,Z1114,Z1114⟩,⟨(R u48 Z2041 48),(R Z5867 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3109,Z6895,Z3109,Z3109⟩,⟨Z3886,Z7369,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z320,Z4167,(R (R (R Z7543 u37 37) u82 82) u101 101),Z320⟩,⟨(R (R Z1410 u83 83) u89 89),Z5067,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2269 112),(R Z6400 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3337,(R Z7055 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z618,Z4370,(R Z7704 u89 89),Z618⟩,⟨Z1570,Z5314,Z1570,Z1570⟩,⟨Z2647,Z6708,Z2647,Z2647⟩,⟨Z3542,(R (R Z7174 u74 74) u82 82),Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z4542 u124 124),(R (R (R Z7810 u37 37) u101 101) u118 118),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨(R Z2890 u118 118),(R Z6814 u83 83),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3773,(R Z7281 u74 74),Z3773,Z3773⟩⟩,⟨⟨Z1184,(R Z4723 u124 124),Z1184,Z1184⟩,⟨Z2110,(R (R Z6000 u37 37) u101 101),Z2110,Z2110⟩,⟨Z3153,(R Z6932 u82 82),Z3153,Z3153⟩,⟨(R Z3994 u72 72),Z7394,(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4050,(R (R Z7453 u37 37) u101 101),Z141⟩,⟨(R u96 Z1232 96),(R Z4799 u72 72),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2165,(R (R Z6138 u37 37) u101 101),Z2165,Z2165⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z6983 u89 89),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z471,Z4230,(R (R Z7581 u83 83) u89 89),Z471⟩,⟨(R Z1463 u124 124),Z5140,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u48 Z2349 48),Z6564,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3424,(R (R Z7090 u82 82) u118 118),Z3424,Z3424⟩⟩,⟨⟨Z671,Z4414,Z7735,Z671⟩,⟨(R u96 Z1607 96),Z5429,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2744,(R Z6743 u118 118),Z2744,Z2744⟩,⟨Z3620,(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4602,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1936,Z5749,Z1936,Z1936⟩,⟨(R (R Z2994 u114 114) u124 124),Z6854,(R (R Z2994 u114 114) u124 124),(R (R Z2994 u114 114) u124 124)⟩,⟨Z3848,(R Z7317 u82 82),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4102,(R (R Z7498 u82 82) u83 83),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1316,Z4904,Z1316,Z1316⟩,⟨Z2212,(R (R Z6216 u74 74) u118 118),Z2212,Z2212⟩,⟨Z3255,(R (R (R Z7011 u37 37) u101 101) u118 118),Z3255,Z3255⟩⟩,⟨⟨Z541,(R Z4275 u100 100),(R (R (R Z7605 u37 37) u83 83) u101 101),Z541⟩,⟨Z1508,Z5209,Z1508,Z1508⟩,⟨(R u48 Z2408 48),(R (R Z6608 u37 37) u101 101),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,(R Z7125 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z736,Z4448,(R (R Z7769 u37 37) u101 101),Z736⟩,⟨(R u96 Z1648 96),(R Z5467 u100 100),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2810 u51 51),(R Z6768 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3679,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z3679,Z3679⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4650,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2013,(R Z5832 u124 124),Z2013,Z2013⟩,⟨(R Z3051 u115 115),Z6879,(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3871,(R Z7351 u89 89),Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4142,(R (R (R Z7531 u37 37) u82 82) u101 101),(R (R Z295 u66 66) u72 72)⟩,⟨Z1374,Z5007,Z1374,Z1374⟩,⟨(R Z2241 u111 111),Z6336,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3320,(R (R Z7039 u74 74) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z588,Z4322,(R Z7688 u89 89),Z588⟩,⟨(R u32 Z1534 32),Z5267,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u49 Z2500 49),Z6652,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3501,(R (R Z7149 u37 37) u101 101),Z3501,Z3501⟩⟩,⟨⟨(R Z774 u111 111),Z4499,(R (R Z7797 u37 37) u101 101),(R Z774 u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2839 u115 115),(R (R (R Z6798 u37 37) u82 82) u101 101),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3756,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3756,Z3756⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4694,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2048 48),(R Z5872 u124 124),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3127 u57 57),Z6900,(R Z3127 u57 57),(R Z3127 u57 57)⟩,⟨Z3927,(R (R Z7373 u37 37) u101 101),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u72 72),Z4174,(R Z7549 u82 82),(R (R Z347 u67 67) u72 72)⟩,⟨(R u32 Z1414 32),Z5071,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2295,(R Z6425 u83 83),Z2295,Z2295⟩,⟨Z3372,(R (R Z7060 u37 37) u101 101),Z3372,Z3372⟩⟩,⟨⟨Z628,Z4379,(R (R (R Z7708 u37 37) u89 89) u101 101),Z628⟩,⟨(R u32 Z1575 32),(R Z5337 u124 124),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6717 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3557,(R Z7179 u74 74),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z4556 u100 100),(R (R Z7814 u37 37) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5649,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2924 113),(R Z6830 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3810,(R Z7288 u74 74),Z3810,Z3810⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z4733 u72 72),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2121,Z6008,Z2121,Z2121⟩,⟨Z3157,(R (R Z6948 u82 82) u89 89),Z3157,Z3157⟩,⟨(R Z4006 u72 72),(R (R (R Z7403 u37 37) u82 82) u101 101),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4064,(R (R (R Z7463 u37 37) u101 101) u118 118),Z161⟩,⟨(R u96 Z1245 96),(R Z4805 u72 72),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6150 u118 118),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3223,(R Z6990 u89 89),Z3223,Z3223⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4238,(R (R Z7586 u83 83) u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1475 21),(R Z5145 u124 124),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2359 48),(R (R Z6571 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3432,(R Z7097 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z689,Z4422,(R (R Z7742 u37 37) u101 101),Z689⟩,⟨(R u32 Z1628 32),Z5434,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2754,(R (R Z6750 u74 74) u82 82),Z2754,Z2754⟩,⟨Z3641,(R (R Z7212 u74 74) u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u21 Z1045 21),Z4614,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1963,(R Z5759 u100 100),Z1963,Z1963⟩,⟨Z2999,(R (R Z6859 u37 37) u101 101),Z2999,Z2999⟩,⟨Z3855,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4114,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1333,Z4916,Z1333,Z1333⟩,⟨Z2219,(R Z6224 u74 74),Z2219,Z2219⟩,⟨(R Z3262 u111 111),(R Z7017 u118 118),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z548,Z4290,(R (R (R Z7611 u37 37) u83 83) u101 101),Z548⟩,⟨(R Z1516 u85 85),Z5224,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2456 48),(R (R Z6614 u37 37) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3463,Z7133,Z3463,Z3463⟩⟩,⟨⟨Z740,Z4462,(R (R Z7773 u37 37) u101 101),Z740⟩,⟨(R u96 Z1652 96),(R Z5478 u124 124),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2817,Z6773,Z2817,Z2817⟩,⟨Z3699,(R (R Z7245 u74 74) u89 89),Z3699,Z3699⟩⟩,⟨⟨(R u21 Z1098 21),Z4660,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z5850 u124 124),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3061,Z6883,Z3061,Z3061⟩,⟨Z3877,Z7359,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z300,(R Z4150 u100 100),(R Z7535 u82 82),Z300⟩,⟨Z1378,Z5058,Z1378,Z1378⟩,⟨(R u48 Z2248 48),(R (R (R Z6372 u37 37) u82 82) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3324,(R (R (R Z7045 u37 37) u74 74) u101 101),Z3324,Z3324⟩⟩,⟨⟨Z600,Z4338,(R Z7695 u89 89),Z600⟩,⟨(R u96 Z1548 96),Z5286,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2517 113),Z6672,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3515,Z7159,Z3515,Z3515⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4514 u100 100),(R (R Z7802 u37 37) u101 101),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1734 u2 2),(R Z5547 u100 100),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2864,(R Z6803 u82 82),Z2864,Z2864⟩,⟨Z3761,(R (R (R Z7270 u37 37) u74 74) u101 101),Z3761,Z3761⟩⟩,⟨⟨(R u21 Z1149 21),(R Z4710 u124 124),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2070 112),Z5958,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3133,(R Z6907 u74 74),Z3133,Z3133⟩,⟨(R Z3974 u72 72),Z7377,(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4190,(R Z7554 u82 82),(R Z352 u67 67)⟩,⟨(R u32 Z1424 32),Z5091,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2307,(R Z6446 u83 83),Z2307,Z2307⟩,⟨Z3385,(R Z7068 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z645,Z4392,(R (R Z7713 u89 89) u118 118),Z645⟩,⟨(R u32 Z1579 32),(R Z5374 u100 100),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R (R (R Z2678 u100 100) u114 114) u115 115) u124 124),Z6725,(R (R (R (R Z2678 u100 100) u114 114) u115 115) u124 124),(R (R (R (R Z2678 u100 100) u114 114) u115 115) u124 124)⟩,⟨Z3564,(R Z7184 u74 74),Z3564,Z3564⟩⟩,⟨⟨Z990,(R Z4570 u100 100),Z7828,Z990⟩,⟨Z1819,Z5704,Z1819,Z1819⟩,⟨(R u113 Z2936 113),(R Z6835 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3823,(R Z7296 u89 89),Z3823,Z3823⟩⟩,⟨⟨Z1201,(R Z4746 u72 72),Z1201,Z1201⟩,⟨Z2135,Z6063,Z2135,Z2135⟩,⟨Z3166,(R Z6953 u82 82),Z3166,Z3166⟩,⟨(R Z4018 u72 72),(R (R (R Z7415 u37 37) u83 83) u101 101),(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R Z4034 u72 72),(R (R (R Z7436 u37 37) u89 89) u101 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u32 Z1212 32),(R Z4763 u72 72),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2145,Z6111,Z2145,Z2145⟩,⟨Z3181,(R Z6958 u82 82),Z3181,Z3181⟩⟩,⟨⟨Z377,Z4210,(R (R Z7560 u82 82) u118 118),Z377⟩,⟨(R u32 Z1432 32),Z5106,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2319 u37 37),(R Z6525 u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3395,Z7081,Z3395,Z3395⟩⟩,⟨⟨Z660,Z4402,(R Z7721 u89 89),Z660⟩,⟨(R u96 Z1600 96),Z5414,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2692 49),(R Z6734 u82 82),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3613,(R (R Z7197 u74 74) u118 118),Z3613,Z3613⟩⟩,⟨⟨Z1005,(R Z4582 u100 100),Z7850,Z1005⟩,⟨Z1828,Z5739,Z1828,Z1828⟩,⟨Z2965,Z6842,Z2965,Z2965⟩,⟨Z3828,(R (R Z7307 u82 82) u83 83),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4078,Z7484,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z4816 u72 72) u100 100),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2202,Z6166,Z2202,Z2202⟩,⟨Z3233,Z6999,Z3233,Z3233⟩⟩,⟨⟨Z522,Z4254,(R Z7594 u83 83),Z522⟩,⟨Z1482,Z5183,Z1482,Z1482⟩,⟨(R u48 Z2364 48),(R (R Z6601 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3439,(R Z7104 u83 83),Z3439,Z3439⟩⟩,⟨⟨Z705,Z4438,(R (R Z7747 u37 37) u101 101),Z705⟩,⟨(R u32 Z1638 32),Z5439,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2787,(R (R (R Z6756 u37 37) u74 74) u101 101),Z2787,Z2787⟩,⟨Z3651,(R (R Z7221 u74 74) u83 83),Z3651,Z3651⟩⟩,⟨⟨(R u21 Z1056 21),Z4628,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5788 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6867,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3861,(R Z7330 u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z262,Z4124,(R (R Z7520 u82 82) u89 89),Z262⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4932,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7029 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z560 u67 67),(R Z4303 u124 124),(R (R Z7625 u83 83) u118 118),(R Z560 u67 67)⟩,⟨(R u32 Z1521 32),(R Z5258 u100 100),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2471 48),(R (R Z6624 u37 37) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3489,Z7141,Z3489,Z3489⟩⟩,⟨⟨Z761,Z4482,Z7783,Z761⟩,⟨(R u96 Z1657 96),Z5505,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2828,Z6784,Z2828,Z2828⟩,⟨Z3710,(R Z7255 u74 74),Z3710,Z3710⟩⟩,⟨⟨(R u21 Z1103 21),Z4678,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u48 Z2035 48),Z5864,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3078,Z6891,Z3078,Z3078⟩,⟨Z3883,Z7364,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z314,Z4162,(R (R (R Z7540 u37 37) u82 82) u101 101),Z314⟩,⟨(R (R Z1407 u83 83) u89 89),Z5064,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2259 48),(R Z6388 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3331,(R Z7052 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z614 u74 74),(R Z4358 u124 124),(R Z7701 u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1559 96),Z5306,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2628,(R Z6688 u118 118),Z2628,Z2628⟩,⟨Z3524,Z7168,Z3524,Z3524⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4534,(R (R Z7807 u37 37) u101 101),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1760 u66 66) u100 100),Z5565,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2885,(R Z6809 u83 83),Z2885,Z2885⟩,⟨Z3767,(R Z7276 u74 74),Z3767,Z3767⟩⟩,⟨⟨(R u21 Z1164 21),Z4718,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z5997 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3146,(R Z6915 u74 74),Z3146,Z3146⟩,⟨(R Z3986 u72 72),(R Z7390 u118 118),(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4042 u72 72),Z7450,(R u65 Z31 65)⟩,⟨(R u32 Z1219 32),(R Z4775 u72 72),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2156,(R Z6126 u89 89),Z2156,Z2156⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z6967 u83 83),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4218,(R (R Z7578 u83 83) u89 89),(R u65 Z447 65)⟩,⟨(R u96 Z1450 96),Z5126,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6541,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3417,(R Z7086 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z668,Z4408,(R Z7731 u89 89),Z668⟩,⟨(R u96 Z1604 96),Z5422,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),Z6739,(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,⟨Z3617,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3617,Z3617⟩⟩,⟨⟨Z1035,Z4594,Z1035,Z1035⟩,⟨Z1843,Z5746,Z1843,Z1843⟩,⟨Z2979,(R (R Z6848 u37 37) u101 101),Z2979,Z2979⟩,⟨Z3832,(R Z7313 u82 82),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4094,(R (R Z7495 u82 82) u83 83),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1313,(R (R Z4860 u72 72) u100 100),Z1313,Z1313⟩,⟨Z2206,(R Z6205 u74 74),Z2206,Z2206⟩,⟨Z3248,Z7007,Z3248,Z3248⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4266,(R Z7601 u83 83),(R (R Z536 u3 3) u9 9)⟩,⟨(R u21 Z1486 21),Z5189,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2405 48),(R (R Z6605 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3452,(R Z7122 u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4444,(R Z7762 u118 118),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1645 96),Z5459,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2797,(R Z6763 u74 74),Z2797,Z2797⟩,⟨Z3674,(R (R Z7226 u74 74) u83 83),Z3674,Z3674⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4642,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2002,Z5813,Z2002,Z2002⟩,⟨(R (R Z3047 u115 115) u124 124),Z6872,(R (R Z3047 u115 115) u124 124),(R (R Z3047 u115 115) u124 124)⟩,⟨Z3866,(R Z7346 u89 89),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4135,(R Z7525 u82 82),(R Z272 u2 2)⟩,⟨Z1371,Z4959,Z1371,Z1371⟩,⟨(R Z2237 u111 111),Z6315,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3317,Z7034,Z3317,Z3317⟩⟩,⟨⟨Z567,Z4314,(R Z7630 u83 83),Z567⟩,⟨(R u32 Z1531 32),Z5264,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2484 112),Z6641,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,(R (R Z7146 u37 37) u101 101),Z3496,Z3496⟩⟩,⟨⟨Z771,Z4494,Z7792,Z771⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5524,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2835 u115 115),(R (R Z6795 u82 82) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3733,(R Z7263 u74 74),Z3733,Z3733⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4687,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2044 48),(R Z5869 u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3115,(R Z6896 u118 118),Z3115,Z3115⟩,⟨Z3911,(R (R Z7370 u37 37) u101 101),Z3911,Z3911⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4170,(R (R (R Z7544 u37 37) u82 82) u101 101),(R Z323 u3 3)⟩,⟨(R Z1411 u83 83),Z5068,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u112 Z2275 112),(R (R Z6405 u83 83) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3339,(R Z7057 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z621,Z4374,(R (R (R Z7705 u37 37) u89 89) u101 101),Z621⟩,⟨Z1572,Z5323,Z1572,Z1572⟩,⟨Z2648,Z6712,Z2648,Z2648⟩,⟨Z3543,(R (R Z7175 u74 74) u83 83),Z3543,Z3543⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4546,(R (R (R Z7811 u37 37) u101 101) u118 118),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1770,(R Z5585 u124 124),Z1770,Z1770⟩,⟨Z2891,(R Z6816 u83 83),Z2891,Z2891⟩,⟨Z3774,(R Z7282 u74 74),Z3774,Z3774⟩⟩,⟨⟨Z1194,(R Z4726 u124 124),Z1194,Z1194⟩,⟨Z2113,Z6002,Z2113,Z2113⟩,⟨Z3154,Z6937,Z3154,Z3154⟩,⟨(R Z3996 u72 72),Z7395,(R Z3996 u72 72),(R Z3996 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4054,Z7459,Z158⟩,⟨(R u96 Z1236 96),(R Z4800 u72 72),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2170,(R (R Z6139 u37 37) u101 101),Z2170,Z2170⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R (R Z6984 u37 37) u89 89) u101 101),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z472,Z4232,(R (R Z7582 u83 83) u89 89),Z472⟩,⟨Z1466,Z5141,Z1466,Z1466⟩,⟨(R u48 Z2350 48),Z6568,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3427,(R Z7091 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z676,Z4416,Z7739,Z676⟩,⟨(R u96 Z1608 96),Z5431,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2748,Z6744,Z2748,Z2748⟩,⟨Z3632,(R (R Z7208 u74 74) u82 82),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4606,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1943,(R Z5750 u124 124),Z1943,Z1943⟩,⟨(R (R Z2996 u114 114) u124 124),(R (R Z6856 u37 37) u101 101),(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩,⟨Z3849,(R Z7318 u82 82),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4106,(R (R Z7499 u82 82) u83 83),(R u65 Z221 65)⟩,⟨Z1317,Z4906,Z1317,Z1317⟩,⟨Z2214,(R Z6218 u74 74),Z2214,Z2214⟩,⟨(R Z3258 u111 111),(R (R Z7013 u37 37) u101 101),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z542,Z4278,(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),Z542⟩,⟨(R (R Z1513 u85 85) u89 89),Z5211,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2409 48),(R (R (R Z6610 u37 37) u101 101) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3458,Z7128,Z3458,Z3458⟩⟩,⟨⟨Z737,Z4450,(R (R Z7770 u37 37) u101 101),Z737⟩,⟨(R u96 Z1649 96),(R Z5468 u100 100),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2812 u51 51),Z6769,(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3680,(R (R Z7241 u74 74) u89 89),Z3680,Z3680⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4652,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2022,(R Z5836 u124 124),Z2022,Z2022⟩,⟨Z3054,Z6880,Z3054,Z3054⟩,⟨Z3873,Z7353,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4146,(R Z7532 u82 82),(R (R Z296 u66 66) u72 72)⟩,⟨Z1375,Z5030,Z1375,Z1375⟩,⟨Z2242,Z6344,Z2242,Z2242⟩,⟨Z3321,(R (R Z7040 u74 74) u83 83),Z3321,Z3321⟩⟩,⟨⟨Z590,Z4326,(R (R (R Z7689 u37 37) u89 89) u101 101),Z590⟩,⟨(R u32 Z1535 32),(R Z5269 u100 100),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6664,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3503,(R (R Z7150 u37 37) u101 101),Z3503,Z3503⟩⟩,⟨⟨(R Z775 u111 111),(R Z4502 u124 124),(R (R (R Z7798 u37 37) u101 101) u118 118),(R Z775 u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5540,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2840,(R Z6799 u82 82),Z2840,Z2840⟩,⟨Z3758,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z3758,Z3758⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z4698 u124 124),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2050 48),(R (R Z5922 u37 37) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3130 u57 57),(R (R Z6903 u74 74) u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩,⟨Z3931,(R (R Z7374 u37 37) u101 101),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u72 72),(R Z4178 u124 124),(R Z7550 u82 82),(R (R Z348 u67 67) u72 72)⟩,⟨(R u32 Z1418 32),Z5072,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2301,(R (R Z6432 u83 83) u118 118),Z2301,Z2301⟩,⟨Z3378,Z7061,Z3378,Z3378⟩⟩,⟨⟨Z633,(R Z4382 u100 100),(R (R (R Z7709 u37 37) u89 89) u101 101),Z633⟩,⟨(R u32 Z1576 32),Z5368,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R (R (R Z2675 u100 100) u114 114) u115 115) u124 124),(R Z6718 u83 83),(R (R (R (R Z2675 u100 100) u114 114) u115 115) u124 124),(R (R (R (R Z2675 u100 100) u114 114) u115 115) u124 124)⟩,⟨Z3559,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z4558 u100 100),(R (R Z7815 u37 37) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1812 u100 100) u115 115),Z5652,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R u113 Z2927 113),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3813,(R Z7290 u74 74),Z3813,Z3813⟩⟩,⟨⟨(R Z1198 u85 85),(R Z4736 u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2131,Z6030,Z2131,Z2131⟩,⟨Z3158,(R Z6949 u82 82),Z3158,Z3158⟩,⟨(R (R Z4010 u72 72) u100 100),(R (R Z7406 u82 82) u118 118),(R (R Z4010 u72 72) u100 100),(R (R Z4010 u72 72) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4066,(R (R Z7464 u37 37) u101 101),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1250 u72 72),(R Z4807 u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6154,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3224,(R (R Z6993 u37 37) u101 101),Z3224,Z3224⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z4242 u124 124),(R (R (R Z7589 u37 37) u83 83) u101 101),(R (R Z484 u2 2) u9 9)⟩,⟨Z1476,Z5146,Z1476,Z1476⟩,⟨(R u48 Z2360 48),(R (R Z6572 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3433,(R Z7098 u83 83),Z3433,Z3433⟩⟩,⟨⟨Z692,Z4426,(R (R (R Z7743 u37 37) u101 101) u118 118),Z692⟩,⟨(R u32 Z1629 32),Z5435,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2755 u50 50),(R (R Z6751 u74 74) u83 83),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3642,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3642,Z3642⟩⟩,⟨⟨(R u21 Z1046 21),Z4615,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),(R Z5764 u100 100),(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,⟨Z3005,(R (R Z6860 u37 37) u101 101),Z3005,Z3005⟩,⟨Z3857,(R Z7325 u83 83),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z247,Z4115,(R (R Z7515 u82 82) u89 89),Z247⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4926,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2223,(R (R Z6262 u37 37) u101 101),Z2223,Z2223⟩,⟨Z3264,(R Z7022 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z550,Z4294,(R Z7615 u83 83),Z550⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5225 u100 100),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2458 48),(R (R Z6616 u37 37) u101 101),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3464,Z7135,Z3464,Z3464⟩⟩,⟨⟨Z746,Z4466,(R (R Z7774 u37 37) u101 101),Z746⟩,⟨(R u96 Z1653 96),Z5480,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2821,Z6775,Z2821,Z2821⟩,⟨Z3703,(R (R Z7246 u74 74) u89 89),Z3703,Z3703⟩⟩,⟨⟨(R u21 Z1099 21),(R Z4662 u124 124),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2028 u111 111),Z5853,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3067,(R Z6884 u74 74),Z3067,Z3067⟩,⟨Z3878,Z7360,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z302,(R Z4151 u100 100),(R Z7536 u82 82),Z302⟩,⟨Z1380,Z5059,Z1380,Z1380⟩,⟨(R u48 Z2249 48),(R Z6374 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3325,(R Z7047 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z601,Z4342,(R Z7696 u89 89),Z601⟩,⟨(R u96 Z1549 96),Z5287,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2518 113),(R Z6676 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3517,Z7160,Z3517,Z3517⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4518,(R (R (R Z7803 u37 37) u101 101) u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z5548 u100 100) u124 124),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2865,(R Z6804 u82 82),Z2865,Z2865⟩,⟨Z3762,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3762,Z3762⟩⟩,⟨⟨(R u21 Z1151 21),(R Z4711 u124 124),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2079 u72 72) u100 100),(R Z5963 u74 74),(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨Z3134,(R (R (R Z6909 u37 37) u74 74) u101 101),Z3134,Z3134⟩,⟨(R Z3975 u72 72),Z7380,(R Z3975 u72 72),(R Z3975 u72 72)⟩⟩⟩,⟨⟨⟨Z354,Z4194,(R Z7555 u82 82),Z354⟩,⟨(R u32 Z1425 32),Z5093,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2308,(R (R (R Z6502 u37 37) u89 89) u101 101),Z2308,Z2308⟩,⟨Z3388,(R Z7069 u83 83),Z3388,Z3388⟩⟩,⟨⟨Z647,Z4394,(R Z7715 u89 89),Z647⟩,⟨(R u32 Z1580 32),(R Z5378 u100 100),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2681,(R Z6726 u118 118),Z2681,Z2681⟩,⟨Z3566,(R Z7185 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z991,(R Z4574 u100 100),Z7838,Z991⟩,⟨Z1820,(R Z5706 u124 124),Z1820,Z1820⟩,⟨Z2946,(R Z6836 u89 89),Z2946,Z2946⟩,⟨Z3824,(R (R Z7299 u37 37) u101 101),Z3824,Z3824⟩⟩,⟨⟨(R u32 Z1203 32),(R Z4751 u72 72),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2136,(R (R Z6070 u37 37) u101 101),Z2136,Z2136⟩,⟨Z3167,(R (R Z6954 u82 82) u118 118),Z3167,Z3167⟩,⟨(R Z4024 u72 72),(R Z7421 u83 83),(R Z4024 u72 72),(R Z4024 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4035 u72 72),(R Z7441 u89 89),(R u65 Z28 65)⟩,⟨(R u32 Z1215 32),(R Z4769 u72 72),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2146,(R Z6115 u82 82),Z2146,Z2146⟩,⟨Z3182,(R (R (R Z6963 u37 37) u83 83) u101 101),Z3182,Z3182⟩⟩,⟨⟨Z378,Z4211,(R Z7562 u82 82),Z378⟩,⟨(R u96 Z1440 96),Z5107,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2340,(R Z6528 u89 89),Z2340,Z2340⟩,⟨Z3397,(R (R Z7082 u82 82) u83 83),Z3397,Z3397⟩⟩,⟨⟨Z665,Z4404,(R (R Z7724 u89 89) u118 118),Z665⟩,⟨(R u96 Z1601 96),(R Z5416 u124 124),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6735 u83 83),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3614,(R Z7198 u74 74),Z3614,Z3614⟩⟩,⟨⟨Z1008,(R Z4583 u100 100),Z7851,Z1008⟩,⟨Z1834,Z5743,Z1834,Z1834⟩,⟨(R (R Z2970 u50 50) u57 57),Z6844,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3829,(R (R Z7309 u82 82) u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z194,Z4080,(R (R (R Z7490 u82 82) u83 83) u89 89),Z194⟩,⟨Z1307,(R Z4817 u72 72),Z1307,Z1307⟩,⟨Z2203,Z6168,Z2203,Z2203⟩,⟨Z3234,(R (R Z7001 u37 37) u101 101),Z3234,Z3234⟩⟩,⟨⟨Z531,Z4258,(R Z7595 u83 83),Z531⟩,⟨(R u21 Z1483 21),(R Z5184 u124 124),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2402 48),(R (R Z6602 u37 37) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3446,(R Z7105 u83 83),Z3446,Z3446⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4439,Z7752,(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1642 32),(R Z5440 u124 124),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2789,(R Z6758 u74 74),Z2789,Z2789⟩,⟨Z3654,(R (R Z7223 u74 74) u83 83),Z3654,Z3654⟩⟩,⟨⟨(R u21 Z1057 21),Z4630,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1977,Z5803,Z1977,Z1977⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6869 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3862,(R Z7331 u83 83),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z263,Z4126,(R Z7522 u82 82),Z263⟩,⟨(R (R Z1359 u74 74) u82 82),Z4945,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2231,Z6285,Z2231,Z2231⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7030 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z562 u67 67),Z4306,(R Z7627 u83 83),(R Z562 u67 67)⟩,⟨(R u32 Z1522 32),Z5260,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2481 112),(R (R Z6626 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,Z7143,Z3491,Z3491⟩⟩,⟨⟨Z762,Z4486,Z7785,Z762⟩,⟨(R u96 Z1658 96),(R Z5506 u124 124),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2829,(R (R Z6785 u37 37) u101 101),Z2829,Z2829⟩,⟨Z3716,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3716,Z3716⟩⟩,⟨⟨(R u21 Z1105 21),Z4680,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2038 48),Z5865,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3105,Z6892,Z3105,Z3105⟩,⟨Z3884,Z7367,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z315,Z4164,(R (R (R (R Z7541 u37 37) u82 82) u101 101) u118 118),Z315⟩,⟨(R (R Z1408 u83 83) u89 89),Z5065,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2260 48),(R Z6393 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3333,Z7053,Z3333,Z3333⟩⟩,⟨⟨Z616,Z4362,(R Z7702 u89 89),Z616⟩,⟨(R u96 Z1560 96),Z5309,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2645,Z6698,Z2645,Z2645⟩,⟨Z3525,Z7169,Z3525,Z3525⟩⟩,⟨⟨Z894,Z4536,(R (R (R Z7808 u37 37) u101 101) u118 118),Z894⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z5581 u124 124),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨(R Z2887 u118 118),(R (R (R Z6810 u37 37) u83 83) u101 101),(R Z2887 u118 118),(R Z2887 u118 118)⟩,⟨Z3769,(R Z7277 u74 74),Z3769,Z3769⟩⟩,⟨⟨Z1167,Z4720,Z1167,Z1167⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z5998 u37 37) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3147,(R (R Z6924 u37 37) u101 101),Z3147,Z3147⟩,⟨(R Z3987 u72 72),Z7392,(R Z3987 u72 72),(R Z3987 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4043 u72 72),Z7451,(R u65 Z32 65)⟩,⟨(R u32 Z1221 32),(R Z4778 u72 72),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2162,(R Z6127 u89 89),Z2162,Z2162⟩,⟨(R Z3206 u118 118),(R Z6969 u83 83),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4222,(R (R Z7579 u83 83) u89 89),(R u65 Z450 65)⟩,⟨(R u96 Z1451 96),Z5127,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),Z6557,(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3418,(R (R (R Z7087 u37 37) u82 82) u101 101),Z3418,Z3418⟩⟩,⟨⟨Z669,(R Z4410 u124 124),(R Z7732 u89 89),Z669⟩,⟨(R u96 Z1605 96),Z5423,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2742,(R (R Z6740 u37 37) u101 101),Z2742,Z2742⟩,⟨Z3618,(R (R Z7205 u74 74) u82 82),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4596,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1844,(R Z5747 u124 124),Z1844,Z1844⟩,⟨Z2991,Z6850,Z2991,Z2991⟩,⟨Z3842,(R Z7314 u82 82),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4096,(R (R (R Z7496 u82 82) u83 83) u118 118),(R u1 Z205 1)⟩,⟨Z1314,(R Z4868 u72 72),Z1314,Z1314⟩,⟨Z2209,(R Z6212 u74 74),Z2209,Z2209⟩,⟨Z3250,(R (R Z7009 u37 37) u101 101),Z3250,Z3250⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4270,(R Z7603 u83 83),(R (R Z538 u3 3) u9 9)⟩,⟨Z1489,(R Z5191 u124 124),Z1489,Z1489⟩,⟨(R u48 Z2406 48),(R (R Z6606 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3454,(R (R Z7123 u89 89) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z724,Z4446,Z7764,Z724⟩,⟨(R u96 Z1646 96),Z5460,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2803,(R Z6765 u82 82),Z2803,Z2803⟩,⟨Z3675,(R (R Z7238 u74 74) u89 89),Z3675,Z3675⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4643,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2009,(R Z5814 u124 124),Z2009,Z2009⟩,⟨(R (R Z3049 u115 115) u124 124),Z6873,(R (R Z3049 u115 115) u124 124),(R (R Z3049 u115 115) u124 124)⟩,⟨Z3868,(R Z7347 u89 89),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z293,Z4136,(R Z7528 u82 82),Z293⟩,⟨Z1372,Z4961,Z1372,Z1372⟩,⟨(R Z2238 u111 111),(R (R Z6318 u37 37) u101 101),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3318,Z7035,Z3318,Z3318⟩⟩,⟨⟨Z568,Z4318,(R Z7631 u83 83),Z568⟩,⟨(R u32 Z1532 32),(R Z5265 u124 124),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2485 112),Z6646,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,(R (R (R Z7147 u37 37) u101 101) u118 118),Z3498,Z3498⟩⟩,⟨⟨(R Z772 u111 111),Z4496,Z7793,(R Z772 u111 111)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5528,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2836 u115 115),(R Z6796 u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3735,(R Z7264 u74 74),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4690,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2045 48),(R Z5870 u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3119,Z6897,Z3119,Z3119⟩,⟨Z3915,(R (R Z7371 u37 37) u101 101),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4171,(R (R (R Z7545 u37 37) u82 82) u101 101),(R Z326 u3 3)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5069,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2281 112),(R (R (R Z6420 u37 37) u83 83) u101 101),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3341,Z7058,Z3341,Z3341⟩⟩,⟨⟨Z622,Z4375,(R (R (R Z7706 u37 37) u89 89) u101 101),Z622⟩,⟨(R u32 Z1573 32),(R Z5330 u100 100),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6714 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3553,(R (R Z7177 u74 74) u89 89),Z3553,Z3553⟩⟩,⟨⟨Z941,Z4550,(R (R Z7812 u37 37) u101 101),Z941⟩,⟨(R (R Z1788 u3 3) u51 51),Z5624,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R Z2892 u118 118),(R Z6817 u83 83),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3794,(R (R Z7283 u74 74) u118 118),Z3794,Z3794⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4730,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2115,Z6005,Z2115,Z2115⟩,⟨Z3155,(R Z6941 u118 118),Z3155,Z3155⟩,⟨(R Z3998 u72 72),Z7396,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4058,(R (R Z7461 u37 37) u101 101),Z159⟩,⟨(R u96 Z1238 96),(R Z4802 u72 72),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2176,(R (R Z6140 u37 37) u101 101),Z2176,Z2176⟩,⟨Z3211,(R (R Z6987 u89 89) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z475,Z4234,(R (R Z7584 u83 83) u89 89),Z475⟩,⟨(R u21 Z1471 21),Z5143,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2351 48),(R (R Z6569 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3428,(R Z7093 u82 82),Z3428,Z3428⟩⟩,⟨⟨Z678,Z4418,Z7740,Z678⟩,⟨Z1624,Z5432,Z1624,Z1624⟩,⟨Z2749,Z6747,Z2749,Z2749⟩,⟨Z3637,(R (R Z7209 u74 74) u82 82),Z3637,Z3637⟩⟩,⟨⟨(R Z1040 u83 83),Z4607,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R Z1946 u37 37),(R Z5751 u124 124),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2997 u114 114),(R (R Z6857 u37 37) u101 101),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3852,(R (R Z7321 u83 83) u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4110 u124 124),(R (R Z7512 u82 82) u89 89),(R u65 Z225 65)⟩,⟨Z1327,Z4910,Z1327,Z1327⟩,⟨Z2217,(R Z6221 u74 74),Z2217,Z2217⟩,⟨(R Z3260 u111 111),(R (R Z7014 u37 37) u101 101),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z544,Z4282,(R (R (R Z7608 u37 37) u83 83) u101 101),Z544⟩,⟨(R (R Z1514 u85 85) u89 89),Z5213,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2410 48),(R (R (R Z6612 u37 37) u101 101) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3460,(R (R Z7129 u37 37) u101 101),Z3460,Z3460⟩⟩,⟨⟨Z738,Z4454,(R (R (R Z7771 u37 37) u101 101) u118 118),Z738⟩,⟨(R u96 Z1650 96),(R Z5469 u100 100),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2813 u51 51),Z6770,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3684,(R (R Z7242 u74 74) u89 89),Z3684,Z3684⟩⟩,⟨⟨Z1095,Z4654,Z1095,Z1095⟩,⟨(R (R Z2024 u101 101) u111 111),Z5848,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3055,Z6881,Z3055,Z3055⟩,⟨Z3874,(R (R Z7354 u37 37) u101 101),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4147,(R Z7533 u82 82),(R Z298 u66 66)⟩,⟨Z1376,Z5053,Z1376,Z1376⟩,⟨(R u48 Z2243 48),(R (R Z6352 u82 82) u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3322,(R (R Z7042 u74 74) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z591,(R Z4330 u100 100),(R Z7691 u89 89),Z591⟩,⟨(R u96 Z1546 96),(R Z5272 u100 100),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2515 113),Z6665,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R (R Z7151 u37 37) u101 101),Z3505,Z3505⟩⟩,⟨⟨Z777,Z4506,(R (R Z7799 u37 37) u101 101),Z777⟩,⟨Z1712,Z5541,Z1712,Z1712⟩,⟨Z2841,(R Z6800 u82 82),Z2841,Z2841⟩,⟨Z3759,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4702,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u112 Z2058 112),Z5951,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3131 u57 57),(R (R Z6904 u74 74) u83 83),(R Z3131 u57 57),(R Z3131 u57 57)⟩,⟨Z3959,(R (R Z7375 u37 37) u101 101),Z3959,Z3959⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),Z4182,(R Z7551 u82 82),(R (R Z349 u67 67) u72 72)⟩,⟨(R u32 Z1419 32),Z5083,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2302,(R Z6440 u83 83),Z2302,Z2302⟩,⟨Z3380,Z7064,Z3380,Z3380⟩⟩,⟨⟨Z634,Z4386,(R (R (R Z7710 u37 37) u89 89) u101 101),Z634⟩,⟨(R u32 Z1577 32),Z5371,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R (R Z2676 u114 114) u115 115) u124 124),(R Z6720 u89 89),(R (R (R Z2676 u114 114) u115 115) u124 124),(R (R (R Z2676 u114 114) u115 115) u124 124)⟩,⟨Z3560,(R Z7181 u74 74),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z4562 u100 100),(R (R Z7817 u37 37) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R Z5671 u100 100),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨(R u113 Z2930 113),(R Z6833 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3820,(R Z7291 u74 74),Z3820,Z3820⟩⟩,⟨⟨(R Z1199 u83 83),(R Z4742 u72 72),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2133,Z6042,Z2133,Z2133⟩,⟨Z3163,(R Z6950 u82 82),Z3163,Z3163⟩,⟨(R (R Z4011 u72 72) u100 100),(R Z7408 u82 82),(R (R Z4011 u72 72) u100 100),(R (R Z4011 u72 72) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4068,(R (R Z7465 u37 37) u101 101),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1255,(R Z4808 u72 72),Z1255,Z1255⟩,⟨(R (R Z2187 u74 74) u110 110),Z6158,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3226,Z6995,Z3226,Z3226⟩⟩,⟨⟨Z512,Z4246,(R Z7590 u83 83),Z512⟩,⟨(R u21 Z1477 21),Z5147,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2361 48),Z6577,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,(R (R (R Z7099 u37 37) u83 83) u101 101),Z3434,Z3434⟩⟩,⟨⟨Z694,(R Z4430 u100 100),(R (R Z7744 u37 37) u101 101),Z694⟩,⟨(R u32 Z1631 32),Z5436,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2756 u50 50),(R (R Z6753 u74 74) u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3644,(R (R Z7217 u74 74) u83 83),Z3644,Z3644⟩⟩,⟨⟨(R u21 Z1050 21),Z4618,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z1972 u101 101) u110 110),(R Z5767 u100 100),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨Z3006,(R (R Z6861 u37 37) u101 101),Z3006,Z3006⟩,⟨Z3858,(R Z7326 u83 83),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z255,Z4118,(R (R Z7516 u82 82) u89 89),Z255⟩,⟨(R (R Z1355 u82 82) u89 89),Z4929,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2224,(R (R Z6264 u37 37) u101 101),Z2224,Z2224⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7025,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z551,Z4298,(R Z7616 u83 83),Z551⟩,⟨(R (R Z1518 u85 85) u89 89),Z5230,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2459 48),(R (R Z6618 u37 37) u101 101),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3465,Z7136,Z3465,Z3465⟩⟩,⟨⟨Z747,Z4470,(R (R Z7775 u37 37) u101 101),Z747⟩,⟨(R u96 Z1654 96),Z5499,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2822,Z6777,Z2822,Z2822⟩,⟨Z3704,(R (R Z7247 u74 74) u89 89),Z3704,Z3704⟩⟩,⟨⟨(R u21 Z1100 21),Z4666,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z2029 u101 101) u111 111),Z5859,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z3073,(R Z6887 u82 82),Z3073,Z3073⟩,⟨Z3879,Z7361,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z308,Z4154,(R Z7537 u82 82),Z308⟩,⟨Z1385,Z5060,Z1385,Z1385⟩,⟨(R u48 Z2253 48),(R Z6380 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3326,(R Z7049 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z611,Z4346,(R (R (R Z7697 u37 37) u89 89) u101 101),Z611⟩,⟨(R u96 Z1556 96),Z5303,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2519 113),(R Z6680 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3519,Z7161,Z3519,Z3519⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4522,(R (R Z7804 u37 37) u101 101),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5557,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2866,(R Z6805 u82 82),Z2866,Z2866⟩,⟨Z3763,(R (R Z7273 u74 74) u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u21 Z1160 21),Z4714,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2083,(R Z5977 u83 83),Z2083,Z2083⟩,⟨Z3135,(R (R Z6912 u74 74) u118 118),Z3135,Z3135⟩,⟨(R Z3978 u72 72),Z7381,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨Z356,Z4198,(R (R Z7557 u82 82) u118 118),Z356⟩,⟨(R u32 Z1426 32),Z5097,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2311,(R (R (R Z6504 u37 37) u89 89) u101 101),Z2311,Z2311⟩,⟨Z3392,(R (R Z7074 u37 37) u101 101),Z3392,Z3392⟩⟩,⟨⟨Z648,Z4398,(R Z7716 u89 89),Z648⟩,⟨(R u32 Z1581 32),(R Z5381 u100 100),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u49 Z2682 49),Z6729,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3572,(R Z7186 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z992,(R Z4575 u100 100),(R Z7847 u118 118),Z992⟩,⟨Z1821,(R Z5712 u100 100),Z1821,Z1821⟩,⟨Z2958,(R Z6837 u89 89),Z2958,Z2958⟩,⟨Z3825,Z7303,Z3825,Z3825⟩⟩,⟨⟨(R u32 Z1206 32),(R Z4754 u72 72),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2138,(R Z6081 u118 118),Z2138,Z2138⟩,⟨Z3175,(R Z6955 u82 82),Z3175,Z3175⟩,⟨(R Z4026 u72 72),(R Z7422 u83 83),(R Z4026 u72 72),(R Z4026 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4038 u72 72) u124 124),(R Z7442 u89 89),(R u65 Z29 65)⟩,⟨(R u32 Z1216 32),(R Z4773 u72 72),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2151,(R Z6118 u83 83),Z2151,Z2151⟩,⟨Z3184,(R Z6965 u83 83),Z3184,Z3184⟩⟩,⟨⟨Z379,Z4212,(R Z7565 u82 82),Z379⟩,⟨(R u96 Z1444 96),Z5110,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R Z6538 u37 37) u101 101),(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3399,(R (R Z7084 u82 82) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z666,Z4406,(R Z7728 u89 89),Z666⟩,⟨(R u96 Z1602 96),Z5418,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6737 u89 89),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3615,(R Z7199 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z1014,(R Z4586 u100 100),Z7852,Z1014⟩,⟨Z1837,(R Z5744 u124 124),Z1837,Z1837⟩,⟨(R (R Z2971 u50 50) u57 57),Z6846,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3830,(R Z7311 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4082 u100 100),(R (R Z7491 u82 82) u83 83),(R u1 Z195 1)⟩,⟨Z1309,(R Z4853 u72 72),Z1309,Z1309⟩,⟨Z2204,(R Z6193 u74 74),Z2204,Z2204⟩,⟨Z3235,(R Z7004 u118 118),Z3235,Z3235⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4260,(R (R (R Z7597 u37 37) u83 83) u101 101),(R (R Z533 u3 3) u9 9)⟩,⟨(R u21 Z1484 21),Z5185,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2403 48),(R (R Z6603 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3447,(R Z7106 u83 83),Z3447,Z3447⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4442,Z7757,(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1643 96),Z5442,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2795,(R (R Z6759 u74 74) u118 118),Z2795,Z2795⟩,⟨Z3656,(R (R Z7224 u74 74) u83 83),Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1058 21),Z4634,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z1996,Z5807,Z1996,Z1996⟩,⟨Z3044,Z6870,Z3044,Z3044⟩,⟨Z3863,(R Z7344 u89 89),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z267,Z4130,(R (R (R Z7523 u37 37) u82 82) u101 101),Z267⟩,⟨Z1360,Z4953,Z1360,Z1360⟩,⟨Z2235,Z6287,Z2235,Z2235⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7031,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z564 u67 67),Z4307,(R Z7628 u83 83),(R Z564 u67 67)⟩,⟨(R u32 Z1523 32),Z5262,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2482 112),(R (R Z6628 u37 37) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,Z7144,Z3493,Z3493⟩⟩,⟨⟨Z764,Z4490,(R Z7787 u118 118),Z764⟩,⟨Z1659,(R Z5507 u124 124),Z1659,Z1659⟩,⟨Z2833,Z6787,Z2833,Z2833⟩,⟨Z3719,(R Z7261 u74 74),Z3719,Z3719⟩⟩,⟨⟨Z1112,(R Z4682 u124 124),Z1112,Z1112⟩,⟨(R u48 Z2039 48),(R Z5866 u124 124),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3108,(R (R Z6893 u37 37) u101 101),Z3108,Z3108⟩,⟨Z3885,Z7368,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z316,Z4166,(R (R (R Z7542 u37 37) u82 82) u101 101),Z316⟩,⟨(R Z1409 u89 89),Z5066,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2261 48),(R Z6398 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,(R Z7054 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R Z617 u74 74),Z4366,(R Z7703 u89 89),(R Z617 u74 74)⟩,⟨(R u96 Z1561 96),Z5312,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2646,Z6704,Z2646,Z2646⟩,⟨Z3536,(R Z7173 u74 74),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4538,(R (R (R Z7809 u37 37) u101 101) u118 118),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5582,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R Z2888 u118 118),(R Z6812 u83 83),(R Z2888 u118 118),(R Z2888 u118 118)⟩,⟨Z3771,(R Z7280 u74 74),Z3771,Z3771⟩⟩,⟨⟨Z1173,(R Z4722 u124 124),Z1173,Z1173⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z5999 u37 37) u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3152,Z6930,Z3152,Z3152⟩,⟨(R Z3990 u72 72),Z7393,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4046 u72 72),Z7452,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1229 96),(R Z4779 u72 72),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2164,(R (R Z6137 u37 37) u101 101),Z2164,Z2164⟩,⟨(R Z3207 u110 110),(R Z6982 u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4226,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1456 96),(R Z5138 u100 100),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2346 u101 101) u110 110),Z6560,(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3420,(R Z7089 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z670,(R Z4411 u124 124),(R (R Z7733 u37 37) u101 101),Z670⟩,⟨(R u96 Z1606 96),Z5427,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2743,Z6742,Z2743,Z2743⟩,⟨Z3619,(R (R Z7206 u74 74) u82 82),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4598,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨(R (R Z2993 u114 114) u124 124),Z6853,(R (R Z2993 u114 114) u124 124),(R (R Z2993 u114 114) u124 124)⟩,⟨Z3847,(R Z7316 u82 82),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4098,(R (R Z7497 u82 82) u83 83),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1315,(R Z4900 u72 72),Z1315,Z1315⟩,⟨Z2211,(R (R Z6214 u74 74) u118 118),Z2211,Z2211⟩,⟨Z3252,(R (R Z7010 u37 37) u101 101),Z3252,Z3252⟩⟩,⟨⟨Z539,(R Z4274 u100 100),(R Z7604 u83 83),Z539⟩,⟨Z1502,Z5192,Z1502,Z1502⟩,⟨(R u48 Z2407 48),(R (R Z6607 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3455,(R Z7124 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z735,Z4447,Z7768,Z735⟩,⟨(R u96 Z1647 96),(R Z5464 u100 100),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2807,(R Z6766 u83 83),Z2807,Z2807⟩,⟨Z3677,(R (R Z7239 u74 74) u89 89),Z3677,Z3677⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4646,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2010,Z5816,Z2010,Z2010⟩,⟨(R (R Z3050 u115 115) u124 124),Z6878,(R (R Z3050 u115 115) u124 124),(R (R Z3050 u115 115) u124 124)⟩,⟨Z3869,(R Z7350 u89 89),Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4138,(R Z7529 u82 82),(R (R Z294 u66 66) u72 72)⟩,⟨Z1373,Z4994,Z1373,Z1373⟩,⟨(R Z2240 u111 111),(R (R Z6320 u37 37) u101 101),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3319,(R Z7037 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z569,Z4320,(R Z7632 u83 83),Z569⟩,⟨(R u32 Z1533 32),Z5266,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z6648,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3500,(R (R Z7148 u37 37) u101 101),Z3500,Z3500⟩⟩,⟨⟨(R Z773 u111 111),Z4498,Z7796,(R Z773 u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5536,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2838 u115 115),(R Z6797 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3741,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4692,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2047 48),Z5871,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,Z6899,Z3121,Z3121⟩,⟨Z3919,(R (R (R Z7372 u37 37) u101 101) u118 118),Z3919,Z3919⟩⟩⟩,⟨⟨⟨Z346,Z4172,(R Z7546 u82 82),Z346⟩,⟨Z1413,(R Z5070 u124 124),Z1413,Z1413⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6422 u83 83),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3351,Z7059,Z3351,Z3351⟩⟩,⟨⟨Z627,Z4378,(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),Z627⟩,⟨(R u32 Z1574 32),Z5336,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6715,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3555,(R Z7178 u74 74),Z3555,Z3555⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z4554 u100 100),(R (R Z7813 u37 37) u101 101),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5643,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2921 113),(R Z6829 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3799,(R (R Z7284 u74 74) u118 118),Z3799,Z3799⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4732,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2116,Z6006,Z2116,Z2116⟩,⟨Z3156,Z6945,Z3156,Z3156⟩,⟨(R Z4002 u72 72),Z7397,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4062,(R (R Z7462 u37 37) u101 101),Z160⟩,⟨(R u96 Z1242 96),(R (R Z4803 u72 72) u100 100),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2183 u110 110),Z6146,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3222,(R Z6989 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z478,Z4236,(R (R Z7585 u83 83) u89 89),Z478⟩,⟨(R u21 Z1474 21),Z5144,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2352 48),(R (R Z6570 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3430,(R (R Z7096 u83 83) u89 89),Z3430,Z3430⟩⟩,⟨⟨Z680,Z4419,(R (R Z7741 u37 37) u101 101),Z680⟩,⟨(R u32 Z1627 32),(R Z5433 u100 100),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2750,(R Z6749 u74 74),Z2750,Z2750⟩,⟨Z3639,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4610 u124 124),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1948 u37 37),(R Z5757 u100 100),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2998 u114 114) u124 124),(R (R (R Z6858 u37 37) u101 101) u118 118),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩,⟨Z3854,(R Z7323 u83 83),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4111 u124 124),(R (R Z7513 u82 82) u89 89),(R u65 Z231 65)⟩,⟨Z1329,Z4912,Z1329,Z1329⟩,⟨Z2218,(R Z6223 u74 74),Z2218,Z2218⟩,⟨(R Z3261 u111 111),(R (R Z7015 u37 37) u101 101),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z545,Z4286,(R (R (R Z7610 u37 37) u83 83) u101 101),Z545⟩,⟨(R Z1515 u89 89),Z5217,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2411 48),(R (R Z6613 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3462,Z7131,Z3462,Z3462⟩⟩,⟨⟨Z739,(R Z4458 u124 124),(R (R Z7772 u37 37) u101 101),Z739⟩,⟨(R u96 Z1651 96),(R (R Z5470 u100 100) u124 124),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2815,(R (R Z6771 u37 37) u101 101),Z2815,Z2815⟩,⟨Z3697,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u21 Z1096 21),Z4658,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2025 u101 101) u111 111),Z5849,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3056,Z6882,Z3056,Z3056⟩,⟨Z3875,Z7355,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4148,(R (R Z7534 u82 82) u118 118),(R (R Z299 u66 66) u72 72)⟩,⟨Z1377,Z5056,Z1377,Z1377⟩,⟨(R u48 Z2247 48),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3323,(R Z7044 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z599,Z4334,(R Z7694 u89 89),Z599⟩,⟨(R u96 Z1547 96),Z5277,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2516 113),Z6670,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,(R Z7158 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4510,(R (R Z7801 u37 37) u101 101),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1723,(R Z5543 u100 100),Z1723,Z1723⟩,⟨Z2853,(R Z6802 u82 82),Z2853,Z2853⟩,⟨Z3760,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3760,Z3760⟩⟩,⟨⟨Z1148,Z4703,Z1148,Z1148⟩,⟨(R u112 Z2064 112),Z5955,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3132,(R (R Z6906 u74 74) u89 89),Z3132,Z3132⟩,⟨Z3967,(R (R Z7376 u37 37) u101 101),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u72 72),Z4183,(R Z7553 u82 82),(R (R Z351 u67 67) u72 72)⟩,⟨(R u32 Z1420 32),Z5089,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2305,(R Z6444 u83 83),Z2305,Z2305⟩,⟨Z3384,Z7066,Z3384,Z3384⟩⟩,⟨⟨(R Z644 u9 9),Z4390,(R (R (R Z7711 u37 37) u89 89) u101 101),(R Z644 u9 9)⟩,⟨(R u32 Z1578 32),Z5372,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R Z6723 u37 37) u101 101),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3561,(R (R Z7183 u74 74) u118 118),Z3561,Z3561⟩⟩,⟨⟨Z989,(R Z4566 u100 100),Z7820,Z989⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z5681,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R u113 Z2933 113),(R (R Z6834 u89 89) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3821,(R Z7294 u83 83),Z3821,Z3821⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z4745 u72 72),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2134,(R Z6045 u82 82),Z2134,Z2134⟩,⟨Z3165,(R (R (R Z6951 u37 37) u82 82) u101 101),Z3165,Z3165⟩,⟨(R Z4014 u72 72),(R (R Z7412 u83 83) u89 89),(R Z4014 u72 72),(R Z4014 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4070,(R (R Z7466 u37 37) u101 101),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4809 u72 72),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6159,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3229,(R Z6996 u118 118),Z3229,Z3229⟩⟩,⟨⟨Z518,Z4247,(R Z7591 u83 83),Z518⟩,⟨Z1478,(R Z5152 u100 100),Z1478,Z1478⟩,⟨(R u48 Z2362 48),Z6578,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3436,(R Z7101 u83 83),Z3436,Z3436⟩⟩,⟨⟨Z695,(R Z4431 u100 100),(R (R Z7745 u37 37) u101 101),Z695⟩,⟨(R u32 Z1634 32),Z5437,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2757 u50 50),(R Z6754 u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3645,(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),Z3645,Z3645⟩⟩,⟨⟨(R u21 Z1051 21),Z4622,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R Z1974 u101 101) u110 110) u118 118),(R Z5781 u100 100),(R (R (R Z1974 u101 101) u110 110) u118 118),(R (R (R Z1974 u101 101) u110 110) u118 118)⟩,⟨Z3009,(R (R Z6862 u37 37) u101 101),Z3009,Z3009⟩,⟨Z3859,(R Z7328 u83 83),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z257,Z4122,(R (R (R Z7517 u82 82) u89 89) u118 118),Z257⟩,⟨(R (R Z1356 u74 74) u89 89),Z4930,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2225,Z6269,Z2225,Z2225⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7027 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z557,Z4299,(R Z7619 u83 83),Z557⟩,⟨Z1519,Z5236,Z1519,Z1519⟩,⟨(R u48 Z2462 48),(R (R Z6620 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3467,(R (R Z7137 u37 37) u101 101),Z3467,Z3467⟩⟩,⟨⟨Z748,(R Z4474 u100 100),Z7776,Z748⟩,⟨(R u96 Z1655 96),Z5501,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2823,Z6778,Z2823,Z2823⟩,⟨Z3706,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3706,Z3706⟩⟩,⟨⟨(R u21 Z1101 21),Z4674,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2030,Z5862,Z2030,Z2030⟩,⟨Z3075,(R Z6888 u83 83),Z3075,Z3075⟩,⟨Z3880,(R (R Z7362 u37 37) u101 101),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z309,Z4158,(R Z7538 u82 82),Z309⟩,⟨Z1396,Z5062,Z1396,Z1396⟩,⟨(R u48 Z2254 48),(R (R Z6381 u82 82) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3327,(R Z7050 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R Z612 u74 74),Z4350,(R Z7698 u89 89),(R Z612 u74 74)⟩,⟨(R u96 Z1557 96),(R Z5304 u124 124),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u113 Z2520 113),(R Z6684 u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3521,(R Z7163 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4526,(R (R Z7805 u37 37) u101 101),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5562,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2872,(R (R Z6807 u83 83) u89 89),Z2872,Z2872⟩,⟨Z3764,(R Z7274 u74 74),Z3764,Z3764⟩⟩,⟨⟨(R u21 Z1161 21),Z4715,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2084,(R Z5987 u89 89),Z2084,Z2084⟩,⟨Z3141,(R Z6913 u74 74),Z3141,Z3141⟩,⟨(R Z3979 u72 72),Z7382,(R Z3979 u72 72),(R Z3979 u72 72)⟩⟩⟩,⟨⟨⟨Z374,Z4202,(R (R Z7558 u82 82) u118 118),Z374⟩,⟨(R u32 Z1430 32),Z5100,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2314,(R (R Z6516 u89 89) u118 118),Z2314,Z2314⟩,⟨Z3393,Z7076,Z3393,Z3393⟩⟩,⟨⟨Z652,Z4399,(R (R Z7718 u89 89) u118 118),Z652⟩,⟨(R u32 Z1582 32),Z5410,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u49 Z2686 49),Z6732,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3579,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3579,Z3579⟩⟩,⟨⟨Z993,(R (R Z4578 u100 100) u124 124),(R Z7848 u118 118),Z993⟩,⟨Z1822,Z5727,Z1822,Z1822⟩,⟨Z2959,(R Z6838 u89 89),Z2959,Z2959⟩,⟨Z3826,Z7305,Z3826,Z3826⟩⟩,⟨⟨(R u32 Z1209 32),(R Z4757 u72 72),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2141,(R Z6084 u118 118),Z2141,Z2141⟩,⟨Z3176,(R Z6956 u82 82),Z3176,Z3176⟩,⟨(R Z4028 u72 72),(R Z7434 u89 89),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37214 ok37214)
