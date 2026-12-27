import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36158 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3375457) (lf 135247849963540) (lf 1138823)) (node (lf 3288702993) (lf 9372026939125384740892) (lf 1126008766681956422) (lf 3288702993)) (node (lf 999913480378695822) (lf 8855419052257054507084) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 13503584177088541573198) (lf 78072707661832) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 96216999387271) (lf 1135024766928781398) (lf 891797393312612378) (lf 96216999387271)) (node (lf 16711622809) (lf 7896134297435675148328) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 141300800765960) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 115456103563272) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269787) (lf 7822131139562495524888) (lf 1062958370958917668) (lf 1269787)) (node (lf 2105535) (lf 9150422825756193669166) (lf 2105535) (lf 2105535)) (node (lf 138003407790235) (lf 141304022384660) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245757) (lf 8707754992490189996044) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 7822320290746845429784) (lf 127550731649066) (lf 270361)) (node (lf 1486246157188956235) (lf 9298140897932261146678) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1892547) (lf 17247879218) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 1098962979258581012) (lf 3359007) (lf 3359007)))) (node (node (node (lf 565285) (lf 3244397) (lf 1062931982679572502) (lf 565285)) (node (lf 1378133375436881971) (lf 6862999530218191224862) (lf 9224480052113669275756) (lf 1378133375436881971)) (node (lf 16174948557) (lf 9298239990318203011150) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991730552880) (lf 137447140917256) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9346855575561) (lf 8855193839290336739344) (lf 891797393312727066) (lf 9346855575561)) (node (lf 137451705688218) (lf 7600842279266732589100) (lf 137451705688218) (lf 137451705688218)) (node (lf 9076798002144061571222) (lf 141296639754252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955257345633878072) (lf 945832893064839180) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 120409073885339) (lf 7895963151853741735960) (lf 1126015363751493668) (lf 120409073885339)) (node (lf 1459212463857270853) (lf 9371873826633658515502) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 1157532866709061658) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186097745982) (lf 693632410356760590) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12282355847) (lf 9150548914451132366872) (lf 1098986069003108402) (lf 12282355847)) (node (lf 59928820162635) (lf 8043708259921224646714) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621361844068098120) (lf 1157536168196784198) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3195187) (lf 107756703268884) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10403045515) (lf 3277175) (lf 882787994900512790) (lf 10403045515)) (node (lf 134153036562613) (lf 8855364983772758523934) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605361377491) (lf 9372026971011221946454) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329169461) (lf 127550328438792) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190542357) (lf 9371864802941729341456) (lf 9076707896060143026202) (lf 46731190542357)) (node (lf 12685058205) (lf 9371783753541599313964) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 1157509776159227918) (lf 14564384921) (lf 14564384921)) (node (lf 68727731871803) (lf 693631315811188748) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85835946946058649289785356) (lf 7822203197156533583896) (lf 115454224252970) (lf 85835946946058649289785356)) (node (lf 113812943986823) (lf 7896044232040197341236) (lf 113812943986823) (lf 113812943986823)) (node (lf 6376087583) (lf 141300800765988) (lf 6376087583) (lf 6376087583)) (node (lf 3219847) (lf 882783596854001678) (lf 3219847) (lf 3219847))) (node (node (lf 10994736881380318609451) (lf 9371702679952213475356) (lf 115456103563314) (lf 10994736881380318609451)) (node (lf 130305886871693) (lf 9150666026733141884986) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742795) (lf 1157554860700041298) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 137447141163028) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112711552868493) (lf 3416479) (lf 8707773012386257649686) (lf 112711552868493)) (node (lf 3825655861) (lf 8855220874082240544808) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 141302814277665) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511255) (lf 135247849472008) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7895918115861830975622) (lf 6641530511643681980440) (lf 107756703334436) (lf 7895918115861830975622)) (node (lf 12819325103) (lf 9371927868729675431980) (lf 12819325103) (lf 12819325103)) (node (lf 67626072629275) (lf 17247272980) (lf 67626072629275) (lf 67626072629275)) (node (lf 9298289549712696230074) (lf 1098955282677317644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 52231030431767) (lf 7379517368183718068248) (lf 1062958370958917674) (lf 52231030431767)) (node (lf 114912455614661) (lf 7379535399074901999670) (lf 114912455614661) (lf 114912455614661)) (node (lf 729169) (lf 141300532297770) (lf 729169) (lf 729169)) (node (lf 3490065) (lf 945838390622994452) (lf 3490065) (lf 3490065))) (node (node (lf 129754184654988) (lf 8855337961075482624028) (lf 9224281871739832057924) (lf 129754184654988)) (node (lf 52232104534031) (lf 9371909869724328706120) (lf 52232104534031) (lf 52232104534031)) (node (lf 68726792233005) (lf 141304022384750) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342667) (lf 1126008766681628692) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 693636808805924886) (lf 1597579)) (node (lf 7583703057) (lf 6715371534432717832222) (lf 1044946171607187530) (lf 7583703057)) (node (lf 5436465169) (lf 9372026965513663807564) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 2416082952) (lf 1974385) (lf 1974385))) (node (node (lf 113811198713999) (lf 1144052856904466556) (lf 1062934181702828058) (lf 113811198713999)) (node (lf 32439015923739) (lf 8855401018067335692328) (lf 32439015923739) (lf 32439015923739)) (node (lf 65426780905495) (lf 17247879176) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 639588115316588556) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50031738740763) (lf 9150296712871999160344) (lf 1126008766681628708) (lf 50031738740763)) (node (lf 1515697) (lf 8855337970971087274030) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029609626) (lf 1157532866440626198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872510601273245884) (lf 8707809035685718540300) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319065) (lf 9150485864056349065240) (lf 1108015258624950314) (lf 1319065)) (node (lf 113813212455051) (lf 9372062982216054931510) (lf 113813212455051) (lf 113813212455051)) (node (lf 133056612319426) (lf 891820483057057825) (lf 133056612319426) (lf 133056612319426)) (node (lf 3326245) (lf 3355738132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1237127) (lf 3309935) (lf 1125982378402283542) (lf 1237127)) (node (lf 1482805) (lf 9371765731446508404766) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 9371909876321398472788) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011328954544) (lf 1062931982679457800) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 82208726765350394861289480) (lf 9371720687753653223440) (lf 84669777723418) (lf 82208726765350394861289480)) (node (lf 4094124061) (lf 7527082324569524437036) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 1157533965281181708) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 1125976880844013580) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120409073901723) (lf 9297915701458217795608) (lf 129749754937380) (lf 120409073901723)) (node (lf 112163609419970) (lf 8855419035764380090414) (lf 112163609419970) (lf 112163609419970)) (node (lf 16980353243) (lf 1157552657918656538) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118619870) (lf 909805195020763150) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 126455515512966) (lf 9150666008041444212760) (lf 945864778902454322) (lf 126455515512966)) (node (lf 59929625469003) (lf 9371873833230728282170) (lf 59929625469003) (lf 59929625469003)) (node (lf 128108608430249) (lf 141300532625478) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326259) (lf 129749620178964) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1155085) (lf 3449251) (lf 82470754467862) (lf 1155085)) (node (lf 1499191) (lf 9371900839435329765406) (lf 1499191) (lf 1499191)) (node (lf 8929206034056162730178) (lf 9150666044325327929434) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1675407238955171892) (lf 135247849357320) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 47830836387863) (lf 9371900831738748370960) (lf 9076861018447473901594) (lf 47830836387863)) (node (lf 16980091037) (lf 7896125292435443646508) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 1157533965415399438) (lf 16711885001) (lf 16711885001)) (node (lf 67627146502203) (lf 945832893064970252) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 85837127663781805736230924) (lf 9150368770466037219352) (lf 134148203626538) (lf 85837127663781805736230924)) (node (lf 8486430125394151096454) (lf 9298077846437966217268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523603999) (lf 141302814277668) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 7305793436785970806798) (lf 3416479) (lf 3416479))) (node (node (lf 1417261) (lf 9371720694350722990108) (lf 1126029657402867762) (lf 1417261)) (node (lf 121509793800333) (lf 9372062984415078187066) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960491) (lf 1157562557281550418) (lf 7449960491) (lf 7449960491)) (node (lf 3178821) (lf 1044942872669356052) (lf 3178821) (lf 3178821)))) (node (node (node (lf 918828891648401546) (lf 3539325) (lf 9224281846451064619030) (lf 918828891648401546)) (node (lf 3825541145) (lf 7600896320263237877800) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 141304022384673) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537923154006) (lf 1098986069003108360) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 7896026205551422750854) (lf 7600761203478323494936) (lf 127550328553508) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 9372062976718496792620) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 107762944606228) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084829) (lf 891789696731332620) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 87421577519247) (lf 7896026202248525037592) (lf 945866977925742634) (lf 87421577519247)) (node (lf 128107668906183) (lf 9150422830154240180278) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827025) (lf 141303082745898) (lf 1827025) (lf 1827025)) (node (lf 3375385) (lf 1098960780235292692) (lf 3375385) (lf 3375385))) (node (node (lf 1433647) (lf 9298077833243826683932) (lf 1062957271581818948) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 9298239987019668127816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845393964) (lf 76967156219912) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3359055) (lf 1098989367538040852) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 172041) (lf 3195235) (lf 9224065673668950442006) (lf 172041)) (node (lf 16174686383) (lf 7527046288075924013086) (lf 1098989367538335818) (lf 16174686383)) (node (lf 7583965257) (lf 8043744299713359953998) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913489) (lf 108856348934152) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 113810124955783) (lf 9371630615761105649680) (lf 84665751126042) (lf 113810124955783)) (node (lf 94905178124558541550665754) (lf 9371927866530652176424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441649815) (lf 1157503178955145228) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440393785) (lf 675616911396077580) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 87421711769747) (lf 6420223625954293252120) (lf 111058056986660) (lf 87421711769747)) (node (lf 2105505) (lf 8855355985369596788782) (lf 2105505) (lf 2105505)) (node (lf 6241869909) (lf 1157554856673509398) (lf 6241869909) (lf 6241869909)) (node (lf 69827243728959) (lf 9076861010750892507148) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 3557138469) (lf 9371864807339775852568) (lf 137447141654570) (lf 3557138469)) (node (lf 129207314800843) (lf 9150485882748046737466) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 1157536168062566468) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 115454224138260) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2751602697) (lf 3457393) (lf 909809593067323414) (lf 2751602697)) (node (lf 64324987412517) (lf 9150422816960100646942) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 9298276022413756923988) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846348531) (lf 882790193923571720) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850316) (lf 9297942718657935556624) (lf 882790196742488090) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 1157552656979132428) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302006923448) (lf 9076473701182937939980) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8043492070650799079562) (lf 7527046284777389129752) (lf 134148204118052) (lf 8043492070650799079562)) (node (lf 47834058006599) (lf 9150666020136072118318) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832803997) (lf 1157562553523453978) (lf 14832803997) (lf 14832803997)) (node (lf 1056895) (lf 78072707842062) (lf 1056895) (lf 1056895))) (node (node (lf 57727649128485) (lf 9372062965723380514840) (lf 1107994367903711282) (lf 57727649128485)) (node (lf 100344237589254090412032012) (lf 8855401027962940342330) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621465800) (lf 1157540566511796298) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506487) (lf 137447141097492) (lf 3506487) (lf 3506487)))) (node (node (node (lf 42334217805837) (lf 3187075) (lf 7748515298953851863062) (lf 42334217805837)) (node (lf 65425170161687) (lf 9371927861033094037534) (lf 65425170161687) (lf 65425170161687)) (node (lf 8929206034056095482002) (lf 9372063002007264231514) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028021) (lf 129749620178952) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252047977422454807) (lf 9150666003643397701648) (lf 108856349114404) (lf 1252047977422454807)) (node (lf 4228341791) (lf 9298077842039919706156) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278219) (lf 1157554856136638478) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067229371) (lf 1098955282677268492) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 8117414157133615939724) (lf 6862999526919656341528) (lf 945863679390810154) (lf 8117414157133615939724)) (node (lf 57729259987013) (lf 8855419039062914973748) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070879) (lf 134149076582436) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 909805197436993550) (lf 3547567) (lf 3547567))) (node (node (lf 59927477723179) (lf 7822230220953321111580) (lf 8560181070686570725444) (lf 59927477723179)) (node (lf 8707854109071898132620) (lf 8855365006862502707272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 1157560359734657128) (lf 16846266603) (lf 16846266603)) (node (lf 3260743) (lf 1107993268392067092) (lf 3260743) (lf 3260743)))) (node (node (node (lf 25840603766799) (lf 3473791) (lf 9224434968838395494422) (lf 25840603766799)) (node (lf 12416639145) (lf 9371783751342576058408) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 17247141896) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672231) (lf 108859033698312) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 84628054252200188107210772) (lf 6346391613663047041048) (lf 137447141163044) (lf 84628054252200188107210772)) (node (lf 17114325151) (lf 6863008546213539004462) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066955) (lf 141300800765972) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727731888189) (lf 76973196328972) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 122606218043535) (lf 9371765728147973521432) (lf 1098989367538040874) (lf 122606218043535)) (node (lf 972891882211819716) (lf 9371864823832450269238) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2105565) (lf 141304022384682) (lf 2105565) (lf 2105565)) (node (lf 3195163) (lf 84665214124052) (lf 3195163) (lf 3195163))) (node (node (lf 11142328850567662002218) (lf 9371900838335818137628) (lf 1126007667170328644) (lf 11142328850567662002218)) (node (lf 122609439695047) (lf 9372081006510169096264) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080994218401956012) (lf 882782497342062600) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3293523) (lf 1098993765584617492) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 303117) (lf 3342691) (lf 891795194289356822) (lf 303117)) (node (lf 11879653521) (lf 7600842271570151194654) (lf 9003074072938827055186) (lf 11879653521)) (node (lf 14027448521) (lf 9371909873022863589454) (lf 14027448521) (lf 14027448521)) (node (lf 62129722499121) (lf 129749619998728) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7600842263877932630150) (lf 8855148803294062952464) (lf 945840589646413850) (lf 7600842263877932630150)) (node (lf 137451705696443) (lf 9372062974519473537064) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804653068487) (lf 1157507577001721868) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528306077753) (lf 76969169551372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 102814874558611) (lf 7379454317788934766616) (lf 1044950569250865188) (lf 102814874558611)) (node (lf 1663171) (lf 8043708253324154880046) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 1157562553255018518) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227967) (lf 891790796242714638) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 15503581353) (lf 9298086838244058185752) (lf 909834881834975282) (lf 15503581353)) (node (lf 8634004080183119200394) (lf 8855355991966666555450) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 141300398407748) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506477) (lf 134148203511828) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 82470754402326) (lf 40134926082057)) (node (lf 93091568025198314593337364) (lf 8855337962174994251806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211795902611) (lf 9298140915524447191126) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 107756703219720) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 9371783738148436525072) (lf 7748524308352129875994) (lf 14161207443)) (node (lf 12685107373) (lf 7600896322462261133356) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 1157560353560641548) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979483) (lf 693631311784656908) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043618172539877081226) (lf 6862972505321892069400) (lf 1126035154961088548) (lf 8043618172539877081226)) (node (lf 179226167279687) (lf 9372062977818008420398) (lf 179226167279687) (lf 179226167279687)) (node (lf 1826911) (lf 141300398063652) (lf 1826911) (lf 1826911)) (node (lf 2105599) (lf 78068681359374) (lf 2105599) (lf 2105599))) (node (node (lf 15637815465) (lf 6715326497336932417564) (lf 1098989367538040882) (lf 15637815465)) (node (lf 121509793849541) (lf 8855419042361449857082) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621220008) (lf 1157559258209747018) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3350935) (lf 115454224252948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112710479093899) (lf 3309947) (lf 9224254824853300346902) (lf 112710479093899)) (node (lf 16577454263) (lf 9372080983420424912926) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158293) (lf 9372081028500401651824) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027414004367540) (lf 108856349179912) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 100615985488019) (lf 9372080975723843518480) (lf 7382319140) (lf 100615985488019)) (node (lf 4228243487) (lf 9371900847131911159852) (lf 4228243487) (lf 4228243487)) (node (lf 52232909840411) (lf 1157562552718147598) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372081034555501134042) (lf 891789696731267084) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 52228882915351) (lf 8043591147639215128600) (lf 1107993268392067114) (lf 52228882915351)) (node (lf 57730333745221) (lf 9150666023434607001652) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114587343) (lf 141304022384676) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 82466727706644) (lf 3293455) (lf 3293455))) (node (node (lf 130304007577741) (lf 9371765730346996776988) (lf 9076689904751377694788) (lf 130304007577741)) (node (lf 52232104534087) (lf 8043744296414825070664) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941613) (lf 1157560360003092588) (lf 1941613) (lf 1941613)) (node (lf 3195211) (lf 1062958370958917652) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1216014783430656015) (lf 878297595049787416) (lf 9224470997635414523926) (lf 1216014783430656015)) (node (lf 12416622745) (lf 8855337967672552390696) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254355) (lf 17247387656) (lf 65426915254355) (lf 65426915254355)) (node (lf 135805995245751) (lf 111058056986632) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118757994471574) (lf 6862900447727854010392) (lf 1126007667169984548) (lf 118757994471574)) (node (lf 1564861) (lf 7600896323561772761134) (lf 1564861) (lf 1564861)) (node (lf 122610245001371) (lf 7382245396) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792889672658288700) (lf 882782500161093644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843104910) (lf 9150422813661565763608) (lf 115456103563306) (lf 8191210140627843104910)) (node (lf 50033081294923) (lf 9371900852629469298742) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 141301337702450) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391773) (lf 909811792090447892) (lf 3391773) (lf 3391773))) (node (node (lf 104465417232526) (lf 9298140883638609985564) (lf 9076743949046417866822) (lf 104465417232526)) (node (lf 999913480378728646) (lf 9371873843126332932172) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 69826572574799) (lf 78068144259080) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424597) (lf 129749754937364) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 1204359) (lf 3408225) (lf 137447141654548) (lf 1204359)) (node (lf 7583703085) (lf 9372062967922403770396) (lf 8707809069770579001418) (lf 7583703085)) (node (lf 999912930287337614) (lf 9298140910026889052236) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13503584177088541573166) (lf 1098956382188716040) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 113809185431687) (lf 1135039060579942512) (lf 909811792090529818) (lf 113809185431687)) (node (lf 1531963) (lf 8855364989270316662824) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 141301337702408) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968232630) (lf 129749754937352) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 32437673631771) (lf 7895918115857467949080) (lf 108859033698340) (lf 32437673631771)) (node (lf 1548473) (lf 9297996778346138517550) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029675210) (lf 1157509776696098838) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 891789699415851020) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270353) (lf 7896107267041817853976) (lf 1108013059601661994) (lf 270353)) (node (lf 1486246157188972619) (lf 9150666024534118629430) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1990891) (lf 141303619682354) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1107970178647539732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3211631) (lf 82470754353174) (lf 10134610055)) (node (lf 168228903354419) (lf 6863008537417445982238) (lf 1126035154961088622) (lf 168228903354419)) (node (lf 14027432081) (lf 9372026966613175435342) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279994892218925104) (lf 82465788182536) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 26939175854089) (lf 9371702673355143708688) (lf 909811792090644506) (lf 26939175854089)) (node (lf 1548349) (lf 8855220876281263800364) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 141296639819788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775554793) (lf 1062926485121302540) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 102815008776339) (lf 8043537104443686584344) (lf 127550731649060) (lf 102815008776339)) (node (lf 117111747322053) (lf 9150539919346505515054) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369885) (lf 1157533966220705818) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711701987074490430) (lf 78068144439310) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15503646895) (lf 9298122867041077215256) (lf 1107993268392067122) (lf 15503646895)) (node (lf 51132458688581) (lf 8855364999165921312826) (lf 51132458688581) (lf 51132458688581)) (node (lf 1621361844068098088) (lf 1157540566243360838) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3227955) (lf 108856349114388) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13624270987) (lf 3375481) (lf 891795194289471510) (lf 13624270987)) (node (lf 16376070325) (lf 9150512888952648220702) (lf 16376070325) (lf 16376070325)) (node (lf 120410953375891) (lf 9298276023513268551766) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675407239156768852) (lf 129749620129800) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 46732801155093) (lf 8855364976076177129488) (lf 8707809043382299934746) (lf 46732801155093)) (node (lf 16980091061) (lf 7527172396562072010796) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 141296773971982) (lf 14564368585) (lf 14564368585)) (node (lf 69827243630683) (lf 76968632811532) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 85837127537679366701088780) (lf 7895990173451506008088) (lf 127550328553514) (lf 85837127537679366701088780)) (node (lf 118210990497927) (lf 9150422829054728552500) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523604055) (lf 115454224138273) (lf 8523604055) (lf 8523604055)) (node (lf 3252619) (lf 909805195020877838) (lf 3252619) (lf 3252619))) (node (node (lf 1342130966160048171) (lf 6862963500321660567580) (lf 1126015363751493682) (lf 1342130966160048171)) (node (lf 130306155323589) (lf 9298239979323086733370) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 141301337931858) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 891820483057057812) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112711552966797) (lf 3441021) (lf 909809595483504662) (lf 112711552966797)) (node (lf 3825655833) (lf 9150368779262130241576) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 141303082745889) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511223) (lf 909834881834975240) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7896026205551489900690) (lf 6715317487938654404632) (lf 108856349179940) (lf 7896026205551489900690)) (node (lf 12819325087) (lf 9150666019036560490540) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 10804871188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372076526007534436538) (lf 1107962482066276364) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 86441664369572614550798358) (lf 7527091320773662916632) (lf 108859033698346) (lf 86441664369572614550798358)) (node (lf 119310502125765) (lf 7896044233139708969014) (lf 119310502125765) (lf 119310502125765)) (node (lf 106390194915959185433296928) (lf 141300800765994) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522833) (lf 1044917583901540372) (lf 3522833) (lf 3522833))) (node (node (lf 1062952877965025420) (lf 9371846795140289593372) (lf 8560235113882099269700) (lf 1062952877965025420)) (node (lf 61028197556239) (lf 9150566955237920948296) (lf 61028197556239) (lf 61028197556239)) (node (lf 13429788193594314408012) (lf 1157560360539963508) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391821) (lf 945866977925742612) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 693636809342795798) (lf 1597587)) (node (lf 11879702701) (lf 6862945487022662680606) (lf 1062960570116702282) (lf 11879702701)) (node (lf 5436448841) (lf 9298276018015710412876) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946281) (lf 2818736136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911371) (lf 5829855753602429288464) (lf 84669777608730) (lf 96217938911371)) (node (lf 67623924949035) (lf 9150548923247225389096) (lf 67623924949035) (lf 67623924949035)) (node (lf 119311441748167) (lf 141303619682312) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 639588115719241740) (lf 2039929) (lf 2039929))) (node (node (lf 1270046982769180699) (lf 9297870665461944008728) (lf 945866977925742628) (lf 1270046982769180699)) (node (lf 1515681) (lf 9150485876150976970798) (lf 1515681) (lf 1515681)) (node (lf 9224362949183415074970) (lf 1157536164975558678) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 945832894944395276) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 9298059816646293913624) (lf 1126029657402867754) (lf 1319057)) (node (lf 129207314784459) (lf 9372080996614564446262) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577798375) (lf 1157533969039278148) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 107756703219732) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355901063) (lf 3375473) (lf 82466727870486) (lf 13355901063)) (node (lf 31339638579237) (lf 7379535385880762466334) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 9371927890719907987540) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 82470754238472) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072140) (lf 7600842263873569800208) (lf 1107970178647736346) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 7822230229749414133804) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 1157536164304470028) (lf 5973401685) (lf 5973401685)) (node (lf 136905641107641) (lf 5682272791614206427148) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120409073868947) (lf 9371702677753190219800) (lf 1099008059235991588) (lf 120409073868947)) (node (lf 116561655931074) (lf 9150566940944269787182) (lf 116561655931074) (lf 116561655931074)) (node (lf 14832853149) (lf 1157554856941944858) (lf 14832853149) (lf 14832853149)) (node (lf 1153061709118423230) (lf 945833992576598030) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 126456052383878) (lf 9298239960631389061144) (lf 1062958370958917682) (lf 126456052383878)) (node (lf 59928551710733) (lf 8855392020763685584954) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803273) (lf 1157559257941311558) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391797) (lf 7382319124) (lf 3391797) (lf 3391797)))) (node (node (node (lf 24740957921293) (lf 3473785) (lf 1107967979624480790) (lf 24740957921293)) (node (lf 31339772796951) (lf 8855401012569777553438) (lf 31339772796951) (lf 31339772796951)) (node (lf 8043744303020015894674) (lf 9298239996915272777818) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320629) (lf 137447141048328) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832447000599) (lf 9150566924451595370512) (lf 9224434971037418749978) (lf 47832447000599)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1157536164438687758) (lf 14564270233) (lf 14564270233)) (node (lf 13946306041455445884986) (lf 1044912086343516172) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 103914386186381) (lf 9297942723055982067736) (lf 135247849472042) (lf 103914386186381)) (node (lf 8486466154191170060422) (lf 9371864822732938641460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14967070935) (lf 141303082745892) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 7748515294555805351950) (lf 3449251) (lf 3449251))) (node (node (lf 59926672416811) (lf 7600842270470639566876) (lf 137447141654578) (lf 59926672416811)) (node (lf 130305886822541) (lf 9372080998813587701818) (lf 130305886822541) (lf 130305886822541)) (node (lf 8255266891) (lf 1157554862176436328) (lf 8255266891) (lf 8255266891)) (node (lf 3293509) (lf 1062957271447273492) (lf 3293509) (lf 3293509)))) (node (node (node (lf 918828892453707914) (lf 3359103) (lf 9002956946363166375958) (lf 918828892453707914)) (node (lf 8120639529) (lf 7896044225443127574568) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 141296639508488) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684415537923153974) (lf 1107993268392067080) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 13745439023113) (lf 7895909108658213191704) (lf 7382384676) (lf 13745439023113)) (node (lf 17114325175) (lf 9372080991117006307372) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439131) (lf 141300398063636) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 909804095509250060) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 122606218076311) (lf 8043600154838469885976) (lf 1044946171204288554) (lf 122606218076311)) (node (lf 128107132035269) (lf 9297996782744185028662) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105567) (lf 17247879210) (lf 2105567) (lf 2105567)) (node (lf 3408153) (lf 1107967979624251412) (lf 3408153) (lf 3408153))) (node (node (lf 61026184060971) (lf 9371864809538799108124) (lf 9076861041537218084932) (lf 61026184060971)) (node (lf 114912858300615) (lf 9372026963314640552008) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127639757) (lf 693631310173929480) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195219) (lf 1107996566926999572) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 303113) (lf 3228003) (lf 82466190950422) (lf 303113)) (node (lf 11879686313) (lf 8043555122140730982430) (lf 1107996566927294538) (lf 11879686313)) (node (lf 5436416017) (lf 8855401038958056620110) (lf 5436416017) (lf 5436416017)) (node (lf 62129856913457) (lf 111055640625160) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113811198828687) (lf 9371648630159615164432) (lf 882790193923702810) (lf 113811198828687)) (node (lf 138001394393243) (lf 9298239969427482083368) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976631495) (lf 88520081440780) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440295513) (lf 693631310173995020) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 87421711769739) (lf 6641584554839210524696) (lf 1098989367538040868) (lf 87421711769739)) (node (lf 9445588753034933305504) (lf 9298077843139431333934) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869901) (lf 141297311399958) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663455) (lf 9224434963340837355532) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1315079681447624741) (lf 7896134288639582126104) (lf 1126034055449444394) (lf 1315079681447624741)) (node (lf 120410416439435) (lf 9298059835337991585850) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023655) (lf 1157540566109143108) (lf 2023655) (lf 2023655)) (node (lf 3309867) (lf 127550328438804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899086345) (lf 3482023) (lf 945838390623158294) (lf 4899086345)) (node (lf 64324987412501) (lf 9297996769550045495326) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505580115) (lf 9372062998708729348180) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577880275) (lf 909811792090447880) (lf 16577880275) (lf 16577880275))) (node (node (lf 936845490254913678) (lf 9371729694952907980816) (lf 9076680874462378754074) (lf 936845490254913678)) (node (lf 8389107757) (lf 9371756731943835041836) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 1157554856002420748) (lf 8120901717) (lf 8120901717)) (node (lf 9445854496202495295672) (lf 9224047653772882788364) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8043618172539944263826) (lf 9371720692151699734552) (lf 135247849963556) (lf 8043618172539944263826)) (node (lf 1468220762757857351) (lf 9298239972726016966702) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353229) (lf 17247322148) (lf 16980353229) (lf 16980353229)) (node (lf 1056893) (lf 1098956382188896270) (lf 1056893) (lf 1056893))) (node (node (lf 57727112224777) (lf 9372080980121890029592) (lf 1126008766681628722) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 9150548933142830039098) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117024664621465768) (lf 1157552661139882058) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522871) (lf 107756703334420) (lf 3522871) (lf 3522871)))) (node (node (node (lf 95117487743115) (lf 3219847) (lf 8707745990788493377558) (lf 95117487743115)) (node (lf 11437512784544570728470) (lf 9150666011339979096094) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1744981) (lf 9372081016405773746266) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 135247849406472) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047979033067543) (lf 9372026932528314974224) (lf 111055640805412) (lf 1252047979033067543)) (node (lf 8523341883) (lf 9371864818334892130348) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905995) (lf 141296774529038) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578791643) (lf 1107962482066227212) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 990895282853224588) (lf 7379508360984463310872) (lf 1062957271447273514) (lf 990895282853224588)) (node (lf 40136939708425) (lf 9150566944242804670516) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038159) (lf 141303619682340) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 693636807732150292) (lf 3383707) (lf 3383707))) (node (node (lf 59926403964941) (lf 9297969746852769595420) (lf 8707755023276515573828) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 9150512912042392404040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 1157562558757945448) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 1126007667169984532) (lf 3293511) (lf 3293511)))) (node (node (node (lf 43432789811215) (lf 3506559) (lf 1098960780236013590) (lf 43432789811215)) (node (lf 12416639129) (lf 7600959370658021179432) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269854716100) (lf 10804822024) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672215) (lf 945866977925742600) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210760) (lf 6420178589958019465240) (lf 891820483057057828) (lf 84628054252200188107210760)) (node (lf 516145) (lf 7896026214343152943150) (lf 516145) (lf 516145)) (node (lf 138003676356819) (lf 141301337702420) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727329366109) (lf 1125976880844259340) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7010483411371519295630) (lf 7379535382582227583000) (lf 1107996566926999594) (lf 7010483411371519295630)) (node (lf 1044953874766045382) (lf 7896134305132256542774) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1777873) (lf 141300398063666) (lf 1777873) (lf 1777873)) (node (lf 3277083) (lf 84665750994964) (lf 3277083) (lf 3277083))) (node (node (lf 11142328850567662002190) (lf 8855401011470265925660) (lf 9224480030123436720196) (lf 11142328850567662002190)) (node (lf 113813078204559) (lf 8043708269816829296716) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930401964) (lf 76973196017672) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3342675) (lf 1108000964973576212) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 565261) (lf 3178857) (lf 909809593067274262) (lf 565261)) (node (lf 16174686377) (lf 8855220868584682405918) (lf 9076861049233799479378) (lf 16174686377)) (node (lf 16174948559) (lf 9298140911126400680014) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991999184976) (lf 7382138888) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7600842271574581174406) (lf 9150296708473952649232) (lf 1044919782924959770) (lf 7600842271574581174406)) (node (lf 1126004373065261210) (lf 9372080988917983051816) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116066455) (lf 1157509776025010188) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305946681) (lf 882782497342128140) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 120407060603027) (lf 7527028270378879615000) (lf 1062964968028782628) (lf 120407060603027)) (node (lf 1728707) (lf 8855364992568851546158) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 141297579229210) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747998) (lf 909805195020632078) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12282306695) (lf 9371873814539030609944) (lf 945863679390810162) (lf 12282306695)) (node (lf 8634058123378647646346) (lf 9150503897146556252218) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 1157559257807093828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 135247849357332) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597722763) (lf 3277173) (lf 1098960780235456534) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 9371846796239801221150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133605361361107) (lf 9371927891819419615318) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 108856349065224) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 7600959357463881646096) (lf 8707755000186771390490) (lf 14161240211)) (node (lf 12685107357) (lf 7896044227642150830124) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 1157562552583929868) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 7231817308207136849932) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 7379481339386699038744) (lf 107756703334442) (lf 1286173)) (node (lf 179226167328839) (lf 9372080992216517935150) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376087639) (lf 108856349065249) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 909805195020812302) (lf 2105597) (lf 2105597))) (node (node (lf 15637881001) (lf 7895918118056491204636) (lf 1107996566926999602) (lf 15637881001)) (node (lf 130305886871749) (lf 9150566947541339553850) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 1157560357721391178) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 129749620244500) (lf 3375425) (lf 3375425)))) (node (node (node (lf 112711552835723) (lf 3342715) (lf 7748524306153106620438) (lf 112711552835723)) (node (lf 16577388695) (lf 8855211866882985787432) (lf 16577388695) (lf 16577388695)) (node (lf 64327135043605) (lf 9372081032898448162936) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 111055640870920) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532435) (lf 5829873772398985314328) (lf 134148203560996) (lf 118208171532435)) (node (lf 8523341871) (lf 9371909854331165917228) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 141297310679060) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134010) (lf 945832893065019404) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 52228882915343) (lf 9150395792063801491480) (lf 1126007667169984554) (lf 52228882915343)) (node (lf 57729259970569) (lf 9298239976024551850036) (lf 57729259970569) (lf 57729259970569)) (node (lf 14966972575) (lf 10804936746) (lf 14966972575) (lf 14966972575)) (node (lf 3408145) (lf 882787994900283412) (lf 3408145) (lf 3408145))) (node (node (lf 130304812884109) (lf 8043618171436002656284) (lf 8707773037675025088580) (lf 130304812884109)) (node (lf 61028197556295) (lf 8855401035659521736776) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 1157562559026380908) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244363) (lf 108859033698324) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1216014783430770703) (lf 900827138058944536) (lf 84665214205978) (lf 1216014783430770703)) (node (lf 16711622837) (lf 9150485872852442087464) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587159) (lf 141300398063624) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310192311) (lf 1107996566926999560) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878685320454294) (lf 7379409281792660979736) (lf 909835981346619428) (lf 972878685320454294)) (node (lf 1564857) (lf 7896044228741662457902) (lf 1564857) (lf 1564857)) (node (lf 138003407855819) (lf 17247879188) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 9076680866765797359628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627843072142) (lf 9297996766251510611992) (lf 1098993765584617514) (lf 8191210140627843072142)) (node (lf 12175328519692063703115) (lf 8855401025763917086774) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2900074) (lf 141302814277682) (lf 2900074) (lf 2900074)) (node (lf 3440925) (lf 945840589646282772) (lf 3440925) (lf 3440925))) (node (node (lf 3288719405) (lf 9371927859933582409756) (lf 9224317901636362715206) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 9298113888429124780108) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 78068681129992) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359067) (lf 1099008059235991572) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1597575) (lf 3440993) (lf 1126034055449444372) (lf 1597575)) (node (lf 3288670225) (lf 9372080982320913285148) (lf 945866979804856394) (lf 3288670225)) (node (lf 5436465225) (lf 9371927886321861476428) (lf 5436465225) (lf 5436465225)) (node (lf 13503521126143666798638) (lf 82464848642056) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 96217938927759) (lf 1144046259834699888) (lf 945840589646364698) (lf 96217938927759)) (node (lf 34638576115755) (lf 9150512894450206359592) (lf 34638576115755) (lf 34638576115755)) (node (lf 65426781003799) (lf 141302814277640) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 137447141654536) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50029859676187) (lf 8043492068447412797464) (lf 1098987168514752548) (lf 50029859676187)) (node (lf 1548465) (lf 9371783754641110941742) (lf 1548465) (lf 1548465)) (node (lf 8191345281055680184474) (lf 141297310842902) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 9076689873965052117004) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319071) (lf 8043681219631762702360) (lf 1126027458379579434) (lf 1319071)) (node (lf 120410416455883) (lf 9372026953419035902006) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925315) (lf 141303753916466) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 1125984577425457172) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1171591) (lf 3244399) (lf 1098960780235407382) (lf 1171591)) (node (lf 168229171789875) (lf 8855256897381701435422) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948553) (lf 9372062995410194464846) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856689) (lf 882787994900283400) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 44531361898505) (lf 6862963493724590800912) (lf 945840589646479386) (lf 44531361898505)) (node (lf 4094124085) (lf 9297942734051098345516) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061472918) (lf 882794047046451212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554777) (lf 76973196083212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120407194820755) (lf 8855193843688383250456) (lf 1099005860212703268) (lf 120407194820755)) (node (lf 954875284611965122) (lf 9150548926545760272430) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853205) (lf 1157536165243994138) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889951) (lf 882783596853886990) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 100067236446342) (lf 9371909843336049639448) (lf 1126007667169984562) (lf 100067236446342)) (node (lf 59928551710789) (lf 9150512904345811009594) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621357445551554600) (lf 1157552660871446598) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3277107) (lf 111055640805396) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624369291) (lf 3408249) (lf 909809593067388950) (lf 13624369291)) (node (lf 16376103093) (lf 9298086841542593069086) (lf 16376103093) (lf 16376103093)) (node (lf 133605092909203) (lf 9372062999808240975958) (lf 133605092909203) (lf 133605092909203)) (node (lf 1675407239156768820) (lf 7382269960) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1237015) (lf 9150512881256066826256) (lf 9224416956638909235226) (lf 1237015)) (node (lf 12684992669) (lf 9371846803936382615596) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 141296774037518) (lf 16711885013) (lf 16711885013)) (node (lf 69827243630651) (lf 882782497342259212) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 85837127663781805736280084) (lf 8043564126041450856472) (lf 129749620244522) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 9371783757939645825076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8523604047) (lf 115457378631716) (lf 8523604047) (lf 8523604047)) (node (lf 3285391) (lf 945833992576712718) (lf 3285391) (lf 3285391))) (node (node (lf 1342130966965354539) (lf 7527046286976412385308) (lf 129749754937394) (lf 1342130966965354539)) (node (lf 114912724033677) (lf 9372026955618059157562) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255299691) (lf 1157559258746617938) (lf 8255299691) (lf 8255299691)) (node (lf 3522881) (lf 909834881834975252) (lf 3522881) (lf 3522881)))) (node (node (node (lf 774704907479523466) (lf 3473789) (lf 9002920917566147346454) (lf 774704907479523466)) (node (lf 8120639543) (lf 7379517376979811090472) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 17247879201) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440148023) (lf 945863679390810120) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7896026202252887867526) (lf 6862891440528599253016) (lf 111055640870948) (lf 7896026202252887867526)) (node (lf 17114325179) (lf 9372026947921477763116) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 17247322132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 1125976880844193804) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 7600878297068635340824) (lf 1107994367903711274) (lf 86441664369572614550798350)) (node (lf 128106595147973) (lf 8043618185729653817398) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827037) (lf 141301337702442) (lf 1827037) (lf 1827037)) (node (lf 3211543) (lf 1062931982679457812) (lf 3211543) (lf 3211543))) (node (node (lf 129754989961356) (lf 8043699236229295472668) (lf 945863681269973060) (lf 129754989961356)) (node (lf 61029271330887) (lf 9298140907827865796680) (lf 61029271330887) (lf 61029271330887)) (node (lf 13429788193594314407980) (lf 1157562559563251828) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3457357) (lf 1062960569982205972) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 106662426919046) (lf 3539297) (lf 7231817313704694988822) (lf 106662426919046)) (node (lf 11879702697) (lf 7379454321087469649950) (lf 9076861044835752968266) (lf 11879702697)) (node (lf 7583965261) (lf 9372062994310682837068) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 3355607048) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113810124955787) (lf 6420151563962208682000) (lf 1098962979258662938) (lf 113810124955787)) (node (lf 67623924949019) (lf 9371909852132142661672) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441748119) (lf 141303753916424) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440393833) (lf 7453124193896525578252) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1270064576834273307) (lf 9371657641756916432920) (lf 1044946171204288548) (lf 1270064576834273307)) (node (lf 2105529) (lf 9371846805035894243374) (lf 2105529) (lf 2105529)) (node (lf 9224371956382669815962) (lf 1157540563022135318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 69827243729007) (lf 1062926485256241164) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 29140078370853) (lf 9371846792941266337816) (lf 134148204118058) (lf 29140078370853)) (node (lf 120410282221707) (lf 8043681238323460374586) (lf 120410282221707) (lf 120410282221707)) (node (lf 15638257863) (lf 909834881834975265) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 108856349065236) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1630343) (lf 3408241) (lf 882787994900447254) (lf 1630343)) (node (lf 33538661834789) (lf 7896044219945569435678) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618231379) (lf 9150666041026793046100) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 1125982378402168840) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072136) (lf 8855220860888101011472) (lf 7305793443383040573466) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 8855247897879028072492) (lf 4094074925) (lf 4094074925)) (node (lf 8120901719) (lf 945844441829752844) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812360920) (lf 8707538819708075819020) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073868939) (lf 6420241640352802766872) (lf 1108015258624950308) (lf 120409073868939)) (node (lf 116561924366530) (lf 9298140893534214635566) (lf 116561924366530) (lf 116561924366530)) (node (lf 14832804045) (lf 141297579835418) (lf 14832804045) (lf 14832804045)) (node (lf 1153061708849987774) (lf 1044913185855143950) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 126456052433030) (lf 9372026936926361485336) (lf 108859033698354) (lf 126456052433030)) (node (lf 44535388872717) (lf 9371900854828492554298) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789159081) (lf 1157560357452955718) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424565) (lf 134148203560980) (lf 3424565) (lf 3424565)))) (node (node (node (lf 42333143965709) (lf 3506553) (lf 1125982378402398230) (lf 42333143965709)) (node (lf 65424767508531) (lf 9298122870339612098590) (lf 65424767508531) (lf 65424767508531)) (node (lf 8929188018558074372242) (lf 9372026973210245202010) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 107756703268872) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832447049751) (lf 9298140877041540218896) (lf 1107970178648227866) (lf 47832447049751)) (node (lf 4228341815) (lf 8855355984270085161004) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 1157540562485264398) (lf 16711884953) (lf 16711884953)) (node (lf 13946297033705294348346) (lf 1062926485121433612) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 121506572230797) (lf 9371729699350954491928) (lf 137447141163050) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 8855364995867386429492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14967070927) (lf 17247879204) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 7748524301755060109326) (lf 3482023) (lf 3482023))) (node (node (lf 24741897609229) (lf 8855220867485170778140) (lf 1126035154961088562) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 8855355999663247949896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255266859) (lf 141302814326888) (lf 8255266859) (lf 8255266859)) (node (lf 3211591) (lf 107759522054164) (lf 3211591) (lf 3211591)))) (node (node (node (lf 918828892453732493) (lf 3383707) (lf 1044917584304865302) (lf 918828892453732493)) (node (lf 8120639513) (lf 8043618178033072422952) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 141296773742600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684412239320891446) (lf 1126007667169984520) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 48929945346069) (lf 9371648634557661675544) (lf 134148203626532) (lf 48929945346069)) (node (lf 12819226783) (lf 7822230230848925761582) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139083) (lf 141300532297748) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732019293) (lf 945832893065084940) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606218076303) (lf 9150404799263056248856) (lf 1062960569982205994) (lf 122606218076303)) (node (lf 128107668906181) (lf 9371783759039157452854) (lf 128107668906181) (lf 128107668906181)) (node (lf 1810649) (lf 141303619682346) (lf 1810649) (lf 1810649)) (node (lf 3424537) (lf 1125982378402168852) (lf 3424537) (lf 3424537))) (node (node (lf 61027123585067) (lf 8855364982673246896156) (lf 9224434994127162933316) (lf 61027123585067)) (node (lf 114912858300559) (lf 9298276015816687157320) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399416012) (lf 76968229961736) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3227987) (lf 1062964968028782612) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 565257) (lf 3260771) (lf 82466727821334) (lf 565257)) (node (lf 11879686289) (lf 9371720695450234617886) (lf 1126010965705211978) (lf 11879686289)) (node (lf 7583965201) (lf 9150548944137946316878) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 115454224007176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6420178585566483398790) (lf 6420178585559972954128) (lf 891797393312661530) (lf 6420178585566483398790)) (node (lf 138001528610971) (lf 9372026945722454507560) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804116164807) (lf 76974471151628) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 76968230027276) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 102815008792731) (lf 6715371531134182948888) (lf 1107996566926999588) (lf 102815008792731)) (node (lf 1614019) (lf 9371864819434403758126) (lf 1614019) (lf 1614019)) (node (lf 8389369947) (lf 1157559254720086038) (lf 8389369947) (lf 8389369947)) (node (lf 69827243663423) (lf 1125976880844750860) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 12282355881) (lf 8043708241229526974488) (lf 1126035154961088554) (lf 12282355881)) (node (lf 8634058124478226456770) (lf 9371846811632964010042) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1892551) (lf 1157552660737228868) (lf 1892551) (lf 1892551)) (node (lf 3326251) (lf 129749620129812) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 1044917583901704214) (lf 22541666230281)) (node (lf 64324987297813) (lf 9371783745845017919518) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505596499) (lf 9372081013107238862932) (lf 185823505596499) (lf 185823505596499)) (node (lf 16846315731) (lf 2818867208) (lf 16846315731) (lf 16846315731))) (node (node (lf 936845490254913676) (lf 9371765723749927010320) (lf 9224254827052323602458) (lf 936845490254913676)) (node (lf 8389107741) (lf 9371765739143089799212) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 141296640311308) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 693631310845132812) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539944263818) (lf 6641611576436974796824) (lf 137447141654564) (lf 8043618172539944263818)) (node (lf 1468220762757857351) (lf 9372026949020989390894) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832738461) (lf 17247387684) (lf 14832738461) (lf 14832738461)) (node (lf 1056889) (lf 1107963581577854990) (lf 1056889) (lf 1056889))) (node (node (lf 57728185999369) (lf 6346391615862070296604) (lf 945866977925742642) (lf 57728185999369)) (node (lf 114912724082885) (lf 9298122885732774887482) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110232232) (lf 1157554860163170378) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359035) (lf 108856349179924) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112709673787531) (lf 3244411) (lf 9002893895968383074326) (lf 112709673787531)) (node (lf 12416639127) (lf 9372026940224896368670) (lf 12416639127) (lf 12416639127)) (node (lf 64327135158341) (lf 9298276037806919712880) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863572) (lf 137447141097480) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1252047979033116695) (lf 9298275985030361579536) (lf 115454224187428) (lf 1252047979033116695)) (node (lf 4228309039) (lf 8855364991469339918380) (lf 4228309039) (lf 4228309039)) (node (lf 52232909905947) (lf 1157559254183215118) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578660539) (lf 1125976880844144652) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1302559) (lf 7600869289869380583448) (lf 107759522054186) (lf 1302559)) (node (lf 57729796874311) (lf 9298140896832749518900) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587351) (lf 141303753916452) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 82465788182548) (lf 3211535) (lf 3211535))) (node (node (lf 59926403915789) (lf 9371756723147742019612) (lf 891820485741428804) (lf 59926403915789)) (node (lf 1695823) (lf 9371873840927309676616) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 141303082762348) (lf 16846250187) (lf 16846250187)) (node (lf 3457353) (lf 909835981346619412) (lf 3457353) (lf 3457353)))) (node (node (node (lf 43433863553039) (lf 878288798956634136) (lf 1107967979624972310) (lf 43433863553039)) (node (lf 16711622839) (lf 7822320299542938452008) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 17247272968) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 1044946171204288520) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107194376) (lf 6641539518842936737816) (lf 909834881834975268) (lf 84628054252200188107194376)) (node (lf 499761) (lf 9150404811357684154414) (lf 499761) (lf 499761)) (node (lf 122610245066907) (lf 141302814277652) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727329366077) (lf 7305793435686459179020) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191075032088930599054) (lf 7600896311467144855576) (lf 1126010965704917034) (lf 8191075032088930599054)) (node (lf 1044953874766045380) (lf 9150512902146787754038) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2105561) (lf 141300532297778) (lf 2105561) (lf 2105561)) (node (lf 3293467) (lf 882790193923571732) (lf 3293467) (lf 3293467))) (node (node (lf 11879702671) (lf 9371909845535072895004) (lf 7748542346939895201862) (lf 11879702671)) (node (lf 122609439694991) (lf 8855365009061525962828) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135039063399170220) (lf 78066667864072) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3375445) (lf 1126015363751493652) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 303125) (lf 3211625) (lf 945838390623109142) (lf 303125)) (node (lf 16174686353) (lf 9150368773764572102686) (lf 1126015363751723090) (lf 16174686353)) (node (lf 14027448465) (lf 9371927887421373104206) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991999184944) (lf 134148203380744) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7600842271574514024582) (lf 9297870661063897497616) (lf 84669777657882) (lf 7600842271574514024582)) (node (lf 1126004373065261210) (lf 6862972516317008347180) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076798002144061571270) (lf 88520081571852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 891789696731086860) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102814874558603) (lf 7600815246673852039192) (lf 115456103563300) (lf 102814874558603)) (node (lf 1613893) (lf 9150512897748741242926) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 141297579278362) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634747966) (lf 1125977980355641358) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503646889) (lf 7896161310237346398232) (lf 1062957271447273522) (lf 15503646889)) (node (lf 8634058124478159274122) (lf 9298077849736501100602) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 1157560357318737988) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457327) (lf 137447141048340) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403029131) (lf 3211639) (lf 1107967979624415254) (lf 10403029131)) (node (lf 12617973941) (lf 8855355976573503766558) (lf 12617973941) (lf 12617973941)) (node (lf 120410819158163) (lf 9150666042126304673878) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867061) (lf 111055640756232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 115459056910483) (lf 9371846788543219826704) (lf 891797395997245466) (lf 115459056910483)) (node (lf 16980091067) (lf 8043618180232095678508) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 141296773791758) (lf 14564384969) (lf 14564384969)) (node (lf 68727732002907) (lf 7305604284502109274124) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 15944730714125) (lf 7527055291976643887128) (lf 108856349179946) (lf 15944730714125)) (node (lf 118211393167559) (lf 6863008549512073887796) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087631) (lf 108860308766756) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 1062927584633110542) (lf 2105593) (lf 2105593))) (node (node (lf 127555698294953) (lf 9371657643955939688476) (lf 1126010965704917042) (lf 127555698294953)) (node (lf 112713566560397) (lf 9298140900131284402234) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 1157562556744679498) (lf 7449976939) (lf 7449976939)) (node (lf 3408193) (lf 7382384660) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95118293082253) (lf 3375485) (lf 8707754997987748134934) (lf 95118293082253)) (node (lf 1107989974287310998) (lf 9150359772062875484200) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 102762089264516544363790356) (lf 141300398063649) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135043461982617780) (lf 7382384648) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782145171) (lf 6198808653873847435288) (lf 135247849406500) (lf 118209782145171)) (node (lf 8523341855) (lf 8855419034664868462636) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 141297579147284) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501002938) (lf 1062926485121482764) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 34636696838159) (lf 9371756720948718764056) (lf 909835981346619434) (lf 34636696838159)) (node (lf 99135164195684672269221896) (lf 9372026952319524274228) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114587295) (lf 17247387690) (lf 17114587295) (lf 17114587295)) (node (lf 3440913) (lf 891795194289242132) (lf 3440913) (lf 3440913))) (node (node (lf 103365905588364) (lf 9297996768450533867548) (lf 909834884250943556) (lf 103365905588364)) (node (lf 43435743043599) (lf 9150548940839411433544) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 141303619682414) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260747) (lf 1098987168514752532) (lf 3260747) (lf 3260747)))) (node (node (node (lf 96216999387275) (lf 963877533110681628) (lf 84665751076890) (lf 96216999387275)) (node (lf 12416524441) (lf 9298059825442386935848) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907539) (lf 108856349040648) (lf 65427317907539) (lf 65427317907539)) (node (lf 135805189939383) (lf 1126010965704917000) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972878685320454294) (lf 7526983234382605828120) (lf 945864778902454308) (lf 972878685320454294)) (node (lf 1564849) (lf 8043618181331607306286) (lf 1564849) (lf 1564849)) (node (lf 120410684874907) (lf 141303619682324) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 9224254819355742208012) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270367) (lf 9371783742546483036184) (lf 1108000964973576234) (lf 270367)) (node (lf 1486237360290627659) (lf 9298122883533751631926) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925351) (lf 141303082745906) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 1062934181702746132) (lf 3473693) (lf 3473693))) (node (node (lf 3288719377) (lf 9150666010240467468316) (lf 1062958371093446726) (lf 3288719377)) (node (lf 936862535504150670) (lf 8855401037858544992332) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856700463) (lf 882783596853706760) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391835) (lf 1108015258624950292) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1204363) (lf 3473761) (lf 693636808403271702) (lf 1204363)) (node (lf 7583703081) (lf 6641584558137745408030) (lf 9224317903835385970762) (lf 7583703081)) (node (lf 7583965263) (lf 9150666036628746534988) (lf 7583965263) (lf 7583965263)) (node (lf 13503584176538449985582) (lf 84664140333064) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 113810124972175) (lf 1135043458626453624) (lf 1044919782924910618) (lf 113810124972175)) (node (lf 67624193450027) (lf 9371900844932887904296) (lf 67624193450027) (lf 67624193450027)) (node (lf 65427317907479) (lf 141303082745864) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957162926262) (lf 639588114242846732) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50031738724379) (lf 8855148807692109463576) (lf 1107994367903711268) (lf 50031738724379)) (node (lf 2105533) (lf 7600959373956556062766) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675162) (lf 141297310908438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 9224263826554996965388) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319069) (lf 8855337958876459368472) (lf 129749754937386) (lf 1319069)) (node (lf 129206509478091) (lf 9298276005921082507318) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990851) (lf 141304022384690) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 2818867220) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 1107967979624366102) (lf 13355835527)) (node (lf 168229171806259) (lf 9297978755151535980574) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027399313) (lf 9372081009808703979598) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011597390000) (lf 1044917583901540360) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 44531361882121) (lf 7527046280379342618640) (lf 1062934181702942746) (lf 44531361882121)) (node (lf 4094124077) (lf 9371729710346070769708) (lf 4094124077) (lf 4094124077)) (node (lf 9076798001593970114710) (lf 1157532865769537548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 1107962482066096140) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008776331) (lf 9150341748868272947224) (lf 1126027458379579428) (lf 102815008776331)) (node (lf 954875284611965122) (lf 9371909855430677545006) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853197) (lf 1157540563290570778) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889919) (lf 891790796242845710) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 126456052433064) (lf 9371927857734559154200) (lf 909835981346619442) (lf 126456052433064)) (node (lf 42336231399437) (lf 9298086856935755857978) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361843598065704) (lf 1157554859894734918) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3309875) (lf 115454224187412) (lf 3309875) (lf 3309875)))) (node (node (node (lf 909811796654784651) (lf 3424633) (lf 1062931982679687190) (lf 909811796654784651)) (node (lf 134153036562613) (lf 9371873817837565493278) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605361344659) (lf 9372081014206750490710) (lf 133605361344659) (lf 133605361344659)) (node (lf 1675405039931916340) (lf 134148203511816) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 30238650343447) (lf 9371873810140984098832) (lf 9003074042152501477402) (lf 30238650343447)) (node (lf 16980091053) (lf 7600977387255553949740) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 1157532865903755278) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 891789696731217932) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280076) (lf 8855220865286147522584) (lf 7382384682) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 8855355988668131672116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6375989279) (lf 141301337702436) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 1125977980355887118) (lf 3350935) (lf 3350935))) (node (node (lf 1342130966965370923) (lf 9297933718055750565916) (lf 1108015258624950322) (lf 1342130966965370923)) (node (lf 130306960629957) (lf 9298276008120105762874) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960523) (lf 1157560358258262098) (lf 7449960523) (lf 7449960523)) (node (lf 3547567) (lf 945863679390810132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918820095555379338) (lf 3506557) (lf 9076707893861119770646) (lf 918820095555379338)) (node (lf 8120639541) (lf 9371765736944066543656) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 141303753916449) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 107759522054152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551489900678) (lf 7379400274593406222360) (lf 115454224252964) (lf 7896026205551489900678)) (node (lf 12819292335) (lf 9298276000423524368428) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 17247387668) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 882782497342373900) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550765582) (lf 7822239225953552613400) (lf 1126008766681628714) (lf 86441664369572614550765582)) (node (lf 128107132035271) (lf 8855274924974350483510) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827033) (lf 141302814277674) (lf 1827033) (lf 1827033)) (node (lf 3227927) (lf 82470754238484) (lf 3227927) (lf 3227927))) (node (node (lf 1062952877965025420) (lf 8855355975473992138780) (lf 9076743947946906239044) (lf 1062952877965025420)) (node (lf 61028197523471) (lf 9371927884122838220872) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429734148749316948012) (lf 1157562559697469558) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3490125) (lf 111058056986644) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 106505) (lf 3162467) (lf 693636813369327638) (lf 106505)) (node (lf 11879702673) (lf 6862963501421172195358) (lf 9224434997425697816650) (lf 11879702673)) (node (lf 5436448785) (lf 9372081008709192351820) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946225) (lf 107756703088648) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113811198697611) (lf 7600743184681767469072) (lf 1125984577425539098) (lf 113811198697611)) (node (lf 67623924883483) (lf 9298140890235679752232) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804250415303) (lf 141304022384648) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393817) (lf 8707502790911056789516) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1270064576834289691) (lf 6346436649659320827928) (lf 1062960569982205988) (lf 1270064576834289691)) (node (lf 2105521) (lf 7600977388355065577518) (lf 2105521) (lf 2105521)) (node (lf 1810525) (lf 1157552657650221078) (lf 1810525) (lf 1810525)) (node (lf 69827243728991) (lf 9003074034455920082956) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 3557105701) (lf 9298077831044803428376) (lf 135247849963562) (lf 3557105701)) (node (lf 129206375243915) (lf 8855337977568157040698) (lf 129206375243915) (lf 129206375243915)) (node (lf 1908967) (lf 909834885526011972) (lf 1908967) (lf 1908967)) (node (lf 3244331) (lf 111055640756244) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1677860873) (lf 3441009) (lf 891795194289405974) (lf 1677860873)) (node (lf 29140480991253) (lf 8043618172535514284062) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157846528083) (lf 9372026969911710318676) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16443662547) (lf 84664811470856) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849055752) (lf 9150368766067990708240) (lf 7748515301152875118618) (lf 82209907429036952849055752)) (node (lf 4094074909) (lf 9150395803058917769260) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 1157540562351046668) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 675616917301673996) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6862900449933387776138) (lf 7379472332187444281368) (lf 1126029657402867748) (lf 6862900449933387776138)) (node (lf 1630279) (lf 9371927869829187059758) (lf 1630279) (lf 1630279)) (node (lf 16980353237) (lf 1157559254988521498) (lf 16980353237) (lf 16980353237)) (node (lf 2105473) (lf 1062927584633061390) (lf 2105473) (lf 2105473))) (node (node (lf 1384489) (lf 9298275989428408090648) (lf 1098987168514752562) (lf 1384489)) (node (lf 59928551661581) (lf 8043744288718243676218) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 1157562556476244038) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359031) (lf 135247849406484) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42334217707533) (lf 3539321) (lf 7305793441184017317910) (lf 42334217707533)) (node (lf 65424633258007) (lf 8855419026968287068190) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206032956583854226) (lf 9298276025712291807322) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 111055640805384) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252030385236410391) (lf 9371927853336512643088) (lf 3355787300) (lf 1252030385236410391)) (node (lf 4228341807) (lf 9150503889449974857772) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 1157552657113350158) (lf 1794139) (lf 1794139)) (node (lf 13946306040904549089338) (lf 76973196214284) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 990895282853224602) (lf 6715425574329711493144) (lf 909834881834975274) (lf 990895282853224602)) (node (lf 1646665) (lf 8855392017465150701620) (lf 1646665) (lf 1646665)) (node (lf 17114587355) (lf 134148203511841) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 8707773007988211138574) (lf 3514795) (lf 3514795))) (node (node (lf 59926403964965) (lf 9371729701549977747484) (lf 7748524331441874059332) (lf 59926403964965)) (node (lf 8117504253868195217548) (lf 9298077857433082495048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7181262891) (lf 1157559260223012968) (lf 7181262891) (lf 7181262891)) (node (lf 3227975) (lf 1098986069003108372) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1171471) (lf 3408255) (lf 9076861016248450646038) (lf 1171471)) (node (lf 12416639157) (lf 9297996775047603634216) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 10804690952) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684415537855774774) (lf 1044943972181000200) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 48929945346057) (lf 6198817661073102192664) (lf 135247849472036) (lf 48929945346057)) (node (lf 17114325167) (lf 9150395804158429397038) (lf 17114325167) (lf 17114325167)) (node (lf 121510733373595) (lf 111061479538708) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019261) (lf 1062926485121548300) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122608365592731) (lf 9297978751853001097240) (lf 111058056986666) (lf 122608365592731)) (node (lf 8560262142083443769540) (lf 9371846809433940754486) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1810641) (lf 141303753916458) (lf 1810641) (lf 1810641)) (node (lf 3490073) (lf 84664811470868) (lf 3490073) (lf 3490073))) (node (node (lf 61026049810447) (lf 9371873816738053865500) (lf 1107993268392411204) (lf 61026049810447)) (node (lf 114912858267791) (lf 9372062992111659581512) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399415980) (lf 76968632614920) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3277139) (lf 115456103563284) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 172045) (lf 3309923) (lf 882787994900398102) (lf 172045)) (node (lf 16174686381) (lf 7379481342685233922078) (lf 1062964968163213394) (lf 16174686381)) (node (lf 14027448525) (lf 9298122896727891165262) (lf 14027448525) (lf 14027448525)) (node (lf 62129722695729) (lf 127550328307720) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7600770206283894702214) (lf 7600770206279531741200) (lf 909811792090578970) (lf 7600770206283894702214)) (node (lf 104466222637210) (lf 9298275998224501112872) (lf 104466222637210) (lf 104466222637210)) (node (lf 118211661586583) (lf 141296639574028) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 76968632680460) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 120407194837147) (lf 6862945483724127797272) (lf 1126010965704917028) (lf 120407194837147)) (node (lf 1630403) (lf 7896134300734210031662) (lf 1630403) (lf 1630403)) (node (lf 6241869853) (lf 1157560354231730198) (lf 6241869853) (lf 6241869853)) (node (lf 69826975227999) (lf 78067741655054) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11745435783) (lf 9150512885654113337368) (lf 891820483057057842) (lf 11745435783)) (node (lf 8043708269824413548682) (lf 8043699252721969889338) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 1157554859760517188) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 7382269972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 1062931982679621654) (lf 40133852274697)) (node (lf 93089501971846011145191444) (lf 7600959365160463040542) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120410953392339) (lf 8855419057754612645974) (lf 120410953392339) (lf 120410953392339)) (node (lf 1126035163149394130) (lf 3355738120) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 10403111059) (lf 8043618164838932889616) (lf 7453376403172240179226) (lf 10403111059)) (node (lf 12685107381) (lf 7527109346167288709164) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 1157559254048997388) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979499) (lf 693631311247785996) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8043618171440365453450) (lf 6715398552731947221016) (lf 1126034055449444388) (lf 8043618171440365453450)) (node (lf 179225630408775) (lf 9298276001523035996206) (lf 179225630408775) (lf 179225630408775)) (node (lf 16980353181) (lf 107762944606244) (lf 16980353181) (lf 16980353181)) (node (lf 1056881) (lf 1125977980355772430) (lf 1056881) (lf 1056881))) (node (node (lf 10920940896786848227336) (lf 6420178592157042720796) (lf 111058056986674) (lf 10920940896786848227336)) (node (lf 114912724082829) (lf 9371909862027747311674) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129196200) (lf 141300801060938) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440955) (lf 111055640870932) (lf 3440955) (lf 3440955)))) (node (node (node (lf 95118293049483) (lf 3277179) (lf 9076680872263355498518) (lf 95118293049483)) (node (lf 16577405111) (lf 9298275992726942973982) (lf 16577405111) (lf 16577405111)) (node (lf 46734814781461) (lf 9372063014101892137072) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863540) (lf 107756703334408) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118209782161559) (lf 9372062961325334003728) (lf 129749620178980) (lf 118209782161559)) (node (lf 8523341879) (lf 9371873825534146887724) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195851) (lf 1157560353694859278) (lf 67626341195851) (lf 67626341195851)) (node (lf 138004481663163) (lf 76969169731596) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 17044242358287) (lf 7896017195049270280216) (lf 1098986069003108394) (lf 17044242358287)) (node (lf 57729259986953) (lf 9371927873127721943092) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038111) (lf 137449758998564) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 82466190835732) (lf 3244303) (lf 3244303))) (node (node (lf 90673421238059478307602444) (lf 7896026204447548293148) (lf 9002902928456405270596) (lf 90673421238059478307602444)) (node (lf 44535523139599) (lf 9150539933640156676168) (lf 44535523139599) (lf 44535523139599)) (node (lf 137454793089226) (lf 1157559260491448428) (lf 137454793089226) (lf 137454793089226)) (node (lf 3539273) (lf 945864778902454292) (lf 3539273) (lf 3539273)))) (node (node (node (lf 43433863667727) (lf 878294296514854936) (lf 1125982378402889750) (lf 43433863667727)) (node (lf 12416622761) (lf 7896107275837910876200) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587207) (lf 17247322120) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775308983) (lf 1062960569982205960) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 101165808427158) (lf 6715326495137909162008) (lf 945863679390810148) (lf 101165808427158)) (node (lf 96718788214909369626001440) (lf 7527109347266800336942) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 141303082745876) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658419772) (lf 7748515293456293724172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843104918) (lf 7896044216647034552344) (lf 1062964968028782634) (lf 8191210140627843104918)) (node (lf 1663051) (lf 9371873831031705026614) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 141300800766002) (lf 2105553) (lf 2105553)) (node (lf 3375389) (lf 891797393312530452) (lf 3375389) (lf 3375389))) (node (node (lf 12819226767) (lf 8855419025868775440412) (lf 9224281872839343685702) (lf 12819226767)) (node (lf 122609439662223) (lf 9298086866831360507980) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574827) (lf 78067741605896) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391829) (lf 127550731649044) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 565269) (lf 3178861) (lf 1044917583901655062) (lf 565269)) (node (lf 32439284441139) (lf 9297942726354516951070) (lf 1126029657402884204) (lf 32439284441139)) (node (lf 14027432137) (lf 9150666037728258162766) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991998988336) (lf 135247849226248) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1187857) (lf 9371657637358869921808) (lf 882790193923768346) (lf 1187857)) (node (lf 137451571470490) (lf 7527055302971760164908) (lf 137451571470490) (lf 137451571470490)) (node (lf 8191327264458147414166) (lf 141296639705100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 909804095509004300) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 120407060603019) (lf 7822176175558769311768) (lf 1098993765584617508) (lf 120407060603019)) (node (lf 46734412161093) (lf 9298086850338686091310) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 141297579343898) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634616894) (lf 7748308128972945932302) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503532167) (lf 9371900836136794882072) (lf 107759522054194) (lf 15503532167)) (node (lf 1679437) (lf 9371864826031473524794) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 1157562556342026308) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522863) (lf 3355787284) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13624254603) (lf 3252619) (lf 1125982378402332694) (lf 13624254603)) (node (lf 134153036562613) (lf 9298077834343338311710) (lf 134153036562613) (lf 134153036562613)) (node (lf 133604958691475) (lf 9298239994716249522262) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528305913909) (lf 115454224138248) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004497941) (lf 8043699229632225706000) (lf 9224263834251578359834) (lf 29139004497941)) (node (lf 12685058221) (lf 9297996777246626889772) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 1157507577135939598) (lf 16711885015) (lf 16711885015)) (node (lf 68727732002875) (lf 8707556834106585333772) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 51129237020685) (lf 7600842268271616311320) (lf 111055640870954) (lf 51129237020685)) (node (lf 127007486189767) (lf 9371765743541136310324) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523604059) (lf 141300532297764) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 78072707891214) (lf 2105585) (lf 2105585))) (node (node (lf 32438747504683) (lf 7379454319987958022172) (lf 1062964968028782642) (lf 32438747504683)) (node (lf 121509793849485) (lf 9371927876426256826426) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255283307) (lf 1157552661676752978) (lf 8255283307) (lf 8255283307)) (node (lf 3440961) (lf 134148203626516) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112710479126669) (lf 3391869) (lf 891795196973989910) (lf 112710479126669)) (node (lf 1515577) (lf 7379481348182792060968) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 141300800765985) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 134148203626504) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 6420169582758764707864) (lf 137447141097508) (lf 118209782210711)) (node (lf 12819325111) (lf 9298140892434703007788) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694811) (lf 10804822036) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034554964132026) (lf 76973196263436) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882882575) (lf 6863008534118911098904) (lf 945864778902454314) (lf 52228882882575)) (node (lf 99135754527527676485861384) (lf 9372080995515052818484) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1056861) (lf 141300398063658) (lf 1056861) (lf 1056861)) (node (lf 3457297) (lf 909809593067159572) (lf 3457297) (lf 3457297))) (node (node (lf 129754989985965) (lf 9371783744745506291740) (lf 9076707919149887209540) (lf 129754989985965)) (node (lf 61029271330891) (lf 9298122893429356281928) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129722466349) (lf 141303753916526) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293515) (lf 1107994367903711252) (lf 3293515) (lf 3293515)))) (node (node (node (lf 113809185431691) (lf 1144021519950659638) (lf 882790193923653658) (lf 113809185431691)) (node (lf 16711622825) (lf 9371864816135868874792) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470487) (lf 141300532297736) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968363734) (lf 1044950569250865160) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118759605141657) (lf 7600770210677578252312) (lf 1044943972181000228) (lf 118759605141657)) (node (lf 1564833) (lf 8855274920576303972398) (lf 1564833) (lf 1564833)) (node (lf 138003407855771) (lf 141303753916436) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245789) (lf 7748524300655548481548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270365) (lf 7600959361861928157208) (lf 1126015363751493674) (lf 270365)) (node (lf 1486246156383649867) (lf 9371909859828724056118) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1990887) (lf 7382384673) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 84669777526804) (lf 3490077) (lf 3490077))) (node (node (lf 7583703087) (lf 9298239962830412316700) (lf 9076861042636729712710) (lf 7583703087)) (node (lf 999913480378728590) (lf 9298122895628379537484) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826438094895) (lf 891790796242665480) (lf 69826438094895) (lf 69826438094895)) (node (lf 3318163) (lf 1126029657402867732) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p36158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9e618182fb04fa09e414e8a0a8abf004400780131d2a00bc062899502ae1b4499b934105f208f4009800f0022060c051802f006223bc01988fb06020bf417c82cb0d6a23d415781bd0b5e242413392ff0abe08ec48586390c7e1c142978900a68b099c97a5341805e265409d93409a6f34e469b8312a6870a3489d5341805e00cc47d803111de1ad404f8011002a004c7c59341060a06f41b28f8d268601b41e583bd1f2a3e3c7c385bf09c20f741478744a6870ae49a18f86a683337c67083130426086c03688f1120e0f241e58f950e0e4d029a1c28f11f1281e18580c5140d4d062ee890a8be717442f946d18026003c00886d11d2903de06280f6a67f16bc359533d8ba217c299dc213057e327664f8c9d06254ce610982bf03b94cde062932ca65f0abc997533585fa0be4999c1df07963e2a6abcd571ab20c4a992c189260a15d418947ad90921eb2504c6310b11281e13e9320932b04040378185132a05ca368c1570202031401780310146060c0378011001e004c5038a0902ae031401780a3030601bc008800f00264ccc17f80f7132a0be40808f891f0e08f414488f511f20abc17c82cb053e0b7c36888f71216098497a499582024c940838994a6670404062932b265a3e247ce863104ba3e6c12788f694570afc11f4a0982ae0404062802f0062028c0c1806f0022003c0098a2b140f0bec181932b052e4c7413c88ef04ee09c447a88f7043e3e2213cc2a904be09e413e8273140e2824997c21f059a4c662af8236945704ec0ab8101018a00cc0178031013e01bc008801500263e247c38f9d1f164cb41448a2b00da01941de8001265e4cac98c88fb11f20c8c15b82bd120223d432d890b0c823e62515c31500de28ac17c82fd264a077c47785d10b12163c0de5331857e4c5e109831294574cac98b82b914554cbe062932d02ae0404037932511f623e420f82df05c24c3403a88ff035a16541fe532d831203da4cac2ff00de05d417685670aa2156c982894500ea2652995c18502e54ca6261841f06460dd2993c5d10b114c9617f806f02ea0b8c17685670ab64c14991c97500ea24e298bc297262e05cc515c8f901fa28aa990ca0d263f132c07c531d941609f447c531b8efe0bdc3a787c2a6330a5c98b817301ee23e298bc185031223e298ac5330e114c4e49480fd14f9356e6ae8d5b06254c4616f8296a61f00b4006530d942e03f4479530b904e1e42671cce319ca0c4a935c5cf06fe49ac0e253098b2a1622983c5c3038903f60c484cb01f94c160c480fca6070c542c45301a58e1fb242cc7ff10b14bfe15a92f488ff11fc23d8562a5fb21b43da52fb8b220d3297cc37907610d1618b83448e471cc42a28722a5ef1cc439152f58e66148c17b81490f7a4bce4308778a5e30bdc41888330f814bbe39987370bc91d1608787730e8a1f741c152ed8fda4bae41f8854903f214440f52e98b9e070c973d26b07014b96408857a8abf1eac3d687490e961ef43bd82f70abe0522589c73f0e761ce461385fb18411b2639d8aa516251b162b8856b06220c040928507017205da361c73f0e761ce459d8b350bb62c5235fc57706220c3c03080b08d7b1cec39c86bd0d7e1b143648c528d7b1cec39c86c3177e1af45e546c38d861adc5de47d38ffe1f4a923c8130e86491a5ebc73d0aea15c431c847308b62f5a1bec73f0e760e0c1be85c1073e17b46b452e387aa49b2969c73f0e7a4b4a970c65708e11d1e3a38794a5bf173c96ec38324d6071a96dc7d9066d1d564298754a5b3125c01580e8a5930f7496452d7869e0d441948d9c991b0d5c64652d5a5960cea969c59d0b3e30f2968c0b900194b3e24092cd867610d4965c7cd10a61faa964c5c124d94b1e41f87daa58b00846ce52c38b7a15ea960c47116f11e263a38788a57f48c40e052a38e7e1cec95152bd86320ef419652bb827a043295cc47508694ade31e863b256b0894959d29d08654ac63ff87f0a55f18fc9554815902a15ea956c641255715ec2198815902a1fbe41387ee9b27364c00a8c82a5530d942d852a787760f046cc801b19694a961449280a5470eec2f652a1852e1b6a94fc435044e4a763f887ff0f4d4a6e6ef83db1b594a062bd9281044d4a6693b85eca52f10f40065295818633f2949c73f0e7a15dc2ba858d06e216e2948c8150af51e1e4288786a51f4a2c946d2810af54a2e1188224a51317049335287a45a1f6a942c233250715ec1129281902a49fe41387a4a4fb48c40e2527b8076026293cc5cf24ef0e7c93352758b8e17246b152738cce2ce2938c665184949be01d9264a4db498c1c1525b8af60f6c40b926907052a9639f873b24b62a92935c79324d31ffc3ef5267a4c60e02932c0270019498e91f87da8fb349243ec526190a21f2292fc73d0e72125433f525d8512089a92dc73f0e76177c2f08b32954b2a942ed8aa2a4b30c1c1808296a4af33ec0088c88a4ab1cfc39c8b29165e17e41c1525380460032928c1cf1a99493e01d800ca49b15ec19d924b9022492642987cca48f1e3c0e252458af648bc0e35243907e1e3a920cd2d1b6e13746e1523f8e8648f6409857aa4770f6c6ee523983a60eac56552378b0a160c91ac49708a148ce2ef85e1189548c62bd922f8f1e48b641f8812a4570d5c644522987b60cea913c4351ac948962de85c91ad1) (ReplayFast.packedGroup 6 0x3e6a325c6830b261a042c38633001a0d0c24f42a98b5e4cfc35886530c96164c0d68689000a0d0c227849e8497033c17882ed05d20b8c18082cb04f206140858033005e00c405181830022003c473891911ba24ac48b891512221cc41548075028224743bb87790ab610643a987490f6a1ef417b82650496249c14884c90d8e1aec2bc89230a5224a2473c0cf05f208f497a465191ce26344b989610e620aa40a087770ef21d4c3a487b50f7a0bdc132824b13120a4435a86c70d7626144c586510a521c129b5c62b0d014da62d781bca5f7265c03a8948a5eb033c17882ed05d20b8c1808279006600bc051818300de0044007801325ea4cc42ad92faa6634db44c652fb818a06140ba8011002a003c20c92fb26d24cc4001931708014da620c803d008a3a6c9a2c36307f54cc62618419013e004400a800f026e4cbc98d83faa65f0c641c28067065a3a6a98dc3170682003297dc419013e004400780130af24bec001931b0b5206b298dc419262e0dca97dc41925f6000402283fb262f0cfc0d652fb826e149c0338e94a5eb060c9a3932311be4bfc185c261265d033e13c8185018a00cc0178031014601bc008800f00264cac0bd85670ad215ac2ab855b0aba033c0888113022a1a1c1854d37801a0c5c1b949798bae1622343c2c104791a0e341857f0d0d0c2e0c1830b10ee244c495891d122e00343988075046e24440d08914861725e43988741061626324bcc18312f24d344bdc19526d525e60c1830b12f2083497f9323046e4d1c12e8593033619fc2c3800c92f30c4c0a58e94861716bc1858372819f0314037818502f615742ab85510ad6159429c8279021600bc01880a50306004400a800f019e25e446e892b12462484398851702e6050c48f87770ef21d4c3a487fb1006158c23f84ad09c6249c35a86c70d72194c48b8929056e1c124bcc013001e004406280cf00de4cac0c2817b0ad64cc404f895b91c23a52472c1832692237c9a3814105ae092c98d48e1807a01923b2c6310cfd0c2e18b802d25f5033e062806f030a05ec2ae85570aa214e413c810b006600bc01880a3014a060c0088015001e004c9b78741019e244c46e892712462484157830a819f00bc13c80c500de06140bd855d0026003c00a8011014a028c018803302164dbc3a085570aa215ac29c932b0306027c69b9369019e23823a0c7310e6a26c2067c0c500de06140bd855d0aae055401780110026092412e80cf0b261d9433f87410c621e847c48f9d1f0e0a2c11348e192b24c5c15188e1058e239411b897112da238c4b782d326892396472897912be25f44bd826705ae4bd24acc007140d23864ac88e112ae256c185c517028212b418553738ea220329b4c013001e004404f806f018a4cac0c2817b0ad634dc2a89368a6df0314037818502f615742ab85510ad6159429c818326de244c46e892b1246248415781410e62145c3bb877902e61d4c3a4891f0ff6200c23f84e30d6a1b1c35c891712520af49b8c64f0e094dbe037818502f615742ad85570aa215ac2b485672656060c04f8d3726d2000c00592fb269a26340ca936d8e624daa97dc5af06e64bec358536b92c2254c11b8972a6d304dc9b3c03d1d2934de0c28127140e084c15c8312940f019474a4279830a0314037827905f605ec2b380f88ee31d2c423445d82860c2e2b1877910c2200a13cc18501ed05ce288845c82170314019802f0062028c052818300de004400a80130202055c13c817305f60c0c185932b140e236c477827704e209fc47a88f712121cd411b810b0ee21d043b280d1029e143e287852b0a622414480845d8a76117211bc2cd046d094639a823b0f561d243de884505ee094434e417384f2055c080802f00220054009933702e6236c43a81871a6e0be40a785310a6a4d961968f8a8957061c29a806302a11176255842d0ac61174401936190c21fda404c74f1012158a9afc2e111f20b2c17382ef11ee24349aac731046d34de0ab802f0026003c00a80a5014600c40808279266e05cc46d818711de21d49aa82c1029e14c429a85371a6e23f448588f126770acc3cc4d378582084c99d8063065a34da9aac013001e00540088183014a028c018802f006604040ab8279266e05cc47d88ef11b623d49aa936105460c1416282c911e2242c3cc88fd26c6240432081bd26be3e629b1c3231f154d860c3814f062614d429b821311fa242c47882b10f314d7e2d7865ca6bb12a425e84c90986240c484890104ce18fc28d855e8f33147c2f081d707661e643f3c80b0fcd4d6e17b92f726b31eec9abc86d10d54d5600880130e5e1ce439d873d121a242c48482b10c7a099c11d87ab0e921ef417b82d305ae042c067877126a7214c3b253518e5e1ce439d873d121a242c48482db269f0ac413389958c7a26520b9c02f020209e499b80c500de06140b9817505da0be42b2855b029e237a9a6c93b00ea25fa9a5c6630cce2682368d12109ba445a11bc2a504c2087c17b86d1046d4d264a6807513354d1e49b807512c94d060168372a5ff24d403a895491bf237c03a88e8932b08ec17b86d18f5621843de455f8e6a117c3fb8749100621142b184870d3909e60ab8101018a00bc01880a3030601bc008800f00261b4435a855f04be0bec181932b04f223bc13b827111ea23dc997829d2639)) (q (ReplayFast.packedGroup 6 0x283620c85af267e0dd435886390cbe19d4649890d120a1cc429f82db02e62404327890b137f0ac428a86b90e3e1be4435886d10b9143e43a88e1120623dc4df89090e6a199428787b58832061c2bc85590f6926fe20c85af06e60d0498b48f3895623f229cc5390a1e15e229cc2670e6a14e42a68559120a243433082db11e6256c47c84e3854a1b1c271495b830e0aec16f831291e70b6c13387350426086c4788907055a17ec9ad48e18832061c2a9833d0af20dc429885ab8a6a0cb207bc18701ed092e12585048a3b106418683090e6a1cdc493892508bb16ac31442ff818a4c7a07ec0fd0216004400a800f00263dbc74a809f007a2384033830906064cca0a0c07500e623ca07ec0cf02160314019802f006202940c18011001e050407e8919141a26fc982815f0952131c2668a7514f6147439a845c81fb0504067810b018a00bc018809f00de0044007801301fa23bc038807312220bfc74a48dd85c20c4a17fc0130022031407e88ef123a3dbc20c803d00ce237417f830105c20b9c09989150a9a149c0668579097a248246ec8e1041607e23a0c62d0b11194619183708283033c0858033005e028c0c1809f00de00440078013266e1d040a088fb00e2057449d895b192e237417c865092b7004400988e1146e329c47241418282256c653c2f9047932962a6857892b70504009800f0022027c3a0813512b5281e2618470927f281c1574135842624fa099c135000e04ca649c3150832153450b85170af20e14261832c927f0afc49f48e9994a329c18948df8c620972185c3230a5a0f3a0a0c741266e033c01780a30306027c0378011002a003c0098141000e002c46f88e905fe0c0417082e7026a324c039830b083215344ac80671d360cb450b922e92b3153420c8c9491d3237c009800f0022027c0a0895900de28da185c8e912aa25d418589649927236c47b88f9061623d251bc21303f1237e009800f002a004404f93370e8205044ac800b000e000c06780c5006600bc0378a07055e106451b82ff0602324c74d88df19d1324e04f8141000e019c03780c5019e1d0499b800b0026003c00a801112b200bc0198a07055e4cd451bc4190426004400a800f146e325c74d8c9306260ae4674c1350a9a285c97d8516946f10641098067146e04d42a68c95870a0ffa51bc39f0392004400a82830572338c9358a37062633c41de8cea946f33a41de8cee940f01d4039930c82834cdc3a080cf021600bc0518011002a003c0098a0702820b849b3812e82830c0417f806f1a6e0004004803d008a325474d814111be28dc09948df85be3a6413c824f11be3a9a69bc30105fe027c0378131025e0b9469b8419263615341fd84ef25f74cbc917c4c30af134de0a087312691281e3a080cf0022003c0099367140d28de2a68517142f1494293832c940f027c0978a070572084c49fcce119be0c4a47fc41f263615341c283fa91cb0bbc17082e72661237e2c981ac855f23fc038893e82830b2c0c188df25fe2394157814109921de497d874904ce1ef417b495d8b9224de2bd922f0385194617782e105ce194499849298c161812473c0cd12c9239618082cb0306237c97f82af02821de43a487bd05ee0984133934725f616bc12c86b091bb08340fc4741821600440098f6e8a2f10649a2857884f323dc03889368497112c22686350a1105be0b7807500e6285a0b7ca3700e22c1a0a1c1bd0b1e06b2089c3150655033e08580c5006600bc01880a3014a060c0378011002a003c009818504f2033c12f82fb265605ec29c85510aae156c2ae8143022a0444089816f123224ac4918921122e1cc416986c7049609d413789271226198415284e38e3e11fe9ac82f6849724ac398892102e6247c36382d3122a199c11b871f122621ac13d8753124e1a0c7e88801095a0c8c2b18513123505be0c1827704e209fc998874102de0aa42b48567062a0c5c1b8416f83064bfc9a382372645050e062806f030a0bec0bd855d0aae15442b28539061a0c0c0c1816f11ba24ac49189210e62145c0b98143123e1ddc3bc87530e921fec401856308fe12b427189270d6a1ae49b8892882df0314037818505f605ec2ae855b0aae15a42b3932b04be060c13b827104fe1d040b7824b10f64cc409181270553065c006424b84e209fc341874104ee092c09182a91f364d2c4b4866112d90aa64ae897d046e25c2125d367032e06ec69b416f83064d2446f92ff268e0abc16b88e52631033e13c8185018a00cc017803100de033c176824b02de24644888075123a156c20c81750222044c154416f8496033c17882ed05d20b8c18082fd059609e40c280c5006600bc05180a5030601bc0088015001e004c0b7855b02ea0444089811711ce21ec4c689731276258499889850e621b1c29f8327269a15e4254936d1312198c132871f10d61d4c3dd884305ee1a741538639145624ba9b6c4c5097e26040b98982a69b14fc398841b130e17ec390886b0ea620ac31092f58b2e06f2193c5310a6a05341938e9a91cf1064154d31b080105be12580cf05f20614154856502de053a154c02f04f2033c17680130022060c05182e326460ba49a382f126921cc411b92ff00664d341258301030a031403781750222044c08b82a9097a13249a587b58d063e6a154d349268e0aa497d864b0cc6) (q (ReplayFast.packedGroup 6 0x32da156c57506220c3407f42a98ae20c441838152854f02ec00642a3860e0c0431a829884f3171c2bd425f9b5e0f6c6f0425185164a7a125c0410271084e0e3820ba4861fb20ebc6811bb105ce24b80a2826b00ac051410b83861e3c3a188130215049e05d80410019042e2e7857a81fb072449b40f78e7215642bc40d18a56047c0a840cf85c6049c0bc40a5814a0aac15389c6814b270c15989dc81470c5c1a6409f883e1942019c56b080100c6180856b02f100be019802f0062028c052818300de004400a80130216033c07e8187013e097c18680d101ee23bc48c807102ba057c0398911123a147420c8135123e0aa425485670ada12f42648921124e03340b98915124609bc489863f0abe1464109891a826b106443b830d030e14c4261857903ae15642a9892312562484066891504ea09bc49389130cc2138c48b81a1046e082a07bc06f026a03da105c531041508de08e81190019082e1818652826b0c2417d81f881ef09c4068806f028209e415780f700e2033449d850f128503de0688141055e09c413c827f04ee0c34181825f030623ec47a89090e6a08dc98e80f7120212cc31f8251055a23c409a84bd120605cc2af89050a3204844794135883221d447081d7120605cc48240f782820abc20c887504e209e413f830d030e14c4261857911c21564481890d0cce1ed2068c187018a09f413980f701a229940668a77098203e207bc27d030e031499040d1830e0bfa04fc0fd019e042c019802f0062028c0528183013e01bc0088015001e004c06880f711de2464038815d00e6244448e813519c20b0443b818705460c9c48f82a90ace15b425e8921019a05cc48a892305ce11fc189820b0496047c0d0800c8497061c125815107260e140344327858210640c38531098615e40a781530aa600f449080cd122a0b9c189820b26c601a209ac0c5122604d4397873b0e7a4c4c9a78926826b244c48c8419054604d448f82a90952159c25e84c91242249c0b982670c7e248c2af8519192a246a154c91f083221dc0eb82a9124605cc49041359232130c09a42a38e6a0a8c49342a98832061c2a9833d0af216ac1b842a388321cdc492821108b904d648c8419030e031429885790aa62484066891505ce04d4189820b0a62061c7b7936302a600f4034413592320a8c16282c9121e4c4c3cc93631235034607e8187019e042c019802f014602940c1809f00220054007801301ee034443d88fb00e205740af8073127625fc106864f058204d4189832705de0b8417384a90ada26344b98961019a260c25d84bf1302262433185af130a11fc343811f05511a1e2b682c10ca7061c0a741358e7e261c39d898b0602325c66e8ceb026a00f449780690bba0f2c67b43278582083443d818706260bbc17082e7131a25cc4b080cd1306154c19389890cc6194c4c084b30b5e261439181d68ca7061c2988579082e0ca47c54327830e21ec3298687064e15e4391c41726c91a1e1958f748ca70b0432982408c9f08340c3895311ca193c189872f0e761cf44c5934f1311193e15d82c913161ccc4bd40d181fa1a1c06845af8e62144436385398ac61c7c9ab880088ff0b0411dc1870236053a0ebc1870e450346009800f002a004405280a3005e00cc06780fd01ee042c0c1806f01a205740af807303ae08ec2548575097a132426185af08fe065410681870a7225a44d0899d04c21cd431f823704a225dc15188dc8a7303344b689670e6a099c31f81730abe25ac28c895912c511fe4c9819511cd08ee106864f0a72106423f850f032a061c11d896913421cd411b897705760b8418987390d0626943318cfe847703344b6823b0eae1ce44b886830cc233fa3abc18706260bbc170897112be1984271896b0e4714ac652423b84ce1cd415182c905ee25bc3de863d0e921eac11d4539841a061c0ca896504c21c8c9b489970e6a08dc4ba82bb06261cec29c89988e470bbc170899b26aa25d2327c9550a1e16be4ab80cd032a253a23fc20d26d1075e0388187018a060c037893f126a10640eb84a90ace15b42ba84bd0992130c4a1894912821cd4133863f02e6157c4a28519127a084e1c28517079e016447f811b20fd075e20c807102be05740c1806f08fe252439a82670a1e250c06682790426075c39d894b0a730ac44ca41d7830e075c2bc42138a5614c44a281731281075e25682670e6a15342ac8945129a1984271893912b6084c10d892d128e0ab417b87bb0f7a1efc3a987490e9621ac3cb884725ee075c305869e89c7099c39a84e28a1f10642a9833d080111fe20c807110f2057c0ae8187030601bc39e85af267e238435883750c72250c32f80cd192609e44a28675129a1cc40b989410c9e26fc4a540d18026005400880a5014600bc01980cf01fa03dc0c188f50a1e07a4106935f032a23dc06893691211034607e8187019e00bc05181830022004c39a8267046e11fc47c807b05761d5c18987430e761d9c48580d1056218f4256825088ff099c39a8187046e23e415d83130e721cec39f890d1216241c16b8663056217e423f87228a1f23d40c380c5030601bc49f930d0a1e12a42b684bd0992130c9ae890312122404485873504ce18fc0b982c90abe24140a785190236047c47f88fc8a1f23d49a8841910ea061c47089030a1e283448487350a71) (ReplayFast.packedGroup 6 0x18f459f830d060e091a0adc7390e7e2e1439e8b8902b62dbc2cc84b708221cec5c5872f0aea0c44186863908fe2ad410185dd0c4620bc3a588470f2e1a8223fc2a305530c3c18381de82b70a8c39c873d17121cfc5c2873b171621fc0ad8b710bb60aa45bc863b1bae0cb46cb86550c5e37041a1c45719ed0bd62fe8dd4855315dc2ba834306e6165c23f831d0e721cfc5c2815b16e2103439d8b8b0bb6147c39e8b890e5e0c3418382a900920ecc3f187e50e921d3441688650c460bd43a186fa868711fc18e82a30e721cfc5c2873b1716056c5b885db18c6103428f872f061e0c041a18595035a0aa402483b30f561f8c3a4875b1006158c26088b504121a1c05544c18e7215dc188830f0166022404284c085531ce40ad8b710aee0c4418780b5055222d223fc47f0aea15dc1b883430e721cfc5c2873b1716056c5b885db054615c4188830d19ee03fc237897101d6344405c849701c90d0e39c873f170a1cec5c5815b16e2176c151856b06220c3c18683070602009c015834302f64c946888b7f145203244b8415b8e7e1cf42bb857502b61d9c1918375252616ca3b3c7390e7e2e140ad8a6708fe1cec5c5857506220c343b385dd0f322ad23b3c73b0e722e2c39e8b8916f218ec39f8b8502b6299c2cd82a31b961fdc6eb415b88fe0a8c39c887f0aee15d42b88311061a0c1c0ad87670b2e0dd41b98323005a2de467b80ff12e2030407589d91a2221d60a98059029e1f2605b800c8ecf056c15187671bae372c3e487f788fe0a8c39c873d0e7615d42b586550c5618bc6ec8dc1002a365c1b28da7093a12045bf47c98546056c23f8323002a365a3b3c7390e7a2e2439d8b8b0aea15c431c863b16f20c8c239415b85461ce439f8b850e762e2c2bb85750ae217744708ab50eae22d43b383d306ea0124031859713b21f245bc87ab10ee1cec39c8b8b056a148c39f8b85082a08240c1873d17121cbc188815a8f931cec39c8b8b056a148c39f8b85082a08240c1873d17121cbc188863b0966056e3508845108e1d243a587790eba20140a380ab0ac604040ad806f006228a23b3c7390e7e2e1439d8b8b0bba2ad4470873d17121cbc2ba857106220c34183831d06462de431d84b30a3619442cb86a1108a1d243fb845f01fe25c406087c88a8f182c6ee447f8e721cf45c4873f170a0c3c186847f0b2e166c0de8a6685531ce439f8b850e762e2c2ed82a31966013415489d888ff0a8c39c873d17121cfc5c2873b171615dc2b888790bba176c55a8b7111c221ec43a83d30092018403188b513b2060c1048523056a11fc3ad87490ef2051c0a487670a8d238639c873d171215d4188830d0f2d237602d800c90f71ce439e8b8916f212cc39d8b8b0c761cfc5c288790bb62dc42ee8ab505461cbc18783070d42211c3a5875d0eae22d410481e708ff012403088b5030611fa43cc2a3190d21de31c847290eb0a8c39c873f170a1cec5c5832316e2176c643454782020a8c39c873d17121cfc5c2873b17161cbc2bb85750ae20c441838473029e18e44ec86a10f7a04f442385dd0bb61d2c55a8b710eba0f4c03088b5041211fe20a80ae854711fc39c873d17121cfc39d85750ae217b42a382a3096612dc5bc8b6f064611ba435c4e11b611f2e10484150c451efe15886fa8547151c39f873b08fe17b42f787390ae20c4418387bf05461f264ec806302a50a8e15185d90e721cf45c4873b17161cbc2ba8311061a1ef43cbc26d0f2d1efe39c873d17121cec5c585750ae218e431d92c08f7b0ad429186a10df61ed6422886110bd1eae39c873d17121d9e25c82ad12e1151e3d587390a8e299c39e8b8904d60a8c397857506220c343b386a109721e5a3d5c73b0e721cf45c48b8b061a0c1c3a1c6390c7a1d0a3ccc757116a00d43cbc0ff12e11d5e2bb8311061e1d5a3b3c7390e7e2e14103873b08fe17b42f782a30bb21cbc2bb8311061e211c3a5882f0c46105445a875780c202d22a3c73b0e7a0c3418385470c5e16ba327c7ff0f95151e39c8547061a0c1c3278743848e2cfa327c7390e7a2e2439f873b05462e2c31e8dcf0b53163c2d845478e7e1cec23f85ed0bde1ce439e8b89171621fc18683070602193c32885a90b1218d45158b3f0c7a12a42a3464f8e7a1cec2bb85750c5e19542c483230b524c241b742a388fe1ce439e8b890e7e2e1443f873b0aee15d42cb859916de193c151862f0bda1954984872386460dba151c64f0e721cfc5c2873d171216645b7859708fe1cec5c5887f0aee15d418685ef14562cfc31e83730b2a1624151863509522db2343c06f03f11946187830d0379193e39c873f170a1cf45c4859916de11fc39d864f0bda19441e583230e761ce45c5873d17122de431d82e68ca30c3418382470e721cf45c4873b17162cfc31e8dc50aea15c42368d9b16f2115c67e464f8ca215d42b8846f0e7a1cec18683070c9d194639f873b08fe17b439c8b850e7a2e242cc8b6f061a0c1c191864f847a197223fc307061a1cf42c1873b08fe16be11e86568b57165c1ba455f9af6359c1458dd28a8f0a645b6451d820e143e3608d3089832ddc2a38a28895337946b6828b1b0511fe39c873d17121cec5c5830d060e091c59f863d08bb354c67e822f1b050d369798844864f15ec3e48851101d0bfe6b48cb3039a352a173ccfd002e)))) (q (q (ReplayFast.packedGroup 6 0xce39d87390e7e316439e8c5700920ab44d68181097209b44738b5d036e1d340db87390e7e081452a8033055a26b40c088850ae20c44183814f020200f411b82b1001a2f1442e811b05a21d4c62687810a82058a158c73b0e721cfc62c873d18ae239c5ae863d056200cc442872f007a08dc0068bc50236313428a86c10df106de39d87390e7e316439e8c5711ce2d7431e820514aa00cc15689ad04da12e402488850e5e0c3418080c50192031c620815b04ba197c33c869d108a1d243bc8913140223cc01e800d0176195c0db49138302148c05f814891e715c41888307029d143e082850e91cb15dc2ba8374909f125412e48438e7a1ce49b547af8e7a1cec233878b8c5e19523b6c0b70ebf00f4006434d8aee0c4418780890165081616680330e7e1ce4442830d060208141a6825d01b200321a6c2cd00661ce439f8885001a1ce439f83010ad60c44102825b02ee040432f873d18ae0ab44d6826d09720604024873b18b21cbc1f280bb140206dc29182b50c72051c1a6869c840b1ce439f82ad135a1cf410285930d0218ac31981b78e761ce439f8c590e7a315c2ba8571061a0c1c1208471036d08160ad82cd00661ce439f8885040a00323a6ca010a4602fc0a4820701e111fe64580eb19f9081639c873d0e7e315c2ba856b06220c0410286651882036c25080bb02ed0b36188803b1225081639c873f055a26b42ba856b059a02dc05d8d1709420812166c56b06220c04166817687cb15c418883070222053a166c0c50e721cf439f8c57055a26b413684b90e763164397857106220c1c18083e5029e18e4500869d0a460ad442188450ea61d243d7885f04a61be416686b5081f0a6c5e243e58e761ce439f8c590e7a315c2ba857106220c3418380b9016e0904238814f16ba30bc23f863d19f908160658c40836f30bc4728b5c806700cc01280a98aee0c4418780b280671ce439f88d3055a26b4016803317d600dc0128c6d18fe1cfc39c85770ad6100464483e7184500ce012802d0aea15dc1b8840f006602a439c873f11a61cf462b82ad135a12e40c080490e7631643978c23032e2cd403a81fd19a6332405583e507b61d7c665874d077a201c02e851f0ac502a639c873f11a6000c00082ad135a06040248a95006a081447981b70e961d7405780a9081201bc611931b081d06de10280350e721cf439f8c5704da12e40c085770aea1db43c580f3018a213c1b98597036d213e00180010e7e1ce42b5831106024c6c0138c2318da05ec0398a54881f1ce439f8577061e0c4405988d30aea15ac2048413081e308c5f5805d07f60ef41b847b3909e094c3a887b2927b0c44186857501f524ee426893990161dba49ac04305451efe6d28db307b637320a4c2b502911d0e31e87be86a70d4c3a18d8b06ae3652497c73f0e7a1cec32a85830bdd21ee2cd887a925b1d343af492790da1e02492c66f12471e8441ec85310792486124866e923f0a34940491d8e7a1cec39c862b0cfe1a0432b8475049208a448dc431253a088a488c73d0e72244248ccd111afa0c34180825d1bb2245e127815a922b1cf439c85910d01244e01e80309223126c33f43538e860d6c1a948ff9b4e37042408dd891e31cfc39d873911e223fc62c490f816a234a484cd9d074a36ea483c9b10cca2692482c73b0e721cf462d873f18b215dc2ba837517e2240e2cc80371909240639e873b0e72316c3328c4691ff177c57548fd8e7e1cec18788fb860e07742fa48f18e7e1ce447848f7861e0c34183830100524c921a9c3531b4923d613687bc91e71cfc39e85b90e72315c4d68a9517d6167c01c8c8491e3176c2f08ae491df1cfc39e85770aea0dc42d448e58c7a4a5202ec05d0e721cfc604873b181e23942ee82a915a5239e18683070479239602e88e19a96007467b48b580ba1cfc39c8c090e76303c183830f03ce2b4c2ee82fe90ff1d443b1487b806a321243cd24b0af521de36d857b0506491a432c5011a51212e39e873b0aea15c432b865d0c5e11ba418c023016501b62bb8311061e01b4035803b0165203e2bb857526811fde2bb8311061e02d23f2ccb1002e33d23d5c80f0af50b9e2bd928706fd017639e8739181a1cfc604873b060e0c042fa805d05ce17b42be85d1267216cc53f82990b36157c5cf42e780ba1cec39c873d181a303c5a585610c7a0b9a2b0c73f0e7a1cec32b85830bd9081e3bc88610ed5017639e8739181a1cec607805d0c7a1e645a5405d8e720c3c186805d037a081c53f405d8e761cfc2fa80490bb21ce4604872f0aee15ac18783010b2e17b42e885d30ac227ac02e88c10306082420a8623106a1d3c3b080ab00de07e41ff8b1500ea2fe22b0c7390e76303c39785710ad60c1c180817f0a460ad437d88670e9e1dfc0a38101053a14245cf81071809081e39d873f0bea176439e8739181a303c604872f04d6081c2cd87ab00ba27ac29182b50f7a1bec2b088650c461f563a688308f571cf439c8c0d0e7e30242cd820704d61764397857506220c3446084150c4620bc3a588470d4212e407f89908f330c3418387978c72091a3b3c4b90f791d6e09d81c90bba012c0368cb28e8731fc63d835119091a1e350835f1096130641987d488ff030c06089d485470094006415b8e721cfc5c2873d17121cec5c5847f156a17740ad82a31bae) (ReplayFast.packedGroup 6 0x32bc0df84dd177d1fee019873d0e761ce4397857506220c3407f804b11ae236445e88910b3212dc47a450f8e761ce45758a1515c2143c56046f7808615dc2b88311061e0f4405a82d084d7010c2b883070622054439c8577081e0f4402e82d111e209ac03f807d139e00cc39c8dd50bfa27ba207c73f0e7617ba1c7c571060e0c4404881510e7e1cec2bb830f060202c429d804705a20e341c4838f03f2188c2f7840e8c4715c4183831102a200cc39d87390c4628142ee89c88c470c440188577061e02c4019873b0e72188c2ee88d91676309c02580751921188e019873915ae2a9c50a8ae10bfa0414696440f861e0c040fc8577062202c439c8d69196633446ea81ef1166273c0258aa685a31cfc39d805d0bea23c4207426b9a5632cc09e8cf6814b00cc39e873b0e721cbc187830d1406281444989c913be26f40528183082a08242ee82d104d6270437b885f0e9220b497a86228def1cec39c8a050e5e15c42b586fb0dee145435a850913f509ae2cd826b0ff34bc431147bd80661cf439c8bc90b3629c23dac107020629423ccc62b12291e062bb8571079e0c3c18388fd03cd14ee187830703b9121e39c8487139d147614781c489671b046f044878e761ce459d8b2f0a3a2c12158c1071a61024639f873b0aee15c4188830f060e0c0415880410162054c048805d081e15842fa93390bda15f423fc1f90351103e39c830f060e32cc0f1826982b2224c02888a882b3013402789c881230c1c2b88311008a15dc187804101620ac4080873f0e760f44048830b0f2e0c5c2bb856b0afa0ffc1a440918ae215dc1e883cf0f5e0c1c18881530c720c5c39e873b0e7215d42b5830d06021974497832b0caa4ce41b2862d01fe140c14c8091081e316c61988d7153226c429182b5096a030401a826902b1103e188830d0aea03fc019873b0e721cbc24384b904da103c46c847f1145121e019873b0e721cbc4cf892b136612cc135847f8b361ef2207c0330e761ce443d8a91150e2a6c53886c101823402048c0330e7a1ce450189c1112621ec47640338e7e1ce42b88311060e00cc0488153140108162e886de812300cc39c873f0aee0c44187830d060e0c0410280c5016a4c9446989ad012201740268c6b01d6325a053c5f511e232ca048c7390e7a1cfc62b8307061a1cec62c8091081e024439c873f061e0c04183830d040a0314992847f135902462bb8033012215c41e783d10bb21ce439e873f18ae0c3c1808307061a08140629325135a09b425c8311016a234c39d8c59056a148c0bf872f0aea15ac31c87af0df6217c3a48803108a1a7432f84a1188212142438caf1906029c2b142079a4a0eac64d415982fe03d410381448123056439f8739012231342808045040a031401988850aee0c44187830d060e0c0405a932511a626b429d80030d8a295406380c902b6310412e87430cf216242e983910716078c611809700ba23c433ec07319a114ee39c873f061e0c04183830d040a031499289ad02b2024462684fd008a22142ba856b001a00b424f87811882032452a43ad8aea15ac250849f0b220d22048c159008a081406287390e7e22142ba856b06220c041d6853d0a8214ec6118a55188205ec04883f3054e127a1d6c73b0e721cfc62c83ad178a1b0433e43ad875a1de23cbc1dd0bdd1e062b580c506020c44012817a8ef30c1c18082988e870c34180859304b919f60ac810106ee1cec39c873f18b20ad4291873d18ae1cbc186830709ca1fec3a9885d0df218e4207c63d04822d721d6c4cf040a031439d87390e7e15d42b58311061a0c042ea86d90c6218d412e84a102b63104065874282b30814062873f0e761ce42b58311061a0c040bb8a5502b231340828797135a031c0ad83ad1a62175446f86d8875b1cec39c873f18b20c1c18086b50d82103a0acc205018a1ce439f857506220c343a181590e721cfc180856b040a0314188817714aa1cec2ba85710192031c620815b0cfa0eb461784370a0e12842ea86790db519f639c873f02b21de433e8c2f075b030466e41598e721cfc180856b040a0314188817714aa0c1c0ac8103178a1e046178797135a03041d686b505391e5e10280c512791e0639c873f060215ac10280c5062205dc52a8103178a1de42ba830d0cfa1d0e07d89ac8cfb1ce439f83010ad60814062831102ee295444285750192031c620815b086e128433e87428e970ad429186f908131ed434e43ad8e761ce439f8c59056a148c0bf80330e7a315c397857706220c3c31d84b30df2217c43188670e921d2c3a788030ff21dfc2b1845f02920eb445a8385184610244874779860e0c042ea829c8e8719e42c442058e761ce439f8c59056a148c39e8c570e5e0c3418382050e92217c3bc85d90e861bec3cb8b5c8ef300cc39f8739061e0c34183830103ce2b943bc8781193a073c65047818ef21ce439f8033060e0c3c0f38ae503a6075469947798e721cfc102874910be1cec62c82b50a461cf462b872f0e861bec3cc8b5c8e9b014465942b18bb215dc2b8830f060e01140f183d111e20172102c7390e7e05fc019873d18ae15dc188830f0ed621141028b5d055a26b425c826d01e602d44698035152a1cbc187830d060e091c0de86390b2e1a82102c7390e7a1cfc62b876b036e0ab44d641b784ce05fc25c80bf01e1)) (q (ReplayFast.packedGroup 6 0x15c401c81530092053c01e8639111200cc397857706ea0dcc18e87af001a0f9408d80b714b2314c0a4865f0c56164434e86550cfe2114191833d10c2303c61387e3081a144c97c43e99b4a343c2418dbe80db1ce439d806c80731cec39c803900db01b44078bf080db1ce439d82ad136601b418e873d18b609b431c80330e5e0c442bb830f0b320fa467a803701d623644188d0e80db1cec39c83110aee15d41878375120a2fc446c8353004e02ca01cc7390e761cf462d888900660c442bb8575061e0c3401c80ff06ea26cc5f889050b320d4c46c8cf500da321403f80b301d600ec9688d0e896733d400f8d9480db1cec39c85750ae211bc1d68c3480731ce439d806d17e200cc39d87390e7a316c2cc83110aea0c3407f8c85136600e43288a9a80db1ebc18e87390e7628140bf86390e7a316c44480330e5e0c442bb85750ae215ac18680ff06e626cc03f826d097201242598c0f00da103429086511536166c43d8cf5190a36fc35088d901d6211442380531a1e2184424800d0fc6201405b83b10ac634a41bb84d50a0a314a259c7af0e7a1cec39c85710ad60c8c1de8c350caa03043168cf31a0233c428184db18a50fa62088599096e1a1a185c25d06150eb667a8d9508ae36fa1c7c73d0e761ce42ba856b093e1d0c5c5868308110c2e2048b8a84c715dc2b583fe82b3073c6a441498e761ce439e8c5b0aea15ac186830109420974623815b0cca033468b40a58a4605243a886fa80ff029403f83170f920562053c73f0e76029c02e4159860e15c418881530e7a1cec186830104c6056c185825d0e8618ac32a845302b232bc48e8ca282b315c42bb853b060e0c440a9830b02b20c5c131815b061a0c041f4825d0c561d0c2c4873d0e7219fc39d865506460eb41c383d10bb20c3c05a873f0b621d9c2ba80fb0c720e3c3a4874f009612ca3a7c0330e7a1ce4501890313c51d2639c88a90ff6224a259c53b060e15c418881530e720c344e480bf047a2aca1c7c93311da012c448415986220c342ba80fb060e15c40a9873f0e761ce42bb830f00ba17d44788cf71a2232cc0ac80b5190e03ac448430b8a76029403f873f0e7615ac188830101761ebc1f4805d0bea23c46598d97074e36d427e8131061605ea131c53b04921e6413187af07d20174478838f07d315dc2b883cf07a6174c207438f8e7e1cec2fa891884c709243cc8311061a15d407d83070ae2054c29d863900661cf439c856b09420fa420484b30bba098c501838f13e912ce39e873915d22b6c1c7c665071d098e12487990aea15ac25086390a760c1c2b8831102a60c3407d83e9081206040528101062e1cfc39e873b0e721cbc1318753188a03040658c331a2211bc2fa840f064615f41a544098e761ce4480838f188d098e25c8263030200cc39c872f0aea15c43a98523056a12cc06086fb0b32217c43387490e9e21143bf869d028e199456d8c2917c2012c028846f0fee0c8c46043e980661cf439d87390e5e24cc47689b1136626941f482b30a4609942ee84ad08121bea3b3c73d0e760c341808ce719b633cc2ca876702b609743c0c62b123a114c32a47678492093c3cc8cfe81e3060413684b901e224ec35047538a460ad437d81450ea3219c37bc80b0efd12ce136876687d31cf439c8906871f032c68b40a5a4b2029216cc2d913f6277c08489bc85b31ed451a8105177d09ae696860b1a5102962b8807f062e1cf439d856b014a09ac283862f252e1952135c0a50ae201fc18b873d0e761ce42b5862d0db6175432a92970a090296052873b0e7218b436e40a58ae20c1c18881510e7215dc1878301014a02445df826b016200c445c8a35020a330403881f9090d09ae39c8091177e15c4183831102a2029403f85750ad60c3418082d91a620c2c69284db1a4e09ac07d81771a0625f451a80c70192056c4278bb686170c5c39e873b0aee15c41f98397073a15f42c185d30692195419183d285b301bc39c873b17960ad42918bbf0c720cbc019872f0ad60c441808105146a05dc13582d91b921be426e84d510ba36f43a983f30fd22ea420383e885b3137c657813d19e509ae18b80b90c5e48d2048c26b01220a341478d5c814b1cec39c8a0513f6277c360826b012335c41448d8680ff18e439c857106220c3c1838301012205441c7804300fe078c14b850f040a0b642598487011602944fd89df137a042413540a5860e0c3c0f18301052e143c102830b014a1ebc3c044b3860e0c0414b857106220544019873909661d445d485fd196a1bdc69647518ae20c1c188815106020a5c2598739006609ac0838c1d0bfa32d437bc13d19f512ce39c80330e7628144f789fb13be17f425942d9860e0c0414b80430a1e0814037873b0e720234047848705b228144de89fb13be1b042a0c1091a61081639d87390409143e39d87390ae215ac28485050ba218d436d42d9860e0c0414b85d90e761ce416c820506150b660bf873b0e721cbc5e58bbf146a148c15a86fb0a820b64082886902ca1d443c2430b8e721ed4135cd1d1a620a2c68f40a58e722efc51a81051a4a349c26d8d3080ff0e3c0218571060e0c4404881510c720c5c39f873d0e761ce42bb856b060209ac2be85830caa1bdc2ec85f50ba20f3c1858509053a1ebc1a4807f011a023c24380a50a1e1fec6558ca11936) (q (ReplayFast.packedGroup 6 0x11cc61a873d18b602fc39c873b06220c342ba80ff136600e401a857108e630d40368889060e322c67e80c101d6281468a814f00461db2027c6310db500de39d8739062215dc1878307016a236401b804f013e078a027c7390e76303c575804f014d027e39d8037061e1cfc47d40378aee0c3c01a873b0e7e15c418383cf07a6174c3cb403580da01bc39d873900661cbc18885770aea15c4187830d060e06dc2cb81a101f600ec020804302a228140bf80b511b2082420a813f0bb21f2c41a880b0ec202b40a4804d181e00d407f89b3006e03045f8809f186904fe2bb8571061e0c1c0f183d105a100d603680fb0076325c01c8cfd0e761ce42b88041060e0c440a88a05036e068439e8c5b0aee15d4187830d016a03fc63888d9136600d401b804d00962a6c5f88c0f15d6027c99c813e81f701b439d873911120a8c07d81b700721cec39c873d18b60c442ba830d060e33f407f89b306160d0207dc003036e1cec39c83110aea15c4186830701f603fc4d9830b186a030450284d902a50c2e01c85750ae211c421f84390172135418540fb836e00e439d873911121cfc39e83110aea15c4186832b0b6211c42c5843901720c2c07d89b2840b143c10241a18e7e1cf42c692a88103164404040c383ba0f3c2fa406d80da0d7c0db836500721cec39c83110aea15c41868307048e03fc0d0847316be26cc0618cfc836f1cec39c873d18b600cc187830d036e166c0de8a9a8187030c61a435f8e761ce439e8c5b00662fc42cc835f036f00e46e78d490e761ce41868307036d0d7e39e806d0e7e0d7a1c7ccd5199e1a3466b435f8b1a16c21a0cc35017f18fc1c740818c66497a036c73b0e720c442bb8575061e0c3405988d900da03fc4d98341192e31c40508cbc80db1cec39c806d062215d418680ff136602fc040411b8972105410481830b3200dc057835f0ec61f1c3eb406d80da1cec39c8889023610b452c85a9001910b6036873b0e722224188856b060205ec3b6817882371cec39c852117e215dc18783110166236403680390e761ce444483110aea15c42b5830d060e03fc0a789b30eda02ec08d803708e2127c6298c83186a10b462345a98e721cec2bb830f062202cc46c80330e7e15ac01f805700b20fec57585f5181e309c2ef867c8a4301b426c8081997a33b40408cfa89b300e439d873911120c442ba8571061a0c1c07f814f136600f400680bb140e090461a80c316bd0ec605d875e817f00e439d8739061a0c1c05f438f848e2d7a1a0c0390e761ce41888571061a0c1c0a980bf848e281405f8b5e836f33d4123823516bd020639d87390aee15ac1f38080834300e439d87390e7a316c2ba8571061a0c1c1238473027f2d7c31f8c3481e313f424e40818802309a036c02d00661cec39c873d18b601b45f885990aee15ac0408ccf1b4a03c46d983fb07ba309a040c7390e7615dc187831101662364036873f0e7a15ac2dc8401032e1cec39c8c2700662cec2fe808081e31ce439d8577061e0c4405988d900661cf462d806d17e216644448ccf190a0d4c0508329077a32c2036c341005201b2040c73b0e72309c59d807519a501b639d8739184e01b405488d9062215ac180817b14b201cc669406d8006000439d873900661cf42ba856b0bfa2cec47b81a1005200b44d98b8b0c9601b201cc73b0e721cf462d80330e5e18e401c859701e20ab44d9818104da12e4350884710921d74417813f0092020405488d90412105431080af006e00d45f88a9b0682309c0cb81b6868315dc2b583410801020609f80490e761ce439e8c5b0c7203c415689b304da00e42cb872f09721a844238849105e1d740c0803300de052446c808101062cec61381ff080e17f4310414984121054055413f81e2009439c873b01e21fdc46c82ad136604fc0148148836f17f459d41498292028465e80eb197d052664b80eb193104fe39c873b0fee23640198415060e15c41888153140a1cf462d8639055a26cc13680390b2e1cbc25c86a1109a202c3b78847109220140c0856b060231b46358c7101e604fc062856302f6057c52c40f18072165c31c873b0e721cf462d872f062215dc2ba830d01fe26cc0a4838f018a03c40db837100fe1ce439d89b311120c442ba8571060e1db40a78a05018230d423780b9092e003416680e0836f1cec39c873d18b60c44186857501fe26cc25c826d0c7200e42cb872f0d422134405876f03020e3c06280f30292211c4248805108a21843f185770ae20c3c183831d0f5e16a41918c0f0762054c05a8a0511b206dc01a804d16be2a6c99c80a6876300cc206873b0e72222439783110ae215ac18380490eda053c50285210ac60ec41bb850518a6134c26c8d268b531cec39c88890e5e18e401c859706220c342ba80ff13661cf462d838f018a03c42b88307186a0cb4060887514090e3e0a48039071e0d94289c8e710950e3e0a4873b0e720c44186857501fe26cc2bb83710f5e0e3a26ac73d0e72162c33f438f8aea15ac24f873d0e720e3c18584098c5619fa185c73b0e720c34180830a82931cf401c873f0b5101b6252840880731cec39c873d18b6222401983110aea15c418683070072053c0a9803d00da03fc4d9814917e2166467a8c8501d61f2468741498e761ce439e8c5b06220c342ba80ff136612e4136806d060e) (ReplayFast.packedGroup 6 0x1460b7857f0afa1cfc39d873900a201f401d8043195619f42f78db50b86074c045467d808605bc2bf857d0e761ce40e48db70b92022e43b80431b6e01046928571060e0c4401d815102de1ce42b58301053a14246de826901161d3a134cd251b7a0a3c2b8856b0a121d2413445a995fa1ae458142698e7200cc24385fd175101f6028816f0afe15f439f873b0e720c442bb8571061e0c1c18081f919a6332c01f8045016232440a8807d0bde33440e982690cfa1b641c682d10b522b3233eccc10e720c1c1808cd9053a0a3c54e8ac10bfe2ae2134c73f0e7209a455285ff0bf62b5203ec307007e32442be873f0e760c3c0f185ed0776006c663405182de15fc2be873f0e761ce42bb857106ee173c33e85ef0d0e00ec02083d100fa1b6c36c8283099e014402e83810fbe1ffc3c981c5038e0bd42ff85fb17e90bd665a81d31ba901462b88307062205442be873f0e7617bc0b7835f00a207a496f859507b632a41d58da680a315f439f873b0bde0d7c1bb816f05ea1e143a692df154a17e4659805113991d3639f85ff0bf62c4c4f685e10e991e162be873f0e7617bc2bb8311061e02d409f42f58b9e1cfc0e287930ffe1f7c1c182f50bf217fc551435f996a0eac6ea42f58e7200cc47882f5154d01f62b88307062200ec02081510afa1cfc39d85ef0aee0ddc1e8816f0ad60c0414e85090f0a01743da876706be0ac42ff807d01161e5a1afc57d0e7e1cec2f7857706ee15c41e8805d06be19323dac05d0e7e30045cb8bf30bf21d8a3c2c3770ae215ac28483070622054439f87390ea61e1414784e117422ee44ed8bbf157a17e40288cb48f334b9c0e3479786ee15c4183831102a204fc2bb83d10e7615ac180829d0a121e5c3cc87b50f921ae43638b9c8f931cfc39d8c0113ca300c3ad88be8f6b2adc3638aca8f330ddc2b8856b0a1215dc1e88cbb1a62376c91c81d3156e0424508479786ee15c42b58509060e0c440a8857707a21cfc39d875302161e1414784e11772276c5de875b116d1e161038d2a8217173c0854761957a1aec56f475399760eac6ed46878afa1cec33e857f0e720c1c1808753007a4a840b7867d06ee0c043a9803d198215c42b583070d0d1d4e1bb87528cfb15fc2be873b0e720c1c180867d007a4a8433e803b007a33041bb816f0ae215ac18383010d0f0a742848cd90d0e0a3c2708ba08cfb07240b785cf0afe15f439f873b0e720c3c18381e30bda0e7c33e87610db61b6414184cf25ce07123b0c1c902de173c3b0857100820c1c180829d0622054439f873b0afa0c3c0f185ed073e07240b785cf0efe1f7c3ff8793038a1e1400b8c9b051e32ea3c2ccdd051e34023bfc3770ae215ac28485cf07020dfc3b382b185621dbe2ff85fd00650ac639f84870bf22bfc4e686c705611d9e69684e11bc11d8e696828f1bc119f60b785cf19a61d8c33e837e8ec705bc2e792628ec307a408547538aee15c42be873f0e7617bc1e8856b1922332c668859507560ffc6698cc907b616e23a7c2d90e93164c350c70d1b751a1e669867d87b61654664464d997615f439f873b0aee15c42f783d11bb60eac2dc443f8e7e1ce45238a410bf628621afc6b917ed05be2be873f0e7605bc1af8d690bda0eec1cf8d631ad6171c21f8cc307c60b9a325c57f0afa1cec39c86db025a1b6221fc73f0e7615f41af8d690bda05bc1dd8d631ad6171c21f830f060e0e7c650857f0e7215dc2b5830d0602010468e85950b2635841fc8d6f07b60dfc3ee88270ee6192c10286d90506133c95d8ce28c9734746b187390ae215ac6b8850909c21c3460e46238b96499a310cc031802177456544d98af6492c19b435f861e10fc18385d903c605bc2bf857d0e761ce41888571060235ac1af8043008a07e40a8862109b20e3436c86231ae21c342c98d6e89b3330c18783110aee02c418385d903c61cfc16885951ac20f9c2dc8aa50bf613645894621808616042bb856b0712100419f832886bf35ac18783070bb2078c65085810aee15c42b58d6307a20eac194835f0b720cfc1fc45b980ba1cfc39d8bf50b5317e456385dd17ed10fe0b785770ad60c3c180803f0076358c6618d6b07fe07e41f1843f1ad21484305858f1acd1486166873f0e762c6c5208c2100e2230c02a805317ea13662f08ad4887f15f439f873b079617b20b7c16f0076330c01f8d630b1e359c6af873f0e7215dc2ba856b061e0c046b583ff03f20f8c2ca8d6106de0d44216cb0717aa17ec5e8416f8b1e357c2be873f0e7615dc2b8830f060e32840b78d63079e0e9c2f68d6903c616546b38d5f0e7e1cec2bb85751ac20dbc1a88bcf158617745e6435f9ad60f6c216416f8b1e0c442bb830f008601140588cc306be05bc6b583e7085b16546b043b38d1a35b21afc571060e0c440228151061e15dc02180b10afe15f439f873b0e720e241c985ed0db2078c6b882d10aee15ac6b584010e1a16446b7416f99860c440188d671abe15dc2ba830f060207e42ca8d6106de0d440b788ba868319342c4432b8b8e18141bf926910510c2e2a7872c836f155424e415395ea49cc592414f883e149c2bc40fb8e6e188205fc1ff0c3d02b60c38152814f249c42e409f897a154c20c857880db0c7c20583b2807308c411a8fb4806f00fc1cb4035806e00e418683070e721cec2ba80350ae2))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c1c4837d1bb11d262b58575094a1cfc39c8de11bce36bc12f8d1909121c8e60c85fb1825054e0a987230cc6198457947238e721cf40a9815b0cca2c9a363c48918311b0e011816901391b0642988228d7b1ffc1cf87df06fd1a861ea83828c9b15fc2be873f0e7a1cec39c85770aea0c3c1808cd904c6334c66b81f90e1a00cc326876f184a163c2ca8ccf071e182c2cc865519a22f5439185ec8c9b16042bf857d0e722c841ed93091991192e2cc8a8a8b53011c2c0857f0aea15ac05d8451027205a425245419bc6371c3d78d9c895730e435d8c3a890f20642bd443f8cce1b3a1c9cc551526167c5f4438d8aee15d41b943898afa1cfc39d85ed0bde0e7c0e4926a86fb173c39f873b0af6205c40987ff107e1f7c3c7837f038a17842ef8bc285631cec0ad8b650d722daa13cc4811af1056636386c1006904160ac8dca811715c42b5830706020a74284808b020a35c46b18d1d09c216546b58d630e761ce42bb856b1ac20fe41ed8269825a307435d8c1a820b15c42b58509060e0c0414e873b020a36f4692828f0b1e36cc13485a9009509a66db81990b261a843de41058afa1cfc39d85cf04d204142f685ef073e07240e187930ffe1f7c1bf83810ece13841ed85951a4504162ca82690b9e15ac2bb83f9020a4912135cdd507b6369a082c763051e34ac69183db020a163c13542698b9e15f439f873b04d2376c2f685ef073e07240e187930ffe1f7c1bf859504bd09a62ca8de10aee15ac1fc825f020a182c2c78dd2820b173c39f873b0c0a0cac61088230bc2214c3c681c281fb03f42f740cf873e0e02045c57d011635c46b18d1d09c235ac3b7837d0fb620fc4098d6b04f2358a045c1e9060e0c0414e857d0e7e1cec06785cf011617b42f7839f0956498c3bf40cf8ae215ac2848dbd1a4a36dc14782b0811715c42b58509060e0c0414e80cf0116041413482b18ede01f409642698e7e1cec6ea8767157a2ee42ee8bbc82df1604194412d8e761ce45d08ba90d722e9a082c73f0ec606fc1478d2b0b1e165403e826b1a460f6c56a40cf8b9e0724048927c81170c1c180829d0e7e37846ed858f0b2a01f46e9825f0c1602445d140518b9e0b9a026c3a51a41011e2bf857d0e7e1cec39c83110aee15c42b5830f060e0c040b7805100de07e402386db0db2192c067804d007e0e4c1c680b102a217b40f182d1025a1cfc39d857d0e7215fc02386d9009a0e342f6803f0db60a0c0b78dd505ea015e2e1927c809b011c39c857f0afa1cec36d8283061e0144037830103f2022c0b7873f0e7a098c6db81ef0b92163c2ca81c71b6636843c683e710a62c6c58e87cd0b320cda023c30f00a201bc18081f9011605bc2be873f0e7615dc2b88047007a011465582631b6e07bc02685ef07a236d436181d301a101360b7808b008e01146db85c900a207bc07e404b8e7200d459786c11609011e028806f02de15f439f873b0aee15ac02b85ef008e012c2ca8400809715c41838311007e0544037830f0aee02c4180829d006207e439f873b009a0e3408281ef0562121c06888ab13962be43cb804b197504162b8830706220544696876305ea270c5078105157901362b8830706220544037830f0aee02c4180829d006207e439f873b05a20134096c1ef01a204b458d8b1f11561d6c4e5412d8bf222b40398a1a81a32a8c2fc8aa0809b15c4183831102a21d8c65a82f5156e270c02688a4808f15f439f873b00ae17bc1838301053a0c3c028806f03f2022c0b78d2504c636dc6de80471b6a07bc134828f154a016457b405780a201bc2be873f0e760c3c183805704c600fc1c480d080af04b41838301053a0c44028806f00620c3c0fc816f0e7615c402b803f02a2193424386bd056210fc58f8b190a822be235ec73b1bc21d8c2d442b1890e1cfc15885f91651193609681c9060e0c0414e805102de07bc6f087630d7a49f202bc30706020a74187805100de07e4045816f1b6e011c02b8268825b15f439f873b0ae215ac18783070a120e3401f80d18bda078a045c05100de05bc2be873f0e761ce4187830106ee022c0fc874d007a192c068812d0bde1d2409f82f503de19345908b1f0d722c6209fc7390f0a2b5a096c74d007a05bc2e7857d0e7e1cec187830703c617b41cf874905cd0346028806f061e0c442bb874d007a02c4325830106ee07e4045816f0afa1cfc39d830701a204b43a785ef027e1d243c282f50c9a1e5c0f78af88f2f06fc35d8b1e8f0b15dc1bb857107a21cfc5638ad5154217ec1af47498e9201423a7c74d099e00f40b785cf0afa1cfc39d830f060e4a640f1474d80a2022c0b785cf0afe15f439f873b0e7219f436d86d90506133c3a483830fbe1ffc3c981c5038e07240f785ef1baa16549648da88e930f8c1ee85951b5119f6187806f060207e41bb85710ad60c1c14e85090cfa1d2457c8ba103de1d9a3a4c3770ae215ac284831100de00c41f18767145e01dc57e467d86ee15c42b58509062201bc018873b0e721d8c0f783e3087e2c8458f8b190a831aec2a0405180a219f4021807d8aee15ac03e4687851e49f233ec051011605bc2bf857d0e7e1cec39c83110aee15c418783070602332c01f804507120e4c0588c9102a233042f686d903c6334466c829d05a2074c14787610d722afa045c5770ad60ddc03ec59507f1) (ReplayFast.packedGroup 6 0xf8c1f38da090bb12046e4464b9b5212046e142798e7a09e4969864a909f0f746db484b8b8e496a424c27917ba166c53b4847908e21ac693484789be136c69248458e7a1ce40198c510b362a42418c5710ad6142405d850285630ac40ac88309067137c5df48318e76056c15886bb170120be39f873b0066312c35d8bb8905b16f49484823899e10d240cc5c50dce4b0c36692eb1025204600c8cb4885b1cfc39c842c901f1cec39c8c1718321ae460848058e761ce45f08bd90d722f7a255c73b0e7212ac0ac8bb70d722ed23fdc83f10491f6e38684df0f3d1f5e2e2870d0f3d1f3638686ce8f93172c270838289571cec39c84ab175d1e7e367879da47e21523bfc4df0d8d03c639f873d01e11d36011879e8e4711d43da86828b53309458e85fb183d0e4e39f87390e462c5a025c59300950cce5b98663182909e639f8278854711bc32a407d83d24912025c5950e7215fc2be873b00961b6426786db0506011c2c0830706020a5c280812b09fe0a8c2ba856b093a15dc1fc873d0e72335c6698cc9198a332c66683db0902305460c8663253d012e03e804b06650df639f873d0e760e4a199c5931ad635c42be873f0e760c3c1838d6f0e1a00cc2c78d670c161f346b4427995124b4c5ed41f38d9e4bb421a41a38b36167458540f1966229842cf8b08809716541838301053207cc03e8739061a164c2d4804b034609741be8cd319ae33143e4870d05162c12025c07d03e60c1c18082990b52164c2c785750ad61dfc3eb804b004a0ccc24e879f0e9a03c40cc87db0e1a1ef43ce828b04f235d23edc5750ad6127439f873d1b5a36146e38d170516120c5d98a6b0b362ec2078c5750ad612740a980f11b5a371c68b848315f5012e187830103f2012c66b47d780fa07cc1838301053216a43bf85930b1e1cfc2ba856b0f920094199849d0f3e1d343eb870d0bf636b46c28dc71a2e0a2c2418bb08faf164c2be873f0e760c3c18380330c1624643e6c5ed0bde1f2e1e081dc8e9b1d346e847c98aee15ac2008cc505161e3a3bfc5930aea15ac669874f004a0ccc24e879e8b53164c186830119b237846c385a906fa09722d4c593066615d42b5849d004a163c6e9879f0efe16a23cfc0b702d203a23cec73d0e7200cc622859b151916a66f38daf0e7e15d42b584a51a3212241278b7a81e315f439f873b02b20a2c07886bb16662cb42fc860b163e35f41c285ec81e315f439f873d0e761ce42bb857500662ce430585990b5235f2025c5750ad61c340a980f100951dfe2be873f0e761fea2d4c7c916190cce27e85a8849b02dc92941f38fb6173404892450b261f6c04885cd0b2a1dfc1838301053a01f40f98333049a1f2c0ce87bd0e1a4a046c243338b2e15f439f873d0e761ce42bb85751b5a1c340198bc90c1616643eb8da6849b1e3c3b785970afa1cfc39d85770aea15c42b5824d0e1a17ec5e186b91772141c646838508562e3c2f6836f1bb20c743738540849b165c2be873d0e7215dc2ba80331792182c2cc8b950af60dbc40892a310a637643e68665066507ce3ed80910b9a36043da8d810b2a36a42c98ddf18ca02443ed85cd0efe165c1838301053a15dc2ba88050e221f8c0ff81f30f3e1e743e38833106e1f041b981ff0e221cf439d872f101e093433182f7178e2e443778355017d203e5b4859916c11d3e6ef85750ad612943a748058b2e1cf439c8033179216641c68b948fb71dfc03e87db1bc11fee3058ddb0bda0eec1e08d9f003632ea3f4c011191d1f6e2ca85c90b26379c1838301053a02446c387db0fc617ec92247e38e7e1cf45e0866325011f6e2cb857d0e7e1cf439d87390aee15d40198bc90c1616646ed87d7972a1f263e485ec8f971cfc0ad85fb16cd1f261dd836e8f1f1dbc39f8739174617ec5d4477f860e0c0414e877f0b1e16542c980251ba634a414785cd1af61e3c3dac24925011e563ca86cf0f72216a3c7c7390e7a37446e6870d1792011c2c085750ad6056c3a68665176e4b4424e47858e7e1cf439c8af9160a2c0457f8af10cc617e46ef477f8b1e333a363c8150869022e2e6924480fb15fc2be873f0e7a1cec39c85770aea022c6b88d631ad6163c2ca859300fa359c6b08d6f07b61c340198c250c1616643468d6917aa35b42f6836f064619521bec0230efd022e04580470afa1cfc39d837d199636f46db85cd0b1e16542c9807d1b6636ec38680330c1636d42f781c90d8e15ec409883f0f1e07041458d768d8f36ec6d087390aea15ac0f4876f0d86342c25286c686fb164c1be475b95fe1aec59947498b9e1cec39c8b21163e1aec35c92dc8c9b35ec1458af887132a0c542859914e50df6045864d0b1e165403e802507120df43a481a303321d6a303c70d0c0d1d6e39c85750ad60c1c18082990efe12943ad874d0e9e1c343de828b1aea341c1ed86c68eb7097c3ad8d868eff02dc023858100191d6e6d785750ad6129468c8489049e2dca3a4c07d0b2a011c2ba856b061a0c0436184a504ba054e39e873902a50df62ca837d1bcd1d0e39f873d163a2c6c2cc8b068713165402385750ad607a436184a50e920e2439e8739060e0c0414c87430e9e1dbc386815b184a199460c474f9b52344c6c084890516093c5b1474d9b9a343c6bd870d122d0e262ca804703d21b0c3a4837da5360c1c18082991b0a)) (q (ReplayFast.packedGroup 6 0x19b241fc6170396179a41dc6c3049607a414181c690730f541bf4827a56210c2410c81510151f663ec837e849b010412647ff86fe1eee1a787b7873e061a3d6c3170ffd0b5626e82890706098611382398f521f820d8c2d504c20a9411c82910d1a4bf43dd81b103fe168a11cc2a505221edc3d6801d04711a8626786a09017137421a47ff80561db23dcc3dd0675138e33784350e16133c37142d385a6138a3a5c5c724a91cd6399874a814b05fc05242af8d6a23ea0a0c141055d14660228876817f1cdc05f406d8a3201b2398c73d267d1a7e39a869e828f05fc0a3414582fe051238fc7310e3d1c8639887208e371cc438d471d8e621c7234ec7350d3902be0c180ae8157060c055461d8e6e187230dc7370c3503d60c080f481e7060407946f98e661be237dc7330df5187e39b861e8f07202c3c147a98f721ea23bac7ff0ee91ff643087fc903b209c41d4773904e1dca40dc83f1041205e429881c901b214441c480790a2206a2bdc8170af5158e40685629007201c2b148019006158a3e1c8010ac50bde3e182f68f831f0417b4943862a493a0b1c17d02c505960be816482cf05f40b348df8b8a237a3acc5d50eb10c2e39c830a806f0c6401b4149830605220b9c02b02e52446018891092830c5450b493f8e764c5213bc27714550ca63b78b12816b062c05a40b3831602ca0c3c315065102c60c580b082a3061c0a8439986320e620bdc18502f505de0c281768c531cfc31446278e7e189a196c3150659113618d844c88970c6c225444986361122228c5cf07010c9618a832486970c5c1a54347862e0d1a1a4c3170691113e18d844e873b0c6c228439586320e520c4c319073903fe0c480fe81f3062407c439786320e5a1cdc31907351c2639d87088d671cf4359472d8e721cb2358c73d0d611abe39e86ae8d5b1cf4356493b817248da0bac18502e905e60c281788e571ce439547298e721ca2383c73b0e0d1c1639d8704908700c4421492b844e1e940e249178dca1b823e2c2f70ac64dcc3e24913a1ca243e00e8fb6920f00747dd4905a1ce240e00e8fb8920313741c148fd869e0cda3ddc7bb05ed1f1e17b87c70f89215611381c70f4b4c2c3d24813804e028a3f8d0192102092e05b8169049510fe2bd9281102e204c3ff883f0fe2215421f843491bf17242de918a8d87010436148258902237a201c57b245a20921fec4030ad20ff247dc5710ad60c1c1808509053604b247bc5c70b7a36d2303c5c50c0d23d62b585770802377c66981a30621054e188876f02a521b631785888f3721b43cd48f38492089a478cdbb090236c246fc4db25992366241924c866718d42c4431186221cf439c833290b31cf439c8033184a16645ea47df8d9e21643ef48d799ae122465f42698b8a172c6db404f8e761ce4027412d825a056413448c180661cfc39d88c091a71b9c6e742698e761ce413448c197461aec61048bd9b5236b46d28daf116a221638680328f0b16fc2e28dd48eb31cec39c85010c621b623a7d2490f410a9e3208c4284f308c40c9419f8ffe1d62025c4890675011e26f8434806316540188279008e16040cf82a7009506769288d6a833335bc6ef81ef1179012e183830111820a642b58577009601bc2008031033a06640cf859304f2011c2c080910f0a1e3c6b58de125a21d3a43acd611ace0d446af47e3943a01cc457464d948e01c4463438d948601c446243118e7a1ce4188927102b50c46330866716e900c6025806f0aee15ac18783070602163c2ca840103f2230414c8031071a03c46b388850c9a374a018c58f0096234c2ca856b0aee012c037840104f2011c2c0857d006221dc1c681a3071100c6183830111820a642ca856b0aee012c03784010b261cf4188803101221e3c3de8d6b1bc2377c6c085cd0fc621d403b8a310b36282a469cd6703de3732460c2790afe15f445fc73b0e720c1c18086db0db213fc14b48bd9b76379c3a48d6e916f1cf439d8bed0d722f8a45acda90c16369a1c6c5950b1e0e32452c59b14f9228e346866c87131cfc1c488a30b3e166c5e848a38e7e1cf460f859d17a5222623a82490d0521de27e839c90af1cec39c84fb0db121064138840909f209c42b42798b2a012c03785750ad60c3c180858f0b2612740fc8279109e21ec32581ef10ee0f9c6d68153033a0e3407848778096164c13c864b10f607bc2c7884f061e0c0403781f90ad615dc200857506e61d0a13cc30f0602012c03781f90aea15ac2c9849d0aee100402385810afe15f439d87391112068c1ce84cf10ee1b6c13c819d11461dbc1f381531b59228e39e87391bbe370c6b58de11b020a2c94f8bb70cc62eca13cc56b0aee012c03784010aea164c24e830f060207e4444858f04f2221243bc04b0ad615dc03784010aea164c24e830f060207e44448877034509e61b982789113164c2c7873f0e7a1ce46098c19182a0e4c6ef8dcd0cc6166c5b9819d150122166d283e71b990cce1998c188c97192c6ef40f18e7a03c21c4c73f0e7a0e2243dc8491add21de2bf857d0e761ce4183830105320a5c28086d890eb29a42cd8ba490bb36bc42e8de6909f36946e884811b7d068e42f884f1b5103c607881a314c6166452f486b8e7e1cec58d85dd163d21266b284811ac109e639e8279109121a619d92490f19218e373803490bf) (q (ReplayFast.packedGroup 6 0x48a4793901900f238ea23ec31521fe421c76583db00961db480f4479890211e4242847d12ee43fc69d8d3d036a48f43f89243258e07bc1bf83811e4e0f5426784dd107642024a4c949005a165436180fb247a4b1c1bf83d506920d3c50092e5102e182c4ed89450b4928067c980111c8125264a489be907300b42ca868d1071273691e92e524864b1c40d883d038607140f48283035a0924337870b0bfe17ec5008382929300b42ca847501460f544a482e6930b08a432e4949805a165423a834b069e028c1ea86c301f625242ef923d25ca1fec40b86050c0206fc3338661250216848744949805a165423a834b069e028c1ea8485129125561c19301086525260168595247a4b9492192c7102e070c0e2838303d207bc14184cf09ba06a44e68937835e27d2490d1251a9e35440da46c381f60a921aec58f005a0d944ef834908ea24da148d2e50af648f441e92692486206c1c081c3038a17a426781e905061b940d689210db9074641186dc81f7073c07d92e50af648f4924883d24d24ac4921881b038607140f481ef050627041d58949074a07441ae828308ea120424282910d860a248cb41d1839e15ec934923d1036490c0e189c1074a25240e2828325624b9441e8817249207441aec35d003a48a47e1435d83d2165401681ad0492280a0e8c1cf038627041d281e925de074423a848108f225546c4835d23a125562ca802d069606a41a781af13ea00744aa4949839e15ec934923d1036490c0e189c1073e4ac44a4898508ea12044ef8a0b803a28160098e109293073c2bd9269256248f440d9243038627041cf89850026073c9728817107a15ec93492b1247a206c92181c3038a0a0c4a4831d03a2120423c92ef18fa0d74737494983d2165401681a9035a06bc124894908ea280e33784350e1617ec500c4cf0dba1b942f2494986960d3c4a489f58c16169207dc0fb004227b60098e66938f06e40d449638042064a30ac4590861101e2c781ab01ca06ec07f42cf89ba258a148c58f005a028c1ea838309ba004c7128df10f5a38c20c9c01d1f8503ee0c9858f0b2e073c35a89c70c2a2564972857b247a1eac41e92692486206c3c3838106fe070c0e285e70bd2133c0f482cf050607fc20386e5055603ec36e882b0e164bf433781a70521266612789988c2b073c23a8481090a277c82f8029247a490c30a81c4938f064c1cf83ab13da271a4f7c8270f2527b61cf831508ea120424289df1e06417c014832d0eda114c85e89eb89ba4aaa4f2c0131cb1277e01681ca8fe315ec91e926924860dfc1c081c707c6133c26e82830fe23c9a4edc60b25ca15ec91e86c124d2490c40d86030702071c2f1870b099e0a0c37286dc836b4b9491e88170d82490c40d81b493b31d1c0e149d586c20d224e7c58d06ca0d2236fc5e30c061b9438586dd8dbe160c36e49cda10e407c1258f2c93970d941a483d50f6e0dfa4d2c879245101e61f181ef25ca1d5401780788a3f07bc0e144c1882e061a0e8c4d307be0e0a0e5c58d134906d6305835d0982072c0e883a9036913060f687190c050d7630581c5038617942f382cf03d6147c15581b587421f144018695098216842d181b506b9271e4c5897e93870f6c19a49c186fe17f42f349bf8af64ac44c449b3802a38224d8c78305ed1b0e8568f49209e092c35086c2935b004c6fe49a586ca0d2a271c87909c62686089845312fd267e43c8338933b0e94173493787aa24dc2bd499b8226061c25d852d0af124de93492b106fe0e7c49b8324933308c4111499788a6044a4cac34f126e044a48bc1d30756245c267838093270d4419c4917838a17a41418916932310cc4c6c39f1317114c1964989873e261649b832c93070d3c2d249818d1a191a4bfc8270af525f60c3832d069e256e2298339259610c249bc45308610a56149829491f70f54173480b8466088a29bc1e9126d0a5614a8312859314dc16480ac8f730f24196419383260094016802925ca492440580131e62440c4bb87b8901738047158e710feb0f7402541938326256a271c34f0671064e0c982a59f2e004472241b1845219620c9c7ab0f0e48f440d92430af64ac493492e5107a205c35a81cf25de07140e1828303d20b3c15288fb10161fd42be857f09c609240d281af0326087c6bf81b08feb06b4124866f0cda1a343498021003a10c43fa843491f71204242905f0c2b46b400c828900423c0c85e88fb23a90a962ca81ad035209240d781930042007415286150cde19b421884350d1a1a4c3fac4d309a2117c39093570fe9185623a847908fa0d2c051834f07aa169c2d283830d2a185c30a84d119f21f124adc95b224525ee7118015202d25de2408485203120e63368249035606bc2d385a3069e177c41c834892eb438400f8f8892e743cc00f8f8c92431c2c4904971849206b20d3c249043e069c4b6c1af032525ae405838312cf11d41ea80a292cb13741a4834b07aa11d44b1c3832602202a4b0c04102d21b0c4afc09703ea02d24adc01d1fed256626e880b12af4c042284955874a3f224a9c4590466246a4a7c1e90385253626e880b05121fb494f92430492071c0f481ac92970d3c1ea83488dff18b437f86e0929300740098e16928f0a244954945835e07a40d448fb816e21de01e83150019218618a874090a71a34428d2e5107a) (ReplayFast.packedGroup 6 0x1802336c1ef0c0300b40128f2688f327643f041b591e606b20c9c479145248f496381b50286064c1bf83db12e5064e51484790af61f4c91e92c7036a064c0a183a50c022a4c879447994524a4493f923d0ff64b1c92181b50326050c23c81c303a619b4349c37f0bbe1812336c3db07c619b223cca29252249fc91e881b258e06d40c9814303de11e41bf89c107b6074c336cf271d8e250c05d80b9150d11e6514929124fe15ec3e981b50326050c1cf8479017602e454383db00961b0c52a4479875628a40f7857b0fa648f496381b50326050c23c894315263b1a23cca931e4d06d623c81b50b2a064c0a18a29247a4b9492192c710361fec41e81c7050619b41bf845107aa133c0b980a30dbe11d42fc866f12f6093c4ba466da47a490c0e181d30ff60c6c1d285df0c0218141f18a8488f316540f481ad049228a491e92e5258e20f423c81b502860e9412a4601817602e454141b5828628a491e92c7036a18041bf89db07aa273c5004601945248f492181b503864b9441e88170ff64b1c18e8595065e064c0a1839f0bbe18141ea83df139e0d24051834f08ea28042d088390d261b0c49041b594524b9441e923d258e16540f481ad049206d423cc37f07aa17fc05184750cdd06d632f81930b2a28a491e92c703d206a40d6866d035e07bc97288170ff60c741978635028617641d581b50b2e182c4fa85a3069e12dc346834907aa0e0c30084cf0e2e113c2338920836b18d40da83650396273c52c843708f119b613880b913962a2223cc5950c6a113c23e846108ce0cf453b81b5037211e20dacf2d12863b2a0c9c143145201e40c990fd07b6267487b81a5a47a15ec96387fe8327050c03c8a5f14524b9440b923d0ff64b1c0a180790b2a0cbc6a18d45063a064c4e591190c16276c30283d507be0d240da834f0d2616820c9c31d14524b9441e8817247a4b1c0a180790b2a0cbc6a18d4503d206a40d681af0492064c23a866d0cde17fc38b837f1396446434981b48327072c1a59119069e27d20a1ca2900f2073c91e857b24864b1c3e981c303de050c0018193005a2a4c0128dff00223c620c9c02d004a00a47a68a951e3d050e514923d258e073c40d9243038627041d281c50af61f4c4ab8a8b0d42050c05d80b903260f6c025900d051241020a1ca2912ae2a2c350923d258e073c40d9243038627041d281e9038a0a0c32f89cd0afa18d40c983db0706133c23e86e30aaa1cb417d82fd05d6050c0d249cda47a4b1c0e7881b2486070c4e083a5038a273423a801308fa13fc4f546a1a47a4b1c0e7881b2486070c4e083a5038a1a8405d801d14e92a2e5148a8b151a282a54ac3db00952a4e1ed8383099e11f423a92289517255c514923d258e073c92181c303d2197c35080b90b2a06a40d689cb04e22a2612e82fd03791a8691e92c7039e16544e684750d42028a4abca29247a4b1c0e7881b2486070c4e083a5038a15ec3e9807915162a244ab91cf07b6012c82880b71525255e514923d258e073c40d9243038627041d28079151207a497288170b2a27340d48475035e004c1a5834f12ae27d48f14a89945201e45448a8d152300747eb4a8b945248f496381cf1036490c0e189c1074a0eac0f781c5050615ec3e9807915163d2c77b803b1522473c1ed804b07064144267824b1527466c14490ae95230c5c0064a8b945248f496381cf1036490c0e189c1075607bc03c8a8915162a3691e92c707b615ec3ffc7d30ffd2a2e7a689431dfd2a26514923d039e490c0e181e925ca205c03c8595139a06a423a81af0026072c1a5834f13ea39fa543d0192102438c127925c950b3b149278f24950741fc80b8a4321c12a060f481c694ff29fc00a80111f1529fe71c801f1c1129f631a844f089a122c4d94a7b8dc21b6c175830a857b1b8c36c82bd0e1129de13a86ae94eb3ecc1448f7494e7285c88e4a5f94be43da3fac025005a00a479590fd0fea4072538c02123c929ae1ee87fe94d30084533c01d1f8d2996124866a94c70e7c1924a61838a1e963d282248fff1ffc19b4a5f802a38fa52cc44f064a133c1cf845094ab3d548129007202a0a249424a51849e4a02523c4750671290e12792a4945328a41524a3788ce044a350c6a108f928d6232832c9463391c0088f98945f11943dc49eb93d638c2514c013145128ae13f86ae9453007470d4a1d873e0cb250bc0131d01283600e8f6694070d3c0c349eb8512395a4dfc01d1be926ce27484f30af1255e1b28e6492930d940c349178dc21c2417c872c9077207c3d546c388ce0cb223ec635073903ee00a8df680f301e400f80fb1365101e4ab843480f301e407d82559f16004471c416b816e101c12a80ff01c205a40b583fe80f311f4361807906bb0f6c173407981f601e41ae87f19f1a004471d447d937e0eac1cf80fb00f20d7418a848112ee3b1c014876d065a420422989ea88f316c4148c41b0c4d01e6361831d01f6252423c8079052215fc2be80fb063a1b0c4a484790fe2256418a923d0af6490c963881b0fa60dfc1c0891707aa0f6c1f184cf08fa3b1c8408f270c16276c3af803d0bc607a404e86e502461b82148c0fb063a1b0c4a484790fe22564148923d0af64b940e992c70fa620f423e837f13b617fc0f489710cdd1fc607d831d0d86252423c89be80f315ec3e980250052)))) (q (q (ReplayFast.packedGroup 6 0x13541ff8cd30d7e00b454181a9014611d43b180c502e6035c06f8dc31b02028403b88ab112a22c4457888d115a22cc1eb83e105ba12e4079861b0b2e1942079c82b106a4d5c40487210a2a1aec94f40778bb21cec39f85830bda17bc2bb83770ad613541ff8cd30d7e03640188a83005a028c3b180c501ae037c0508c650e7a1ce439780f307ae0f8403b888b1132227c44d889d05b609b425c814081e7176439d873f0b0617b42f7857706ee15ac26a83ff19a61afc06c8031150600b40518763018a035c06f80a11b0205cc6e1847506921cf439c88c3112e231444788c703fe09b425c81f10ed220ac079861d001e165c33e8cb483e30b742a49357124e1e6c390816303e21384128414183fe02fc4158835106e4d5c37840a198ca07241cf873f0e7a1cec39c872f0282028403a864d071a0b6c0fe807104da290452284150c3e20ac41b879b0f8e07c4155926a8143319439f873d0e761cbc3b383d707c21f8c039826d0972286c50f82090c3e20d449c880901e6148c05089b700c632d23b3c73f0e7a1cec39c872f16422c6c58f8b1d082a082430f882b106a20dc9ab8a1904da12e42a482dd0de31f1c40486f10e411d8e186830104b919f639f873b0b0617b42bb857507960dd226ac09b07aa1cfc39d85830bda0e7c0288d6a83334b9440b85a681370364013873f0e76160c2f785ed0062028c54187570ad60c0404c809b0082037c0bb40f189b6101a06cc7cb033236dc6b5873f0aee15ac1fc873b0ae20c3c18383011a9a13540d18cd3004a036465a87f703ba073404c85ef008217443b387630a120a7455e40d983321f2c26a81a319a603c447785770ad60fe41e580d9065913560cc80f11a9a23bc3e58db70e7a1cfc01885b30aee15ac1fc873b061e0c1c40881dd079617b4196858301b202cc42f85d109aa19f242fc0310e7a1ce42ba856b033600a434084a511e9204639f873b0bea0f2c408419981e21cfc018873d0b620d3c3e585770ad60fe41878307153206640ee80d110be1d261ed874890bf358469f81cd19511d262e384d887274b6c1bf419995321cf439f803101e216cc2bb856b0f960fe439d830f11de0f2c2f6832d0b06174406c80b3033235846648daf10be07bc3a441998aee15ac1fc80310e7a1ce42ba83db0cfa13540cd80290d0212941c983110332235a26ac315006206b426a875e8cfb15ac183830115160a7409685619ae219f466c44d58aea15c42b5830d060e0c0400380670ca602dc05d825d093e135206cc3cb006215d42b8856b0602009401d8943035a027406c88e702ee1584093847095331f2c438cd4100263202068c73f0e720342216c1c9038503c63e585770ad60fe40788db71b4236cc2bb857519020dcc1ab842c81e321c407848bb873e17d2438c001061e0c340de8031035103c60788ae5004a22ea3eac0bf0faa21c245dca990aee15ac3e583f919a6068c6698dcd1b5215dc2ba830f06e63224059818706ae0f2c45d80a119692b960788a99062a1f2c5748cd3001a068c2bb856b07f20c1c1808ae51bc220c414c812c95d32a642bb857515d20f2c1b9818695d315dc2b587cb07f21fdc04c4ae59ad6173c18a80310e7e1cec39c85d10bda17bc2c4839f039218d43188dc30c9648c420381c51573133c14186dc81e31f2c2bb856b07f215d4078874386e610b2078c5c70f9615dc2b583f9069e2ae41ed80f10e86359c3a480fd1ba503c601880f11ace07bc6678025158f19440d440f18aee15ac3e583f906522ae41ed834f0b8e2a64078835710b217ec5638c8f15a71ae49364ac78e7a1cfc60f831500621cec2ba856b0ba217b42f788610b120f2c31a8631267212745a68c130c7a19846f14ab9869e2a6418a85770ad61f2c1fc80310e7e1cf46d28ab90e8621642fd8c1f158e174443085891b5618c43468dac958f0c1c1808daf0532230255ccd610b8e1cfc39d876f156a16640198b3301fa36bc35d924481fb1cfc39d85d101f92ad63b7873f0e7a1ce459885f916712ace6d98da106a2364254ccaa10aea15dc1b7856b0f960fe454c4aa79b5e367c1a88dd2954717e45884aa19b32007c67d40c38e7e1cec2bb8571061e0c1c06140d1953a03445534a9d8ede1cfc39c8ad50bf62b5a54dc5d3007e0f041cc4a9986a610b2078c0f10ede0e22216c73f0e7210b43b78b090bf22c323e5c3070e7e1cec2e985ef061e1f2c2f64a938ba60e62545c5250a112a26021800c950f15f41b4834b097e16c2542c2110c4d28fe51f810313d12a0e01681ac94eb07e4016820d0355297e176817894b309f407f4a5586c6044a514c60b1076179a500c3e303de1a4a4f5c63509fe02ec2274693a47a490c96387fb0d25257e4af809c93b3083c05a497183d225c24e6c1e9037e25aa4e5c3db06fd2706240833a92f7121421847f59ec6004471346938d26070a0c9c1930fea399a4b9c94307fd25ae3da81ac92af3ef40088e5c924313fc05d847c91e7093c11343b186360ec2093c31b024d20e60bb809c8fff32bc65683128c8b1a3432247f580223f32271c48109c51c5e0e481c48dbf120419c46a188360d2206dc55701b61282336c4dd247a15ec96392b112d5180623a80a28327007c00a8e1a8287087404c40798326000c0a18a2900f248f42bd9243258e1fec3e987f5152619b40e1869307c6) (ReplayFast.packedGroup 6 0x4a6c2fb46b780ee07a439e873b0e721a345f68bef0d6e1aec2438747038e0c3c18683070602357c35fcbd719c51a661838301009e1d6414b46978c6a215a348c15700f519f63e983368ca31e540e3461d84ba06aa06cc4cf09fa1f5c1478d2e80ef03642e9807681e7115421740d981e6174403bc07701b20c5c0f6c0310b1104ae095875e81e703cc0f6861b9b3e005464744518e7e1cec92192c7070611443b7838c8c23490c96381c70ede0e0a079c0f303da2a821c6c251038509a639f873b0eb5081639d882f0bf6081457e4251839222ea0fec027024d05ae206866e81e71ad40f6807701b200c4186830703fa03cc04a8513150635b411f816a81e70c04183830d061e07f46ad8d630d6a0a6403b80d900621cf439d87390ae215ac04089150cfe140c6b2824908ea136c417929f086a1fcc3d48223045208140798657095108162fd838c83fb1ad41838301053209a403b80d90ae215ac0fe8205010224542818650840b09a46c28dbb0516186c34c41fd860e07b403b80d900620c3432f870d0a2607f411f8a8302d71ad401885770aea15c42b5830d06020974016820502e602e424b834b073a14240b58374840b00d435a830706020a6439e87390aee15d42b8856b08da140c102876f025a0ffc1258091108e2efa0fec70d0d6a0c1c180829904d21ce46dc84a90c3907b60fe8611049209440f6867d1ada1a5c6c1467d80ee193639e873b0cf90946180830d0d22197c308825d049207f432680d9062e01dc01885890ba20c1c14c85bb0e7a1cec39c85710ad636dc6b58d81051609445e48bc70d722eec281817307aa17da128c28b1b6e1ce42b8856b0d1a37743d785031b86136c1288661177d07f60fe86108cfb239c32b41fd8d22036418b8077006216242e88d871ae236f46f0865f0b760c34180824904ba07f40f68de50f5e1afc33e41ed8d22197c0f646bf812200b46de830706020a6401885770ae215ac2818dc904960ffc2bd80a308ea1af20fecdbd060e0c0414c80310ae215ac1ea876f07c605cc0fe8cd90a06092c048469181b20c5c03b80310b12174434882868d7b49a4958898906fd19f639f873b0cf91a4606c803101361a4234cc1fd0bed1a463488d6f1b0a1a5e14580d9062e01dc01885890b764a02348c0d9062e01dc01885890ba216ec39e87390ae215ac040867f0a0611d43488d6307be3592348c07701b22454328c2490ca235dc347c28b2501194603b80d9122a00c439c873d0cfe11d412480810e7e1cec3288dc31af20a2c33ec8551256089c3b781c90f4e1af42fa465189b609446c084350fda4b1c1c1876f0e95193606c831700ee00c42c485d1060e0c0414c85bb03421cf439c8db31af6359c6e9864d1ba2020448a867f1b7e092423a84db04a1193606c81a11af6374c1458db31b9a1ce4386861d960a186e3b785f68c2300c454180d88b532ad439f873d0e7216a229dc4db08690f7e26d86c6850f356400e8d0083db036418b8077006216242e885bb034207b41438dbb0a7636f2143c0d9062e01dc01885890ba216ec39f873b050e35c46f3868d090e4a443d58ab50e8e210440382e70cd60e7c2fa81c9038617ec50185a0850f1cfc39d853b18ce35bc24387470bee1dbc55a83df038e1a6434b82870c221aec309c5f9166518463978033006a184c30886e90dd61f122fbc57b24d2121c3a3873f0e760b9c1c1839f02b21c5c2fa453b8d1a1c3426bc66b081b210494841ed80621cbc6308db31ace37446e9870d252200cc01a88410dd21bac335866f0d221a3c23a81ed07aa0f8c0518027199d07b691e87fb0af649a417383830c0e103426b81ed03d61f1226ad28d0445111633c876287c3171c1348dbc80ef01dc06c81a1006200b4563420587c2081459143e18c760f8203bc07707ad0f863208aee87af34e40098c7a871b1aec596407781b200b403b42ab95f207f639f873903fa2c1203bc0770e761cfc2c185ed078214ec2f742058c7a2bb20ffcdc70e1a37220f8c95d012b35c43868d6e80ef036418e873b0e7e160c2f685770ae20f3c2f7806100ee0e7c018856b012a07c41ff80a30cf22a0a0fec5f915fd07c693d83d501ae21c20a0c31d004229fa06bc5c705cd025606c831d0e761cfc2c185ed0aee15c41e785ef00c2016c04a8317001a035c18383010c6e050405b82970409050606c8031061a0c0412e8a82812b0c5c00680310aee15ac18083b1088a02e40bb80a3012a0ffa06bc31d0a2502fe2fb857a80ef1cec39f85830bda01dc9538db680ef0364018807701370924541407786ee03642ec873f0e7a15c42b580770cbe0204318862b1b8637842818d811bba136c06b809b01e60b6c05f86bb01424a7c6248543082a1f5497b40bf85b6197c39f873b1702312c33c8415187202fc2a1882b26ae4bda079c73d0e7200d4628863d0c764acc111409b81b201dc0408dc30c62378426d857106ee15ac281873f0e76160c2f785ed0e72026c3ab88ce8137036439d873f0b0617b42f7837700ee02046e186311bc2136c0798d810b9618ac6ee85710ad6140c1cf873d0d76028411388cb0f4e1afc934809b07aa0dea079c571010215ac31885030e761d5c46640d78e7a1cec39c8b2f16562cb4050c6bb256d01de1bb8c650e7e1cec2c185ef0bda03642ec80310e7a1ce439785770ad6)) (q (ReplayFast.packedGroup 6 0x1a02078c04f0f9636f42e6828b00ee07a439f873d0e761ce43da868308ea17bc0e481c10f261e44958927f08620894320863f178d028603f84510a1e16ac027807703d2186c10f80a101e206542cd40f18492144c6b840a18b56013c0f680310e7e1cf439d87390d021a0c31984750bde17b40e4839f0216166c13b80a11b8a03c46b640a18142033c6b240a18e7a1cec26d80a1177618f45de421f8c3601fc228850f0b56013c0f680310e7e1cf439d8739095219ac34086330bde0724085828b02b20ac46b2821f014209dc2cd40a18e7a1cec39c8b5316aa02845ab410b80ee07a40858d708cd701dc0ca850f00fe11442d5804f0c36166c143461b80fe114428785ab009e1f2c01885710ad617de281831b0c6616222d5c7cb00ee07a4018873d0e761ce4183830105060a6414b86310db219fc34084cf09fe11d4124929f1b623594289c5cf10a9143e18383010a1e0a643e5830f061a0c1c1808d770b56356a287c45100fe1f2c187830d060e0c040278d871aee033c6ad445180fe07b43e5807700621cf439c85710ad60c3c18383010b76160c2e8868103f20924012819505320e242cd8503024e143a1c4c30f061a0c1c1808d871bca121c3d482230462355a0f6c5970f9601dc018873d0e761ce42bb85750ad60c1c180862b108619fc32a845303da17440ca8299081e166c6de8d87123a372404087af06de0fe412f8388881f15c42b584370a0507b639e873b0c56195422988430f9601dc0f480310e7e15c42b581ed0bda0e7c216819508a2133c281804f0506103c48e8d770b9e1e62207c7cb081e36c2228c73d0e7618ac32a845300621ce418383010db20a642cd8dc9123a361a216c73d0e7618ac32a84530062359448e8d5c80ff1cf439d8739085a144c03f85d10b56114431686db0db2195432b8283099e114c11492b51ab91146216851300fe16ac6b7845108f3171c6b544518ba201dc39f873b0e720c3c18085ed073e114418a8d5d090e499c3d484cf09ba1b7468e81f9050609344798d0488a335b46af8455064f0c9c19043e18b9e11e21c6c07703d21cfc39d85cf090e0b9c3a3838c80ff144c03f8de70ae21f2c215856b0a0610b403b81e9061e0c046f083e10bee37943468d7103f2121c972923d0e8e205c41e8451038e169c26e8283035e34c435b824b0492346424288a28bef01fc6b8807f0a2610b403b830f060207e401287cb1bc20f842b8842b0ad6140c0f480310e7e1cec2ba8487247a1eac3a3845124c2071c0e184dd0506072469885f50dd2092c1cf8d9f09420b9c35f834b04bd144e03f85131b9217dc6f287af0c3517de03f85131bce10b403b81e90e7e1cec3468d710b9e48f49729243102e20f40e185a70b4207240d785f5073e0b9c6f086b70bf22992289c42d0a2635942d5c07703d2173c07e440f8ba201dc0f4873f0e761ce4316840f0bda1b640e4839f099e4ba46b245138ba218d445f41ed863607b2216c42d0f9617dc6c8442d8f9601fc6de873b0ba21cfc2f683cb1956003c640407f8a2601fc2d5842d050617349188a8100ed10b63e5842d019e36ec34686f10cd511e623c837e885b17343e5807703d2121c06787471b7210b435fc73f0e7617d4191892e8cd71f2c39e873917920a2c0678d768b5716ac289459b8b3619aa2d5c5750aee16aa335c7bd02b221122cdc73f0e7a1cec33581590d722f0c5e3859b14dd19ae39d882f012a166c54786bb14d9025639e873b189e1aec5dd407f8a261ad42cb87cb00ee07a4018830f0602358c6b785cb0cd635b40fc8d6b004a025435f831700fe00ec00688310dd6028c1ea874b8806181a38bc73d0e7231440ac8bc88dd71ad43bc873d0e761bac31784390ca91bae35a87390aea15ac2508d65049a136c0488bbe8d7f1ad42bb85750ae215ac1b78d6107f21ebc1ed8503093a2124407466b8f96358c2e5874b0d1a01dc94892e51082205c33585a7049206bc35bc031061e0c040fc8025035517de0108d408a271bac35b873d0e72144c6ce868d17de1c346cc45138a261bac35b830f061a0c1c1808d6f0d1a1afa289c51300621734016834907aa17dc37586b70f9636446dd868d17ae33c2375c7cb0d6e144c018802d06960d241ea86eb0b9a1cf439c85f70e2d1bae35a873d0e761ce42b8856b1ac635bc2e5868d247a2fb45f792c7116e1ae41bd8503086e298a35bc7cb0d6e36e40678d6c8d6f1ad418383010d6e144c3ab862f006200b41a5873d0e76195421b87af0d6a1ce45f386eb0eb302546b547578062144c03b8317005a0d2c35a87cb0aea15c42b5830f060e0c0428184a10eb21c843ab829c8eb31ad418383010d6f0a6435b4757849a07e235bc1590e761ce435b47218e761ce45c68be70d762f9235bcb950d722e4a289c5130e7a1ce435b87211ade1a345f7874b8e1a35aa390c5130d6e1f2c39e8739019e1c5e6dd868d17de1bc63868db68d6f1f2c35a85750ae215ac35b80cf1b721ebc281849d0de22012067c5cd0af6121c9348747019d1bc64788da08d6f1ad42ba85710ad635b43d78503093a21ec40245138d6e1bac2898d6c8dd717343e5807703d21eac2bd848724c249a43a380cf1b2236e421686e98e7e1cec2fa892f073e114c19040cf8b9a01dc0f4873f0e76070c0e381c902b2033c2fa46b78f961adc6dd8d6f0b96) (q (ReplayFast.packedGroup 6 0x1ae435a85710ad60c1c180804d0202142414e882e81e31c346ee404d869e01b41cf810b012a061c2df8033009a1514078803315a63642078c0950b2e0d3c036839f0216061c019804d0e1e2424373873d0e7615d42b883a5156636e4040862b0545013604a834f073e042c0c3804d04ce12dc20586ed0e5e200407892f30229099e62e83a518bd01360268d24822b1ad41a7806d012a00cc08586b90dda1bbc08a86e704ce0d6c1d28c8084cf15c42b58503006600c439f873d0e761ce46c88d9b075618bc32a8147081e19fc4f98661121104561cf873f13ee061c0a383af07563642078c09502161bb425b872f08161f0c4938809073e1b9c03680330d721ad41a7873f0aea15c42b580f104ce140c4178187022a242452787110cc2058c61b80c50941099e0858095073e01b401986b9069e1cfc2ba856b063602ec133811d022a048452782dd02c6061c06289090cc230dc98784a484cf0e7c04a810b0dce01b401986b90d761ad41a7873f0e7a1cec4178187121219845d88441081e19545d5831f1b3503c642686b5009e00c42b8856b0cbe1a7413383110a060c6c07843118e7e0c34183823d16a1042e03686b50e7e1cec2b8856b060e0c04085850318960564157c2991785087e979814682171cec39e873f00da3154441834f012a16fc018810b043e162431787ab103e178c1cf818712121a346dc83a51b35087e2c1873b0e7e01b444180310b121ad402785d682171cec39f88830215025603686b5009e00c439f873b1b6a025444182af1896136c6e0821f01e2376210fc033009e087a157c73b0e7a1cfc036809518aa00cc35a804f0ae215ac28182af1bb21a343308dd7187e18bc2078654855f15c42b58503069e013c018873d0e7202043198da70cfe0d4420781131b2d02560278db500da00cc6b480778d721aec2e5804f247a18446ea406d80ee0d3c2cc806d012a172c2bd9269055d09de1a7804f06a209da157c04f0b9615dc2b582af04d60fe45698858855f172c35a83070602035c5698383099e0a6438b40958b32182c37385db055e1aec35c8ddd0d6a0c1c18082990d6a013c39e85770ae215ac5cd8095079a1ebc28142af8d6a013c2bb85710ad60c1c180805d079a37743d782990a061c5a06ec70d0cd1035e01880c387aa035a036c0770b321ad41a7804f0e7a1cec2bb85710ad6030c036860b0bbe302c1e6811301ba140c627820389b6370a06ec4530aee15c4027873b0e7a302c1e685cb0f5e1eac40686431bb901b62cc8077009e03740368dd9010207b66d38357190d01b61a7859900ee07b402480dd0186080c39e873b0e72316c2e58411009e15dc2b8870f0e1a4a4430f881d106a01b460583cd02261ebc22986431bad01b63f3804f18c61cbc03686431bae1ebc6cb8359074620220f6c04f0e7a1cec2bb857107a232cc0f68c0a84ef061c6cb40c38e7a1cec443873918b6013c06180dd021609466ec821f8e1a37520f6c187074e365a085c6b5009e00c4078c63312f1037635a804f0e7a1cec2b8856b1b82140c26d8c4e8187172c30580c3019f20ec2f440c3873e0e940c38d98811f20343d54077809e36d43058db6809f1f2c027873f0e7601dc6de85d10bde023c93a8db680ef1f2c0278d630b9a48f492187cb009e358c2e6807703d235dc14581c6811f07243e5804f1ac614dc03b404f811e013c1a78187073e030c06788fb0215030e2e78478811f033c018804f069e01dc016834b0186042c2bb87cb0ad60ffc047831701e20c3c186800d01ba06f435b40c380ee033c016810b0aee1f2c2b583ff011e0c5c061800c838332140088cf482570d3c39e873b06fa16742cc8a968187033c03b8031009e0d3c016834b0f9603c4187830d037a1adc22280c30b76174410f88310ef2094403b86b704920e22061c0cf0062013c1a78077005a0d2c18680f1061e06f435b84450f96030c18b873b0e7207b40e086d902561b6a0e0c0cf061a03c418781bd02160f543e588310ef20e340e042518b3612ca0f6c0cf0ec6020405e41c19ace166c6b8410b809e0d3c07ec03101af00b41a440cf80ee07a406b8d610b9e033c07e8dae819f035c0678d6081af03c402787cb01ae1efc1ed922a81af0e34078804f069e21d40c3839f01ae35aa078c04f069e00c439f873d0b61013e39f873b061e0c1c078804f0bde17b41e581dc809f1f2c43880f1009e068408581c1019e35841ed8d6a83831cf401887390b061cfc078804f0b6601dc18781a106020654340810b0f9615dc2b583f903f216ec0f683111ade070491e41ed8e7a00c439c8681004a15dc2ba856b094a127405c894312c20aba085c0f1009e06842e88d7104be0e32027c04f021601dc187830103f200ec3f2410b8f96013c6d981ed0216359c0e087cf066e36920f6c25107aa013c0f64251805a013c6b380310146013c64280f1062a003412883cb001e32c2128c4750f96013c6d985cf01e201dc0f4873f0e7617d419681c908a610e40e189ef1b7d087e39e873b0aea15c432a843908dd07b66b387cb071a36ca0e0c5cf00ee07a439f873b24864b1c0e1825106fd042e3e587be81e30f5c01080a1802a31d203fc7ef0865013e03f87cb006215c42b581ed08a2143c2d5804f014236f46b18db901e217dc2cd40f18f9601dc018873d0e7203c46d88633032a) (ReplayFast.packedGroup 6 0x12044bf427788a617042cb873f0e7615dc2ba856b07f20bfc305827718422f442f0836f06462fd217fcdc30c9625fa13bc1cf04d70f6c69f41d18b820c1c180862b0c5a18bc14c92e5249215c42b585030b2e013c2bb83f9117a074430583db1386230442e41d18ad615d424e826a822b042c2e0804d0aee15d42b8856b060e0c040e8862b0c5a18bc24e850305320fe408a826b8c9612ac6f041d1821601340e887af0b8215dc2b583f9022a2a820e8c73d0e761954229810b0b8201342bb856b07f204546e1923d0af6490c32792b1038a0a0c0e88d99074a0c820e8c73d0e761954229804f00621ce418a85890bae074421941158b2e15dc2ba923d2486070c0f487428217358c0278db50b8636840858dbb25ca492440b8db7009e36d4026860b0066168433083388217358c6d0804f1b6a170c02685710ad60c1c180810b022a18c431992e51b7a0a642818db7102e24dc2cd411580621cf439c8a470cfd042e6b1804f1b6a170c43c404d809a0c3c180806d0aee15ac1fc81150b5207e4012804f244a042c1a785970e7e1cf42b8826b1b6a2acc6d0860b0226307c229827725220cc41e887ef086230f44a184391b6109ae2d481e9009e489439f873d0e760bfc13583db0c16358462a8311a47a276c92185e103850bfe2d481e9009e1cfc39e8c1f0c160acc6b44115809a48ac6d4410b822a01361a7804d02160bfc0278ddb1b7a170447d80fc85ff013c6ed839f030e0482095c02d0695042e17f83111b860c7c095810b069e00c4016834907aa0d2c23a857b133a1af46cc4311825601b41a783108657073c5714311806215dc2b580fd07fe009c30580d702160c4218fc5770ad60d3c0368db701fa0ffc01380d70256042c3058031062348f418892e485ff04ac085812b00da0d3c17f831f1ad601e46db431f806215dc2b5860b01ae03f41ff923d25ca009c188c7fb102e24a44a285a285ff020409582ff0c16377a17fc12b006202049728817247a1fec036834f0aee15ac2d181af1bbe035c07e892907fe07a401381a882570d3c02780311b6a00b41a483d51ad204ac0f482b38b9e1cec39c84870af61d1c93481c715720e0a156c24f10a1080639d8739090e4a443a387ef038e2ae421a41d1899e1b72095c04f1b6a00b41a780311ad2173c1a584750e761ce40d682491afa04ac6e0928125220a0c3f781d082570c34180812a81870c3418080c30257020424b825c80ff013c187830d060e0c046ed8d57039e35c2036c07f0b3200cc036853f096e167c1a78597009e00c439f872f0aee15ac187830d060e00b41a481bd03be04ac0d48a5b0a2a0d3415188a10092060c20982010ac621fc055806f07fd0a8e17f82a31a66074c64f42a3839e075465041ed876635ba04ac571060e00ec020815080ff01fc04a816399da004463f40958aee15ac08a87390e7601b426780950c621b641fc85bb0b320d3c1a883571902013c39f873b061e0c1c0f6816306f230842f081df15a9058e39f8bf5030e058a0f6c39f06ba322208ac04d1b5e0d5c64740958b3200cc026834f0b2e013c04a8ddb154e379c08581130d1a198422992911bca1fbc3d784311b91025603684cf0b3200cc39d87390dba0a0c0f685870c5a025408581150d1a198c110d2811b0507b639d806d099e1ce436e82830b3200cc39e86d90b76161408a868d0cc607b46d586570452121c3d482211ae907b62cc80330b0a0454330868d0aee15ac1fc85bb0b2e1cfc2ba81ed10ea358c6b58d6d07b61ebc24e8c1283db0d5c1aa85990d2a01b425b834f0b2e1eac2bd881f24d207b40c3835284ef0d3c0c38ab283db00cc29f804f0e5e0e7c0f68db518be36dc2f1883f0bce1c6428a82b30f8907b61bf83db191104562bb856b07f21664019806d0a7e12dc026873f0e761cbc6338dbb1b5a377c94d835525ae30841cf85150656202416d88730e3d030e39d87390ae215ac183850526221b7203fc04f03d901b6027806d1b6a0d3c02780311ad2173c03f857b24d2030c1c14095809e18b43188dd70d1a376203fc04f1b4e35a493c827680db16641a78597021601b43d5857b103e49a42f1839f030e01fc1c183d501fa0d4a03fc34f073e0252036c10b069e01fc1cf85e1030e04540368267874a121c2bd874724d2070c1c1876f1b31058e1ed8d98824336f41d28d9e822b358c1d28d5e821717042de8db680ff499c0268dbd0b320d3c02785770ae2042c1e6811308a604546dc87af252201fc6d8411588a600c439e87390c721a3431e8dbb0c6219fc23a81151b62205421741158e7e0c34183843704822d42085c34f012b061c036cd9106b63202026c34f009e1cfc39e873b0aee15c42b586b500da00cc04a85bf02161aec35c86ed0dde1b9c026811502420f34600850302c6499c3c58db882c71cfc2bb8571009e0f342b58c010a0600cc018873d0e7210ec207867f17fa19849338dba8243044c0b1812125221fbc229831d0f5e099c23a842f24ce36c2133c03300621cfc39e8739186e198420484330a81058e35a85710ad6140c3d78121a4ce36e208ac033009e1cfc39e85770ae215ac6248bc1180e1424090812907a20f3408089fd14a6012408982dd0a92051c2078777055a30f449389a90192058a026c10b00da00cc35d86b50e7e1cf4026877917810136085806d0066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80e02782631baa098c1014163a47a4b1c94887ef02c60dea101c20304d6370a168c0310e7a1cec3c0426b90e2172c085813f00624a4491e92ab0fde4b1c229843508ea028c1ea837b073e0e941968d988407080c438426380ee21c413184db1ac9098e03b8d650ae21ad42b5850304c6182c3bc882e84c721c42e5810b027e21c40189291247a4aac3f792c7086a11d405183d506f60e7c229804f065a0d0a0cdc60b1b8501de0e08077099e1ad4187830d0ef206f42cd407790e21ad409f85710ad601dc284850304c6066c1d88450833701dc35a810b027e00c443885cb04c648f4963838307aa028c2078a1c82c70f5495c80a280ef070435a8077009a1de4472872080ef21c402785770ae20c3c1838263073e066c0f180b504d60a0c0b180ad00ee0b420b1c5cb02c509ae187857704c60e7c0cd80b5060e013c0f1873b0ae220bc05682d1096601da0cdc26303361ad409f873b0e721de441783b101222efc5de85db00ed098e3118870833721c42e5810b027e013c018839f03360ecc6e0832d247a15ec22992c725620e0c4b3842e83370e7c03b898b033501de438804f00ee07ee1458d7c80ef172c91e807725d61b320cdc8710b96066c0fd816382c648f20fdc28b1af1066e43885cb021604fc0188815085e11d497180a282c74bac92181c50bc21b32085c5770ad60fe40b1810b0381065e1ed839282c721c40b1925704d60f6c0098c7e82c7495c438873f00621cf42d8834f032e104c02788e111de0c740cd87cf02c6054e39f80310e7a054a0cdc307061e013c0ef873b0e72490c963837f07060eac1d084cf03360a0c0ac86dd00fe2a740e1419b838e07140fd8329039e4cea0cbc871082635846b583db09b104fe438804f00621cfc39e830f060e000409f802d021635846b48d67004a16cc13180a91986065c0ef83dd0b0a097a0a9c8fd0b6104fe183830f009e077c016810b0052009409f80310e7e1cf439c85750ad604142d9819b032e054c252849f0c661a020a9c5770ad60fec39e87390d06101c0a988f4880f013c20341a3809e37640e98cb8827f009401685770ad60fec0008871009e0c3c180844103f2334c6ea81a3015204fc2c2c26700d1100e20189288a8b1b9c3ce86cc8a6f170c91e4515892e0e72289c4e1051e4b7a090c04f0242376a287c43b180d12de2ee8aaa8967177c3b044ab8e7e1cec31044799562177c5ad4451861e0c34183830108a20eac47483a508a3013c6cb83a7196511062bb856b061e0c041ff81f901a110ee39e873b181617745674413809e170447b8dd484d709ac6a04411809e02e448c440d805a06aa06ec40d01b9102e0108d968813114c1934105809e041211dc23b0019101e6ec81cf1aa90f9601a873f0e76184c58f43d783d202721d9c0330bb600d21d7c033006a182c46943a3809e1e1439e873b0e1a4b942439291006a20f43d487ef0cd210d4218863b02b2114c6eb898504490d0e1a18d96871b1c340f94389809e00c439e873908ea121433f8dd883af013c018873d0e72092412781d686fb1214363437983de49121b7c19f00f50d6e02284fd07350d665168a23019623e21aac03f00190d4e6b8875910c635b2198c1cf24f90aae3c782aa864300fc1de839885eb177c2ee8b9c84cf0e7c2e082e684bf013c2bb8571061e0c1c0f183d1027e21ac12f8cb503de328212fc3ab03a616e46b54075861e0c1c02781e307c635ac17a88a700ea2a7a08acddf0102370a085c5770ad60fe408a826702160cc402685970e7e15d41b98187073e097c190925684bf1704027873f0e76358445a8da917d2097c5e8431f87ca250a12fc6e70ede276c12f41158b2e15dc2ba8373022a099c08583310b821edc18f8daa8643182c1ed8bd0863f48ec173426782160cc402685770ae2013c1e685750b2e0dbc18f83a50642357c2e0873b0e7248f41339243099e071414181590dba0482190c73f0e760c8218fc04f061e0c1c18f83528663013c08a8dd7021635a42e7804d1afa121c19887a919ee11d40278d690e7a1cec39c823304460894124828305160a243418ddb1a5623fc27f86dc8663013c6b485cf133e369a08ac10b009e04546d38d6906621ebc1aa8359009e00c439e873908ea102447f4359809e1ebc6e0873d0e7625f41cf8323080e195426d862d1bb50d56027811506621ebc0858d690b9e044c229804f1afa013c6e08031123a15ec47f88268663013c08a81d19b2e007c67b4115821601342cb804f0aee15d42b8830f060e04540e88331079a357c1b783a506a7077c56143319ac21cf439d87af1aca0cc4216865510f6256a0e8c1150b2e1cf439d85770aea15ac0e8836f0f5e0cc432a8323085a127443d83530bba177c5ff435380621cfc39e873b0e7219fc43d8c3f0bc22ff2198c5750ae215ac18383010c5618b424e887b1ae2140c14c84aa83a3045408585c1009a07440d783310b4a205c97243318c1635aa0e8c73d0e7607442ee88a517d90746699873f14f206cc63b4115809a165c027873f0e7615dc2ba8571022a07443d783cd06de0c7c190c5df0bc22fa218fc73f0e762f342ee8bce84ef325c0088c6a83a31cf439d804d0216074432a84530b8200c439c82770cfe11d443c8031063e247419c8da2863f0ce46ba4277809a042c08a81d10e7a1cec13b865485ff) (ReplayFast.packedGroup 6 0x46c0928123017601844fc89dd1b0e05246348dd31b9214fc32f82d10c2e0b4c12089d280ab015415a815a80ab03142b5830102ee05ec020807700aa05120aec13f009e15dc2b883d112860f320adc0c50ad60c040bb817b008201dc0a2c11b018a15ac1808177061a0c1c08880bb00c237246c3814905a209040a241499b0e372406285750ad60c34180825d0942379c127848513ad05162ba857108e2379431d863d13a1046e0858317027e0032057c48512fd018e00680618e761ce409281230db90156062856b060205dc02a804f0aee15c41e885230202028403b830f061a0c1c0f380610df2219c37b8145028e08f403b873d0e76018c32b862d0fd1018e43880a10756354c0ea845d1551018639f830d060e18e431e824700c22ab42f08b4680c3176c2ee8aa880ab148c09d80c50ad60c040bb810100ee01240a386f710ce1be431c863b0c7a03142b5830102ee05ec02080a1021604fc02780310e7e15dc2b8830d060e015403583cd00ca021c1a48323048212dc5a7405981d6323a02ac04f055100be062856b060200d449e802f02f605dc02c82b500a9016602785770ae2028402e83d100de0f3418e8049006600d42ee807702160c5c09f88710e761ce4397806100c623b402c80af030212e409281230176105408d814913f61b740b1887f1b92134c2b140618e720c7c4e44055809e15dc2b880a100ba0f44080806f009200d40198077021604fc018813b0a46051c3be86f7125a219c0a486f90c7218ec0ad8061010e180402a415b8e7215d42b888c9076211c202cc8dd139100be02785770ae2028402e83d1009200cc01a85dd00ee1ce439781d100b200bc48688ed126605f415a8523028e01843be86f725e622444968867041210540a486f902ba057c17b869b100100be02c81d1009e15dc2b880a100ba0f4402483cd006600d42ee80770e721cbc0c0826d0972056c0b0815d02be00bc05782b50a46051c37b92f305ee186440040af93920184449402f82be12e40c085770ae2013c050805d079a0c741e88049006a00cc39c872f0412105408d8163100624b401780ae82c7148c28d89e3064627c20b0c31d009228544de8061056a148c44f814702361bdc51d886706461be431d8a4882b701640e8804f0aee15c4050805d07a2012401980350bba1ce40ad8a15137a018415a8523113e051c0a4892d0ef9056e25c826d030215dc2b8804f014201741e88049006600d406288710b821cbc06380c902b601540308163041210540a4875d125a1dc40b0816b0d39058637a86f30f8205844014163897209b42bb8571009e028402e83d1009200d443885c102161ce444982b50a46051c3b1877b0cbe02043b8869d02c618ec4bf40558aee15c402780a100ba0f440248033006a177403b810b062e04fc39c857513922b6c15a8523028e1df437b892d10ce052437c88a90c7218ec02a8ad9001a10e423840598aee15c402780a100ba0f3418e83d1009200cc01a85dd018a042c09f873d0e761ce402c806300be285449988a9018e032408d815b15b62b14222833d0646195456b809715b201cc31d8cd483a315c418381010ca615dc2b8804f014201741e6803303a21ebc101826b0d1a151a135c203021621c42bb8571009e028402e83cd0342170403b8dd300f2359a101c10b010210ac2bb8571009e028402e83cd034200cc6e8860b0229074608080350ae215ac282820303a218ec0b188710aee15c402780a100ba0f342e0810b027e00c439c896509ba0c8c615420390e2028406285c1021604fc01885750ad6197c25080a307aa058c24282ce83a315c4080856b0a0a00d403b88710e72074426e816283a327ec4d381b584da12e439a4163821615dc2b8804f014201741e681a10066066c6df40a1809e35f44388031021601dc6ed81631b8218d46b48dd5082604fc05084cf09fe34ac144861103a24b7c3d181e903690746027803107aa1dbc0b9885503ae3442050c04f1afa01dc6ed81631b8218d40858317006216244388d690826028409f873b0e720c3418086dd12760a0c688825d03ae06b40f4885482c721c40278d6900ee376c2098d4b1baa15ec0b182010ede1af42054163809e35a4438841300ee013c6ed923d258e042c09f803108ea028c1ea873b0e720acc1c181e9099e06b436e824905064a046be40a180ee013c6ed810b10e200c439e8739010218c46e084131baa19fc6b484751afa0b446eb857b12fe080422a876f0d7a365a03bc04f021601dc0d081d102c615dc2b8804f021601dc0d083cd00ba1c3410180a11a7101761d9805c840701dc2bb8571009e042c0d083cd0d6a15ac18783070406077c131850301024b12131c73f0e7606345658adf0bb62b72101c10b00ee068443884db040602046c94203821601dc0d092c4831b072439f873b246612aa0b1c10b00ee06845504077809e058c03b8d6882c7042c0b180810382013421588710b961cf439d818d040615046f183a50c5e102432a42038382080c3058884840706340b181c1009a21c42e5873d0e7637743d7862f0caa366422983a5064d063603b810b02c602040e0804d10e2172c3738d6f0d1a4b949488817103a169c322804f0e7a1cec187830703be34cc0c68ae682c7080c6df887109b6172c6df810b027e21c4018816325560e7c229832d0759)) (q (ReplayFast.packedGroup 6 0x1cf42bb8571061e0c1c1e881e70a1d00be02a802f018a042c09f8871009e00c439e873b0aee15c42b5830d0602046403181070292046c0268081022a18d412e8123087a110c32a80a307aa0ffc0d681e90112019c032839f079a07240d083e102c50136062802f00aa04640318107029221c405085c100621cf439c8161020203040af81090c621a0433f824908ea0634036804d02ca28046668cc5197a0b444a980111c0505fe972881713e9059643880a10b8204fc018873f0e7a02740f481950b660c440e0404d8aea0c3498288710142170408580310e7e1cf439785770ad60f5419e83ff0b6201bc0e0804d0c16278451c89870d2605fc15a854905ba059413681eb136101b623a80c5005e015408c8063020e052443880a10b82042c0da83d5067a1a4c39f80310e7a16c439d85fb17d201b40e041b590e215d418680c5260a02842e080310e7e1cf439d832907ca06542d981c10c1608044d58cf301d6320a0c6cdc319f6360416889531bb904262ba830d018a4c1401780550232018c0838149009201dc39d856b06021284084825d18ce361467f818d05ae09940da81ed03a2268c0638a4c83db26ec06388ea83a3028403b873f0e5e0ad429181470eee1bdc9ab82f70e3e1c742a4860f149506d616b8543019a032c38f890b11b621bc15a8523043d063608380490232015401780770e760634256854303a206d451380c912dd07464dc80c911c506d605080770e7e1cbc15a8523028e1ddc979935710021c7c38d82dd0c1a28920c6cb7d13ae25a44a981b4818315d4186930510e202842e0856b06023594672816b094209746b786610cc6275c4b480c112fd05ae1808307061a0c3c6ad8d6500621cf439c8631085a1a0433f8d6d049211d44a94161818a00bc02a811900c6041c0b0814882c707b46b3414980ee1cf439c8d7102361de441881331a6205246e4816302d6222403b8dc9023620c443880a10b82042c09f803102d611d405183d505aa361a0b5c87109ba02842e0813f0aee0c3c21a82cf12b21fb41ea839f2486019c0c680b307ae070a0b1c0771b9221c405085c1021604fc01885750ad612846f380a30cc20f5416741498ef201dc08580811bce198c085808110e201dc6b880a10b821cfc39d830d060202ec048825d1b0e2dac5b385dd1255041e08c8063023601540a488310ef204cc08341498232018c08d80550292058c02785770ae20f440508871075611446578ca119460cb40c3815f140e0b4465c41638232018c02785770ae20f4408d805502920c3c18381e300ee0a8c2ba830d018a4c1439d85710ad60c1c4e28ad1142224c413684b901922b24250865f0e6a18e431d863d08e209045554161860e15c439d87390ad60c040ad41498c6a0454091830f060e013c0f185770ae20f4405088710e7a1cec1868301087a0a5c32a832d048211440818d1b0546337468f822f1551048e39d8739060e0c040a44115817613fc0984063805e015408c811500c6047c02080a9024601d61878307009e078c05085770ad60c041ff81f900ea3244669844103a6330a03ac04f0aee15c41e880a110e201d412f4123861e0c1c02781e30aee15c41e880a110e215ac18083ab19220ffc0fc825f02460d7a0afc5c100f1047e1878307009e078c2bb857107a2028439d873924b21b74267815f023e040e39f873b02c2040c17a8b9882071cfc39d8a3f0bba28f408189e682c32adc4e281031421057e0508871040e4a2208fc0a110e20eac13b410990e202842e08dc700f23592031c063020f01dc65d804f10e21d4c2b8856b0a1234c42bb83d101420c3c183830103c635c414e826303a6041c0848ab6820f26d45098107141d047631a815a822b00ec01e887101421704085811f02be047408a415f823e15ac39d87390ae20c1c180842b02b714140a4411f8aee15ac1ff80770ac221c208ec10b027e00c42bb803b0ad60ffc0518301007a1cf439d8739060e04743168655023e052614b86dc823f15c42b584370a09047601d802f009e0aa4187830103f215dc2b583ff0142042c438804f0ae2034408e812307c60f3466681a101020e3a08ec30f060207e42bb856b07fe21c405085c110d60ca42f082e6823315c418380730232047408f865282471dbc5528122828b21c405085c1022a042a08ec73b0e7215c418386dd023a194a08ac11500f235aa091c73f0ede2a8a090c30f060207e42bb856b07fe02844388cc11a3a34b41f181ef10d6034208cc07302160c5c09f873b0e72044436e800d0ae20c1c08c86528223042c18b813f0ae20c1c11d40b18ae20c1c080865280e701dc1434063814201dc438804f0aee15c41878307007a01046b881e307a202c43a98cbb19b201660e98a11114e01cc03883e080ab03140858317027e15ac180817b02ee010402a811100190156062856b060205dc0bd804102160c5c09f8063024201dc68080c500aa15d4186930500b2042c0d080771ba6028439f873b1356182c6f0412182460154062856b060205dc0bd804100ee013c39d85770aea15c418683cd023602ec03093051a0211bc090898f01822fea091c055018a15ac180817702f6010403b810b062e04fc027873b0aee15c409183cd13d2018c090412380aa1cfc39d89ff018a15ac180817702f6010401780a100ee042c18683070342) (q (ReplayFast.packedGroup 6 0x1d6433f86811032024423a82870b7e00bc2bd87d3256201cc41784fd244d01ce23a803500621cfc39e860b0bf617e46b385b30b620d3c19a8d61032a0cf41f24063850e018437380350e1a0c1c18082990b7e00c439e873910320a2c0488d850cfe1a0423a80630c1617e46bd873f00621cf42d8834f0b660a1c183828b08ea013c39d830f0af61f4c19a8d75032a0cf40ef879701a1018e14385bf005e0c64018882f09fa15ec2c48d7925620e2c079842f131635ca030c3070e7a1cec18680610b5e018a038c7a90449018e1438de309521f5a030c2870b7e00c439e87390d02092432684a904410166134803280ab0f5419b40538312028c26792b8805f00bc039404d8e7e1cf4287402f80a600bc02680a102160c5c09f8871009e15c42b5830f061a0c1c180800d00aa00ec02081e300b20eac10380610a0a1ffc26e826280c3042c09f80310aea0c3424b8173011a03fc070405982160c5c018813f009a003402a804100c216241878307009e00ec0f180950142014c02e802f10e21cfc02c81731276023436b8103193634b468e81d300c50166017810b027e013418b800d00aa01040308911061e0c1c027803b03c60284029805d10e21cfc2b8856b0a0a098c920807100c6074c02c406380c62b32038cd6509ba3472030c73b0e7215c42b583070602047202cc871014217046508079197101560178055061e0c040fc80a1021621c402783070f5a02a40f1807507562a941af8ca103de324202ac10b006200bc2bb856b07fe05cc180873b0e7215c4183815a80a700bc026815d021615dc43880a10b8204fc018856b07fe014c0518cc3093601e466b4053821615dc43880a10b8204fc018856b07fe01fc0518d6b093601e46ef402f809a00bc05088710236344c02a805302ba01fc65f4055805e344c050810b10e20c3c18083ab074a3264684803b034202c465f81f91a1e0f8c305852080a700bc026811b1a26341443885770ad60c3c1808053007632fc1ff81f907c607bc58740538ad60c04026811b00a605dc2b8830702a2047a029c02f1a0a0284438804f0aee15c42b5830f060e0c0401e804107a232640f1817b015232fc1d58058809b00bc43880a10b82013c2bb85750ae2014c1e8804d00c2341c05d8d0d00e20cb423882d100a901c60178cdb003e3422029c04d00a501b622c92aa80a700bc683806100a63412030c02f10e202842e080c30212015668b80791a09014e01788710142170409f80310e7a1ce41d88d0d19b601e468b86310d020424168824908ea254c68a404d8e761ce42b8856b060e0c0405c80b702b500be0508077027e21c402780310e7e1cf439d872f0aea15c42b5830f061a0c1c062802f009a0ecc1d083a9010201540368c4318aa177c57381e300c2295c0be80530236030c1d884a1260a197c04480ab096a03b46188ce719e624742384053805e01b439e873b00c2295c1878307009e0284026873f18aa177c57381e3060200ec02980c103f223546698071166d018606280550e761cf4017806d061e0c1c02780a1009a1cfc62a85df15ce078c2b5830102ee0b34030811a80db042c06280550e7a00bc040873f009a02842ed8c3d061e0c1c02785e115c6078c43883a5073e04fc2ba830d260a02240758c7b18ee32240c3806d01820cf4529803b018e05945c140eb8302031439e802f0e7e013405085db10e20ea41d083b300ee1cbc07580ef020e294c06380ab1706197c3b14107818a015439e802f0e7e013405085db061e0c1c02785e115c6078c43883a5027e01b467540ab8a920b7429c4055809a00bc06280a100ee15d41869305191e0154044c73f0e7a1cec4d485db135d0206050804d07660204333865f005e031439e873b061a0c0404485db04ba2e1a044c0a1009a0ecc04086670cbe00bc062873f0e7a0c34180825d1705020623a804d005e0314050807702161cfc39e8575061a0224257847b015602044848de70342041c6e893050c1626a2055cdc90212371a044c07708ea0444085813f0062028c050804d0766150c43883a907560e84017873d0e761cbc2bb856b1012200c439892d0e3e0bcc16e82db07fe01bc05581150bb62cdc04488d4822b1cfc39e8a53010e2342088cc6918ce0426018873d0e721d92083c42b0289030e39d87390ae215ac183830102b6110c09140c1805e15dc2b5830f06020ffc0fc85a880ff0f8c133406d8ad60c040bd817700c2250a031c5f90bf60f8202ac0eb1a01013601780770216013c39e85770ae20c3c186830700c60f340d081df009a01fc0de805514b90136062802f009a15dc2b8804f00c60f34085813f00621cf439d85750ad601b41a58349022602c421c84a10c62239c97040b1827e15dc2b5897280db0c3408585770ae2013c03183cd03420c3c0de8307005e01340ef80c510e202842e0813f00621cf439c85750ad601b423a833d018202c41d884a10c621a040d4824903d206340e089db02d63392058c007018a042c09f856b060205dc058809d01861ada058c577061e02cc09080b100c9030609f8031061e0c044a1847e80db042c09f80310aee15ac0518973021604fc01880a3062e1cec39c8307000e06ac0d4834d00ca044436e82372621018e01780a1009e1cfc39e830f060e301c0ef843a80ab374c64781b31ab10136050804f0e7e) (ReplayFast.packedGroup 6 0xc0414c8739061e01d2030c06100c618ac143804f0f0a376424387a900f1016e3b7806100c618ac143804f0f0a48f4243857b24861e243d492b100b601e46ec405b80c6016401a8033050e013c3c2873d0e76182c2ee805b08a6197411481c300621cfc39e8d671a6625b42d9405b80b200cc01a85dd060e0c0414c805b050e013c39c830f03be10cc56084cf00e501e618383010532016402d8287009e1cf439c8d691afa0a2c1d182270cca2f22031c30706020a6403180779aa6004c6454063850e016401a8063009e1b9c0fd8d6880c7016401a8033009e1ce4187830700c6375c2ee807480c71cf439c8059179200d402d842b0aea15c431d84711759016602d8287009e1e14030873d0e760c1c18080590c560a640318d691afa375c1458077009e018c6b4828700c201646be828b00b618ac6eb830706020a643c2873d061a1ae495b92ad04822d0a031c287009e1e1440a805b00c20164315828700c61b9c6c186b90d76013c3c2873d0e721c8c21a406380c611d403f828702b2016c02787850d8d018e017806100b201fc04880450c5612a4143815900f2016c02787850b061cfc39e873b0e720c3c186830706021a0c12480630abe182c62a923d090e15ec40d87fb0f524ac42f185e5073e0e641ea8929037e356c111863f0865018e39e873f006216cc02c87390d060184315807f09520a1c0ac8079060e0c0414c805b009e1e14017873b061e0c340ca81df047e018c10283850d9202342fd92af18a901fe14380790e2a1c4c183830100c2016414c805b085600bc018873f0e7a1cec1878bc30bf617e43058b03174e07e403783f3012628cc03f8679032a096c5da85b307d101fe39d873d178e197c39c85750ad61a0c5b5849f04ca031412981670f061ec203cc3070602018402c82990c56016c143804f0f0a1cf439d8dd51ad637746c086e7051601de5e3873d0e724a0424382490f521a0c11284750c7e25fa02cc0591bbe01dc3318079009e0a1c3c29281011101de03c873d0e760c1c180829900ee2f1a03cc28700b21d641458d8080ef016402d82870d7201fa02cc759050e013c3c280310e1a0224145805903d207bc03c8cd680b300bc2b8805b085615ac14380770d720c1c180870d0532013c3c287591bb202241458081105e141c02283190e7e15d4187830d00b207e401281f103461db400684a104ba345c98292810d8a2ec40668358810317742fd92be80ef1d64143870d01120a2c18383010532013c6ec873f0e762f0c2fd807680b70184143804f00b6020431786330156028412840ab81e2378a050c05b00c202043198759050e022414586e7014102260448d8081430c1c180806101020a6402d86330eb20a1c027873b061e077c55f81cf080e1c346a6408180b60a1c0278061005e1cfc39d830f060e0c046b28dc11b8602043158dc5053235e4373828b10322f0c05f84cf0bf617e404a87d3025a2c0c6df81f907e6054c6d1405b80c20a1c027803500b618ac3198dc50dce370202dc03500660a1c0278739061e0c1c18080a100b635946e085dd053235e4054c28b00eb077c560405b806a0184143804f0e7a1ce41868307060218bc14c805b1ad235f46eb828b179208fc31e8b4480b70c1c1808061053218bc39f80310e7a16c401a80330b060a1c017804f0e7215dc2ba830f00ba177437383530952378c6ee8ac100ea03640f1805b03120ef498d837081430184143804f0142372c6e68dbf0c5e0eba050c30706020a640198061050e013c39e8739012a18bc0508d691afa375c6ec828b0d1a2f22050c0350066182c3738ddc812b013c0cd8dc0811b1cfc39d8479169102263868d84810307fc6e1407f809e1e146ef843f1b0101d60308287061a0c1c180862f088e02e405d8d831a2a097414d824f0561018602780611ad20a1c018873d0e7215c42b58307060201d43bc8d7d051601fc0408d2b0112104405c867f02ee110c32982d88113013c69582870e7215c42b58dc10a0e20ca040c04f1afa02dc05d8d111232370467b81d705a20e24040407f809e01846b482871baa1de46be828b005e0c6401885890b9a1cf439c870d1bb21a0412482270f46490c03f81c68103254c6eb407f805e1cfc39d878f0bf60e445e186b9105d01d603a804f00c237546b48287005e0c641878307060235f414c828b055624d40fc4075809e01846ea82871ad217340188d7d051601d40f481ef19a201e6012896a80eb0f5402780611ad20a1c14585cd00621cf439c81c710aa1e3412486c10d02181c6ec40738e72056435d8ae080c3018414380730dce37746c0873d0e76195c11480611ad60a1c14585bf250501ce0308d6b050e3604145830706020a640ce804f0e760c3c0ef8abe80c300bc18c80310b120a1c03081590b7e00bc183830100e61b9c35c803300ba182c2ee838700ea0a643c792be80eb00c439f873d0e7635b46b386550b620c8c6af80211a6501ce143806102b21cfc39d8307060200d4039803500ea01e43ac407580ea0a1c030815900ee01e6143806102b216fc018873f0e7a1cec39c830706021a04124829916062f0c0ca860b0b664a046bd4077850e00d438685bf080e4afa03ac287006a01840ac873f0e760c1c18080738bf60aba031c32907c9018614380310e7a1ce4183830105320184373803500c6)))) (q (q (ReplayFast.packedGroup 6 0xd2a151c4db0b964aaa150d2851e2d0a7e11386cf053b0924385868885370efc027429580ba062207dc02101f50a1e00e8f1883db171c0f642098b7a100a06ec5c501b9060e0c1820882ff16f40bf42818b9a194213cc5c10d2509de2e782d483ff00fc0ff40d986c20362136c5c11401029615a80a484c7105c131418d87760632058c5c101610586291816083a3174c0e8426b817214520cec03f033901d62c58074817f175405f409583a60252134c5cf06fd0946014825082d7010c0b540f38b2a03ca0a9c55902a5053e178814e82571654095409b8992026a133c3172611098e20c818684bf14342b2850a84a7122419c42518b26096c0d642478a521c12122c57d076a061c20c83988487153c39540f581ea117c9b0876a848318c4993423f8a461bea104c209082a1fe211dc7d3034d08de01f839a844317143a5421f8c6612541ce408b851607a404542078e1a19ba102c5d3007e0f041cd4203a48614da100c4db24cd07fe1de83210736048c02c818683f7120430a41f18b8e0a3427087c90e1a1f7a0f6c3db02260cb41a7839f0fb2270a0f5c5270dfd079e29580a88223070408841e586a2267a0f1c4c701fd07860f785c90c09075e234846b009d07461dd839a83830d2c20c80a2837f0afc11e41b58736105c0c441b38ba218b437e86e0834f17242bd41a3863202ec28c84fd0343160c1ce419d877a0e5a0cdc5d50579031e20b863500f618d423e80c7089d06562de87aa831b02442a6839a831716341b285b4830b23f40c341818b7a28a20bec485253d05be2e2838c82d7062c0c2802707e6025a0b2c22f2505058e117822482c30ad437c415d84e606aa0adc1e1060a07920acc5c71395054e18b831908360fe20a8c4a70ace128a0a7c55d02f5052626f8432828b0ef40b7413f898612ec1a5412d8aca15bc1ff412380860fcc1cc412181fa1a84314411f8422034407e80cc823b0c842be81aa8237164c5044119890610c208ac36f105104461ba834a82171c1c32d41098dba1b8c316870880bb152c02e41078dce1922082c4db12a9040e29a80ac819b00b406640fd884a18a2079c02d014503c620b83fe81df156439540ed8b2a2a0a075c4cb14b1039e24082ce81c713ec23e405d897a017206fc383260210d206cc3b906c6013a06bc55702f503561fe802d05d2156c1fe83ff02f6165420c80df069502262c8808881a3106c1088628819b16541a440c78976030e2a9804e8183173434740bf89f60e6a058c3a506fd02ae1718551025205da054c2c50ca5028602185d50735027e25f86b0813709fc39840958b86070a048c3bb15250236266828101fd0226015849b01450206071800301cd01fe1e5818680f7149c296844e80f301ac0338215016501de3aa935300f6259c06a40758376095c0d5402f805e266a039c02f14f9018e01789b280c300bc14a405d805e053a02dc02f013d01660178c9280a700bc28b404f805e15e2026c02f062500d614f82f9054100ce1228303048500c62408334805f00cc02c862d00ee018401980590c5a00bc2ea8697009e1cfc39e873b0aea15c4187830d060e077c11f807300621a3401a8d4d0c162b8c5ac8c5505461784320804d185a0ef4236403580a601cc018868d061a00cc02c862d060e08fc187804f03be018401a873d039e08c4557405380e600c43468307061e013c0ef8061006a1cfc39e8d811a6a182c1954031806234d40098c78806300bc019803500c2170c3d5878700621cfc39e873b0e72018c2d981af00b6014c940828305121b742808d1a80a700d4030805d0b861eac3c3873d0e7e00c42d981af00b616c41a780730af64ac497292490492014c36f8d3e80c700d403085c30f561e1c948927f0062352403181052516016c12481af0d6e069a039c30d006601643168307047e0c3c02781df005e175434c803500c2170c3d5878700621cfc39e8ddf1b0a101c6aa8279046206bc55685b30c163742031c03500c2170c01780330e761ce46bd928105060a2443286dc80a7017401780330baa00c41878301005a2a0c0fc804307e6014a030c04f11c1017601780330baa1a5c0308da30d3201643168dc5009e370401a85c325ca205c6e3805d1b7e1a3404a85a106ae320a030c02f0066175434b80590c5a37140278dc1006a170c34c92e50d82205c6e3805d1b7e1a346e180950b420d3c07e80d707e624a40f78ccc80bb1cf439f80310b6606bc01a804f005e00cc2ea86971b82170c02c862d1b8a35e424387891a8e016e0e78278806b00bc01985d5009e00c439d8739061e0c3418383011ab6016c26786dd05060a5c0228189006a35841f98d6b03f2489404d9280806b00bc01985d500b6133c18383010e761ce436e8297008a06241ea828300b218b46b6830d061e356c34b8d65006a35bc2ba856b065e120424e805d0fa20cea02ec73d0e7649fc3f78225086218fc153405b809e00cc02c862d1ada00bc2ea86971aca0c04183830d061e35ac912857b256210cc22c8ce280b300bc01985d50e761ce418383010db21b6c2808296806b00bc01985d50d3100ce143804f0e720c3c183830100b200cc01a829900b637546b58d810bba02a202dc059006a00cc143802f009e1ce4187830700b6018402e85dd00c6077c56b838500e5018e0278059006a00cc03085dd060e) (ReplayFast.packedGroup 6 0x16dc10d86268d2b3ddc05b8f5c803f007c7ce4693890244e2218c48108611a3e267820482df12040b7453989be14e22d7d27f109e08942d786cc82fb093c0be46878b9a0c3a341c68323ee173c8b346838b9a172c8ae46798cf248042e491668cf317342e291628cdf120c26d83db259919ae1ed88248cd3137c8fb46678902011c2e588148ccb171c2e591ca8433086405946638aaa1ca2185c2fd06150a0638682808cc3173c2e39146871f0e3c367465f899e4aea32ec5c70b9e45e2328d067016e4302327c23d04f61952326c2f10e59192e1e085f08c8b17143e64643849e121448d463f801618fa320c5c70cd918fe2e887408b731bf42dc81b28c7b1bf432d463ba2e6172490945a38b4645b203bc15700ed188e2e385cf1f55188686480b720dd07c60f8896702dd187e30f917f0b8a45e230fc5cd0b92487230ec61d22d2172c8bf461d8b9a173c903461b8b9a172490f4619a2ea17148b7461783de071a30ac5ff0d9d090600582408113164400180b70111178e81c85c70bc5184e2e485cf20c5184612d80bc80cb019411e460f851e1f5a306c23109a918067f780bb1efd17ee7f980bb1f0517e62e181cf128d048e1a48123014515162a2867e8bcb207c2f245f79f0602dc7b541b18d1606c22fac53100f117a62ea81888a0f15bc2b4841f0a0e0e5a2f3ce05016e381a2f1d031016e425a2f0d029016e423a0b5c62b02d50a562ea8a0882d71a8c32c412382d60fcc14a8122829b053403c45df8d4619fa2eec4e10701176e14d804f09de0e5a083c233020d16e636c856185ca1cb2179c65b0caa09ec04f40eb8baa0bca049c4870e8e1582044c0eb04a2024c044855b14bd16d604f86588b5f1b942d745b385120a3486f43338baa0cca2d7c2290cb516ae119910481270224075809304a103be17780ee8a33146481242778b9e0a2426e894d08ea028c1ea827712e24b7a2d4c1e901d9169e81c80b922f1126e7f780b91ecd03ae12d849b054e06ac040c0eb010116960e98ed28b47172490545a18466135208ac3e30229070e0e781c28b3f252c4fa459d88b63e9a26cc5c109b1166e24a80a28a93170c2a443f787ee0fbc027459989320fdc05145878a020812217c42f044d16162e383e324d915e62e385cf230d15de2e3857a8aeb14041cd430f89be4aaa08ac5bd02290bce17984f709da0c3a08ac115125113662e184d885e70624179839a8ae3170c2de8faa8ad71a3424282ac8ac3000c14485608a8706242a183988ac7121c3a38561879a27340e3455f851a459a2a4c1cf0799151e0108f8e8a8b1a1417580ee8a870e14066805d01e5081e1278206891f123c1a54541a08202e48cd453fa08a02dc851453989061b1a29bc2750d6514d600e8fbe8a5700747ad4529a05602dc848452181763dca28dc01d1f89146605b908c8a2f3d5c05c8fa68a2b3d6c05c8fc68a1f3d5c05b8f708a1b02dc7ad44b5a05a02e48a842d98b9e0b6207ac4b5045603d2285c3d5013913662de916e89a73f8c05d8f78899b3fb405c8f6489973fb405d8f7c8957132c25580b91ea5132e08080bb095512e67bc80b71ebd12de3e9832a8967008400d44af803e3e3a256c1d3038912ae7b080b71ef512a675080b91d21129e75c80bb1dd9128e00c801d1d3111b600c846c88ff0074751445d88ba3b1223dc01d1d2d11e600c8ee688bb006422e446d803a3a6a22fc32b2596046222ec0171f15114676180171f0d111626f828d0b7e151200dc01b003e3a5221dc4570875110e74880b71d25110622c8118887f08c41178fac887711547d643dd87ba41fa217c10f0eea1e9a16bc23305ad10b620790e0882b005400f8e14882714040c444118042103e00e8fb2881716fc48f440983d20942203c5c3039e1a1a201c5c3039e0a2493e43fba2b642d414491a487d30fa48a985c923d10fa62de85c322a90f9627b840084e306b413881a887bb004c71843d79eb202dc7b943cd851207121dfcf55016e3dba1dbcf69016e3e021d9cf7d016e3d921d7cf67016e3dfa1d6d0a9016e41221d4c3a9238a17248a243a98b7a170c8a343a5835206b413881bc8747093c49243a1845e13521c9c28d0b7e4a3a1c7c7a910b50e3654890fc871300747ea438780260d721bfc01d1fc50dee0108fc486e300741b7c0131c250d7e0088f5486bb007470a4359802238fa1a1c01300420d0a1a9c93f0dc10d362de85c322c50d0e00e8e0e8677004c702433989064b5408c433785da05da19ac45912fd0cae241833881f703ec194c9ad1e490c9e2a68a8a863f11d40794313869e11d40954311892e0d2a187c03f0536013c1f5839885e70fc414d42c18b8e269215fc5cd0f55019616082bf05e60c1416082bf01660192158c4bb08e50abe15785c105610c362e48486860f248c451430186161b6a17bc2fd061206e430e42f585de1a02179c06b0846019214dc3b7053502a6054806885cf0b7c17080ec85b7093c26a42d985124a3a16ac2d51ea2172479d42d78512089216ac5c70b9e3cfa169c5bd074a0d72061c189036a030a168c2e1035903265a08a2101922542167c5bd0af5076e177872a83b3076c0ec804c859b13741c042c580560da4248834a85671494296839a8563173c79e42af9e9e170c79d42ab86760aa61ea88230311031e27d80bf018e0622153c49b0056)) (q (ReplayFast.packedGroup 6 0x175419086f5257a10641cd40e58c5a18f2046c08d01c91b8e31685d10dc51c3e233870e8eb31d6402181d707da02423ffc043018d1ff61ce844f0ff3124c3fbc465009d023e04789808fe70ee41da83f101b21644247804e83cf019c0f38068834727ac05d81a30ae919662c186588fd315fc32c479b8b221e6a3f3c361009d1f9620c8427012d1f8e00e8e0a8fb30fb41cc476b86960d243b587b689430d2c25083488fab108401740ad857602b208cc32b069e265c08c47638b961d8a011c02312851f46296804e8f9b173c2e08e508d37009434d47cb8a961422385c24f0e151f1e2e6828b14c112ce25987c71c1e003c74d47c7802e00446f84415882a39940088fc68f8b0f8c10447c38fa649a453547118146275438847c18b2212541ce87bf889a149605181c10a9a149409f804e81d700fc07547bd8a9a105c02747b78aa600ba3dac3650b1a1254319834b068a000c39184c10739177e2c585de8e9f3ea40088e50873717540eb832309ee0e6a291c04b0e9e23ca0d1c4fd077a0ed41dc804508c2013c08185570ab6068a081c13902620aec08143c1840a2a6c2a683c10e62098c19684c31282013a0ccc68d033110362ca840c89db1754316826682f704c40bd813685e313ec2274207809612243e88841040d05de17881768867175427642b5897a0cf421941478a460ad40a343058ae612fc095840083f30be418281f88f6700ac1b289cf03960b142a983eb03ae013c1dc83248b5b0074871423f856a08fa07ec21b0b5a03f23d8c6a9009d1ebe2a8817885c703fc02782730aa603a20bdc2e302f505de2ae81768f571eac3d2916103aa3b623d5d1011d8e074c86847a5839e073478042e1856e0b8402647a38122074402c87308e234af437c819c886710641b943a388ce1c420e3c3a311e5041626d85cf0516041421987ed24864bac30a81c68f3b0c24314479b8932028a3ccd0ef0f2f004c73047898f12409a3cad159002a394a3c7c3cb06591e2e00e8fae8f13008482b417582ea05e23c3c2331f291e167ca81d31d291e0e144828b211d1e0600e8f848efb00747d644ed89da0e6a2cec59d22a211647d0443b8876455a3bdcfe9045e46e23bcc7930eea04323bbc02123391dc67e0823120091d4611287a9061905863a8816089831534292846107ee013c02c84c08eab15fc22644c781c203a426387548e9b008c3a6431180560c4236fc4810f421e9c92492b10dbd08d611a8e371c8e08cc70442358ee2397c11a8e0c8ee308c41178e1c8edf37e401d8dee8ed7105c1b58186864f1134193839c8ed318bc23386568ecf0c6c31a93268ecb061c1e2802e8ec7136c93647338baa048a32bc44d0e66195a13ac73304e91c46399871081871ccc06146f98e661be202ec73300b9176e39985da8a871ccc2a143f78e660fda075c73301d5031e39980c685371ccc14d41d98e6607620ebc73303ad07fe39981fe81b31ccc06c402f8e6600ba039c73300e5018e399806280c31ccc030405b8e66016a02cc73300b103de39980f680a71ccc029404f8e66013a026c73300991d8610681f88ebb0d841da81868eb70eec1964217842e03f23acc04303191d360b4874d0eaf03843aac27301fd1d4e2e8811a8e97164433f433f867e061a1c1c5cf07051d0e24a89208b4718d422444d989b2168a3a0c58d26051cfe1ed87c88e7b0eec2e985ec8e771254079443d887a0cb236fc9950dbd1ce60e6926a8e6f073c0674735839a49f2399c73318de007463947338026004466f47318776061a397c58f2605065e2e381968e470d94089451f8b92147a34fc7b30d3d12862a984a0813f1ac404f84c5089908360d5820d03591c862e88a7a85d30a3c145907c82eb0ba407281748cd31c8485b866923e91c8639091fb09c242e2390c4dd09b642fa272c8010ffa139238fc0850351077610a81dc8e3b14c4238471b85121e941e647198dfa17440d986db0a9e149428246d184b600a40d543fd87fa423c84284db21050ff636884e109be442a06ac3fd01aa156c52f80ec8e2f25dc24191068e2b106c54247138a4e0e1428446078d82181a214c4290c51194e18286528e2318bc001865708991c3e317844e8e17088c3d0924904a5196e316865b0caa132413d86b08e13019c20e808300f11c162f885ed058e14bc38246ff8c5e119c22640c38afe15f41cd844f073a14b425d80c28df3149425d854b009d195e37c811284eb06d407b818884df09bc13a86568df70adc11e405d80ba0ee402d81888df30cb402e844e8def154c1ff46a186ce1a842d846f5877a061a2cec4550b391bce2e184868bb700f42ed45078832141a17bc58f05ed060e39b81828b4715e42d1433386320cca063c5d5018d029639980a48d37164c34d451d8b9a147230dc5c30c3515e62e085788b33009c2cc418d8ba606322bac0450ae9104e0228412858b163416242a78b220a9a378c319004e2a22377c6e91d9d1bb618b926e852b0c6414a46eb8c5a174413346e98b92158e14485628dc71bf436c46d78b920c343a383cc8d930c642c785d50e81048e02183f3004e048a363c31912691b161f988128d7f005473e45f38dfa17ca35ed0cd016e41d235dc6fd0bdd15d62ea85748827175420946b98b9247f235bc58b14111a7682e80b721751a6e12c81f703591a661a7832a8d2f) (q (ReplayFast.packedGroup 6 0x17451b40b5813202d44ec82fd107118f61dc863c8df34694386919e8c0f0a2c303433d8ba61d6c1dd875d0df20e5419e8730903f152c2a983948fb3010c3ec4511946a013a183c3071015139628884e49037119c0024819878e28d209ac26b092e15fc09a467d859e0f9c33e41f3851e07ca304c609267920562c9821f092a14942264813808a13f40614811828238940088f5a83e7173426f81f2901f005c00c800f1c1107560ea81cf1db50dd62b3854b06ea0d123acc1d3079910ee278843a87f70fec3ac828f0516427a3acd34321251c960a08e6a884f48c498343f9884e3a2c1fc8f228627010c1dd872503a20cb44a0875908e106660cc831310a51f3e7708ed1039e3c3a3bfc7cf0fda04620c8c19125051c4615984c3009d079624481e48a4b00b4292469f803a3a722c5c4e10f3d090e2c582428beb170c97244d789021dfa24fc3e710d216e21c8c0450176031a132c2650d3d0d5625e849e86330c641aa433f87c607bc96f41ff8d1a135a01bc003000e0ef495e86f503fe00dc19f813f06c20fcc1f885f5009d07fe00181ff0afa0e44388480d802237b2404ced3002e3e6a403c007257a1bd419088058566130c3e3c3f5009d1e6e00183a5000e0d243cd80d9009e25041cb47bd8baa21823d8c0111c6d1e261b1848b06951e160088e3c82bb0574996476b8022392a3a6c0111c5d0f5e00e83d68e3300747d347178026382a2cfc01d1c19123e00e8fc0874b0d8c247427d803a3fd2138c01d1f79057613e815c84bb09748e184e12369097626e84df237908260d68271074a0bf412e4195832a13544038249035a06ac0f481af0b3e0822389c4d9090d1c2600e8fea8df73fc405d8f808db70bec0de46d5803a3f62352c1cf0f8d0ae615c81328d2f415c05b90b28ceb170448046738f42088a038c22f00e1193e20191da8c9b074c2f6419f833e1e9a314c01d1fa5177e00e8fa089cf1a5c2d8443b89ce013a175c453000a10ea121c6a30bbe1a1417582428c4b098c4ea46178e32001213bc59504ed0e6e01f839a860b132418242018b9608022f9c0b70e9917be00087088b0317442c041c38b86070a2efc62b0bbd16e62e4861685e318d417845ad801616222d5c5270f7915762ae864c8b3316442cc45818c5a16e20b5c6a30c561954161816a8ac31a142aa86808a9b0c343a3851e823f047c27c442980060cde2c68336837f000c003809d012e10a40df89d88a0b200437c4125824a0672214c003000e1f944af4423884627621c2c5270a9a0e1428180bb0e25109e3b581cd039e3a3a1fcc1cd03aa3cf21e7c4bd084e013a0a9cf9700323a9201cc153235e00e4871430ba1de00848d142e1a2660ade00e9000841f00447cd41eb8f0a07340e78ea2837f108c0c341b78042479a0a9c153045e08c47ee41538b563e320a7d0cf028f00747cf4143a02a00747ac412f8b5a3ed2094cf9b0022392208bc01301cb007470f40ab803a3fca046c06308f901962aa856080bf1b842a786da8093105c3de80f70dc5001637e862d0caa039413d81bf000900263d88628800b017c2f9830b06320c6c024855d0ba21bf42f780090c5a1954210831700ca0014005864d0cea0232024c5d10dfa18b436d86e30a4e154409485048013017c2e886fd0c5a002436d80ab0dc5002602f830b000a00242e886fd0bde18b432a80e504f6054c0bb814f0092018410881428093017c0bb81010c5a1bf432a85f30ba217bc210830b062e0c6c0328315063218e435a86e103d6045c1e78049025e22040a3887c825f017c31686fd0caa17cc2e885ef08420c2c18a81eb0dc216042ae804f0d4a0c5c312880480cb12fc03286e30ce606da032c5270a96013a02fc0e50c5a1bf432a827b0be617442f7830b00ca0c5c18c84210ba21bf431682b700be1b6c097854d07f104be0028009013a025c10782e080bf108418c83150a4e0f3c18d8005001600240a9854f0daa025c282805f025d0ade00280090dc606cc0a982b705ca027404b820f00990196185831500120c642f985d10dfa17bc210862d0caa039413d84290a4e01941e744298dfa18b432a80e504f61bec0d9430b8616039437e85d10c5a1b6c15b864e861717cc2e886fd0bde1084316865501ca10a4293854f009e1aa4352830a8c4b189424184850e2e19c601091d88c4b1e2424089770042413a214c5f30ba21bf42f7842104f618b40d982b705ca013431284290ce216e2214c5670851201623a862d0c7e11342e885f30dfa17bc21086550a9e013c264811308290c2e18586288ce319c42c447fd8b2212541a247b78ffa1e7627a804e8ef300ac0e0425984b2095c026438f871e23ca2cdc0270b22166a3b5ce8903a63cba392c3bb0e62130c196472380061edc1a546078b8a185c0f786070f1917b61d581808b3b1474147877889f300b42ca81a8898b13e40ce445b8b1a0d942d884c50e45115606c832c866f0d943b542178dfa061c2f982170bd9026604b833701310bb6003876881af0bb406b42df85be3da482a845720d50b7e16f8f6108b6414216fc45908aa3d6a168c0050b020b7c16844298e4a1e74358421d843a10a221dc59d087645ea401cf911fe208c47dc45eb89b61e7a0b0c5330bd61c1a0a3c161028d20062b48573093d06161ed87d324d205660ac839f030918f61da804e8737) (ReplayFast.packedGroup 6 0x273c24980f107fe106c361818a8f0b1e147c7435986b23e421f7c3ef13a9214e3d88f8890a3007470b433b803a0cea426c01d1d491d26425882e896f0074287437589060dd425b46098ba21d22302c605073e0724304415987b60562424c01d10963ef2423c66109c514560108514908b00747f448438b92477241ec041107921060108fcc907f0c54126483d862e4992370cfd70dda3a8236cc0191dd5019636c80650dc120ee10884811cf520e601381ca8f5f16343d7477b84621dea410c48110411ebe1b289648dc749fc416459f8026167a263c1b300ca1b8a210c4dd109509ae00e8fe683c7007478d408d8c6a00ac135849709e611340ba84c703c60bec3d740738b1a18d43da836500e6119c230818b011a10844a445c18b82153a41bc5cf03230a240c8483580261f8a419c01d1f4520c600980211cc520be00e8faa902b004c727480f8042453a406c6310b220d2230bc62d0c2d016e31a84fb0baa001c05f818904ea0ee4224805b0225201e1b686f488bb0b1407544178aea104c1f880d907720eec20b85010baa1c8c39481130afe075c172c2e50335006e00d845c900b3b34400c0171f29194e4078ece85574ac43e98481055510ce4078ec887333a2400b8f16858f203c4068e94853700fc2ea82c70732062427b829a858f00fc1fa8395053610ca0bcc2fb02f1020e01f83bd0642098c11b8083058d02ce03c865301651fde01085de8aab17240c8452d80320074743446d804211b213ac635076a14b41dd84fb0aaa001c13a455589f61c3c071882f0aaa066a3efc013003a00646f4447b803211ea3ecc3bd0fb2201a041c08303cd1c6e93f8039044901661de8321046e01640c3470580321a7a17cc22f0e35051617c814486a717249474145828a0ef41908059046d0be601f8145257a0c84122880480bb01742da42e58e5a0be4172835284f71c14252827a8fa300848a847cb80323b6a1c1d26907051f1e00e85f68f7f171c27147b7873e06023a4c3cb042d0e862e3856086af0d5c3a4427f803a17ea0dec24f074106961ed85c7034900be017827f037903de1a3812d01ed1e76315879c832b00b40ca479d8d4600ba1efc48307bd1d8e14580c10eaf25c49224755805a1ed4031474d8516064217ec0251285076617e835480d30f2c0ec80688e971164047460d849e1832398c22f0e151c5601281f5138d0b0624082c085eb1d8c2bd83d525620bd4079468587c61d8a29dc763063e14ea0c8c4870e8e06440e246818b961f7c1c1454f8a9e4aaa151c4db0546153e2299277065910661ed876284f30f6c13c430386aa1254319821f089a11842a78a8a80c70d5424a86330f120d2c0e080a3068e018c1818a350831153e2a783468b6f11841a3456187b623621bac34f1341088e1178222864f1254319821f064e11341ba8a8a878f116c1e3420184022634151445b8026116a24cc01d1eed116e00e8e068317062c954845b14550fde23386ff0e1e14cc3e543c78e9a3dba039c82500e50d561fb85aa86930c5499342f588ea14ea12cc02706920d2a0edc731000905ae015849704d602e43df4119a5620462017c5930d021a142b081db04a220041aa802e80eb1a8c3158593005a277c00486a100ea12640dc804d03ae05aa108c3cb12f9002601689cf13be154c1b2859509f2062c2db82110e2a106c00481d7078e0c92026c59304b2013417a80ec896f12dc167431f87aa0c7a398c45305fd1ca62c880030696189424c802e854f0d9415345ab874616d436187890b56028a1fbc4950926122c2338533104a013a1a4c3f706911c1e369874a87a738cc0088f7887a318cc40a419788ce1b0c089839f069e065a13ac63507a60f4423384610baa09d40cd4705882e1f421fbc48b07ed0b8e00e8fb081c30b8c07045598ab21ca2358c0212059195650690228be308bc7d84551839e0734777417582ea038229bcfa7003a43521a3c67f0a6e1a2209ac02b0172125c0b98347026a15fc1b085510fee1132139c497017200ac07440f981fe03e4139841e86b711a495e41a1817606841ad4425884a1cc22cec28d0449091e2e9873d03a2091c2f8456986d60c9220cc41901ed0fb62e98704872b0fb43e342c7900e250a123c2c7048d0d8e1b183948a231d540d443758ad20dd220fc0b925b10d1601f87a2811b11943fc808d0f6e0c9c1a2436388c20d8c1924395883e1d741ca83f10a21107e415857d0b060cb42308465030e0d842af804f073a0fc400180a281d31d5c07443238176167420f832306c61e7422543038c66164420b821f08920c8c391427b80c6168a085c57f05861ac4181827b02150b0e2bf87e9058619522cec5270a5a112a1c7c70d071d157e230843a85e70bcc89e855f21290bce2ce82f3051e46ca2ced0a1051642fa161c2c30e0d04f609e859c8b6b119c317844885e70a34144916682c30bcc0b08303058616d2417c4bb0fed20ae249848b0c7a20ac1b081869057124c245863d0ff20cb21cac75d08760e520eac1d303aa3b22409c05b0de900de01b831880f7010c21d804f072e0a6c03d80bb01690f3e05d88128133010c0138099079e0d22183c24f060d14ce31782f30a661b0a414ca2f009d1d961b28764904f15bc2b98471104b0d8408942bd857a019448b48238b1a0d9427342fd86ca28da02ec2ed0d86))))) (q (q (q (ReplayFast.packedGroup 6 0x18d41a48098832716541aa812b22de463c8c681930af205d40ecc6350691064e12784d5046243620a7c073032503ce2e780528133057c7fc80111d0501ee01383ee80e701cc00d8027024e0f1a039c07b00e60c440798099029e411482582732099053e00d802705121654091c757250102661889031205640f481f828d0e1a162a039c07b01e6165400d80270c6a0264039834906aa136409186e9208a412c0af90468247165481590351eae40dc81d82330329026603d80f3102101ee08085950036009c1f981230d8a160c2458493013215bc03d40f38036009c0a7831101e60764193879883b3290c04640f384ce053c2ca83110036009c0ec919522e61384933926d073e0f5407989d50d5e0cb20ecc267029e09642ca81d906220c2489f914d22864524270868d24da0c7c06e430984ce053c2ca81d90622093c5289291051a49fc8c9880b1f6109662ca801b004e1e240ec86ad06ca1a8412c881909cd053e00d8027029e0c9c046414f84ce053c03986350b2a0d241aa84d90b2a0c2486e9183231210fc0ca4309849e121c26a87a9087e3e1c40590da84cf0c24133833b0615099e13383090622290c0a0836086131e54133814106110d8e0f4851286c34694139919886bf009c37443118b8e014a184c10107f6456c89d838f229d099e31a82670ba2006c01380e10b2a050418883088677006c01383278b2a1ba218cc01b0dda12ca188c5c9148646640af919c8613468c374915883ff1c340e3416b85f61caa06ac92109fe131a029c16b0c32172490a401b80560c24029812b0056006c88a86bb01a9014e015812b061200ac00d90e50b2a00b41888053066e44342ca83552226445c872901b049e444438685c503fd0c462ca802b003618d40398349221a0d547c7910f2222444c11985bd03290c260158309025720ac1b180d9825603cc1f880d881c7016c071430980360dc2181c319096506661f58367019901f603e8198858f17141458378853f00647794261845e1672110c22f051a4a0a10fc28b14a1079e00e8f1c838308bc7e741a98b9a1d8a0bdc0210c5105ae2e6861882af004c73e4153841a103436d8a74822b12bc87a40ff82a6004400b8df280ef3db400e902880370ddc18b801b0c6a01dc2c8849501fe12cc03980630b56000c2c48657043e1b4c2db40ff86ee006c03b8743092a18d4015807300c60004001821f089a13cc2748461009e0d841e287fd083a079a03bc077011b023470680131f11023600e87b080ef006c1bb802b00e6023403b87f502e60ddc03986350b2a00b4104834903d2195203bc07701ef1f7c1634077803600ac046837700e618d42ca802d06920d541d8802d0b2a0f1c10481e902e6055c07b823500ee03947244077805a165412780770ce503de00980111f2e3e4c08a8f9480370ddc00d80d50b2218cc24a80ff003e172c07b816b053e0f5439d416b82820f7207bc0bb07a103860a0817881ab18cc24a85910f6a16ac06a81a900060e940e080f7014503562c884950b561ed4319816b0176183c10f844d000213d4230817b068e0d843fe872b0a8a0bec359402b868629fa00dc01b005602e424b837701c203520bcc7551c9903561bb801b09661eb41e3849702820fec21680f301aa0f5420f83030492098200acf41002a37ea00dc01b02e705cc4df8df682e7004c0a1c0111e2d045e296839881ff050418140f18e4a004400a8fd08037006c078814281f30d7c71140f1867640a42e5802d0b2a1d8c809401b86ee006c332801f01f243ac87890ef0b2a03c41f180ff21d2088487681e9033103e600d859e803f10444ba401b86ee006c08b80f9003e44e42ca824f01fe44dc2d08f9c803f05cc00f9133005a0ec42c284e1078d05ce404865307c6181c2284117822e04b6009801d1c41045e00e8019002637a408b801f849e04b41e3802d0761006e0b980f9005a006c00f90f88037006c1d883c702ae0a34270812d0e8a093c1f1913282e7008400e802d1fa600842e5846d07620f1c0ab828d09c204b43a2824f07c647ba09aced5001e392a096c157051a138421740e180a615fc1ce81350cad014e01580b9092e1de40b980530f1204b42ad80e082eb173c2e385cb232103fe184835481f3171c2e5913480a705cc188802b0172125c3c4805302ea03e40bc80fe860739b40088fd283530c0c1934199805a16540d681a9049206bc0cc41358982118409a80e88f83057c79746558f821f1432a47c1a042004c714429f89c21f2414687dd24fe213c14f479b8b2a1dc60168762811b125c05c892101191d560088fa080c71644031453388ce14ca123c3bb048d1b462c8879a84ef00b413b46ad8ee21ab2039c42900e509d61de82748d7716543aa43b5876a0cb2350c58d0d411abe23087f8860b159c182460f8c661f020d0c4fd03410ee61dc832c8a4b165429245dd863621b21d2c591074914162e886ba886f10dc282441b8b961772205c5930da1085e2e8821684c309843e443098746106a148c3650faa25220c5c58d0316208c14883090d5d0e3e2e584e1071d0c8e127840a84e7138430740538056125c3c4832304e6156c02940f1805a165407847718d5e29dc0dd840c89d7004c716444b845e1dc20bdc04f017613ac225853102f5014e51a80528837072c4e78467092620941ff40f193be) (ReplayFast.packedGroup 6 0x117c811809500521db41704055831e0eec04881d1031a091c21e8425087610042af8025064a0db415a80fd01a21442000c2ad011a04e4000805500b2119c95e880480b3172418a911b10023b341cd92bd0dea44bc229834f0516016422f912d204200a43b68251211207a4109814880f311a423581d7072a13dc2f440598516120438681ff093e07cc8108f2f049a422202ac0010272015402c807906b21bd41a792bd08a60ef43648315065e117c04180951c4600a4184876d1c9206e47174095877a1b242c7897d08ea1204107862b0d46090c2a2819c81070cbc81483090d2625f203cc08d0272000402a80590d92163c2e4848701c61d1c1cc8079004a010c041800f0ec6392a041c5c90d92121c3d4857b065e3b5414580c1044a0924114879d1da6120417f80dd0556114c345865880b3119c95e80f680ab000409c808d00b203dc1cd835b257a1bd4229846b069e020c2e4857b25561f4c26780550339020e88c9121015205fc0608025072a06bc124811c80f33b24890828b095901661768467257a0c2c23392bd04e6172424392910e8e016476a8759211d016623392bd04e60e8c31785c9051612b475a86e90b5e15f4267805c800304e4046800110023b341de912b0b9215ec3ba8059225e17542ba8145064208dc84484cf05121ba4086813b0bdd01662e484870f520a2c3c382248003000409c808d062a020c03c85d50d6e0254403829b00b102562e48315033617d42bd848724921d1c21980950732010c2ea85c9038a0a1405082ab1f3502561f381ef1382025476940798b1e172403c92bd0dea114c1a78a31105a19f440e81350d8e024c059845f0bc2041c1df40b38166448209ac0b31e6d038e2e484870e8e0b1c0f780951da902a689082c71e55020e0008139011a0c5419780a90baa038c1de83210aea08dc131808307c9038e2e480e3038a0a14144818101423e4c0f581351edd0286416881d0fde17542e482330b420cd422c81fb088211dc323811b04ca16940504181a10a075488c81358f6e15d2071d1251da2074c0c086d7073e15d484640a9800204e40468079015217d441686c124fe1fbc0598f9d2242061c16b84410bc21b1a059c5c905160b1c9428f171f221b1c1ba8445077d02a62e4913701c6447c16786c706ea4ac428c92bd08a6052203cc5c90269000609c85c9011a00048958f95251a08cc16b822521120a2c0d1912e800304e42e4808d0002163c1998135007e0ef440380c7145e1bd495e836b0abe20a403c819d0aa6068405980a8826b066c09a81c5890e1d1c94281eb0389066e768800f1c8d000609c85c9011a000401f83bd017e031c07185f50d82061c14582c70541061e8938f370c160782071d137058e3cca063c3bd0d8e10f40c38a2f257a06742618394800304e42e4808d00023e4c7cc81eb0c161b5c15f8f6f03463e72000c00100b602ec18c87832509000618f85d501c618d427d80c705e21ffc000827508ca207c15e819b0b2619ec393876103590c7e18c9285026b0a2c09a43199da244dc0e9828b084d04e686b85bd011a0c547c38451077a04e486d839b0d861bd495e90df21aa0d3c229845f202600a43b6830f20f504e61de803f0b7a08cc416881d0632435405f90df0dce04e4324431980da041c26790df0baa08da188c57306da1aa4273430b80b6031a184c25b0f390afe15f86e70bc90b862838372855b0f0407b4273817613f4387410788b2041a133d1290782194a12cc76b1f3907f61fa84c483c30f9c0f041f1800e0c4c3d141b989021c340f940a180da06042a684cf073e028479a418f87761b0a0b5c16b226a172486f416b8b9a171486c414d801e3b3a09cc453257904de71a80111f0d008e0098022807b00f41e4814c8047008c0698343022204e40208851005a164418b813725ca007440688171c36386400681950c161ca40c7898282730d0c0698111026e00744068e1b1bea38641368e0a8047034c08883c7005a008a09bd2910fde007429d8e2081cb28741c040d38026034c07240f5839a2982069c013005a034a004c13f085200240dd81b900c204dc09c82c90aba1b72069c34301a6173c3f140d3803a0c7408892e50af64a449a992b124fe05ac2a784dd09a2179c1278485133225ec26a80f501a505ae00e8e0b106e05ac1e341d9851a07c20d8c2311cd105ae43b80f6827f000419b411180360d64009801b06b9018e22c8062811f006400e8e9e80a30f8c2e3923d0a9a01443fd860480e707340e240638466023a011c5910cd9006e039801b00c602e4011407380c602e418c4023804603da031c07300c61ed401540638036009c0398591092a0d2c2cd85990c66018c2a284c902d60d5408840638c66164418b801b004e162424a834b00c6044409f84c90e0e11220b5c34702d61aca0c9c94301ed053e92784b28257491493681e90a1503fe12784d503620ab205ac28b05124042051c6630ab2028a04cc5cf0b9a46f203ec4f1016901ce0a7825900e6255c2ca814f06aa04ac039801b013240e483a906d0c2641cc03e828903fa403a04cc14f025601cc2ca8193013213640ec80f2813301cc0a781930036009c093859506aa04ac04c83d32412484c908828900f9026617085950036009c04c82670b2a006c21580ff00221bb4049860084cf1d8c74240998b2a)) (q (ReplayFast.packedGroup 6 0x5ae055817d028218a405b83130c3600647838f151d660dd4789413da3821cfc8da403f878e0ba401f40a3a34e46ec0b791b6807f04f42ca80a3177e05ac13b90ef007e43aa0b5d1150e1a444209ed0f104ee445a081c00121f90266332809881fb4694820866f2331026604c913e815b46948d1866b2331014e0ba8052815702ac05681031f220cbc00c86e0807f1384147870d007e0a041ea85fd03d2033462680fd09f1040e0568a73003a0022056c0ad0156040c0d783c7003a023438b827706dd040e37880aa815b02ac004913521b205ac2ca80250ec643aa055c0ab02061b1c05580ad02fa1a0c0128593003a3f843b18fb4815b02ac1c680ab015a040e41990d0815b1b1c0558683034e02b47ed8fdf1f6a3f54386828b0bd502b60d386c701561a0c0be80ad078e19a409e848725561ea422b8261232e0bf477440ad834e1b1c055868302fa040c8d391b109b60df40569042834f02ac0be80f3803a3f82055c6c7015606bc1e380010c3a09f400e8fe31fde498c39f40ab835e1b1c1e380ab000203cc26f8749102903ce8ba8421232102ae36381af015600041e380f30296069c41b801d1f7a0f6c337851308123d620e2c36304a1069e2c98025003a1d8c7db414b82ae20dc24740ab829614dc36381af02960f1c00080ab06fd05a61178750815709f405584e102d23fbc09e80211e160bf48f2416987b600fa0a5c1af0d8e052c00083c7102a1e2c33382e282971b1c0d7800101e6052c1e3882102d2106415b416989ba212c911414b87a61c2426b81568263009407b803b034d040e145816481d305a40208025049604c415d829905a20032056c16900821b1c01280e90206092c0568131029609341688298835f010401281a7801a0c5401541a5a52249fc1468227053a1e7a09ec1cd027905fe75f8eef02723c4a09ac483252223643f782a88267163c38a41278c36049c8c34129a3e217348aa41278c3616fc8c84123803a3f7a090c58f024e15cc353836d09cd047e838824f24410276021809d012e108c1cb4103826a140c2b385f2815b05a4020824b015a04c2074c5650ada127407440f9803605f202dc7c11e6900f627384bf0941009e1f98037037d002600081a3001100463ff85d50fb2016a004c08d005605f40d28111026e09dc1e380f902fa009c0d280090222171c0088e091c8237dc1368132802300b42ca80f7002205cc312803d04da3e5437583cb00fe281c19640df805a165408f821b0241018e78b8f331e5a018c79a4009805a165408885c706ee0d944ef89cf0f5e11d42a9876507aa0f1c14883ff01be16c441384cf0d460022075c6e91c5d03662c381990b1a03ac182836909cd035e0168595008a104c20b85010aea00dc1f880d90fe6040c09480d70411009e04680f902fa16543998085078e009c08881230c82434a091c17d0b2a02141af83c6810b0234015817d01f204440428e350b92048c05b84291c4639040bf8e43101a1bac724856b1c8d05fe2e485950e6638f403d815f0c9a06547248ded038e08d2091c5c901f216543998e3d1c120bf46f681231c821934099ce43101a1bac72482350e96391a091c2fd1bda16543998e3d1c1201ec0138839139e20fc1ea8e23024620343758e49046a391c22c86428247390c411815f03a60eac0e28e48810b04dc07c817d022206e42e381010022072c2148f93077e02147ca880d0dd63e6c2b58f98810b10a47c985c70b2a01ec0888041004e057c2e0864d1f36133c74a8123074a1ca42cc81a705060d3c02793290a6205fc0338133035e021427c41cb907a05f20e3c59903ae069a0e2c3e10cee16a20dcc5950e661e1207cc00101f2068e00d87f0833718543e440f9811a068c07c83c707fa066c2d98785037204da0d1c0010345066e015817d022209640be819b04021e120cdc0270002066a0bec0010fe104a606c84910c7903e600081a5011a00ac12c80f70fe2044426d87ad01f204dc145810502fa114c09481a703730cfc0b941a7822629543dc85990fcd069600087850347066c01687f0833700ac07b80370fe1062e3ae81cb0316273a0c9c33d03a214943ad418f8eba277c0c5c7b3054e0b1419e818a80fb1384425405d851a038a001c00308ce1b0c02e83b5070a01f20c6c4bf0585061e05c84670e1e1bfc1dc83b509e2123402741818b8e1f0c2bb414d87b6081a09cc4df051a05ba09ac54b0a0615b424e41278e5e163c1888636823b17241278489038e148c2ff8854820f0aac0d340e3891207fa06ec58f0ecd034618d8025029d03062e8863508fa113c26380650a5e0ac201fc70d09c200fa059c5930ec502a611d825281430c6c126400180560004152409590ee0532048c437094a155c098403f851e1a02000c001007e0694869403f807e17245464083804a064a02cc025024d00c61ed848103da114c21887eb0fda492496380310f7609a201fc0010f0900be315830904a2096c20581f5005d000600090eb21b2099c2e1803f00b244d42ea81a309f63e5c845805d05124a148984059851600fc2e1808300b244c2041c467257a194a01fc03f223a0c547228083226a17540078ecf077a0c8411b83d5099e4b3c08d9132810744c414585c300b34a147cb403f807e0e6c329403f9c8a003c767803f0dea0d3c95e845306b6391488e8315065e) (q (ReplayFast.packedGroup 6 0x490c07e8289079a01cc94787ce81fb15ec9588621076607ec00c8f0e81eb001c201801d026a006422140ef8baa1f6400387bd048a01e407785c90b86004c74140ef8d92002c2ea811b0226196c372832d073e1cdc00e80191d450396010919905fa1b6206dc3a101b61ddc16982790812410206dc0db0582471a06dc15f05a6468a066c00121c502ce17e84a2815b0e8442040618dfa18b42e880250b1e04cc05681ad035607dc0dd8061060206ca056c6fd0c5a09bc03087208157172413540a3802639da045c5610d6102268ec8fc3010a08bc3a591d6810b17540028453056611bc9558567099e1602035c34d0d71019e8cf85c9227500fe2b88fa90b923fe200bc03f002e105201fc017022202ac00b8067010a0f1c01f861d000e02248a091c3235204f412e828f0fba1f843b98747021a1474039813b0392073c776806b079646fa044c0891f4e45fc8af917922d2098411c873e811320dc1bf408580ce005c1898103010a450485291c3080e46fa042c61f142e09f40428fa7213245dc3718260810b0a2c02b90c304423fb2033c03f002e240c0558017007e019c13e8025010a18740598718810b187405b808522be416c10f91f8810b02dc042917922d240cc0a6917c810b18743a64067807e02ac0808017004a0c4c03381a7010a1c64145805700323c22042c019094d02061458056807f005c08140398df2468a013d15b00ae47b200bc02b0156005c0138053085200e401f807b8046023201fc0390156005c0138370807302ac00b8039011201b405e4039807202ac00b80270b2a00943c284db00da097c1e38035007e433c86e81d921b101b604282a4807302ac00b802700a610a412c81570046123a013c59500f600941f986c5004e033436884bd01b500be05b852a802f005c017803912c605042ef806d028202048cc919f234a03f41ed81c5015902060a088370a3501b60558141106205ec00e8fcd1eea19bc2864039805e050400090f2805f05f40178833005e00e400b805302fa01b415191a680db014c145838909b601b41178a0480db089495a87a708a649a40724047803a1a52017c02f0072005c0be881500a60a8a017c039002e014c0be808b008e137c42480ab020202f414784df002e3edc051806d005e46e2023c68708a6044c2bd92b1008e120423a84df01560a3c3ba810f02aa20dc08080bd003a3fac30880810815022e01c801700a605f4055808b01de243c337827081df14fc20c83ac8117005c045828b07be120c0778fe706ea1dfc4be8fe524860f2c0398e9e81df08bc11287a10f4e492408c409388a61a64089408b802e02ac04580b7078d022e145808b09b6024c00e8f67020a015c229878f0765024e049822f08863d9c03983db07061e4a049c0f5044a3abc3d383db0705022e14581651ebd00e60be80f302fa0b8c00b805302fa02ac0a5803880ef20dc1b84039834e00e4241821100ee0e840d74077a42a0dd49074039878e02dc03b401782fa00e43fb8039002e05f4055802506261f6495e80670b76114c3a782e301160c3c84a408b8b76022c187909c81170dd4955801d09be143a01cc17d00720d0a043c3312339015e0e780568073022c00b817d0156009418987d9257a15f42c184530072019c04382f3214246ac0a481cf04164c1a043d2bd08a61734043830f214d021e95e84530b9a073c043814904161472043d2bd08a60bfc85490ab06ea4aac4bf900b099e11d4128825b033a03bc34440678dea4af426183bd0626001c0fe81250e3a11c403580670ade13bc10a85db03be021c15c40398156005c95e8453011605f4012868701261264189812500721a9436a412583fa1bd495e84c3000e11ac0eb8395024a1f92049d2bd08a61a1c189813905161bd41a792bd08a61734947845f01261bd495e84c308a6431c1d9846b045e0e5495a84cf0339024e20180928273040437a834f257a114c22f80938516173494786f5257a130c229801d25560edc267846b072a0672045c17d02f6005c0be8313257a186c229808b2366472c8e482ff239a073c1ba86f3209a1d1c4a78250811705f407980ab002e1bd41a792bd08a61f642be831302fa022c30d80930f01022e05b845f09d5005e0be81410116177c04581391dae005c7cf4139815605f404580c5062605440b5816f1d6e3b7c76c8edd02723b8c1c9815a82df00640be415b8b260dd4416801d0fde143c7d6804709be18ac23a81a482a3171409340c580323b92045c16b02fa0504012816f011611e40628593035103160a080191d763bd477d81391df1022e0b7816b02fa0c4c045855100323ae477782030a39022e055831302b605bc0b5817d018a00640458f031d7a1e9436b408b8b261734055808b02fe054475f85391d5905fe2e68ec10a723aba0a8c37501263aaa045c08b04a1031614585cd038e03147818ebd0fb63c12062c28b006a03140a881cb1576073c786817f1e21072e24084831d610316062884d003a110c09c8ea6838f0a2c2e6873482df05ac0be814102de47c41fd8efd0b921cd20b7c16b02fa0c4c0b741a78032069a0b7c29f02de069e00e8ea882df186c0e681a70c3605ba0d7c01d2005069e7ff82f9219505be3798747079a1e020b5c17d08f612cc0b580ab02fa0c4c00c869f109a17340b7837508fd05be080801d0885) (ReplayFast.packedGroup 6 0x163c00183fb004e424c8a9913b22b645548ac83230fae12d426780c2804f0f3c1fd83e90afa006c2158061247a121c972802725d61ea49248039099e030c0c480b907aa013c8cb804b0a81013e479805720a500e63678645007247a420190b080070f3c2be80430c5e119c0a2818707720b0c001810b0d56027a024c005009e0124033404f82f2001430d805f00ce01ac05d804f07f6021a035c0250605019e317831b08ce1624361838b02c216d2030d1f3234602048f5405f800a012402f80bb07f6013c02b919c80bf001402480d0809f00747e580811fa5012618d862f0b12010c012846706224af41dc839500920e5c04e85b50aae18f2024c38b0ad210ea00bc0f9000b005c0888004802f005c002859500920c5c012805f00c2001402780d3011901860028595009e005c399837080bf2034120814e809f04dc4298005009e09dc03683c680930124015404f800a06e400b40498092005c002802f010610a42ca873309b201ea024c005002e00bc2ca8733121e005c002802f0106165439984d90146001421480170b2a1ccc0098e751cf206541178e12808f444413b90d8805f0024152400b8b9e02aa002c02f120a00bc09881031522002c00b80050b261d4c14a84d9008e45e48bb9169059e1f4c934802102b24542023c0170b260a540058753004a15ec2b1801d0fa649a426984cb0c020f6c058815914cd001600b804722f245f402491690cba0184002917b04620b6c0274005a2ee005c012863f0b1e00848a8805f000901868b482cf0fa62a54027c01d0a2d01262ea87d10fb21f2a023c047009e019c14480610092200c1124061845e0124112404f808e005c0308101051201ac31f858f000a06dc02488f3044a08bc28a4049a4fe1ea4948830d0cba4812002c0050c12085c234846b0786013c02480bd02e206fa035c403106e480a030c017004a0f1c035806114d2017e00280070c12085c234846b0786013c024805f02da0a4c04b81dd043a1412035c27f003a134c0af84ca808f011c0338289080601ac18982890aaa29c2035d21706a64862033c27f003a180425586fb0b921832023c01700ce011c1448403242e486c2e48a43061a01c42664067862629a2023ca690baa18b42d68007048a007403c8601095617ec089834f015100c60128562805f04c40a0800b002e00bc018913d2276011c3a980672296211c89f4047a28e44f41d48047227e108489e83a9228e011c89f83a10a51011e0a0913b0016175408d84e3229500c6017812f005e03340988141002e011c033806b0062103a035c6610b9246da018c01700161d4c018406780161d4c0a081f100ce468c17f857b08a64ac47d9800503f64682023c02f019a04c40a08017008e01ac8cf80db233101ae098802f019a011c0358271003a10847db406b875202141eb40478282002c00380170baa046c02391a3020e467a023c0170752002c2ea811b0063138c3cb402f805e011c0988089106605040058017006245548a783db0b8e01ac3a9915901ce424c05b82eb067240b2035c141229e171c1ed9153011648f405b92c70cea0f1a018c017015a024c0058753006200743118fa48063040491e857b258e4ac401891731f4a01ac0fd82830c2e45c2049c3c7012602dc2f18483042211ea056c4d9247a15ec96392b1012600c440a4093810a12da044c131005e038400b80470baa1f6423d404780024342017c17d005e282a018c2cd09ba2642017c047026205f40a0800b002e1ad401787530062022405681010126173c42140ad878e0a2441b91dd023a477a044c141002e002c3a98089051220dc8ee85c900d502260a083c70d2e02dc240861312fe114c00282de8063005c0058753006202142e7863b0b92093c36f82231fcd00c600b800b0ea600c41448837015601ae243928f0f5208941178feb03b63fa2018c00b0ea60f1c05b86130af64ac4035808900621af483981fb075d00c601887c681130014030801908a6182417f8eb080d7194425c82ff03f6114c002906480bf174431680050dfa017c0eb402f808e04c40be8141002e1ad426c806b011200bc049c4830af623644bf87d325620cac21a84b1080a14f4049801d0159024e6c78d8d09c9022641b864e805f00bc1e3406b808e1364098817d004a02140358593247a15ec2b1801d258e1f4c25c8159075d01ae0358085890615ec4bf87d3012501ae0358289106e100c24380711fc901ae00e84b90bee1efc1d74047826205f40a0800b000e005c2ea811b010a011c0f891d50b9201ac8eb928f00320a2477a8587215901ae364808923a1011e09880850016005c2ea811b02fa050403580cf23a647640e7804701ea02bc242862d08a603fa067c131010a01ac00580170baa046c0be87d90f56033c07780f5890e1ea4091824f1332088c7ee40ef8f5601ac023d23d24860f3402340cf8016175408d80070d9218b43de8245247a01e49218113065a0f3432d839f0dca033c8ff869d090a03fa042c01702fa03bc04285c9028207c44f64085802e07c40428141090e1ea407a8289044a4a3c0e040f58af6001c2ea81350016046c0a082ab0d2d02160f8800b0baa046c003808481df002c2ea811b028203bc1f48141000e15ec00e82ab1fa103be00585d502361f6407780f50b92170c00c8f0c81eb001c07a8135247a)))) (q (q (ReplayFast.packedGroup 6 0x7401088310e7e3f32012c0050176164c31985ad078e16ec012857b24d2004c00e8e130e7e386a012c00501760f1c14485930c6616b42eb80b9000e1a6c0128027034e01fc1e586c3065a0574019844b087225440648b41019605dc59e867f04ae026c38f8068804f0a2483b906907b60b6483c86c3073e0f2c39c8eb2802f001400180010262164c31985ad0b76174c05d842b004a009a001c0050036000c50587f0801b136400e88370af606147d54003811a00340008003000a02ec1e3801d002620dc705400d800a006c00680171cb200340248017804a001418d814f001a02cc000400d801a001400d8041106600140068011078e010400d80170806012c3384017804a000c00b800d0082001400883c70b9e15ec3ba82890036057c025804f0076014c06084cf0085014e8fe81691fb1013e00d87048097000c00b800d000a00441e385cf0af61dd4144801b05fa012c38d92908097006c40d870f1fb2197c780404183460012006c003000a00441e38001063600940378019002620dc3b7800c802f001400b801b025e000c002804101760f1c00b8001091e01f41384049800a006c00990e28083005c0028041003604ba020c00306ee005c04c8001008200441e384e1090e212c3a39147051e01cc77882fd003d0106000848f002f005c0018377000a006c2158041017602e41e3804b00921a0c8b28fa3037a40ba024c2e300921e9c02f82611f5d0126934873f105d010e08781550255010600b80050082010c00d88328087000c0ba80050036010400b9291109e49fc2bd92690092010c1e382f3248a0894117804f09c2066a027c01b1fc1012600d92010516058c7ed4043802e001400d804f0516058c7ef8a510091010602080430bb2000c0ba801700de014c2bd92910eea49a493f884f00220f1c02a9191231e13843e4859d051a043436786cd021e0f6411888f3047e0b74053816680ab0f1c0ba857b24d21cfc8c283571ca9014e0018017002220dc1e34041802e001400d8041106601040018175000a005c2c7804f004a1d8a024cf5d00921f5a027c01b01e5010602185d9000605d400b8005008215ec948801d0eea49a44278059078e013c7d8828d09c21cfc20d86cd251e04348aa83a70149013e0ba857b24d20c7417e80c5051a1cfc947918d0ed24552024c4cf01d1010e0018175000a005c024804b252249fc008804f003a010a027c37707ee0382025c003002e00441e38175032101260018377000a00442eb80170b1e177402081752522007493f8043887e01c2020c58f000600441e381750061004602c80048007000c00889130092001400180430022010405d83c70172037400d804b22ba45cc8b5805322e23e948188489060d012e14480ab090e4a3c3d4804a8083001400180110086012402083c7009e02ac40a4041800a000c0208042809f013c40a40539036203a027c4870f520a24947804b844a08bc7f4881b06f501062e88635003624844f584ff0082035403284bb01421c0c048847305fa0b22021c0030022244c0018011000a010c05d83c7009202e400d8053032245748ba917322de01748184049800a000c008806a8087000c008804301ca4392021c0030022001400d8067102a000c00880530086001400d8067090e1ea4024828b02c6151c7e240498d7e4782021c0050036000c008806700730bf40474011800a00e427d8011009100e600b80050086104400286c70086005c2e9831b007216242238049840a12ca01cc58f01e202e400d842b0092012c33c80390b8a169c09491811f560d4439840398be200e2025c0b9017610ac243804b0f52017c0279092809301242e480210251012605c80bb003610ac91e857b090e490c97587d30f520124145807311e60894117849b09521a3c32240498092018402a82f280c323cc112822f1ed9015605a82890912264c862404987f623cc82c40438086006c02a4039a2b640fc8c283510e15000e00280030072006c033890f0e2600143d48049241a45b44cc906101420f1c16b8fe480932054002840300b20f1a01cc639000a006c02180390c6a175427d87ff017e06240da80b900d900e6002801b00721b1c02480cd120e48f49218147039e007403c85208093006c03080b90176006c1188039090e01243d4801d00e101e628e8fc080e33ec42ce8f7080c300e400091032212440488390d10e1a0a2c373882d109e1b2a001c00300c221148894061800a006c02186c70172018431a85d509f602fc0c481b500db0fd413d856d05c9018600286c7017202ec00d80610a6a00e400d80490ef901860009104800701b4001806106e101b60018061000a01ae00d8067800243ea030c0050c5e006c2ea84fb07221ffc0218333017e17a40da80b907ea09ec2b684630b46019425f87010fd208f417d872d052e0422027c0b9003610ac025805f009e425202fc261051a23cc28b404fa1360794804404b9f6206f481f4049890e1ea4024828b010208941178f651ffa3fe40718fd880931e041448403023e4a0201cc8df024d000e00b80210005009e2b1801d099602043c04003802e001400180270b1e00e48ed91e1233202048a740398c5e119c01c844d08920cb405d85270a12159c085403988ce14cc0c6810a804f005c00180050c5e0c6c4bc4003800a10ac0218049079e) (ReplayFast.packedGroup 5 0x1c3402b8603030622e200bc199005a165400d813f06ca062c0c982f70942189c5438120801f008400785950b921dc2007c59501be1724016801d090e1d1c28f8fd3006e003c0f540118fee00b419b8011000e004c7278e550b96008a007c3170ba60eec3ad873d06820fb2003c007001e214a00ac0290ed9003e003859e8017002c00a400da33e46740e7851e801700b401b84a2800f002c00387f08017001c5054009877615d2003c0270012002c00381431bed001e003802d05aa078c01183370055002e0138009005e00ac003800d0dd610a400580230026005a006c429000e003401180390492003a00bc0351cf1003e3bd84d4801b002c003c14100660ca4019814104aa1754003854307aa00cc0a0800f09da27b42e481ef002e13b42ca829508ba00340098030802f00e412484d5002606c2007c03308d900260138009001e044401280fb1e5209dc790802d10ee3a2400b86eb1e5e016c1fc8f3100ea17b479640179e52005c2e7803d101a018a01ecf2d1d123cbc3268f30804b03ec01680250dd60abc08b8877066e0f1c01c8023049217e47a74025805a009443b83c704ee078a012c03d004a005c011403d8b9e009600c8e8c801f002407d802d006e045a004c111004e00240078025005a0c5c259811504ee1d7c1e3400f80120d0a006c0d9082500260888027001e00b4006803d0012011c04a83c6807b391471e81ef04da0144721400d805a16540098337001a023c73c86e910ee0f1a01dc5cf004500d60068e77039e153200bc02d0036277c4e788270ded003e0168595006e005c01a8039049200ec01e800f0dde3ad201dc013007500f6016859501d6391201dc03b003237ca01dc5c903de215414480191bd500e6016859502a603b201ac01701ad00ce2ca80070baa1d742a183f10e461c4422a40319cd639a47128e310d22067c4cc4027906a04da012c02d0605005e3ae802d0b2a006c2ea8741027e0d944ef89cf031e18c40c9803c802300b401b847a801b034c011880d0f99000e0468003000a005c000801101760f1c013802501c2164c19982410019009601380050006005c2c983330049009e0028003002e004405d83c70002009c0158593048200740098e1b032e0b640c28ffb0f261522013c593000a0ccc1b840118002004407082fd08f5009640a80008023005c0018011078e000401285cf0b2600c2012c0050b260ccc4188593000a0ccc01c40178262000400b8025004e001405d83c7003a3eac03e8fa4804f005c1718000804b005c0708005002e0004063847a802f000c2c980050c6604c42d685bb0176000401a8017078e00940bd857b24d2)) (q (ReplayFast.packedGroup 4 0x4c00e80f7002a0e1c70d83a11c090026009801d0016001c70d8009001e004402287a28023393c1638e7c801f001c00580090026007470580111c4100260098315001e00243a9808f107639ca007c01d0026386c01f800f03de48f492181c31c31003e009800f1c9d004614582c700ae3fe2007c575077a00646f7400b811a116c00580771069002e41a8013003a100c1a180f7068a3862003c02f0016279400582870016001c00e8fdb1fc20b1c7d1400d877a13f40d08a2f10260672005c00f001a001c008800b1e8e3d0c2e6801b05ea3d12006c00f002e003c00d89030042004c00f800f0022008c0068e5b0402395a006c02d01be008401b919f061a15343a381c9001a174c3254023801e128a00fc00f000e123a008c011001e3ce200bc02d066e007a008c00f0036240c0078011002e003c13880130d0a396a00bc4a3005a00dc00f4011801e001c8a6400f8022008c007800703cd003e0088007001e008c0108013002e00b419b8e6c802f00ec0ab400f8022001c0078016804717343cd4017805a16540d481ae801f0084096828b0b721e4493f878d0d82003c0cc81ef005a1654112822700264a2c115822d049203b4206820d14ea07e40dd821905960b9c1778017004639a4351862b0099008e03a8234802f165c2e480171cd6) (q (ReplayFast.packedGroup 1 0x1400d8a0a8003000c0004005800a0006003800102e602341a1800b0012004c00e8007001a060470d400d81ee00341b840098686001c004800b062a) (ReplayFast.packedGroup 0 0x280f90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36158 : (runProg 6 (evenMask 217) (s36158,get4 s36158 0) p36158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h74 h82 h83 h85 h89 h114 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s36158 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R (R Z7288 u74 74) u119 119),(R u65 Z24 65)⟩,⟨(R u32 Z1215 32),Z5189,(R Z7793 u119 119),(R u32 Z1215 32)⟩,⟨(R Z2028 u119 119),Z5807,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z2808 u51 51),(R (R Z6744 u68 68) u119 119),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z332,Z4688,(R Z7402 u82 82),Z332⟩,⟨(R u96 Z1458 96),Z5391,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,(R Z6000 u68 68),Z2203,Z2203⟩,⟨Z3047,(R (R Z6865 u68 68) u119 119),Z3047,Z3047⟩⟩,⟨⟨Z618,Z4930,(R Z7534 u82 82),Z618⟩,⟨(R u96 Z1647 96),Z5539,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2341,(R Z6232 u74 74),Z2341,Z2341⟩,⟨Z3191,Z7004,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5014,(R (R Z7674 u85 85) u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5700,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2513 113),(R (R Z6520 u89 89) u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R Z7199 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3813,(R Z7315 u82 82),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5236,Z7848,(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),Z5833,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2865,(R (R Z6763 u68 68) u74 74),Z2865,Z2865⟩⟩,⟨⟨Z354,Z4795,(R Z7435 u89 89),Z354⟩,⟨(R (R Z1518 u85 85) u89 89),Z5423,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2238,(R Z6056 u85 85),Z2238,Z2238⟩,⟨Z3078,(R Z6910 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z654,Z4946,(R Z7551 u82 82),Z654⟩,⟨(R (R Z1733 u33 33) u50 50),Z5565,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6312,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3235,(R Z7068 u82 82),Z3235,Z3235⟩⟩,⟨⟨(R u83 Z979 83),Z5044,(R Z7694 u89 89),(R u83 Z979 83)⟩,⟨Z1927,Z5727,Z1927,Z1927⟩,⟨(R (R Z2649 u50 50) u51 51),Z6572,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3555,(R (R Z7228 u74 74) u85 85),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3855,(R Z7343 u89 89),(R u65 Z231 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5288,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2121,Z5859,Z2121,Z2121⟩,⟨Z2965,(R (R Z6800 u68 68) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z472,Z4875,Z7466,Z472⟩,⟨(R u96 Z1557 96),Z5463,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z6112,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3115,(R Z6942 u119 119),Z3115,Z3115⟩⟩,⟨⟨Z692,Z4972,(R (R Z7636 u85 85) u89 89),Z692⟩,⟨Z1798,Z5602,Z1798,Z1798⟩,⟨(R u48 Z2405 48),(R Z6372 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3320,(R Z7118 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z1064 u17 17),Z5087,(R (R Z7714 u89 89) u119 119),(R Z1064 u17 17)⟩,⟨Z1960,Z5747,Z1960,Z1960⟩,⟨(R u49 Z2687 49),Z6636,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3617,(R (R Z7247 u74 74) u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z289,Z3875,Z7372,Z289⟩,⟨(R u32 Z1414 32),Z5336,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z5930,Z2164,Z2164⟩,⟨Z3005,(R (R Z6837 u68 68) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z560,Z4908,(R (R Z7512 u82 82) u89 89),Z560⟩,⟨(R u96 Z1600 96),Z5502,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2315,(R (R Z6180 u74 74) u82 82),Z2315,Z2315⟩,⟨Z3156,(R Z6979 u85 85),Z3156,Z3156⟩⟩,⟨⟨Z743,Z4992,(R Z7655 u85 85),Z743⟩,⟨Z1845,Z5653,Z1845,Z1845⟩,⟨(R u48 Z2465 48),(R Z6460 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3397,(R Z7181 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5153,Z7747,(R (R Z1144 u82 82) u85 85)⟩,⟨Z1992,Z5778,Z1992,Z1992⟩,⟨Z2754,(R Z6700 u119 119),Z2754,Z2754⟩,⟨Z3670,(R Z7264 u74 74),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7295 u85 85),(R u65 Z30 65)⟩,⟨(R u32 Z1221 32),Z5196,(R Z7804 u119 119),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z5813,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,(R (R (R Z6750 u68 68) u74 74) u82 82),Z2840,Z2840⟩⟩,⟨⟨Z336,Z4732,(R Z7406 u82 82),Z336⟩,⟨Z1483,Z5404,Z1483,Z1483⟩,⟨Z2209,(R (R Z6016 u68 68) u119 119),Z2209,Z2209⟩,⟨Z3051,(R Z6887 u82 82),Z3051,Z3051⟩⟩,⟨⟨Z634,Z4934,(R Z7538 u82 82),Z634⟩,⟨(R u96 Z1652 96),Z5547,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2345,Z6256,Z2345,Z2345⟩,⟨Z3210,Z7017,Z3210,Z3210⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5018,(R Z7680 u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1901,Z5706,Z1901,Z1901⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6533,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3496,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3824,(R Z7319 u82 82),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1307,Z5257,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z5842,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2891 u119 119),(R Z6774 u68 68),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z374,Z4812,(R (R Z7440 u89 89) u119 119),Z374⟩,⟨(R u32 Z1522 32),Z5434,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,Z6068,Z2242,Z2242⟩,⟨Z3092,(R Z6916 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z660,Z4950,(R (R Z7557 u82 82) u119 119),Z660⟩,⟨(R (R Z1761 u66 66) u114 114),Z5577,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2377 112),Z6328,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3258 u119 119),(R Z7087 u82 82),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z5051,(R Z7698 u89 89),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1932,Z5731,Z1932,Z1932⟩,⟨Z2664,(R Z6588 u119 119),Z2664,Z2664⟩,⟨Z3561,(R (R Z7233 u74 74) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z247,Z3861,(R (R Z7349 u89 89) u119 119),Z247⟩,⟨Z1360,Z5297,Z1360,Z1360⟩,⟨Z2130,Z5863,Z2130,Z2130⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6804 u68 68) u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z519,Z4888,Z7481,Z519⟩,⟨(R u96 Z1561 96),Z5475,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),Z6136,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3125,(R Z6952 u82 82),Z3125,Z3125⟩⟩,⟨⟨Z697,Z4976,(R (R Z7640 u85 85) u89 89),Z697⟩,⟨Z1814,Z5623,Z1814,Z1814⟩,⟨(R u48 Z2411 48),(R Z6380 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,Z7128,Z3331,Z3331⟩⟩,⟨⟨Z1095,Z5101,(R Z7726 u89 89),Z1095⟩,⟨Z1968,Z5751,Z1968,Z1968⟩,⟨(R u49 Z2694 49),Z6652,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3632,(R Z7251 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3879,Z7376,(R Z296 u66 66)⟩,⟨(R u32 Z1430 32),Z5365,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z5950,Z2176,Z2176⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6845 u68 68),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z564,Z4913,(R (R Z7516 u82 82) u89 89),Z564⟩,⟨(R u96 Z1604 96),Z5507,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,(R Z6194 u74 74),Z2327,Z2327⟩,⟨Z3164,(R Z6983 u89 89),Z3164,Z3164⟩⟩,⟨⟨Z761,Z4996,(R Z7660 u85 85),Z761⟩,⟨Z1852,Z5660,Z1852,Z1852⟩,⟨(R u112 Z2474 112),(R Z6476 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3432,(R Z7185 u74 74),Z3432,Z3432⟩⟩,⟨⟨Z1148,Z5163,(R Z7759 u119 119),Z1148⟩,⟨Z1999,Z5784,Z1999,Z1999⟩,⟨(R Z2759 u50 50),(R (R Z6714 u68 68) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3680,(R Z7269 u74 74),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3767,Z7306,(R u2 (R u1 Z37 1) 2)⟩,⟨(R u96 Z1236 96),Z5213,(R Z7812 u119 119),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z5823,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2846,(R (R Z6755 u68 68) u74 74),Z2846,Z2846⟩⟩,⟨⟨Z344,Z4750,(R (R Z7423 u85 85) u89 89),Z344⟩,⟨Z1489,Z5411,Z1489,Z1489⟩,⟨Z2224,Z6032,Z2224,Z2224⟩,⟨Z3056,(R Z6901 u74 74),Z3056,Z3056⟩⟩,⟨⟨Z645,Z4938,(R (R Z7542 u82 82) u119 119),Z645⟩,⟨(R u96 Z1657 96),Z5555,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2349 48),Z6276,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3224,Z7029,Z3224,Z3224⟩⟩,⟨⟨(R u2 Z900 2),Z5028,(R (R Z7684 u85 85) u119 119),(R u2 Z900 2)⟩,⟨Z1911,Z5714,Z1911,Z1911⟩,⟨(R u113 Z2615 113),Z6540,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3522,(R (R Z7208 u74 74) u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3829,(R Z7335 u85 85),(R u2 Z153 2)⟩,⟨Z1316,Z5265,Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5850,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2930 113),(R Z6783 u68 68),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z403,Z4824,(R Z7449 u119 119),Z403⟩,⟨(R u32 Z1532 32),Z5441,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),Z6080,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3103,Z6930,Z3103,Z3103⟩⟩,⟨⟨Z666,Z4957,(R (R Z7561 u82 82) u119 119),Z666⟩,⟨Z1770,Z5581,Z1770,Z1770⟩,⟨(R u112 Z2387 112),Z6348,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7091 u82 82) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1002,Z5055,(R Z7703 u89 89),Z1002⟩,⟨Z1946,Z5739,Z1946,Z1946⟩,⟨(R Z2675 u114 114),Z6604,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3578,(R (R Z7237 u74 74) u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z267,Z3866,Z7355,Z267⟩,⟨Z1379,Z5306,Z1379,Z1379⟩,⟨Z2135,Z5867,Z2135,Z2135⟩,⟨Z2985,(R (R Z6824 u68 68) u85 85),Z2985,Z2985⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4898,(R (R Z7503 u82 82) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z5479,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2300,Z6152,Z2300,Z2300⟩,⟨Z3138,(R Z6956 u82 82),Z3138,Z3138⟩⟩,⟨⟨Z721,Z4980,(R Z7645 u85 85),Z721⟩,⟨Z1821,Z5643,Z1821,Z1821⟩,⟨(R u112 Z2431 112),(R Z6391 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3339,(R Z7148 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z1104,Z5120,Z7735,Z1104⟩,⟨Z1974,Z5764,Z1974,Z1974⟩,⟨(R u113 Z2712 113),Z6668,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3647,(R Z7255 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z308,Z3884,Z7391,Z308⟩,⟨(R u96 Z1444 96),Z5372,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),(R (R Z5964 u68 68) u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3030,(R (R Z6852 u68 68) u119 119),Z3030,Z3030⟩⟩,⟨⟨Z588,Z4922,(R (R Z7521 u82 82) u89 89),Z588⟩,⟨(R u96 Z1608 96),Z5521,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2332,(R Z6204 u74 74),Z2332,Z2332⟩,⟨Z3168,(R (R Z6988 u89 89) u119 119),Z3168,Z3168⟩⟩,⟨⟨Z768,Z5001,(R Z7664 u85 85),Z768⟩,⟨(R Z1866 u68 68),Z5679,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2479 112),(R Z6492 u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3443,(R (R Z7190 u74 74) u85 85),Z3443,Z3443⟩⟩,⟨⟨(R Z1170 u19 19),Z5177,(R Z7765 u119 119),(R Z1170 u19 19)⟩,⟨Z2014,Z5788,Z2014,Z2014⟩,⟨(R Z2783 u114 114),(R Z6721 u68 68),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3704,(R Z7275 u74 74),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3774,(R Z7311 u82 82),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1244 96),Z5227,Z7824,(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z5827,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2856,(R (R Z6759 u68 68) u74 74),Z2856,Z2856⟩⟩,⟨⟨Z349,Z4780,(R Z7427 u85 85),Z349⟩,⟨(R (R Z1514 u85 85) u89 89),Z5416,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2232,Z6040,Z2232,Z2232⟩,⟨Z3067,(R (R Z6906 u74 74) u89 89),Z3067,Z3067⟩⟩,⟨⟨Z650,Z4942,(R Z7546 u82 82),Z650⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5561,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2359 48),Z6292,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3229,(R Z7044 u74 74),Z3229,Z3229⟩⟩,⟨⟨(R u83 Z969 83),Z5034,(R Z7689 u89 89),(R u83 Z969 83)⟩,⟨Z1920,Z5721,Z1920,Z1920⟩,⟨Z2645,(R Z6556 u119 119),Z2645,Z2645⟩,⟨Z3533,(R (R Z7212 u74 74) u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z161,Z3842,(R (R Z7339 u85 85) u119 119),Z161⟩,⟨Z1330,Z5273,Z1330,Z1330⟩,⟨Z2113,Z5855,Z2113,Z2113⟩,⟨Z2946,(R (R Z6796 u68 68) u82 82),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),Z4858,Z7454,(R u65 Z447 65)⟩,⟨(R u96 Z1547 96),Z5456,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z6096,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3108,(R Z6935 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z670,Z4968,(R Z7566 u82 82),Z670⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5585,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2401,(R Z6364 u82 82),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7107 u85 85) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u83 Z1022 83),Z5061,(R Z7709 u89 89),(R u83 Z1022 83)⟩,⟨Z1955,Z5743,Z1955,Z1955⟩,⟨(R Z2680 u114 114),Z6620,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3613,(R (R Z7241 u74 74) u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z282,Z3871,Z7361,Z282⟩,⟨(R u83 Z1404 83),Z5312,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2146,Z5871,Z2146,Z2146⟩,⟨(R Z2996 u114 114),(R (R Z6830 u68 68) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z550,Z4903,(R (R (R Z7508 u82 82) u85 85) u119 119),Z550⟩,⟨(R u32 Z1580 32),Z5493,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2310,Z6168,Z2310,Z2310⟩,⟨Z3152,(R Z6973 u85 85),Z3152,Z3152⟩⟩,⟨⟨Z737,Z4986,(R Z7650 u85 85),Z737⟩,⟨Z1832,Z5647,Z1832,Z1832⟩,⟨(R u112 Z2435 112),(R Z6400 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3388,(R (R Z7177 u74 74) u89 89),Z3388,Z3388⟩⟩,⟨⟨Z1137,Z5137,Z7739,Z1137⟩,⟨Z1988,Z5774,Z1988,Z1988⟩,⟨Z2734,Z6684,Z2734,Z2734⟩,⟨Z3663,(R Z7260 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4068,Z7396,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5378,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2192,(R (R Z5988 u68 68) u89 89),Z2192,Z2192⟩,⟨Z3041,(R (R Z6859 u68 68) u119 119),Z3041,Z3041⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4926,(R Z7530 u82 82),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1643 96),Z5534,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2336,(R (R Z6217 u74 74) u119 119),Z2336,Z2336⟩,⟨Z3181,(R Z6997 u119 119),Z3181,Z3181⟩⟩,⟨⟨Z774,Z5009,(R (R Z7669 u85 85) u119 119),Z774⟩,⟨Z1873,Z5692,Z1873,Z1873⟩,⟨(R u112 Z2487 112),(R Z6508 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3452,(R Z7194 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5185,Z7780,(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2024 u119 119),Z5795,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2795,(R (R Z6736 u68 68) u85 85),Z2795,Z2795⟩,⟨Z3710,(R (R Z7283 u74 74) u119 119),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R (R Z7289 u74 74) u119 119),(R u65 Z25 65)⟩,⟨(R u32 Z1216 32),Z5191,Z7798,(R u32 Z1216 32)⟩,⟨(R Z2029 u119 119),Z5809,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z2809 u51 51),(R Z6745 u68 68),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z333,Z4716,(R Z7403 u82 82),Z333⟩,⟨Z1466,Z5393,Z1466,Z1466⟩,⟨Z2204,(R Z6004 u68 68),Z2204,Z2204⟩,⟨Z3048,(R (R Z6874 u68 68) u119 119),Z3048,Z3048⟩⟩,⟨⟨Z621,Z4931,(R (R Z7535 u82 82) u119 119),Z621⟩,⟨(R u96 Z1648 96),Z5540,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2342,Z6236,Z2342,Z2342⟩,⟨Z3192,(R Z7005 u119 119),Z3192,Z3192⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5015,(R Z7676 u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5702,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2515 113),(R Z6524 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R Z7200 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R (R Z7316 u82 82) u119 119),(R u65 Z125 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5247,(R Z7851 u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z5834,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2866,(R (R Z6765 u68 68) u82 82),Z2866,Z2866⟩⟩,⟨⟨Z359,Z4798,(R Z7436 u89 89),Z359⟩,⟨Z1519,Z5427,Z1519,Z1519⟩,⟨Z2239,(R Z6060 u89 89),Z2239,Z2239⟩,⟨Z3080,(R Z6912 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z656,Z4947,(R (R Z7553 u82 82) u119 119),Z656⟩,⟨Z1749,Z5569,Z1749,Z1749⟩,⟨(R u48 Z2364 48),Z6316,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3236,(R (R Z7083 u82 82) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u83 Z980 83),Z5045,(R Z7695 u89 89),(R u83 Z980 83)⟩,⟨Z1929,Z5728,Z1929,Z1929⟩,⟨(R (R Z2650 u50 50) u51 51),Z6576,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3557,(R (R Z7229 u74 74) u85 85),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3858,(R Z7344 u89 89),(R u65 Z233 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5289,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2122,Z5860,Z2122,Z2122⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6801 u68 68) u82 82),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z475,Z4879,Z7469,Z475⟩,⟨(R u96 Z1558 96),Z5464,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),(R Z6124 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3119,(R (R Z6947 u82 82) u85 85),Z3119,Z3119⟩⟩,⟨⟨Z693,Z4973,(R (R Z7637 u85 85) u89 89),Z693⟩,⟨Z1800,Z5605,Z1800,Z1800⟩,⟨(R u48 Z2407 48),(R Z6373 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3322,(R Z7120 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5091,(R Z7717 u89 89),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1962,Z5748,Z1962,Z1962⟩,⟨(R u49 Z2688 49),(R Z6640 u119 119),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3618,(R Z7248 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z293,Z3876,(R Z7373 u119 119),Z293⟩,⟨(R u32 Z1419 32),Z5337,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,Z5934,Z2165,Z2165⟩,⟨Z3006,(R Z6840 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z561,Z4909,(R (R Z7513 u82 82) u89 89),Z561⟩,⟨(R u96 Z1601 96),Z5503,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2318,(R (R Z6186 u74 74) u85 85),Z2318,Z2318⟩,⟨Z3157,(R Z6980 u85 85),Z3157,Z3157⟩⟩,⟨⟨Z747,Z4993,(R (R Z7656 u85 85) u119 119),Z747⟩,⟨Z1846,Z5657,Z1846,Z1846⟩,⟨(R u48 Z2471 48),(R Z6464 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3399,(R Z7182 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R Z1145 u85 85),Z5156,Z7748,(R Z1145 u85 85)⟩,⟨Z1993,Z5780,Z1993,Z1993⟩,⟨(R Z2755 u50 50),Z6704,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3672,(R Z7265 u74 74),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7296 u89 89),(R u65 Z32 65)⟩,⟨(R u96 Z1229 96),Z5197,(R Z7808 u119 119),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z5814,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2841,(R (R (R Z6752 u68 68) u74 74) u85 85),Z2841,Z2841⟩⟩,⟨⟨Z340,Z4734,(R (R Z7407 u82 82) u119 119),Z340⟩,⟨Z1484,Z5405,Z1484,Z1484⟩,⟨Z2217,(R Z6020 u68 68),Z2217,Z2217⟩,⟨Z3052,(R Z6889 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4935,(R Z7539 u82 82),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),Z5548,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2346,Z6264,Z2346,Z2346⟩,⟨Z3211,(R Z7018 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5019,(R Z7681 u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1905,Z5707,Z1905,Z1905⟩,⟨(R u113 Z2603 113),Z6536,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3510,(R (R Z7205 u74 74) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R (R Z7332 u85 85) u89 89),(R u65 Z129 65)⟩,⟨Z1309,Z5258,Z1309,Z1309⟩,⟨Z2083,Z5846,Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R (R Z6775 u68 68) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z377,Z4818,(R Z7442 u89 89),Z377⟩,⟨(R u32 Z1523 32),Z5436,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),Z6072,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3094,Z6917,Z3094,Z3094⟩⟩,⟨⟨Z663,Z4951,(R Z7558 u82 82),Z663⟩,⟨(R (R Z1762 u66 66) u114 114),Z5578,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2378 112),Z6332,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3261 u119 119),(R Z7088 u82 82),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z5052,(R Z7700 u89 89),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1934,Z5734,Z1934,Z1934⟩,⟨Z2671,Z6592,Z2671,Z2671⟩,⟨Z3564,(R (R (R Z7234 u74 74) u85 85) u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z261,Z3862,(R Z7351 u89 89),Z261⟩,⟨Z1363,Z5299,Z1363,Z1363⟩,⟨Z2131,Z5864,Z2131,Z2131⟩,⟨Z2976,(R (R Z6805 u68 68) u82 82),Z2976,Z2976⟩⟩,⟨⟨Z522,Z4895,Z7482,Z522⟩,⟨Z1572,Z5476,Z1572,Z1572⟩,⟨(R u112 Z2286 112),Z6140,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3127 u57 57),(R Z6953 u82 82),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z705,Z4977,(R (R Z7641 u85 85) u89 89),Z705⟩,⟨Z1815,Z5624,Z1815,Z1815⟩,⟨(R u112 Z2428 112),(R Z6384 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3333,Z7130,Z3333,Z3333⟩⟩,⟨⟨Z1099,Z5107,(R (R Z7729 u89 89) u119 119),Z1099⟩,⟨Z1969,Z5752,Z1969,Z1969⟩,⟨(R u49 Z2698 49),Z6656,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3639,(R Z7252 u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3880,Z7380,(R Z298 u66 66)⟩,⟨(R u32 Z1431 32),Z5367,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,(R Z5956 u68 68),Z2179,Z2179⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6846 u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4915,(R (R (R Z7518 u82 82) u89 89) u119 119),Z567⟩,⟨(R u96 Z1605 96),Z5508,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2328,(R Z6196 u74 74),Z2328,Z2328⟩,⟨Z3165,(R Z6984 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z763,Z4997,(R Z7661 u85 85),Z763⟩,⟨Z1856,Z5661,Z1856,Z1856⟩,⟨(R u112 Z2475 112),(R (R Z6480 u85 85) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3433,(R Z7186 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z1152,Z5164,Z7761,Z1152⟩,⟨Z2004,Z5785,Z2004,Z2004⟩,⟨Z2768,(R Z6716 u68 68),Z2768,Z2768⟩,⟨Z3699,(R Z7270 u74 74),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3769,(R (R Z7308 u82 82) u85 85),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1238 96),Z5217,(R Z7813 u119 119),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z5824,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2847,(R (R Z6756 u68 68) u74 74),Z2847,Z2847⟩⟩,⟨⟨Z346,Z4767,(R Z7424 u85 85),Z346⟩,⟨Z1502,Z5413,Z1502,Z1502⟩,⟨Z2226,(R Z6034 u74 74),Z2226,Z2226⟩,⟨Z3060,(R Z6902 u74 74),Z3060,Z3060⟩⟩,⟨⟨Z646,Z4939,(R Z7543 u82 82),Z646⟩,⟨(R u96 Z1658 96),Z5557,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2350 48),(R Z6280 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3225,Z7030,Z3225,Z3225⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5030,(R Z7686 u85 85),(R (R Z905 u17 17) u50 50)⟩,⟨Z1912,Z5715,Z1912,Z1912⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6544,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3524,(R (R Z7209 u74 74) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3830,(R Z7336 u85 85),(R u2 Z154 2)⟩,⟨Z1317,Z5266,Z1317,Z1317⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5851,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),(R Z6785 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z404 u68 68),Z4825,Z7451,(R Z404 u68 68)⟩,⟨(R u32 Z1534 32),Z5442,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6084,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3104,Z6931,Z3104,Z3104⟩⟩,⟨⟨Z667,Z4965,(R (R Z7562 u82 82) u119 119),Z667⟩,⟨(R (R Z1786 u33 33) u51 51),Z5582,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2388 112),(R (R Z6356 u82 82) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7092 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1005,Z5056,(R Z7704 u89 89),Z1005⟩,⟨Z1950,Z5740,Z1950,Z1950⟩,⟨(R Z2676 u114 114),Z6608,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3579,(R (R Z7238 u74 74) u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z276,Z3868,Z7357,Z276⟩,⟨(R Z1385 u19 19),Z5307,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2136,Z5868,Z2136,Z2136⟩,⟨Z2988,(R (R Z6827 u68 68) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4900,(R (R Z7504 u82 82) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z5480,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2306,(R Z6156 u119 119),Z2306,Z2306⟩,⟨Z3145,(R Z6957 u82 82),Z3145,Z3145⟩⟩,⟨⟨(R Z723 u74 74),Z4981,(R Z7647 u85 85),(R Z723 u74 74)⟩,⟨Z1822,Z5644,Z1822,Z1822⟩,⟨(R u112 Z2432 112),(R Z6392 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3341,(R Z7173 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z1105,Z5125,Z7736,Z1105⟩,⟨Z1976,Z5765,Z1976,Z1976⟩,⟨(R u113 Z2713 113),Z6672,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,(R Z7256 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z309,Z3885,(R Z7392 u119 119),Z309⟩,⟨(R u96 Z1445 96),Z5374,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2188 u74 74),(R (R Z5974 u68 68) u82 82),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3031,(R Z6856 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z590,Z4923,(R Z7522 u82 82),Z590⟩,⟨(R u32 Z1629 32),Z5526,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2333,(R Z6208 u74 74),Z2333,Z2333⟩,⟨Z3175,(R Z6991 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z771,Z5002,(R Z7665 u85 85),Z771⟩,⟨(R Z1869 u68 68),Z5681,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2481 112),(R Z6496 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3446,(R (R Z7191 u74 74) u89 89),Z3446,Z3446⟩⟩,⟨⟨(R Z1173 u19 19),Z5179,Z7768,(R Z1173 u19 19)⟩,⟨Z2016,Z5791,Z2016,Z2016⟩,⟨(R Z2785 u114 114),(R (R Z6727 u68 68) u119 119),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3706,(R Z7276 u74 74),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3793,(R Z7312 u82 82),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1245 96),Z5231,Z7825,(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z5830,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2861,(R (R (R Z6760 u68 68) u74 74) u119 119),Z2861,Z2861⟩⟩,⟨⟨Z351,Z4781,(R Z7428 u85 85),Z351⟩,⟨(R Z1515 u89 89),Z5417,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2235,Z6044,Z2235,Z2235⟩,⟨Z3068,(R Z6907 u74 74),Z3068,Z3068⟩⟩,⟨⟨Z651,Z4943,(R Z7547 u82 82),Z651⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5562,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2360 48),(R Z6296 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3232,(R Z7045 u74 74),Z3232,Z3232⟩⟩,⟨⟨(R u83 Z970 83),Z5035,(R Z7690 u89 89),(R u83 Z970 83)⟩,⟨Z1922,Z5722,Z1922,Z1922⟩,⟨Z2646,Z6560,Z2646,Z2646⟩,⟨Z3536,(R (R Z7213 u74 74) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3847,(R Z7340 u85 85),(R u65 Z221 65)⟩,⟨Z1333,Z5276,Z1333,Z1333⟩,⟨Z2115,Z5856,Z2115,Z2115⟩,⟨Z2958,(R (R Z6797 u68 68) u82 82),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z450 65),Z4860,Z7456,(R u65 Z450 65)⟩,⟨(R u96 Z1548 96),Z5458,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z6100,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,Z6936,Z3109,Z3109⟩⟩,⟨⟨Z671,Z4969,(R (R Z7633 u85 85) u89 89),Z671⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5586,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2402 48),(R Z6365 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7110 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u83 Z1024 83),Z5067,(R Z7710 u89 89),(R u83 Z1024 83)⟩,⟨Z1956,Z5744,Z1956,Z1956⟩,⟨Z2681,Z6624,Z2681,Z2681⟩,⟨Z3614,(R (R Z7243 u74 74) u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z283,Z3872,Z7363,Z283⟩,⟨(R u83 Z1406 83),Z5323,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2156,Z5872,Z2156,Z2156⟩,⟨(R Z2997 u114 114),(R (R Z6831 u68 68) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z551,Z4904,(R (R Z7509 u82 82) u85 85),Z551⟩,⟨(R u32 Z1581 32),Z5498,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,(R Z6172 u74 74),Z2312,Z2312⟩,⟨Z3153,(R Z6975 u85 85),Z3153,Z3153⟩⟩,⟨⟨Z739,Z4988,(R Z7651 u85 85),Z739⟩,⟨Z1834,Z5648,Z1834,Z1834⟩,⟨(R u112 Z2436 112),(R (R Z6450 u85 85) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3393,(R Z7178 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z1141,Z5143,Z7743,Z1141⟩,⟨Z1989,Z5775,Z1989,Z1989⟩,⟨Z2748,Z6688,Z2748,Z2748⟩,⟨Z3665,(R (R Z7261 u74 74) u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4084,(R (R Z7399 u82 82) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5379,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2193,(R Z5992 u68 68),Z2193,Z2193⟩,⟨Z3044,(R Z6861 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R Z614 u74 74),Z4927,(R Z7531 u82 82),(R Z614 u74 74)⟩,⟨(R u96 Z1644 96),Z5536,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2338,(R (R Z6220 u74 74) u119 119),Z2338,Z2338⟩,⟨Z3184,Z6999,Z3184,Z3184⟩⟩,⟨⟨Z775,Z5010,(R Z7670 u85 85),Z775⟩,⟨(R Z1892 u33 33),Z5694,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6512 u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3454,(R Z7195 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u32 Z1203 32),Z5186,Z7781,(R u32 Z1203 32)⟩,⟨Z2025,Z5800,Z2025,Z2025⟩,⟨Z2796,(R (R Z6737 u68 68) u89 89),Z2796,Z2796⟩,⟨Z3733,(R Z7284 u74 74),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7291 u74 74),(R u65 Z27 65)⟩,⟨(R u32 Z1218 32),Z5192,(R Z7799 u119 119),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z5810,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2810 u51 51),(R (R Z6748 u68 68) u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z334,Z4720,(R Z7404 u82 82),Z334⟩,⟨Z1477,Z5394,Z1477,Z1477⟩,⟨Z2205,(R Z6008 u68 68),Z2205,Z2205⟩,⟨Z3049,(R (R Z6880 u68 68) u119 119),Z3049,Z3049⟩⟩,⟨⟨Z622,Z4932,(R Z7536 u82 82),Z622⟩,⟨(R u96 Z1649 96),Z5541,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2343,(R Z6248 u85 85),Z2343,Z2343⟩,⟨Z3207,Z7007,Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5016,(R Z7677 u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1899,Z5704,Z1899,Z1899⟩,⟨(R u113 Z2516 113),(R Z6528 u89 89),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,(R Z7201 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3821,(R Z7317 u82 82),(R u83 (R u65 Z126 65) 83)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5254,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z5836,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2879,(R Z6769 u68 68),Z2879,Z2879⟩⟩,⟨⟨Z360,Z4802,(R Z7437 u89 89),Z360⟩,⟨(R u32 Z1520 32),Z5429,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2240,Z6062,Z2240,Z2240⟩,⟨Z3081,(R (R Z6913 u74 74) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z657,Z4948,(R Z7554 u82 82),Z657⟩,⟨(R Z1759 u114 114),Z5574,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2375 112),Z6320,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3249,(R Z7085 u82 82),Z3249,Z3249⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z5046,(R Z7696 u89 89),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1930,Z5729,Z1930,Z1930⟩,⟨(R (R Z2651 u50 50) u51 51),Z6580,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3559,(R (R Z7230 u74 74) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3859,(R Z7345 u89 89),(R u65 Z238 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5290,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2125,Z5861,Z2125,Z2125⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z6802 u68 68) u82 82) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z512,Z4880,Z7478,Z512⟩,⟨(R u96 Z1559 96),Z5472,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),(R Z6128 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3120,(R Z6949 u82 82),Z3120,Z3120⟩⟩,⟨⟨Z694,Z4974,(R (R Z7638 u85 85) u89 89),Z694⟩,⟨Z1812,Z5607,Z1812,Z1812⟩,⟨(R u48 Z2409 48),(R Z6375 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3324,(R Z7121 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5093,(R (R Z7723 u89 89) u119 119),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1963,Z5749,Z1963,Z1963⟩,⟨(R u49 Z2692 49),Z6644,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3619,(R Z7249 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3877,Z7374,(R Z294 u66 66)⟩,⟨(R u32 Z1420 32),Z5353,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,(R Z5938 u119 119),Z2167,Z2167⟩,⟨Z3009,(R Z6841 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z562,Z4910,(R (R Z7514 u82 82) u89 89),Z562⟩,⟨(R u96 Z1602 96),Z5505,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2319,(R (R Z6188 u74 74) u85 85),Z2319,Z2319⟩,⟨Z3158,(R Z6981 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z748,Z4994,(R Z7658 u85 85),Z748⟩,⟨Z1847,Z5658,Z1847,Z1847⟩,⟨(R u112 Z2472 112),(R Z6468 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3424,(R Z7183 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5160,(R Z7750 u119 119),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1994,Z5781,Z1994,Z1994⟩,⟨(R Z2756 u50 50),Z6708,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3675,(R Z7267 u74 74),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3764,Z7297,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u96 Z1232 96),Z5198,Z7810,(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z5815,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2843,(R (R (R Z6753 u68 68) u74 74) u89 89),Z2843,Z2843⟩⟩,⟨⟨Z341,Z4737,(R Z7408 u82 82),Z341⟩,⟨Z1485,Z5407,Z1485,Z1485⟩,⟨Z2219,(R Z6024 u68 68),Z2219,Z2219⟩,⟨Z3054,Z6893,Z3054,Z3054⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4936,(R Z7540 u82 82),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1654 96),Z5550,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2347,Z6268,Z2347,Z2347⟩,⟨Z3222,(R Z7027 u119 119),Z3222,Z3222⟩⟩,⟨⟨Z894,Z5020,(R (R Z7682 u85 85) u119 119),Z894⟩,⟨Z1906,Z5712,Z1906,Z1906⟩,⟨(R u113 Z2604 113),Z6537,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3519,(R (R Z7206 u74 74) u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3827,(R Z7333 u85 85),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1312,Z5262,Z1312,Z1312⟩,⟨Z2084,Z5847,Z2084,Z2084⟩,⟨(R u113 Z2924 113),(R Z6778 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z378,Z4822,Z7444,Z378⟩,⟨(R u32 Z1530 32),Z5439,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2248 48),Z6074,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3099,Z6927,Z3099,Z3099⟩⟩,⟨⟨Z664,Z4952,(R Z7559 u82 82),Z664⟩,⟨(R (R Z1763 u66 66) u114 114),Z5579,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2385 112),(R Z6336 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3262 u119 119),(R Z7089 u82 82),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z5053,(R (R Z7701 u89 89) u119 119),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1937,Z5737,Z1937,Z1937⟩,⟨Z2673,Z6596,Z2673,Z2673⟩,⟨Z3566,(R (R Z7235 u74 74) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z262,Z3863,(R Z7352 u89 89),Z262⟩,⟨Z1364,Z5301,Z1364,Z1364⟩,⟨Z2133,Z5865,Z2133,Z2133⟩,⟨Z2978,(R (R Z6819 u68 68) u85 85),Z2978,Z2978⟩⟩,⟨⟨Z531,Z4896,(R Z7484 u119 119),Z531⟩,⟨(R u32 Z1573 32),Z5477,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6144,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3130 u57 57),(R Z6954 u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z706,Z4978,(R (R Z7642 u85 85) u89 89),Z706⟩,⟨Z1817,Z5628,Z1817,Z1817⟩,⟨(R u112 Z2429 112),(R (R Z6388 u82 82) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3335,Z7138,Z3335,Z3335⟩⟩,⟨⟨Z1101,Z5111,(R Z7732 u89 89),Z1101⟩,⟨Z1971,Z5757,Z1971,Z1971⟩,⟨(R u49 Z2699 49),(R Z6660 u119 119),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3644,(R (R Z7253 u74 74) u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3881,(R Z7384 u119 119),(R Z299 u66 66)⟩,⟨(R u32 Z1432 32),Z5368,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,(R Z5960 u68 68),Z2183,Z2183⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6847 u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z569,Z4920,(R (R Z7519 u82 82) u89 89),Z569⟩,⟨(R u96 Z1606 96),Z5514,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2329,(R Z6200 u74 74),Z2329,Z2329⟩,⟨Z3166,(R Z6985 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z765,Z4999,(R Z7662 u85 85),Z765⟩,⟨Z1858,Z5662,Z1858,Z1858⟩,⟨(R u112 Z2477 112),(R Z6484 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3434,(R Z7187 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z1163,Z5168,Z7762,Z1163⟩,⟨Z2007,Z5786,Z2007,Z2007⟩,⟨(R Z2781 u114 114),(R (R Z6717 u68 68) u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3701,(R Z7273 u74 74),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3771,(R (R Z7309 u82 82) u89 89),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1241 96),Z5221,(R Z7814 u119 119),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z5825,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2852,(R (R Z6757 u68 68) u74 74),Z2852,Z2852⟩⟩,⟨⟨Z347,Z4770,(R Z7425 u85 85),Z347⟩,⟨Z1508,Z5414,Z1508,Z1508⟩,⟨Z2229,(R Z6035 u74 74),Z2229,Z2229⟩,⟨Z3061,(R (R Z6903 u74 74) u82 82),Z3061,Z3061⟩⟩,⟨⟨Z647,Z4940,(R Z7544 u82 82),Z647⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2351 48),Z6284,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3226,(R Z7033 u119 119),Z3226,Z3226⟩⟩,⟨⟨(R u83 Z967 83),Z5031,(R Z7687 u85 85),(R u83 Z967 83)⟩,⟨Z1918,Z5716,Z1918,Z1918⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6548,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3525,(R (R Z7210 u74 74) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z158,Z3831,(R Z7337 u85 85),Z158⟩,⟨Z1327,Z5267,Z1327,Z1327⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5852,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),(R (R (R Z6794 u68 68) u82 82) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z405 u68 68),Z4848,Z7452,(R Z405 u68 68)⟩,⟨(R u32 Z1535 32),Z5453,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),(R Z6088 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,(R Z6932 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z668,Z4966,(R (R Z7563 u82 82) u119 119),Z668⟩,⟨(R (R Z1787 u3 3) u33 33),Z5583,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2389 112),(R (R Z6360 u82 82) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7093 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1009,Z5058,(R Z7705 u89 89),Z1009⟩,⟨Z1951,Z5741,Z1951,Z1951⟩,⟨(R Z2677 u114 114),Z6612,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3589,(R (R Z7239 u74 74) u89 89),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z277,Z3869,Z7359,Z277⟩,⟨(R u83 Z1394 83),Z5309,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2144,Z5869,Z2144,Z2144⟩,⟨(R Z2993 u114 114),(R (R Z6828 u68 68) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4901,(R (R Z7505 u82 82) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z5484,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2308,Z6160,Z2308,Z2308⟩,⟨Z3147,(R Z6958 u82 82),Z3147,Z3147⟩⟩,⟨⟨Z724,Z4983,(R (R Z7648 u85 85) u119 119),Z724⟩,⟨Z1824,Z5645,Z1824,Z1824⟩,⟨(R u112 Z2433 112),(R Z6396 u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,(R (R Z7174 u74 74) u82 82),Z3384,Z3384⟩⟩,⟨⟨Z1114,Z5126,(R Z7737 u119 119),Z1114⟩,⟨Z1977,Z5767,Z1977,Z1977⟩,⟨(R u113 Z2724 113),(R Z6676 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3656,(R Z7257 u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z310,Z4056,(R Z7393 u119 119),Z310⟩,⟨(R u96 Z1446 96),Z5375,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,(R (R Z5976 u68 68) u82 82),Z2189,Z2189⟩,⟨Z3032,(R Z6857 u68 68),Z3032,Z3032⟩⟩,⟨⟨Z591,Z4924,(R Z7523 u82 82),Z591⟩,⟨(R u32 Z1633 32),Z5529,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2334,(R Z6212 u74 74),Z2334,Z2334⟩,⟨Z3176,Z6992,Z3176,Z3176⟩⟩,⟨⟨Z772,Z5004,(R Z7666 u85 85),Z772⟩,⟨(R Z1870 u68 68),Z5684,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2482 112),(R Z6500 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3447,(R Z7192 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u83 Z1180 83),Z5182,Z7769,(R u83 Z1180 83)⟩,⟨Z2018,Z5792,Z2018,Z2018⟩,⟨(R Z2786 u114 114),(R (R Z6731 u68 68) u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3707,(R Z7277 u74 74),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3794,(R Z7313 u82 82),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u96 Z1247 96),Z5232,(R Z7829 u119 119),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z5831,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2862,(R (R Z6761 u68 68) u74 74),Z2862,Z2862⟩⟩,⟨⟨Z352,Z4782,(R (R Z7430 u85 85) u119 119),Z352⟩,⟨(R Z1516 u85 85),Z5420,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2236,(R Z6046 u82 82),Z2236,Z2236⟩,⟨Z3075,(R Z6908 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z652,Z4944,(R (R Z7548 u82 82) u119 119),Z652⟩,⟨Z1712,Z5563,Z1712,Z1712⟩,⟨(R u48 Z2361 48),(R Z6304 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3233,(R Z7052 u74 74),Z3233,Z3233⟩⟩,⟨⟨(R u83 Z971 83),Z5036,(R Z7692 u89 89),(R u83 Z971 83)⟩,⟨Z1923,Z5723,Z1923,Z1923⟩,⟨Z2647,Z6564,Z2647,Z2647⟩,⟨Z3540,(R (R Z7214 u74 74) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3852,(R Z7341 u85 85),(R u65 Z225 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5281,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2116,Z5857,Z2116,Z2116⟩,⟨Z2959,(R (R Z6798 u68 68) u82 82),Z2959,Z2959⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4867,(R Z7457 u119 119),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1549 96),Z5459,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),(R Z6104 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3113,Z6937,Z3113,Z3113⟩⟩,⟨⟨Z676,Z4970,(R (R Z7634 u85 85) u89 89),Z676⟩,⟨Z1796,Z5587,Z1796,Z1796⟩,⟨(R u48 Z2403 48),(R Z6367 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7113 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5072,(R Z7711 u89 89),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z6628,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3615,(R (R (R Z7244 u74 74) u89 89) u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z287,Z3873,Z7365,Z287⟩,⟨(R Z1409 u89 89),Z5324,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2158,Z5914,Z2158,Z2158⟩,⟨(R Z2998 u114 114),(R (R (R Z6835 u68 68) u89 89) u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z554,Z4905,(R (R Z7510 u82 82) u85 85),Z554⟩,⟨(R u32 Z1582 32),Z5499,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,(R Z6176 u74 74),Z2313,Z2313⟩,⟨Z3154,(R Z6977 u85 85),Z3154,Z3154⟩⟩,⟨⟨Z741,Z4990,(R Z7652 u85 85),Z741⟩,⟨Z1840,Z5649,Z1840,Z1840⟩,⟨(R u112 Z2437 112),(R (R Z6452 u85 85) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3394,(R Z7179 u74 74),Z3394,Z3394⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5146,(R Z7744 u119 119),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1990,Z5776,Z1990,Z1990⟩,⟨Z2749,(R Z6692 u119 119),Z2749,Z2749⟩,⟨Z3666,(R Z7262 u74 74),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z329,Z4168,(R (R Z7400 u82 82) u89 89),Z329⟩,⟨(R u96 Z1456 96),Z5380,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2201,(R Z5993 u68 68),Z2201,Z2201⟩,⟨Z3045,(R Z6862 u68 68),Z3045,Z3045⟩⟩,⟨⟨(R Z616 u68 68),Z4928,(R Z7532 u82 82),(R Z616 u68 68)⟩,⟨(R u96 Z1645 96),Z5537,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2339,(R Z6224 u74 74),Z2339,Z2339⟩,⟨Z3189,Z7000,Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5011,(R Z7671 u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5696,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2511 113),(R Z6516 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,(R Z7197 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R u32 Z1209 32),Z5187,(R Z7787 u119 119),(R u32 Z1209 32)⟩,⟨(R Z2026 u119 119),Z5803,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2797,(R Z6738 u68 68),Z2797,Z2797⟩,⟨Z3735,(R Z7285 u74 74),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7293 u82 82),(R u65 Z28 65)⟩,⟨(R u32 Z1219 32),Z5195,Z7802,(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z5811,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2813 u51 51),(R (R Z6749 u68 68) u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z335,Z4724,(R Z7405 u82 82),Z335⟩,⟨Z1481,Z5402,Z1481,Z1481⟩,⟨Z2208,(R Z6012 u68 68),Z2208,Z2208⟩,⟨Z3050,(R Z6884 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z628,Z4933,(R Z7537 u82 82),Z628⟩,⟨(R u96 Z1651 96),Z5543,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2344,(R Z6252 u89 89),Z2344,Z2344⟩,⟨Z3208,Z7008,Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5017,(R (R Z7678 u85 85) u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1900,Z5705,Z1900,Z1900⟩,⟨(R u113 Z2518 113),(R Z6532 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,(R (R (R Z7203 u74 74) u82 82) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R Z7318 u82 82),(R u65 Z127 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5256,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5837,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2890 u119 119),(R Z6773 u68 68),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z366,Z4804,(R Z7439 u89 89),Z366⟩,⟨(R u32 Z1521 32),Z5430,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2241,Z6064,Z2241,Z2241⟩,⟨Z3086,(R Z6915 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z658,Z4949,(R Z7556 u82 82),Z658⟩,⟨(R Z1760 u66 66),Z5576,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2376 112),Z6324,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3250,(R Z7086 u82 82),Z3250,Z3250⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5050,(R Z7697 u89 89),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1931,Z5730,Z1931,Z1931⟩,⟨(R (R Z2652 u50 50) u51 51),Z6584,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3560,(R (R Z7231 u74 74) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3860,(R Z7348 u89 89),(R Z244 u85 85)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5291,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2128,Z5862,Z2128,Z2128⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6803 u68 68) u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z518,Z4882,Z7480,Z518⟩,⟨(R u96 Z1560 96),Z5473,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),Z6132,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,(R Z6950 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z695,Z4975,(R (R (R Z7639 u85 85) u89 89) u119 119),Z695⟩,⟨Z1813,Z5621,Z1813,Z1813⟩,⟨(R u48 Z2410 48),(R Z6376 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,(R Z7127 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5100,(R Z7725 u89 89),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1967,Z5750,Z1967,Z1967⟩,⟨(R u49 Z2693 49),Z6648,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3620,(R Z7250 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3878,Z7375,(R Z295 u66 66)⟩,⟨(R u32 Z1426 32),Z5362,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z5946,Z2170,Z2170⟩,⟨Z3018,(R (R Z6844 u68 68) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z563,Z4911,(R (R Z7515 u82 82) u89 89),Z563⟩,⟨(R u96 Z1603 96),Z5506,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,(R (R Z6192 u74 74) u89 89),Z2326,Z2326⟩,⟨Z3163,(R Z6982 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z749,Z4995,(R Z7659 u85 85),Z749⟩,⟨Z1850,Z5659,Z1850,Z1850⟩,⟨(R u112 Z2473 112),(R Z6472 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3425,(R (R Z7184 u74 74) u119 119),Z3425,Z3425⟩⟩,⟨⟨(R Z1147 u82 82),Z5161,Z7752,(R Z1147 u82 82)⟩,⟨Z1996,Z5782,Z1996,Z1996⟩,⟨(R Z2757 u50 50),Z6712,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3677,(R (R Z7268 u74 74) u119 119),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3765,(R Z7303 u119 119),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1235 96),Z5211,Z7811,(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z5816,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2844,(R (R Z6754 u68 68) u74 74),Z2844,Z2844⟩⟩,⟨⟨Z342,Z4743,(R Z7410 u82 82),Z342⟩,⟨Z1486,Z5410,Z1486,Z1486⟩,⟨Z2223,(R Z6028 u68 68),Z2223,Z2223⟩,⟨Z3055,Z6896,Z3055,Z3055⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4937,(R Z7541 u82 82),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1656 96),Z5551,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2348,Z6272,Z2348,Z2348⟩,⟨Z3223,Z7028,Z3223,Z3223⟩⟩,⟨⟨(R u2 Z897 2),Z5027,(R (R Z7683 u85 85) u119 119),(R u2 Z897 2)⟩,⟨Z1907,Z5713,Z1907,Z1907⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6539,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3521,(R (R Z7207 u74 74) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3828,(R Z7334 u85 85),(R u2 Z152 2)⟩,⟨Z1315,Z5263,Z1315,Z1315⟩,⟨(R (R Z2105 u9 9) u33 33),Z5849,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2927 113),(R (R Z6779 u68 68) u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z379,Z4823,Z7446,Z379⟩,⟨(R u32 Z1531 32),Z5440,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),Z6076,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,(R Z6928 u119 119),Z3101,Z3101⟩⟩,⟨⟨Z665,Z4956,(R Z7560 u82 82),Z665⟩,⟨Z1765,Z5580,Z1765,Z1765⟩,⟨(R u112 Z2386 112),Z6340,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3264,(R Z7090 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z989,Z5054,(R Z7702 u89 89),Z989⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨Z2674,Z6600,Z2674,Z2674⟩,⟨Z3572,(R (R Z7236 u74 74) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z263,Z3864,Z7353,Z263⟩,⟨Z1376,Z5303,Z1376,Z1376⟩,⟨Z2134,Z5866,Z2134,Z2134⟩,⟨Z2984,(R (R Z6821 u68 68) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4897,(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),Z5478,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6148,Z2295,Z2295⟩,⟨(R Z3131 u57 57),(R (R Z6955 u82 82) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4979,(R Z7644 u85 85),(R Z720 u74 74)⟩,⟨Z1818,Z5634,Z1818,Z1818⟩,⟨(R u112 Z2430 112),(R Z6389 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3337,Z7147,Z3337,Z3337⟩⟩,⟨⟨Z1102,Z5114,Z7734,Z1102⟩,⟨Z1972,Z5759,Z1972,Z1972⟩,⟨(R u49 Z2700 49),Z6664,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3645,(R Z7254 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z300,Z3882,Z7390,Z300⟩,⟨(R u96 Z1440 96),Z5371,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2184 u74 74),(R (R Z5962 u68 68) u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6850 u68 68),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z574,Z4921,(R (R Z7520 u82 82) u89 89),Z574⟩,⟨(R u96 Z1607 96),Z5518,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2330,(R Z6202 u74 74),Z2330,Z2330⟩,⟨Z3167,(R Z6987 u89 89),Z3167,Z3167⟩⟩,⟨⟨Z766,Z5000,(R (R Z7663 u85 85) u119 119),Z766⟩,⟨Z1865,Z5671,Z1865,Z1865⟩,⟨(R u112 Z2478 112),(R Z6488 u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3437,(R (R Z7188 u74 74) u82 82),Z3437,Z3437⟩⟩,⟨⟨Z1164,Z5171,(R Z7764 u119 119),Z1164⟩,⟨Z2010,Z5787,Z2010,Z2010⟩,⟨(R Z2782 u114 114),(R (R Z6719 u68 68) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3703,(R (R Z7274 u74 74) u119 119),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3773,(R Z7310 u82 82),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u96 Z1242 96),Z5225,(R Z7823 u119 119),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z5826,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2853,(R (R Z6758 u68 68) u74 74),Z2853,Z2853⟩⟩,⟨⟨Z348,Z4776,(R Z7426 u85 85),Z348⟩,⟨(R (R Z1513 u85 85) u89 89),Z5415,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2230,(R Z6036 u74 74),Z2230,Z2230⟩,⟨Z3066,(R (R Z6905 u74 74) u85 85),Z3066,Z3066⟩⟩,⟨⟨Z648,Z4941,(R Z7545 u82 82),Z648⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5560,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2352 48),Z6288,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3228,(R (R Z7039 u74 74) u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u83 Z968 83),Z5033,(R Z7688 u89 89),(R u83 Z968 83)⟩,⟨Z1919,Z5720,Z1919,Z1919⟩,⟨Z2628,Z6552,Z2628,Z2628⟩,⟨Z3528,(R (R (R Z7211 u74 74) u82 82) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z159,Z3832,(R Z7338 u85 85),Z159⟩,⟨Z1328,Z5269,Z1328,Z1328⟩,⟨Z2110,Z5853,Z2110,Z2110⟩,⟨(R Z2942 u89 89),(R (R (R Z6795 u68 68) u82 82) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u65 Z443 65),Z4854,Z7453,(R u65 Z443 65)⟩,⟨(R u96 Z1546 96),Z5455,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z6092,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3107,(R Z6934 u85 85),Z3107,Z3107⟩⟩,⟨⟨Z669,Z4967,(R Z7565 u82 82),Z669⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5584,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2390 112),(R Z6362 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7094 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1014 u19 19),Z5059,(R (R Z7708 u89 89) u119 119),(R Z1014 u19 19)⟩,⟨Z1954,Z5742,Z1954,Z1954⟩,⟨(R Z2678 u114 114),(R Z6616 u119 119),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3593,(R (R Z7240 u74 74) u89 89),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z281,Z3870,Z7360,Z281⟩,⟨(R u83 Z1395 83),Z5310,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2145,Z5870,Z2145,Z2145⟩,⟨(R Z2994 u114 114),(R (R Z6829 u68 68) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z548,Z4902,(R (R Z7507 u82 82) u85 85),Z548⟩,⟨(R u32 Z1579 32),Z5487,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2309,Z6164,Z2309,Z2309⟩,⟨Z3151,(R (R Z6971 u85 85) u89 89),Z3151,Z3151⟩⟩,⟨⟨Z735,Z4985,(R Z7649 u85 85),Z735⟩,⟨Z1828,Z5646,Z1828,Z1828⟩,⟨(R u112 Z2434 112),(R Z6398 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,(R (R Z7176 u74 74) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z1121,Z5132,Z7738,Z1121⟩,⟨Z1981,Z5771,Z1981,Z1981⟩,⟨(R (R Z2731 u85 85) u119 119),Z6680,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3660,(R Z7258 u74 74),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z320,Z4060,(R Z7394 u119 119),Z320⟩,⟨(R u96 Z1450 96),Z5376,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2191,(R (R Z5984 u68 68) u85 85),Z2191,Z2191⟩,⟨Z3035,(R Z6858 u68 68),Z3035,Z3035⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4925,(R Z7524 u82 82),(R (R Z612 u68 68) u74 74)⟩,⟨(R u32 Z1642 32),Z5533,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,(R Z6216 u74 74),Z2335,Z2335⟩,⟨Z3180,Z6994,Z3180,Z3180⟩⟩,⟨⟨Z773,Z5006,(R Z7668 u85 85),Z773⟩,⟨Z1871,Z5686,Z1871,Z1871⟩,⟨(R u112 Z2484 112),(R Z6504 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3451,(R Z7193 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u83 Z1191 83),Z5183,Z7775,(R u83 Z1191 83)⟩,⟨Z2021,Z5794,Z2021,Z2021⟩,⟨Z2789,(R (R Z6734 u68 68) u82 82),Z2789,Z2789⟩,⟨Z3708,(R (R Z7279 u74 74) u119 119),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3810,(R Z7314 u82 82),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1255,Z5233,(R Z7845 u119 119),Z1255⟩,⟨(R u112 Z2067 112),Z5832,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2864,(R (R Z6762 u68 68) u74 74),Z2864,Z2864⟩⟩,⟨⟨Z353,Z4783,(R Z7434 u89 89),Z353⟩,⟨(R (R Z1517 u85 85) u89 89),Z5422,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2237,(R Z6048 u82 82),Z2237,Z2237⟩,⟨Z3077,(R Z6909 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z653,Z4945,(R Z7549 u82 82),Z653⟩,⟨Z1723,Z5564,Z1723,Z1723⟩,⟨(R u48 Z2362 48),(R Z6308 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3234,Z7061,Z3234,Z3234⟩⟩,⟨⟨(R u83 Z972 83),Z5041,(R (R Z7693 u89 89) u119 119),(R u83 Z972 83)⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,⟨Z2648,Z6568,Z2648,Z2648⟩,⟨Z3543,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3854,(R Z7342 u85 85),(R u65 Z227 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5283,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2119,Z5858,Z2119,Z2119⟩,⟨Z2962,(R (R Z6799 u68 68) u82 82),Z2962,Z2962⟩⟩,⟨⟨Z471,Z4871,Z7460,Z471⟩,⟨(R u96 Z1556 96),Z5462,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z6108,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3114,Z6941,Z3114,Z3114⟩⟩,⟨⟨Z689,Z4971,(R (R Z7635 u85 85) u89 89),Z689⟩,⟨Z1797,Z5597,Z1797,Z1797⟩,⟨(R u48 Z2404 48),(R Z6368 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7114 u85 85) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1044,Z5078,(R Z7713 u89 89),Z1044⟩,⟨Z1959,Z5746,Z1959,Z1959⟩,⟨(R u49 Z2686 49),Z6632,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3616,(R (R Z7245 u74 74) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z288,Z3874,(R Z7366 u119 119),Z288⟩,⟨Z1413,Z5330,Z1413,Z1413⟩,⟨Z2162,Z5922,Z2162,Z2162⟩,⟨Z2999,(R (R Z6836 u68 68) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z557,Z4907,(R (R Z7511 u82 82) u85 85),Z557⟩,⟨(R u96 Z1599 96),Z5501,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2314,(R (R Z6178 u74 74) u82 82),Z2314,Z2314⟩,⟨Z3155,(R (R Z6978 u85 85) u119 119),Z3155,Z3155⟩⟩,⟨⟨Z742,Z4991,(R Z7653 u85 85),Z742⟩,⟨Z1844,Z5652,Z1844,Z1844⟩,⟨(R u48 Z2463 48),(R Z6456 u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3395,(R Z7180 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5147,Z7746,(R (R Z1143 u82 82) u85 85)⟩,⟨Z1991,Z5777,Z1991,Z1991⟩,⟨Z2750,(R Z6696 u119 119),Z2750,Z2750⟩,⟨Z3668,(R Z7263 u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z330,Z4512,(R Z7401 u82 82),Z330⟩,⟨(R u96 Z1457 96),Z5389,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2202,(R Z5996 u68 68),Z2202,Z2202⟩,⟨Z3046,(R Z6863 u68 68),Z3046,Z3046⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4929,(R Z7533 u82 82),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1646 96),Z5538,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2340,(R Z6228 u74 74),Z2340,Z2340⟩,⟨Z3190,Z7002,Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5013,(R Z7672 u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5697,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2512 113),(R (R Z6517 u89 89) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,(R (R Z7198 u74 74) u119 119),Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1210 32),Z5188,Z7789,(R u32 Z1210 32)⟩,⟨(R Z2027 u119 119),Z5805,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2807,(R Z6739 u68 68),Z2807,Z2807⟩,⟨Z3756,(R Z7286 u74 74),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36158 ok36158)
