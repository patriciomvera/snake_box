import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s24171 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7600842277067709333544) (lf 1138823) (lf 1138823)) (node (lf 131404458746023) (lf 17248977012) (lf 131404458746023) (lf 131404458746023)) (lf 7718215763) (lf 13798732086666477846614)) (node (node (lf 43433863553039) (lf 9372026949020989390894) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416524441) (lf 7748542315054057996300) (lf 12416524441) (lf 12416524441)) (lf 1794139) (lf 3408145)) (node (node (lf 32437673631771) (lf 9371909873022863589454) (lf 32437673631771) (lf 32437673631771)) (node (lf 178125984563269) (lf 1108019656671526932) (lf 178125984563269) (lf 178125984563269)) (lf 2105561) (lf 3539285)) (node (node (lf 1035923583082487942) (lf 141301337702420) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410416439435) (lf 127556905664586) (lf 120410416439435) (lf 120410416439435)) (lf 1639371844128178220) (lf 9150296708473952649232))) (node (node (node (lf 40133852274697) (lf 9371864816135868874792) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686381) (lf 1098953083653881864) (lf 16174686381) (lf 16174686381)) (lf 102762974726248130400518164) (lf 136905775554793)) (node (node (lf 26939175854093) (lf 9371900852629469298742) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107357) (lf 9002704740385986658318) (lf 12685107357) (lf 12685107357)) (lf 8389369947) (lf 3309861)) (node (node (lf 990895282853224602) (lf 9372026973210245202010) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118211393167559) (lf 108861986488346) (lf 118211393167559) (lf 118211393167559)) (lf 16443547813) (lf 3260771)) (node (node (lf 128104447402121) (lf 882795697723179044) (lf 128104447402121) (lf 128104447402121)) (lf 121509793849485) (lf 9372026984762366017742) (lf 9371864802941729341456))) (node (node (node (lf 900812294652559497) (lf 7527172396562072010796) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443220149) (lf 107761266884616) (lf 16443220149) (lf 16443220149)) (lf 119311441748167) (lf 14093889002892771967038)) (node (node (lf 679957) (lf 7896134315027861192776) (lf 679957) (lf 679957)) (node (lf 12819325103) (lf 135249460641806) (lf 12819325103) (lf 12819325103)) (lf 6376087639) (lf 3522871)) (node (node (lf 1319065) (lf 1157552656710696968) (lf 1319065) (lf 1319065)) (node (lf 57730333745221) (lf 8781532974780047196196) (lf 57730333745221) (lf 57730333745221)) (lf 66528037642281) (lf 3178869)) (node (node (lf 12550791307) (lf 11141128230) (lf 12550791307) (lf 12550791307)) (lf 131405666967755) (lf 7986896979) (lf 7527055294175667142684))) (node (node (node (lf 1207006484530167821) (lf 8855355985369596788782) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12819292327) (lf 1071933684510261260) (lf 12819292327) (lf 12819292327)) (lf 5973385289) (lf 3318163)) (node (node (lf 14429905055) (lf 9371873843126332932172) (lf 14429905055) (lf 14429905055)) (node (lf 1564849) (lf 909835981346619412) (lf 1564849) (lf 1564849)) (lf 17114587343) (lf 3293511)) (node (node (lf 125356406571173) (lf 141296773791758) (lf 125356406571173) (lf 125356406571173)) (node (lf 119310502109321) (lf 135251071254566) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052579047833768) (lf 3441021)) (node (node (lf 846773498580074636) (lf 1157552661139882058) (lf 846773498580074636) (lf 846773498580074636)) (lf 5436448785) (lf 1135043461982748852) (lf 9297942726354516951070)))) (node (node (node (node (lf 9597689991) (lf 7379517376979811090472) (lf 9597689991) (lf 9597689991)) (node (lf 7583703087) (lf 7748263089678137262088) (lf 7583703087) (lf 7583703087)) (lf 120410953392339) (lf 1144050661371723990)) (node (node (lf 113809185431687) (lf 8855355988668131672116) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685107355) (lf 127552744914956) (lf 12685107355) (lf 12685107355)) (lf 12765570287955625000986) (lf 3522833)) (node (node (lf 102815008776331) (lf 9372026966613175435342) (lf 102815008776331) (lf 102815008776331)) (node (lf 125907840344261) (lf 8560027925209495666714) (lf 125907840344261) (lf 125907840344261)) (lf 23757471850) (lf 3359067)) (node (node (lf 22542605918217) (lf 141303753916436) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 8781695129655400267858) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 62129856929871) (lf 8855193839290336739344))) (node (node (node (lf 1188989886728962057) (lf 9150512894450206359592) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12483739828) (lf 7305604282303086018568) (lf 12483739828) (lf 12483739828)) (lf 134705007206611) (lf 136905641238745)) (node (node (lf 82209907429036952849072140) (lf 9150666024534118629430) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 7231871352502177021966) (lf 16980091061) (lf 16980091061)) (lf 8389369933) (lf 3227943)) (node (node (lf 10551816850933027127310) (lf 9372081028500401651824) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 118210990497927) (lf 9002956948562189631514) (lf 118210990497927) (lf 118210990497927)) (lf 16577798375) (lf 3211625)) (node (node (lf 128105521160357) (lf 1157540563961659428) (lf 128105521160357) (lf 128105521160357)) (lf 990906280989720716) (lf 9372026984762097385646) (lf 9371873810140984098832))) (node (node (node (lf 13624254603) (lf 9298077842039919706156) (lf 13624254603) (lf 13624254603)) (node (lf 1396180759832100919) (lf 8560235080896750436360) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 122609976631495) (lf 1153061708313116862)) (node (node (lf 5704491029) (lf 8043744296414825070664) (lf 5704491029) (lf 5704491029)) (node (lf 12819292319) (lf 945840589646282772) (lf 12819292319) (lf 12819292319)) (lf 6376054863) (lf 3440961)) (node (node (lf 1315079681447624741) (lf 17248092168) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135164195684672269221896) (lf 8781559996377811468324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1621357445551554600) (lf 3252619)) (node (node (lf 128654538801290) (lf 1157540566109143108) (lf 128654538801290) (lf 128654538801290)) (lf 122609439694991) (lf 64329148440629) (lf 9371864809538799108124))) (node (node (node (lf 95118293082253) (lf 7896134300734210031662) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 7748326142271943819276) (lf 8120639543) (lf 8120639543)) (lf 8120901657) (lf 3482023)) (node (node (lf 117659959279768) (lf 9298122895628379537484) (lf 117659959279768) (lf 117659959279768)) (node (lf 1515697) (lf 13288128532) (lf 1515697) (lf 1515697)) (lf 761945) (lf 3424585)) (node (node (lf 161631296618535) (lf 882794047180668942) (lf 161631296618535) (lf 161631296618535)) (node (lf 7969930299079227113608) (lf 111063828348996) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 876619) (lf 1144021519950659638)) (node (node (lf 61026049777679) (lf 17248632906) (lf 61026049777679) (lf 61026049777679)) (lf 14027448525) (lf 9298276040562678857908) (lf 7600959365160463040542)))) (node (node (node (node (lf 1171591) (lf 9371765736944066543656) (lf 1171591) (lf 1171591)) (node (lf 7583703081) (lf 8559928836122088685576) (lf 7583703081) (lf 7583703081)) (lf 119861130453186) (lf 1144050110474928310)) (node (node (lf 113811198697611) (lf 9372080995515052818484) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107771) (lf 891790796242714638) (lf 8389107771) (lf 8389107771)) (lf 122610245066907) (lf 3490073)) (node (node (lf 981871590655615114) (lf 9150566961834990714964) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1026932878649893058) (lf 9076545766473557393434) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1925351) (lf 3440993)) (node (node (lf 89464347826477860678582280) (lf 1157552657918656538) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 42336231399437) (lf 135254024044626) (lf 42336231399437) (lf 42336231399437)) (lf 61030076637231) (lf 9371729694952907980816))) (node (node (node (lf 92919001391241) (lf 9150666016837537234984) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 9002704737087451774984) (lf 1482805) (lf 1482805)) (lf 9003002018649834406084) (lf 9445854497302006923448)) (node (node (lf 114908697059465) (lf 9372080996614564446262) (lf 114908697059465) (lf 114908697059465)) (node (lf 8523341883) (lf 108861181181966) (lf 8523341883) (lf 8523341883)) (lf 14832853197) (lf 3457321)) (node (node (lf 10671579279) (lf 141303619682337) (lf 10671579279) (lf 10671579279)) (node (lf 7896134315035445444742) (lf 127553684439066) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040911047) (lf 3211631)) (node (node (lf 8560118009301034123428) (lf 11007172644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 61028197556295) (lf 7584211025) (lf 9371765728147973521432))) (node (node (node (lf 1269899) (lf 9298239971626505338924) (lf 1269899) (lf 1269899)) (node (lf 12416639143) (lf 130851011411976) (lf 12416639143) (lf 12416639143)) (lf 16577650899) (lf 1056893)) (node (node (lf 46732801155093) (lf 9371909869724328706120) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325151) (lf 945846087204503572) (lf 17114325151) (lf 17114325151)) (lf 6375989279) (lf 3195205)) (node (node (lf 99517413531813) (lf 1157516373094875148) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 130852890460196) (lf 119310502125765) (lf 119310502125765)) (lf 132506789388489) (lf 3449251)) (node (node (lf 3020201997) (lf 1157560357318737988) (lf 3020201997) (lf 3020201997)) (lf 8191291231262545068174) (lf 68727329169461) (lf 9150341752166807830558))) (node (node (node (lf 774704907479523466) (lf 9298086850338686091310) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639513) (lf 9076491715581447454732) (lf 8120639513) (lf 8120639513)) (lf 14564384921) (lf 3211529)) (node (node (lf 10330573028833030774804) (lf 9298276018015710412876) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 9445588753034933305504) (lf 1044950569250865172) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1827037) (lf 3162443)) (node (node (lf 96218610196615) (lf 945833995731091470) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443753096) (lf 9076870048736472842308) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1925323) (lf 5829873768000938803216)) (node (node (lf 16040468655) (lf 1157555961688080488) (lf 16040468655) (lf 16040468655)) (lf 14027432137) (lf 66528440377399) (lf 7896134291938117009438)))) (node (node (node (node (lf 1630343) (lf 9371846801737359360040) (lf 1630343) (lf 1630343)) (node (lf 11879702673) (lf 882780298318872584) (lf 11879702673) (lf 11879702673)) (lf 64327135158293) (lf 113643749955258445950943288)) (node (node (lf 7600842263877932630150) (lf 9150503894947532996662) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389107757) (lf 7231817309306648477710) (lf 8389107757) (lf 8389107757)) (lf 999920078253867162) (lf 3408159)) (node (node (lf 33537051025421) (lf 9150666042126304673878) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 107762474844186) (lf 47834058006599) (lf 47834058006599)) (lf 16443580645) (lf 3539297)) (node (node (lf 92919941079177) (lf 10805788698) (lf 92919941079177) (lf 92919941079177)) (lf 114912724082885) (lf 132507192090799) (lf 7600959357463881646096))) (node (node (node (lf 756688309946753158) (lf 9372062974519473537064) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 93091568025198314593222676) (lf 7748380183268449107976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1761367) (lf 140754468700348)) (node (node (lf 7674638256168252850316) (lf 8855355999663247949896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228243487) (lf 115458251046926) (lf 4228243487) (lf 4228243487)) (lf 16980353237) (lf 3391797)) (node (node (lf 270361) (lf 141296371138568) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 9076897047244492931098) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3457393)) (node (node (lf 11745468555) (lf 1157540564095877158) (lf 11745468555) (lf 11745468555)) (lf 61029271330887) (lf 9445818464106941382832) (lf 6420178592157042720796))) (node (node (node (lf 24740957921293) (lf 7600878309163263246382) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577454263) (lf 693631310173995020) (lf 16577454263) (lf 16577454263)) (lf 9076798002144061571270) (lf 2105597)) (node (node (lf 12282175623) (lf 9372081006510169096264) (lf 12282175623) (lf 12282175623)) (node (lf 466993) (lf 11140382740) (lf 466993) (lf 466993)) (lf 14967070879) (lf 3342661)) (node (node (lf 98967590600869) (lf 1157536164304470028) (lf 98967590600869) (lf 98967590600869)) (node (lf 128107668906183) (lf 111061815083046) (lf 128107668906183) (lf 128107668906183)) (lf 9150666052579048063176) (lf 3187075)) (node (node (lf 12684992677) (lf 1157555959406379078) (lf 12684992677) (lf 12684992677)) (lf 7583965263) (lf 136905641205941) (lf 7527055295275178770462))) (node (node (node (lf 918828892453732493) (lf 8855401021365870575662) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622839) (lf 7305793435686459179020) (lf 16711622839) (lf 16711622839)) (lf 16711885001) (lf 3244301)) (node (node (lf 14563877001) (lf 8043744299713359953998) (lf 14563877001) (lf 14563877001)) (node (lf 1728707) (lf 15570108436) (lf 1728707) (lf 1728707)) (lf 1810649) (lf 3342667)) (node (node (lf 127005875364007) (lf 17248141326) (lf 127005875364007) (lf 127005875364007)) (node (lf 1486246157188972619) (lf 115462009143366) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8389533773) (lf 6641539514444890226704)) (node (node (lf 16040452263) (lf 1157559260625666158) (lf 16040452263) (lf 16040452263)) (lf 14027399313) (lf 69826975260759) (lf 9372026940224896368670))))) (node (node (node (node (node (lf 1597575) (lf 8855220874082240544808) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 17248993398) (lf 131403384938639) (lf 131403384938639)) (lf 6107619411) (lf 13798705064518622036022)) (node (node (lf 43433863667727) (lf 9372062977818008420398) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622825) (lf 8560235083095773691916) (lf 16711622825) (lf 16711622825)) (lf 52232909905995) (lf 3440913)) (node (node (lf 50029859676187) (lf 8855419053356566134862) (lf 50029859676187) (lf 50029859676187)) (node (lf 178126521434181) (lf 16375513108) (lf 178126521434181) (lf 178126521434181)) (lf 2105553) (lf 3424599)) (node (node (lf 1035927981128999046) (lf 141302814277652) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8634058124478226456770) (lf 130855440597066) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1639378441197944876) (lf 9297870661063897497616))) (node (node (node (lf 40134926016521) (lf 7896134297435675148328) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879653521) (lf 1107960283042840584) (lf 11879653521) (lf 11879653521)) (lf 119311307530437) (lf 136905775456473)) (node (node (lf 44531361898509) (lf 9371909859828724056118) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091067) (lf 84671925010446) (lf 16980091067) (lf 16980091067)) (lf 6241820749) (lf 3326245)) (node (node (lf 8117414157133615939724) (lf 9372081016405773746266) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486189767) (lf 111061009776666) (lf 127007486189767) (lf 127007486189767)) (lf 15369543845) (lf 3309923)) (node (node (lf 97318121808009) (lf 1157532867380150308) (lf 97318121808009) (lf 97318121808009)) (lf 990906280989769924) (lf 9372026984762366017710) (lf 7896134284241535614992))) (node (node (node (lf 9597722763) (lf 7600977387255553949740) (lf 9597722763) (lf 9597722763)) (node (lf 16443154597) (lf 108860778528776) (lf 16443154597) (lf 16443154597)) (lf 135804250415315) (lf 140204310388927)) (node (node (lf 679963) (lf 8855365006862502707272) (lf 679963) (lf 679963)) (node (lf 12819325087) (lf 738675003700232212) (lf 12819325087) (lf 12819325087)) (lf 6376087631) (lf 3350935)) (node (node (lf 1319057) (lf 1157555955245629448) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 107763145932836) (lf 57729259970569) (lf 57729259970569)) (lf 62129453998121) (lf 3277173)) (node (node (lf 15772115083) (lf 17248337958) (lf 15772115083) (lf 15772115083)) (lf 114912858300559) (lf 2007157) (lf 7600842270470639566876))) (node (node (node (lf 95117487743115) (lf 9298077843139431333934) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577388711) (lf 1098955282677137420) (lf 16577388711) (lf 16577388711)) (lf 8120901717) (lf 3350935)) (node (node (lf 14429905031) (lf 8855392030659290234956) (lf 14429905031) (lf 14429905031)) (node (lf 2105535) (lf 945864778902454292) (lf 2105535) (lf 2105535)) (lf 14966972575) (lf 3342663)) (node (node (lf 1368103) (lf 1157509776159227918) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 8560181070686570725444) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052578913616040) (lf 3359103)) (node (node (lf 1433647) (lf 1157555959674814538) (lf 1433647) (lf 1433647)) (lf 7583965257) (lf 1135043461982617780) (lf 9371729702649489375262)))) (node (node (node (node (lf 1122439) (lf 8043600163634562908200) (lf 1122439) (lf 1122439)) (node (lf 3288703017) (lf 76974940848136) (lf 3288703017) (lf 3288703017)) (lf 981902380739748034) (lf 1144050661371723958)) (node (node (lf 113811198713999) (lf 9150503893848021368884) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107355) (lf 130851279847436) (lf 12685107355) (lf 12685107355)) (lf 121510733439179) (lf 3408153)) (node (node (lf 120407194820747) (lf 9298276019115222040654) (lf 120407194820747) (lf 120407194820747)) (node (lf 125908377215173) (lf 8781388854094412939290) (lf 125908377215173) (lf 125908377215173)) (lf 1892581) (lf 3318163)) (node (node (lf 57727112241189) (lf 1318932) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 127557442535506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826572574799) (lf 9150341744470226436112))) (node (node (node (lf 92918464454791) (lf 8855392010868080934952) (lf 92918464454791) (lf 92918464454791)) (node (lf 1491124) (lf 7748326140072920563720) (lf 1491124) (lf 1491124)) (lf 134704470319301) (lf 136905641238713)) (node (node (lf 82209907429036952849072136) (lf 9372026953419035902006) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12684992669) (lf 91268994875406) (lf 12684992669) (lf 12684992669)) (lf 6241755165) (lf 3309863)) (node (node (lf 10551960966121102983182) (lf 9372081032898448162936) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 127007083520135) (lf 9076743924857162055706) (lf 127007083520135) (lf 127007083520135)) (lf 15638257863) (lf 3309929)) (node (node (lf 128104447385737) (lf 1157552658589745188) (lf 128104447385737) (lf 128104447385737)) (lf 1695823) (lf 9372022478413690945710) (lf 9372026932528314974224))) (node (node (node (lf 10403045515) (lf 9371864818334892130348) (lf 10403045515) (lf 10403045515)) (node (lf 12416639143) (lf 8781596009781667708936) (lf 12416639143) (lf 12416639143)) (lf 14967038163) (lf 9445881518900173848766)) (node (node (lf 5704687637) (lf 8855401035659521736776) (lf 5704687637) (lf 5704687637)) (node (lf 17114325175) (lf 1044919782924828692) (lf 17114325175) (lf 17114325175)) (lf 8523604055) (lf 3473729)) (node (node (lf 160531650773029) (lf 141296639574028) (lf 160531650773029) (lf 160531650773029)) (node (lf 99135754527527676485877768) (lf 111061680865316) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1621361843598065704) (lf 3375481)) (node (node (lf 128655344107658) (lf 1157552660737228868) (lf 128655344107658) (lf 128655344107658)) (lf 131405532717199) (lf 68727597867093) (lf 9372026939125384740892))) (node (node (node (lf 112710479126669) (lf 8043708253324154880046) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639449) (lf 8559982881516640485388) (lf 3825639449) (lf 3825639449)) (lf 14564384981) (lf 3514795)) (node (node (lf 117659959230598) (lf 9150666036628746534988) (lf 117659959230598) (lf 117659959230598)) (node (lf 2105529) (lf 945866977925742612) (lf 2105529) (lf 2105529)) (lf 761937) (lf 3457353)) (node (node (lf 161631833489447) (lf 1157532865903755278) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560226109437932765320) (lf 9002956971651933814852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960523) (lf 1144026468625399884)) (node (node (lf 61027123585039) (lf 1157552661676752978) (lf 61027123585039) (lf 61027123585039)) (lf 14027448521) (lf 2023543) (lf 9150485867354883948574)))) (node (node (node (node (lf 11208351879) (lf 7600959370658021179432) (lf 11208351879) (lf 11208351879)) (node (lf 7583703057) (lf 78074452492296) (lf 7583703057) (lf 7583703057)) (lf 1744981) (lf 2039929)) (node (node (lf 113811198828687) (lf 8855337975369133785142) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074925) (lf 909805195020632078) (lf 4094074925) (lf 4094074925)) (lf 120410684874907) (lf 3522841)) (node (node (lf 981886983818403978) (lf 9150666041026793046100) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1026937276696404162) (lf 91269800181786) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1892547) (lf 3473761)) (node (node (lf 89464347826477860678565896) (lf 1157555956453589018) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5167996941) (lf 135255903092846) (lf 5167996941) (lf 5167996941)) (lf 69826438094895) (lf 9150404794865009737744))) (node (node (node (lf 110511187435657) (lf 9298239969427482083368) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987297813) (lf 84671522357256) (lf 64324987297813) (lf 64324987297813)) (lf 990910679573217476) (lf 9445854496202495295672)) (node (node (lf 97316510998665) (lf 7896107285733515526202) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228309039) (lf 111060204470286) (lf 4228309039) (lf 4228309039)) (lf 16980353243) (lf 3506473)) (node (node (lf 12819095695) (lf 2105377) (lf 12819095695) (lf 12819095695)) (node (lf 8486430125394151096454) (lf 9003083049351756234778) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911015) (lf 3244399)) (node (node (lf 8560118009301034123400) (lf 17248321572) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 43435743043599) (lf 111225898279995991730552880) (lf 9371864807339775852568))) (node (node (node (lf 13624369291) (lf 9372026947921477763116) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669479) (lf 134149546344456) (lf 135802102669479) (lf 135802102669479)) (lf 14967038151) (lf 1056889)) (node (node (lf 46732801187861) (lf 9298239987019668127816) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 1071946878649925652) (lf 516157) (lf 516157)) (lf 14967070935) (lf 3227973)) (node (node (lf 125905692598437) (lf 882794047046451212) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 8781532975879558823974) (lf 128106595147973) (lf 128106595147973)) (lf 136904835899593) (lf 3473785)) (node (node (lf 11068316686594672459788) (lf 17248583748) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 8781650092566125297806) (lf 13724936103172250681396) (lf 7527046288075924013086))) (node (node (node (lf 918820095555379338) (lf 9371873826633658515502) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639157) (lf 84671790792716) (lf 12416639157) (lf 12416639157)) (lf 14564368585) (lf 3293449)) (node (node (lf 10330573028833030774792) (lf 9372062994310682837068) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1614019) (lf 1108000964973576212) (lf 1614019) (lf 1614019)) (lf 1827033) (lf 3195211)) (node (node (lf 100616656707719) (lf 1157552657113350158) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 134153572876356) (lf 1663051) (lf 1663051)) (lf 8389484621) (lf 7600761199080276983824)) (node (node (lf 131403519221927) (lf 1157559260223012968) (lf 131403519221927) (lf 131403519221927)) (lf 16174948557) (lf 69827109511255) (lf 8855364983772758523934)))) (node (node (node (node (lf 13356032135) (lf 8855355982071061905448) (lf 13356032135) (lf 13356032135)) (node (lf 16174686383) (lf 909801896485748744) (lf 16174686383) (lf 16174686383)) (lf 64327672045637) (lf 113643749955258445950812216)) (node (node (lf 7600842271574514024582) (lf 9371864823832450269238) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8389107741) (lf 7748326143371455447054) (lf 8389107741) (lf 8389107741)) (lf 999920078253801626) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 9298239994716249522262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179225630408775) (lf 8560181047596826542106) (lf 179225630408775) (lf 179225630408775)) (lf 15638241477) (lf 3162467)) (node (node (lf 128104447402149) (lf 10335821850) (lf 128104447402149) (lf 128104447402149)) (lf 114912724082829) (lf 132507191861423) (lf 7896107262643771342864))) (node (node (node (lf 900803498022609030) (lf 9372080988917983051816) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12416622757) (lf 91268592222216) (lf 12416622757) (lf 12416622757)) (lf 65427317907539) (lf 69826975227967)) (node (node (lf 7674638256168252850312) (lf 9150503904843137646664) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8523341871) (lf 127552879132686) (lf 8523341871) (lf 8523341871)) (lf 14832803997) (lf 3424565)) (node (node (lf 270353) (lf 1157516372826439688) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 134150754304026) (lf 57729259987013) (lf 57729259987013)) (lf 9076870068535266164902) (lf 3482023)) (node (node (lf 15772016813) (lf 1157552658723962918) (lf 15772016813) (lf 15772016813)) (lf 52232104501263) (lf 1153054011328954544) (lf 7379454319987958022172))) (node (node (node (lf 42333143965709) (lf 7600959373956556062766) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499303) (lf 909804095509004300) (lf 1499303) (lf 1499303)) (lf 5973401685) (lf 2105593)) (node (node (lf 14429659271) (lf 8043708269816829296716) (lf 14429659271) (lf 14429659271)) (node (lf 96718788214909369626001440) (lf 909834881834975252) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 14967038159) (lf 3162439)) (node (node (lf 1026919682631073957) (lf 1157552656979132428) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128106595147913) (lf 115459861659686) (lf 128106595147913) (lf 128106595147913)) (lf 9150666052579048063144) (lf 3219847)) (node (node (lf 11611185293) (lf 1157560357452955718) (lf 11611185293) (lf 11611185293)) (lf 5436465169) (lf 136905641074869) (lf 7600842271570151194654))) (node (node (node (lf 1171471) (lf 9371909855430677545006) (lf 1171471) (lf 1171471)) (node (lf 12416622761) (lf 7748515293456293724172) (lf 12416622761) (lf 12416622761)) (lf 14564270233) (lf 3293453)) (node (node (lf 972878685320454280) (lf 8855401038958056620110) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1613893) (lf 1099009158747635732) (lf 1613893) (lf 1613893)) (lf 1810641) (lf 3391821)) (node (node (lf 127005338427527) (lf 141298384551956) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416455883) (lf 8560235117180634153034) (lf 120410416455883) (lf 120410416455883)) (lf 8389533741) (lf 6715326490739862650896)) (node (node (lf 12819226767) (lf 1157560360137310318) (lf 12819226767) (lf 12819226767)) (lf 1728595) (lf 69826975260727) (lf 9372080983420424912926))))) (node (node (node (node (node (lf 1597579) (lf 9150368779262130241576) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715618958) (lf 630578715964833800) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7718232147) (lf 136905775308983)) (node (node (lf 1216014783430656015) (lf 9372080992216517935150) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622809) (lf 8781596011980690964492) (lf 16711622809) (lf 16711622809)) (lf 52232909840411) (lf 3457297)) (node (node (lf 50031738740763) (lf 9150666037728258162766) (lf 50031738740763) (lf 50031738740763)) (node (lf 178126521466949) (lf 16509747220) (lf 178126521466949) (lf 178126521466949)) (lf 9445732885817342951584) (lf 3490135)) (node (node (lf 1035927981531652230) (lf 141303216979988) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 134153975529546) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1957999) (lf 9371657637358869921808))) (node (node (node (lf 40134926082057) (lf 8043708250025619996712) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686377) (lf 9126969352) (lf 16174686377) (lf 16174686377)) (lf 134704738771155) (lf 136905775456441)) (node (node (lf 26939175854089) (lf 8855419040162426601526) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058221) (lf 8781388847497343172622) (lf 12685058221) (lf 12685058221)) (lf 8389369941) (lf 3162407)) (node (node (lf 990895282853224588) (lf 9298276037806919712880) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 113812943986823) (lf 8560235090792355086362) (lf 113812943986823) (lf 113812943986823)) (lf 1099005867796758692) (lf 3342691)) (node (node (lf 128104984289445) (lf 1157533966891794468) (lf 128104984289445) (lf 128104984289445)) (lf 8117504253868195217548) (lf 8855513644349823500462) (lf 8855364976076177129488))) (node (node (node (lf 10403029131) (lf 8855355984270085161004) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675520925860) (lf 7748542312855034740744) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14564384979) (lf 1153061708850118846)) (node (node (lf 1946361877) (lf 9150512912042392404040) (lf 1946361877) (lf 1946361877)) (node (lf 17114325179) (lf 882790193923571732) (lf 17114325179) (lf 17114325179)) (lf 8523604059) (lf 3375425)) (node (node (lf 1351717) (lf 1157559253780561928) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 108862657576996) (lf 57729796874249) (lf 57729796874249)) (lf 66527500509225) (lf 3342709)) (node (node (lf 102266259734666) (lf 1157533969039278148) (lf 102266259734666) (lf 102266259734666)) (lf 131405532717255) (lf 68727597867123) (lf 9371765730346996776988))) (node (node (node (lf 112709673787531) (lf 9371864819434403758126) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825655861) (lf 1107962482066096140) (lf 3825655861) (lf 3825655861)) (lf 5973385241) (lf 3416479)) (node (node (lf 100066162573446) (lf 9371900864724097204300) (lf 100066162573446) (lf 100066162573446)) (node (lf 1548465) (lf 1098987168514752532) (lf 1548465) (lf 1548465)) (lf 17114587295) (lf 3375433)) (node (node (lf 30239724216359) (lf 1157515273717448718) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 108864805060676) (lf 128107132035209) (lf 128107132035209)) (lf 1925227) (lf 3383707)) (node (node (lf 26941189316623) (lf 1157559258209747018) (lf 26941189316623) (lf 26941189316623)) (lf 5436416017) (lf 1117027413064843444) (lf 9150404802561591132190)))) (node (node (node (node (lf 11208302727) (lf 8855256902879259574312) (lf 11208302727) (lf 11208302727)) (node (lf 3288702993) (lf 639585915219591176) (lf 3288702993) (lf 3288702993)) (lf 117661972979906) (lf 1144050661371592886)) (node (node (lf 96217938911371) (lf 9371864822732938641460) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564859) (lf 693632409685622798) (lf 1564859) (lf 1564859)) (lf 121510733439131) (lf 3424537)) (node (node (lf 120409073901723) (lf 9372062995410194464846) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377247941) (lf 9002749782979330211866) (lf 125908377247941) (lf 125908377247941)) (lf 1925349) (lf 3375457)) (node (node (lf 57727112241161) (lf 2105364) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 130855977467986) (lf 1679437) (lf 1679437)) (lf 69826572574767) (lf 8855220860888101011472))) (node (node (node (lf 110510650499207) (lf 8855401018067335692328) (lf 110510650499207) (lf 110510650499207)) (node (lf 1523892) (lf 8559982879317617229832) (lf 1523892) (lf 1523892)) (lf 134704738771141) (lf 136904835801273)) (node (node (lf 82209907429036952849055752) (lf 9298276005921082507318) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091053) (lf 8560172033800502018062) (lf 16980091053) (lf 16980091053)) (lf 8389369885) (lf 3326247)) (node (node (lf 10551960982613844549658) (lf 141302814277665) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 127008023109831) (lf 115459056353306) (lf 127008023109831) (lf 127008023109831)) (lf 15638257831) (lf 3178861)) (node (node (lf 128104984289417) (lf 1157559255659610148) (lf 128104984289417) (lf 128104984289417)) (lf 61028331806795) (lf 1974385) (lf 9372080975723843518480))) (node (node (node (lf 1171595) (lf 7896134299634698403884) (lf 1171595) (lf 1171595)) (node (lf 1515703) (lf 9002956938666584981512) (lf 1515703) (lf 1515703)) (lf 135804116164807) (lf 2105473)) (node (node (lf 29139004497941) (lf 9150548940839411433544) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226783) (lf 1107970178647539732) (lf 12819226783) (lf 12819226783)) (lf 6376054815) (lf 3547567)) (node (node (lf 160532187643941) (lf 738678858970333196) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135754527527676485861384) (lf 8781596025174830497828) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136904835915977) (lf 3408249)) (node (node (lf 128655344124042) (lf 1157555959272161348) (lf 128655344124042) (lf 128655344124042)) (lf 131405532684431) (lf 68727597867061) (lf 9372080982320913285148))) (node (node (node (lf 112711552868493) (lf 8855364992568851546158) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639541) (lf 8781343810401557757964) (lf 8120639541) (lf 8120639541)) (lf 14564384969) (lf 3547567)) (node (node (lf 117659959279750) (lf 9298239989218691383372) (lf 117659959279750) (lf 117659959279750)) (node (lf 2105521) (lf 1044946171204288532) (lf 2105521) (lf 2105521)) (lf 729169) (lf 3490121)) (node (node (lf 161631833538599) (lf 1157533965415399438) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262138234951729288) (lf 115461874925636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943819) (lf 1144046259834699888)) (node (node (lf 11879702695) (lf 1157555960211685458) (lf 11879702695) (lf 11879702695)) (lf 16174948559) (lf 69827109511283) (lf 7600977379558972555294)))) (node (node (node (node (lf 13355835527) (lf 7896107275837910876200) (lf 13355835527) (lf 13355835527)) (node (lf 11879702701) (lf 693629111150739464) (lf 11879702701) (lf 11879702701)) (lf 64327135158341) (lf 66528440393833)) (node (node (lf 6420178585566483398790) (lf 9150485880549023481910) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8389107765) (lf 1044913185855012878) (lf 8389107765) (lf 8389107765)) (lf 999920078253867210) (lf 3391773)) (node (node (lf 981886983952621706) (lf 9372026969911710318676) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1026937276964839618) (lf 7748515301152875118618) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1925315) (lf 3490145)) (node (node (lf 97318121824421) (lf 1157559254988521498) (lf 97318121824421) (lf 97318121824421)) (node (lf 5167947789) (lf 135256305746036) (lf 5167947789) (lf 5167947789)) (lf 13503521126143666798638) (lf 9371765723749927010320))) (node (node (node (lf 110512261177481) (lf 9372026945722454507560) (lf 110512261177481) (lf 110512261177481)) (node (lf 11363716799950966136868) (lf 7748371176069194350600) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1098999269854716114) (lf 14020102025498824769596)) (node (node (lf 114910844559497) (lf 8855364999165921312826) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228309023) (lf 8560235084195285319694) (lf 4228309023) (lf 4228309023)) (lf 14832853149) (lf 3522857)) (node (node (lf 8191210140627843104910) (lf 1157502079175065608) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486466154191170060422) (lf 9076870025646728658970) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781959) (lf 3285391)) (node (node (lf 8560118009301034107016) (lf 1157532867514368038) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 61029271330891) (lf 132507192074417) (lf 9372026936926361485336))) (node (node (node (lf 1663115) (lf 9372080991117006307372) (lf 1663115) (lf 1663115)) (node (lf 12819292327) (lf 135249057988616) (lf 12819292327) (lf 12819292327)) (lf 16577716439) (lf 1056881)) (node (node (lf 12282224793) (lf 9372026963314640552008) (lf 12282224793) (lf 12282224793)) (node (lf 516153) (lf 1107975676205760532) (lf 516153) (lf 516153)) (lf 14967070927) (lf 3260741)) (node (node (lf 125906229469349) (lf 1157532865769537548) (lf 125906229469349) (lf 125906229469349)) (node (lf 110514274869385) (lf 107763280150566) (lf 110514274869385) (lf 110514274869385)) (lf 128108474212521) (lf 3506553)) (node (node (lf 11879686309) (lf 1157536168196784198) (lf 11879686309) (lf 11879686309)) (lf 8781650092566125265038) (lf 13724918087124272185396) (lf 7600833264370896437278))) (node (node (node (lf 918828891648401546) (lf 8855392014166615818286) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639145) (lf 90169349013516) (lf 12416639145) (lf 12416639145)) (lf 16711885013) (lf 3326217)) (node (node (lf 84628054252200188107194376) (lf 9372081008709192351820) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1630403) (lf 14093533204) (lf 1630403) (lf 1630403)) (lf 1827025) (lf 3244363)) (node (node (lf 127005875314855) (lf 1157555955648282638) (lf 127005875314855) (lf 127005875314855)) (node (lf 1486246156383649867) (lf 135253084520516) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 8389484589) (lf 6198817656675055681552)) (node (node (lf 12819226791) (lf 1157560359734657128) (lf 12819226791) (lf 12819226791)) (lf 14027432081) (lf 69827109511223) (lf 9150512888952648220702)))) (node (node (node (node (lf 1122313) (lf 9150503887250951602216) (lf 1122313) (lf 1122313)) (node (lf 11879686313) (lf 945830694041583624) (lf 11879686313) (lf 11879686313)) (lf 64327135043605) (lf 113643749955258445145505848)) (node (node (lf 1187857) (lf 7896134305132256542774) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 8559982882616152113166) (lf 12685107381) (lf 12685107381)) (lf 990912328639266970) (lf 3195173)) (node (node (lf 85837127663781805736230924) (lf 9372026971011221946454) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167279687) (lf 9002902905366661087258) (lf 179226167279687) (lf 179226167279687)) (lf 15638241445) (lf 3195235)) (node (node (lf 97318121824393) (lf 17248239642) (lf 97318121824393) (lf 97318121824393)) (lf 121509793849541) (lf 140203773485263) (lf 9150485859658302554128))) (node (node (node (lf 900812294115631238) (lf 9150404810258172526636) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16443187381) (lf 7305793433487435923464) (lf 16443187381) (lf 16443187381)) (lf 65426781003847) (lf 14093889002893308969054)) (node (node (lf 7674638256168252833928) (lf 9298077857433082495048) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341855) (lf 130851414065166) (lf 8523341855) (lf 8523341855)) (lf 16980353229) (lf 3506485)) (node (node (lf 1319071) (lf 1157532865501102088) (lf 1319071) (lf 1319071)) (node (lf 40136939708425) (lf 135250265948186) (lf 40136939708425) (lf 40136939708425)) (lf 1908841) (lf 3506545)) (node (node (lf 12550774923) (lf 1157555957258895398) (lf 12550774923) (lf 12550774923)) (lf 61028197523471) (lf 7986913395) (lf 7527046286976412385308))) (node (node (node (lf 42334217707533) (lf 8855337970971087274030) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577388711) (lf 945832893064839180) (lf 16577388711) (lf 16577388711)) (lf 8120901719) (lf 2105585)) (node (node (lf 14429905049) (lf 8855365009061525962828) (lf 14429905049) (lf 14429905049)) (node (lf 1564861) (lf 945863679390810132) (lf 1564861) (lf 1564861)) (lf 17114587351) (lf 3211591)) (node (node (lf 125355869667493) (lf 1157559254048997388) (lf 125355869667493) (lf 125355869667493)) (node (lf 128107132035269) (lf 130853024677926) (lf 128107132035269) (lf 128107132035269)) (lf 8855486620552901755048) (lf 3391869)) (node (node (lf 97318390243469) (lf 17248600134) (lf 97318390243469) (lf 97318390243469)) (lf 5436448841) (lf 134705544077493) (lf 8855220868584682405918))) (node (node (node (lf 25840603766799) (lf 9150666020136072118318) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622745) (lf 8560181039900245147660) (lf 12416622745) (lf 12416622745)) (lf 16711884953) (lf 3326221)) (node (node (lf 1269787) (lf 9150548944137946316878) (lf 1269787) (lf 1269787)) (node (lf 1459212463857270853) (lf 1108016358136594452) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 2105565) (lf 3391829)) (node (node (lf 819750800968704134) (lf 141300398063636) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 113813212455051) (lf 9002956974950468698186) (lf 113813212455051) (lf 113813212455051)) (lf 7583932461) (lf 7379409277394614468624)) (node (node (lf 16040583343) (lf 17248927854) (lf 16040583343) (lf 16040583343)) (lf 5839167571) (lf 65428660084791) (lf 7527046293573482151976))))) (node (node (node (node (node (lf 13020250246) (lf 9371729708147047514152) (lf 13020250246) (lf 13020250246)) (node (lf 3288719377) (lf 5682227753418909384712) (lf 3288719377) (lf 3288719377)) (lf 7718264915) (lf 135805189939383)) (node (node (lf 96216999387271) (lf 9371765743541136310324) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548475) (lf 115458116829196) (lf 1548475) (lf 1548475)) (lf 50033349713947) (lf 3490065)) (node (node (lf 120409073885339) (lf 9298239990318203011150) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747322053) (lf 7748371185964799000602) (lf 117111747322053) (lf 117111747322053)) (lf 942187) (lf 3539287)) (node (node (lf 1384489) (lf 141303619682324) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 135253487173706) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 69826572574827) (lf 7895963147455695224848))) (node (node (node (lf 1188989886728896521) (lf 8855364989270316662824) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12550856885) (lf 6125012661583527231496) (lf 12550856885) (lf 12550856885)) (lf 121510330785989) (lf 136905775325369)) (node (node (lf 82208726765350394861289480) (lf 9150566945342316298294) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058205) (lf 90169483231246) (lf 12685058205) (lf 12685058205)) (lf 6241820701) (lf 3211559)) (node (node (lf 52228882915343) (lf 9372063014101892137072) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023060679) (lf 8781596019677272358938) (lf 127008023060679) (lf 127008023060679)) (lf 16040927463) (lf 3178857)) (node (node (lf 101716168319113) (lf 1157536165915082788) (lf 101716168319113) (lf 101716168319113)) (lf 990906280989769868) (lf 9372026984762365821102) (lf 9150512881256066826256))) (node (node (node (lf 1155211) (lf 9150503889449974857772) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 111059801817096) (lf 1499191) (lf 1499191)) (lf 14564384967) (lf 1153061708849987774)) (node (node (lf 3557007381) (lf 9371873840927309676616) (lf 3557007381) (lf 3557007381)) (node (lf 12819292335) (lf 891797393312530452) (lf 12819292335) (lf 12819292335)) (lf 6376087583) (lf 3408193)) (node (node (lf 29140078370853) (lf 1157560353292206088) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877828) (lf 7748542328248197529636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1621361844068098088) (lf 3211639)) (node (node (lf 128655344124076) (lf 1157536168062566468) (lf 128655344124076) (lf 128655344124076)) (lf 131406606491851) (lf 68727329415253) (lf 7600977378459460927516))) (node (node (node (lf 112710479093899) (lf 7822347324439237607470) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655833) (lf 9395404812) (lf 3825655833) (lf 3825655833)) (lf 8120901705) (lf 3449251)) (node (node (lf 117658348617862) (lf 8855401037858544992332) (lf 117658348617862) (lf 117658348617862)) (node (lf 2105533) (lf 1107994367903711252) (lf 2105533) (lf 2105533)) (lf 778329) (lf 3408201)) (node (node (lf 1324087980348211239) (lf 1157516373229092878) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8560262142083443769540) (lf 7748542345840383574084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 909419) (lf 3506559)) (node (node (lf 34637770711055) (lf 1157560357721391178) (lf 34637770711055) (lf 34637770711055)) (lf 7583965201) (lf 1135041811574325428) (lf 9371765731446508404766)))) (node (node (node (node (lf 13355786375) (lf 9150404808059149271080) (lf 13355786375) (lf 13355786375)) (node (lf 3288670225) (lf 7231763262812585050120) (lf 3288670225) (lf 3288670225)) (lf 119860996235458) (lf 1117028512710705334)) (node (node (lf 113810124955787) (lf 9372026952319524274228) (lf 113810124955787) (lf 113810124955787)) (node (lf 1532059) (lf 882783596853755918) (lf 1532059) (lf 1532059)) (lf 122610245066955) (lf 3473689)) (node (node (lf 837756402579759242) (lf 9372081009808703979598) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 954875284611965122) (lf 90170288537626) (lf 954875284611965122) (lf 954875284611965122)) (lf 1876163) (lf 3408225)) (node (node (lf 57727112224777) (lf 1157540563290570778) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996997) (lf 134154512400466) (lf 5167996997) (lf 5167996997)) (lf 62129856700463) (lf 9150368766067990708240))) (node (node (node (lf 110512261111943) (lf 9150548923247225389096) (lf 110512261111943) (lf 110512261111943)) (node (lf 1523894) (lf 8781343808202534502408) (lf 1523894) (lf 1523894)) (lf 134705007206597) (lf 9445854497302812229816)) (node (node (lf 79724190736521) (lf 9372062982216054931510) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341815) (lf 107761669537806) (lf 4228341815) (lf 4228341815)) (lf 14832853205) (lf 3424553)) (node (node (lf 10551960982613844549646) (lf 141303216980001) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 127007486173319) (lf 9003056027753991962650) (lf 127007486173319) (lf 127007486173319)) (lf 16577847527) (lf 3244397)) (node (node (lf 6789194545579406164104) (lf 1157560355171254308) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535523106831) (lf 7584211049) (lf 8855193843688383250456))) (node (node (node (lf 13624270987) (lf 8855364991469339918380) (lf 13624270987) (lf 13624270987)) (node (lf 16577405111) (lf 115457848393736) (lf 16577405111) (lf 16577405111)) (lf 14430134471) (lf 1056895)) (node (node (lf 46731190542357) (lf 9298122893429356281928) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325167) (lf 10334978068) (lf 17114325167) (lf 17114325167)) (lf 8523604047) (lf 3178821)) (node (node (lf 160532187676709) (lf 1157515273583230988) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614661) (lf 115459727441956) (lf 114912455614661) (lf 114912455614661)) (lf 128108608430249) (lf 3424633)) (node (node (lf 1417261) (lf 1157559257807093828) (lf 1417261) (lf 1417261)) (lf 8781650092566125297862) (lf 66528305913909) (lf 7895963155152276619294))) (node (node (node (lf 112711552966797) (lf 9150512897748741242926) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639529) (lf 9002704739286475030540) (lf 8120639529) (lf 8120639529)) (lf 16711885015) (lf 3178761)) (node (node (lf 1253401) (lf 9372026965513663807564) (lf 1253401) (lf 1253401)) (node (lf 2105505) (lf 13556596756) (lf 2105505) (lf 2105505)) (lf 106390194915959185433296928) (lf 3539273)) (node (node (lf 100617059377319) (lf 1157536164438687758) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769480) (lf 127556503011396) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1958123) (lf 1144052856904466556)) (node (node (lf 11879702671) (lf 17248698450) (lf 11879702671) (lf 11879702671)) (lf 14027448465) (lf 66528440377431) (lf 9298077834343338311710)))) (node (node (node (node (lf 1368199) (lf 9150485872852442087464) (lf 1368199) (lf 1368199)) (node (lf 11879702697) (lf 747672307484491784) (lf 11879702697) (lf 11879702697)) (lf 46734814781461) (lf 113643749955258445950943320)) (node (node (lf 7600770206283894702214) (lf 9371846809433940754486) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094009373) (lf 9529622542) (lf 4094009373) (lf 4094009373)) (lf 8191345281055680184474) (lf 3359007)) (node (node (lf 15944730714125) (lf 9372081013107238862932) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 9076680874462378754074) (lf 1630279) (lf 1630279)) (lf 128658297356482) (lf 3514795)) (node (node (lf 101716168335525) (lf 10335035418) (lf 101716168335525) (lf 101716168335525)) (lf 100344237589254090412032012) (lf 13503584176538449985582) (lf 7600896307069098344464))) (node (node (node (lf 110512261243017) (lf 9298275998224501112872) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716799950966136852) (lf 90169080578056) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 1098999269854716100) (lf 140754468896956)) (node (node (lf 7674566190327676371080) (lf 9372026955618059157562) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523341879) (lf 8781596013080202592270) (lf 8523341879) (lf 8523341879)) (lf 14832804045) (lf 3391789)) (node (node (lf 270365) (lf 1157503178686709768) (lf 270365) (lf 270365)) (node (lf 8486466157489704943750) (lf 130852219371546) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577781927) (lf 3441009)) (node (node (lf 12550791341) (lf 1157533967026012198) (lf 12550791341) (lf 12550791341)) (lf 61028197556239) (lf 1153054011731607728) (lf 9372080980121890029592))) (node (node (node (lf 1155085) (lf 7600869301964008489006) (lf 1155085) (lf 1155085)) (node (lf 1564855) (lf 78074720927756) (lf 1564855) (lf 1564855)) (lf 16577650887) (lf 2105599)) (node (node (lf 14429708441) (lf 9372062992111659581512) (lf 14429708441) (lf 14429708441)) (node (lf 516145) (lf 11006148628) (lf 516145) (lf 516145)) (lf 17114587355) (lf 3293509)) (node (node (lf 125906229502117) (lf 1157533965281181708) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 108862791794726) (lf 114912455614601) (lf 114912455614601)) (lf 136904835670185) (lf 3539321)) (node (node (lf 11879686285) (lf 1157552660871446598) (lf 11879686285) (lf 11879686285)) (lf 5436465229) (lf 13724936101522781667380) (lf 7379481342685233922078))) (node (node (node (lf 918828892453707914) (lf 9371900848231422787630) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416639129) (lf 91268860657676) (lf 12416639129) (lf 12416639129)) (lf 14564368537) (lf 3178765)) (node (node (lf 12416393353) (lf 8855392031758801862734) (lf 12416393353) (lf 12416393353)) (node (lf 1663171) (lf 1108013059601661972) (lf 1663171) (lf 1663171)) (lf 2105567) (lf 3293515)) (node (node (lf 127004935774343) (lf 1157559254183215118) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486246157188956235) (lf 111063962566726) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 7181279277) (lf 6420178585559972954128)) (node (node (lf 11745419407) (lf 17248878696) (lf 11745419407) (lf 11745419407)) (lf 16174948553) (lf 66528440148023) (lf 9371873817837565493278)))) (node (node (node (node (lf 22541666230281) (lf 9298077839840896450600) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686289) (lf 1044909887320129544) (lf 11879686289) (lf 11879686289)) (lf 102762974726248130400632852) (lf 113643749955257345633878072)) (node (node (lf 9346855575561) (lf 9150512902146787754038) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 8781343811501069385742) (lf 12685107373) (lf 12685107373)) (lf 999919527894007962) (lf 3260709)) (node (node (lf 846764701413228684) (lf 9372081014206750490710) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 179226167328839) (lf 9076689881661633511450) (lf 179226167328839) (lf 179226167328839)) (lf 16443547845) (lf 3228003)) (node (node (lf 101716168335497) (lf 1157516374705487908) (lf 101716168335497) (lf 101716168335497)) (lf 112713566560397) (lf 131407143362735) (lf 9298077826646756917264))) (node (node (node (lf 900812294652502150) (lf 9371765739143089799212) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12685058213) (lf 7748515291257270468616) (lf 12685058213) (lf 12685058213)) (lf 12618104422856315822162) (lf 14093889002893308837950)) (node (node (lf 221205) (lf 9371864833728054919240) (lf 221205) (lf 221205)) (node (lf 12819325111) (lf 134149948997646) (lf 12819325111) (lf 12819325111)) (lf 14832738461) (lf 3359031)) (node (node (lf 1319069) (lf 1157533965012746248) (lf 1319069) (lf 1319069)) (node (lf 57729259986953) (lf 91270471270436) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642313) (lf 3539313)) (node (node (lf 15772115117) (lf 1157560355305472038) (lf 15772115117) (lf 15772115117)) (lf 114912858300615) (lf 7852679251) (lf 7600833263271384809500))) (node (node (node (lf 1207006484530069517) (lf 9150485876150976970798) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 2023607) (lf 1044912086343385100) (lf 2023607) (lf 2023607)) (lf 5973401625) (lf 3187075)) (node (node (lf 12282224775) (lf 9298086866831360507980) (lf 12282224775) (lf 12282224775)) (node (lf 1564857) (lf 13153894420) (lf 1564857) (lf 1564857)) (lf 14967038111) (lf 3227975)) (node (node (lf 125356406538405) (lf 17248124940) (lf 125356406538405) (lf 125356406538405)) (node (lf 128107668906181) (lf 134151559610406) (lf 128107668906181) (lf 128107668906181)) (lf 9150634525732254580904) (lf 3416479)) (node (node (lf 103915460010125) (lf 1157540566511796298) (lf 103915460010125) (lf 103915460010125)) (lf 7583965261) (lf 1135043461982748884) (lf 9150368773764572102686))) (node (node (node (lf 43432789811215) (lf 9298239972726016966702) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622837) (lf 108861046964236) (lf 16711622837) (lf 16711622837)) (lf 9150562459341049888920) (lf 3244303)) (node (node (lf 2080612379) (lf 9298122896727891165262) (lf 2080612379) (lf 2080612379)) (node (lf 1459212463857270853) (lf 15972810772) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1777873) (lf 3490133)) (node (node (lf 1035927981531660455) (lf 141300532297748) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410282221707) (lf 115462277578826) (lf 120410282221707) (lf 120410282221707)) (lf 8389238829) (lf 8855148803294062952464)) (node (node (lf 16040452239) (lf 1157560360539963508) (lf 16040452239) (lf 16040452239)) (lf 6107603027) (lf 69826975031351) (lf 7379481348182792060968))))))
set_option maxRecDepth 524288 in
private def p24171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca408d85cd110e307462443298cae196c457876908ba228c19480068237196432b88b1053612b432e88ab07ce084c09d865b115e1934177861f0e9a1d3c33286670d2a1a0c388811b015213bc07e812700f6311c3f345e98cae19744558659116215ec41f8c77018a007432d88af0c9a140427e82ef05d60b9c17d83071142172c23184a50bd214f430f874d0cca1bf421080fb0f62033c63e45e98cb2195c45883071142196c45785cb0612197445580c5003a15ec41f85030a020bb4175836f036a06cc00d81510a7206142f489f30b5e07e44fc40c58cae196c457865d1156196445885030a020bb41758c810a7a150440880c506e206d42bd85790a4620fc44d8151060e221c2f485cd1289031632b80c51136195c32e88ab0cb215e445840c58cae1974455865b115e32042a08811006a1e5401b87b1005e322c64487690a0613f417782e719320ea41d3830706123274062883f00b21f140918c9f80a6001a062c6570cba22ac32d88af0a82204432c82ed05ce078406281510bd1327632c86571162196c45788a10b96197445582ed05ce25742bd85e9107e326e0a881e09933195c32e88ab07ce196c45784690272015c64bc0ad19271a0c3338c858d1a03ca640c6570cb622bc32e88ab0cb222c43b4850309fa15ec2bc883f113631dc6498c8507460ea4024805700da01bc3ca87c50276084c256829b18fe1a0433286950236047464084690f6232565f88c8698ef195c32d88af0a020bbc1758271191631da649c6570cb622bc45086591162172c6498941128a14642ef4c938cae196c45788a108c6196445885cb0c9a187c3a986690d621d3c33386830cba22ac2bc889b0af620fc28184fd05da0b9c6448c7f075207841848363028a27cc0c985e902a2204263fc05700da1e5409d8c7e99230c74647c303191b2f0436d4c8b84de09c440880370f6132261088213102200d43ca4c878a020bbc17580fa990b195c32e88ab0cb222c41838c838af2226a640c0fd0cae196c457865d11561964458864d0a06140427e82ef05ce10dc09085c30f8a187c08b874f0af615e4333883f11361a0c1d4806d0f2a084c63fc3e7015931f63e2806f024931ee3a6875d8ebe1d7263ccc750f2a007c63bc0fb0f6131d628182ef05da01b405e4c7398e60c1232fc65f0d36053a639c6d918e31a8c0a74c6f981605aa636c6a118d71c2c36b40c58cb2195c458865b115e22842e580c498d319b43494c67860e177a632c02f000d012e0258bba9313262430a898298bf0c044cac5090d9e16a63ac871a8b4f16a428885a6818b195c17384fd05de04943e2895d130e045c4ca8c5f130e195c17384fd05de04943e28c61018a1ec2631c28f045d318628082ef05d6002c07d4c5f8cae1da462d4c5d851e08a262dc051000d31664ee83b113f9315e2908bd698ab012c08a4c538a620cda601c045000d1ff62a087fc8cdf1d6433746ad8d5a300c18e4c51889e0cda627c019066d31360258006989708cc0a741098586042409a4c49843a05440d744c18ca6117426084ee866f0bd419b4c4587e23112617c4f70cae30ba623c2e309ee04d2622c30706d10d4617983eb09aa30fc1a8850506f611cc18a45bb8cba0fdc2dd495582e206ba4a9c95312aa0bc2621c307096e0e92620c65d0b7530fe25784b1062930f61bd83d0987715bc2d14c398d8e0b6a61bc5af0b290d461f583510a0930d61798312986705440da435186a20f42618c2f5064a001a617c3d107aa15b42d14c2d8cce1d3a615c13f097e01bc09147158cd61c5427747638eca1d8a614c75f0d71309e0d9801b06dd26864d189a105e1309628d83128aaf155c3194c23843a0a940a8894d929e253417849b1936226cc1784c218a5a145a60fc5230745307600d800697db14245f68168983715bc60cc52f0a2d19fe35487490cfd305e17b857107151b2e32a85b305b61ce439d86ca982b011c0ed80708e5b1d643964c138cba196432b8885110215e44324c118a060bbc176806d0171303e38586e0981b05a40a68c0b97c61a92604c56906f1246632e865b1231301e5e4831a8cc7198c3564c058d5a0c7c601c6630dc53006227801901d92fe61d98bf897ff197432d85590ab60ce40c3831b02d21b8438586aa97fb149c2ac4bfb8cba196c2a18545115124662a1854512312fe62b48bd597aa14225fbc7490de92fd62b385088d47198c3514bf385ee0e7c18a4bf18016001a5f7c50917db1a9c3ad871c97d7062c0a64be983d205b25f0c39317c12f9e00381bd02c12f9621585de97c71d6434d46778eb219da5f0c56917bf19841bb4ba197421bd25eec02d01752f6e29489fa97b3097c306490d8bee24325ebc65b0cb2090c2f04bd58e461bdc1bc4bd3871e0ddc5e8cbc306011bde38586f68cc31bdc28486610e452f3e0218015000d2f361d8837917970c7c5e4cba90de52f1e1c78bc586ee0c145e1c6f117831d643674bbf8cb6195c2268608977b02fc4c24bbb8022001a5dcc11700c12ede0218bb58012001a5d9c043000d2ec61c78304975f16f42844bad8a120c7c5d5c71d17531d6c36e4ba79326278c24389ec974b1c7c28448578cb6196442b886f0b9a21c25d1c44f08212e863a4871e973f1d6c3534b9d8cba195c0fc85a2973714dc3054b9987c608442a185b2972f140c280832106cd) (q (ReplayFast.packedGroup 6 0x258a641c7550e2e1a42470c04f11c1008e2a18022990312b4277486584c6182a08ec29b02391ec6136861e8d631ac43d889c5067e272a40cc65d0cae206429f88649033197432b881911a930ce17682eb186531d62a08c7498ff13bc05487130cd21a12616c055000d23ce227840c915703d4455811c8e8f1d6c3a348ef87a60cda364c045188d018e03180068d631ec41a186b083d7197432c865703d61b2449448a383c207ac3b548978092001a446c83f000d21962a28834909714840af482193a20e3c4f348198a822062011c02312811f2632c86570cb624ac32e89290a0614041b888d90a7e00844a047b389de187c61687108f4322142c7890e8ed7196432b865d12520bb417381e10d9315f442a41eb8cba195c0f546b1867a275a012c65d0cb6158c32b89270f6a20d446a8545004a25020f5c5790afe214a06cc0d9111a170c3b080570d6214f40f5865b0cae23cc32e88ef0c9a140c27b82ed05d61dac63087b3027211a430f874f0cce1a0c39b86c9112e1e8410983e7015a02a42d9801d00f616140d7801b02e20f5445146c98ed61ac4446851903d6195c32e88ef0cb223d42bd884b107e0bb432d82e30ab6144429685270bc21b241138011040a0732364c2e7111a196c35886590cba195c4778821042223cc29e85c301b219343b58c610f6611a430f874f0cce1b2409c88f50af6212c27e82ef023608bc0db828f10ca048415987c905360b6a3b5c1eb0cae1974477865911ea15ec425883f0ed6001a06cc1eb0cae1974477865911ea15ec425883f0ed60364003488d83d6195c32e88ef0cb223d42bd884b107e0b9c358853d0ed6196c479864d09fa0bbc175800718c209143d9888d045a11a4138828f18fe048406687c8912f140c17782ed05d600ac44b81ae98ff173414a82370c3e1ae43af874c81b3196c32b88f304e209a43d980d9023531f61b1831098db0c14636814c98f3197432d852d0342156a614c04d17691d8617681eb0cae196447a865d11de0b9c0f087608d63196c32b88f30cba23bc61488210a8207ac4d586b1107e1dac003801713760624005894098eb007c4a04c2983d61ac441f82ed0cae1dac613c2eb036a06c4609c00d000d07ae32b865911ea197447781eb0ec12eae5d5850883d7076c0f548bf8cb619642f046af802202ea274c50305de0bb403c8077008602ea0f5c1450cb6195c479865911ea197447785030a0213f417782ed05d60b9c0f5853d0a7e150445f882109d21e84357813b0d6205444468295024a1f24609836f036603ec29c87b3173a03342d78984982709b400e80370f6611a406680f5047230a43454b9d8ade2e72472c5030a020bb4175802f184d226e00d81b28d63195c32e88ef0cb21d8447a46af8cae196c479865d11de07ac2a088210cb223d42e68c75111913a628182ef05da00d405e41eb89d21abc4fb86570cb623cc32c88f50cba140c28084fd05de0bb417588210ac607ac2e588e5086e0d8c05e80fb0f421ecc00f894883d727dc32e851d0cb6156c293865711e6208413785630d7605140f546af93ee1aec32b851d028a196c479865d0b8613a441085630ab6149c13781eb8cae196447a82e709fa0bbc09287c9053604dc28082eb0d621e840f5801d113507ae32e865711de0f9c108864d05da0b8c0c986af0cce1a0c364873701560b6c2d9807b03d6081460946b18cba195c47782110cb623cc326850305de0bb405e801d0066064c3d986b108d219a463bc7530c3d13a632b84e9111a196447a865d11de31d60a887618af6212a35dc51d0cba196c296819b0ab513a632b865911ea196c479826d052a17340a2864d046a1ae435d86650cce1d343b0861f09d218d260ec45d0c3d2e862848ba106e9226e00f889a91c3004c00348af860231b40a548ab8d2a1d7c34548a390ca020447048a18cd21ce244dc0fb0f65225e00980ba910f140c17782ed000e20fc0a8803d00c6013405c483f85da0b9c02381e09023197432d89f3135a06ac2b1c5630a1615823d8c93f127a0cec4a047958c3e0d343a986eb8e761baa3b4c2ed05d62ed40d9411b8cba196432b88b1115620fc32b865d115619644588c830cae196c45787690f6209c409c80c5112e119c32e88ab1142046c03687950426324c63f411b9142195c32d88af0cb222c408d85cd110e1da43d882710cba22ac06288970a7e119c1f1850309fa0bb417383a903c20bec0a28151069a20443778211032619b435a411b8cae196c45787690f6209c432e88ab018a225c29f846707c61964458864d0a0613f430f85790ea6226c33486eb11420d3408d82fb0751228632b87690f62031444b801d004231d43ca47699142195c3b48c95037a08ba450c6570cba22ac32c883f11611f160d5815c8237015c32b865d1156196c45780c5112e14fc23383e30c9a09c430f874f0cce046c09c86830f8a01a43ca82130159046e02b86570cba22ac32d88af018a225c29f84670cb222c408d85790f2a01b444d483f8af620fa062c6570cba22ac32c88b1018a320a194cbb30175031632b865d11560ca440880c5003a1964458850105de0bac2bd8c79107d1f9e00c80068bd30c1c21b4329818a007432b865b115e1974455865911621da4281850109fa0bac2bd8c77107e31d43ca85e907460ea41b883690092015c037853d0f8a) (ReplayFast.packedGroup 6 0xbbc05386570cba196449484ad026e02343328695023a196c493829b0d720514052888f01221eac05c80090eda221c32b865d004a0024053876d0a0613f40f58761074e036e02780068123197432b809d00b2024442940a58b9a09b411c409182a200f46308040804b197432b808d0cca028448a8695014a024432b865d05de0bac28080fb0f6a0334447850305da029c05e87ab11aa0094051815100b2214a052c6570cba140c17682ef014e02f43d58659125212b409b84fd023a016c3b083a9060e235432b865d0a060bb417780a7017a1eac28082eb01f624e401087b48143195c32e850305da0bbc05380bd0f561bf434a8659125212b409b865b124e13f42e5846301420474210805b05f60ea43b040a18cba195c28082ef05d6033c05040a38cae197428182ed05de029c05e87ab0a020bac49a8021014303ec3da40918cae197428182ed05de029c05e87ab01220c1c06c805b12bd024628084fd18ae10da046c6590cae19744948137014e196c493864d0a06140427e82ef05da1a2c3a680a1111e02343da846904e203cc078801d019e02f448a87ab003e008441a88d50146054442980a506e2024421b40a5860e15fc06c40a38c9a0bb417582e7048a06d4048c5c30a7a187a046c74d014e195c32d865d124e193428182ef05da029448e845d011a1eac05e86e7006200cc41a856304de256c4c1861d022e028a046c6570cb6197449380a5123a036c046826f021620d2046c6570cba029448e86c7026e196432b865d12520a6c32680db05b61c3c0858c6105de0bac28080fb013a195c32e876d007a001c32b865b0cba249c22e8659125212b409b80a70c9a140c27b808d0ff2133415c84ef11020f841ed876112120dfc048837d06aa0f42046c65d0cae13dc17780d502360abc15988b711020234084410b85de0bac28080fb003a318432b865b0cba249c22e870f0d02196449484ad026e1db4326803711aa0f9427784c101561334490807b0ff2311c085800681b7197432b876d041a081c429888103723252052c6570cba1b1c32c8929053604dc32d89270c9a035c06e80db0ff2046c13482b505b6195c32e8699026e029c32d89270a06140417782ed05d603ec052812b0f5600c405c86e70ac601ec4c1895b022e04a2095c65d0cae1db4106820710a622040dc8006814b197432b8033006e1eac107883481431b1c34c868b0cb2195c32e8929053604dc053865b124e193428182ef05da09b464487b50256139c22e891d01ae03743fc811b056a0b6c097807b01721eac052865d0cae0b5c050812f01ae1fe2052c6570cba196c493812b08ce235422e891d09ce1a2c64487b504da1b1c34c865912520a6c09b80a70c9a035c06e87f902360ad416d812f041e029441a8037126904ae32b865d0cb6249c3458c890f6a09b432c89290b9a1d3434081370eda193428082ef05d6187c1a480d301f6318448a801d000e04ac37387ab191622fc0564c8b814e197432b83e107ca1d8446a830706fd22fe32e8657041a081c42981b911011b9e0188033103104ae17786570cba196c493868b19121ed41a4826d0cb224a42e6864d0e9a186c3638699053604dc053850305da045c051891d01ae03743fc811b056a04a416d807b01421b9a051c70f0d32196432b865d125212b409b80a70cb6249c326850305de0bb42fb811b01aa1fe426684ef025601ec05186e781721eaa1a4c6570cb61974493826d0cb224a42e6864d0e9a186c30f868b19121ed41188c8b130e196432d85e305de0bac28080fb003a31842f5870f0dce195c32e8929095a04dc3b689270c9a13dc00388bf05f6147c215898119320c1c46a881900621eac1f284ef069210ec18b84591239326632b865d0eda0364188805b00661eaa45fc0a7117e0dfc29080d9107e07aa645c0a712953226136813708d2033407849899312261a432c65b0cae14dc43248ab827222aa61dc65b0cae182a5f2c65b0cb22f92346c7510d19255628182ef05da022c05d46c985de010c36440a7814e3222360c1eb01b119a628d85588953197432b85311875029e05380110a060bbc176800b0175029e00580a68773197432b8503185e169a053c0a70cae19743d586c10f6a140c17682eb003212a446a802107ca0044334868503661ac40b88177185e0ee2342c65d0cb6195c17682eb0a4e1564286851d12aa168a334c937127e197432b850309ee0f544a183bd121112a6008865d014e0064280850306d223942a7800109ee0bb41758c8b07720f44617839f02e201d40ed81ae8773029c32b865d0f56196c49386c10f6a11a409c80570cb224a43268909190a22042d38081040e25d44b680a907720ec4342896f0cd20e7c38980d9095213ba642c65d0cae0bb41718171040a199e2b785a0814f195c32e87ab00021b043da813900ae20d400f820f0016009464286670d0602b405383db00f624246188c8a990b007c32b865b0cba249c13884690272321237fc13901ea02b434687510d0519ae33586fe992714742ac4c8b8cae197428182ed05de02ec3d5850109ee0f6c1f283e11212235406c83d1073e0da2360cc61191119b633686c09913197432b876d12c7011c00346bf8eca1afa1bfc65d0cae140c27e82ef05da0b9c1d2837f009e014c1be89210172048c62389090f561f2c3fc807f0206))) (q (ReplayFast.packedGroup 6 0x33c3e6812500ce001a096c65b05d60374034865d05da158c2ac852d17ae06ba07ac065000d037607a82e709fa0bbc06e81250242011432c86570ede001a07ac00b0cae196463087b70cb624ac01282ef0a061404176812d11b223941b7883b002a31d405d87ac81bb196432b865b12560094177850305da037463087b7041a04b407a88d9017a23943d682d598ea20ea106c00b01b903d632b865901ba31843db800105de140c28082ed01ea04b446c836f0c32005405d8072825b195c32c8c610f6e03d417d865b125609c42e180250c9a0bbc28182ed06fe008435787ac81eb196432b82ef0a06140417683710f9223643d686b1002a02ea06ec6570cb21dbc17785030a020bb417580dd01ea03ec1b887b711b21f2435887ad065204ba07ac0dd0cae19643e681370cb624ac01285030a02007407a827108d204b429f854111b220ec1b38035025e1eb402b821307ce325a096c6590cae196c49580f508d209c400e86810f99045e1ca83a911e903d600e80dd0cb2195c3e681370b86196c49580250c9a140c28087b7022e0d9c0198037025e1eb441d805704260f9c2a0826f015a03d4343844f0e2e247c3aa8c1c822f195c32c865b1256009446c853f1306195c32c876f000e014405f899081eb196432b850109fa10cc256891681bb195c32c87cd026e170c32d892b004a193417d82b501ea23641f1853f08ce260c4f5820d003a0dfc1a682d505b209a413782710dca1bb437488b110761edc3b287170ea200c434b87550d061eb406e80d50c2e02b448f87fb022e10ec096420d804a196432b865b125614fc3b782ef0a06140417682eb01f625043db80210f5a0ca405e40f58cae196410688910f9a196c495876f004a0bbc281850105d603d407d836f0f6e04bc30c84e9186620ec63a80630f591866034865b0cb2319a07ac6590cae196c49580f509cf09bc138883b006e1eda07ac355003a0ad42e186590cae196c49580250c9a18643db84690d16150441d80350f5a084c1f380f50c361a5447a8307122e033c4c084e712fd1a5609b805b192d03d601283e70426196432b865b125611a409b874f0eaa1d4438b86830d2202b407a805b019e23d418389168d17196432b865b125618643db8469003a1a0609b85c30c9a199630f87550e2e1a44079461986aa007415a813700d2170c32c86570cb624ac012864d006600dc3d6883b04260f9c2a089eb13ae139c30c874f0bbe1d44183868311ea016c05644e78cb2195c28084f70bd610f422c891e86ff0f8c29f84670f290836034865b0cb208c42f040698cb2195c3b7851f0a42146410684e70bba22443328855107e01a43e6888d0cb2195c32d892b004a140c2808c610f6e03344c1853f0a82236441d802f06e101a632c86570ede01a41bf87ac8ccb195c32c84e70bba22442908519041a147c32d892b0ede0bbc281850109fa0bb417582e70d1619940908045000e003c006836703621a02345c6590cae196c49585030a020bb417581b506e21a0641d88190d01199610685210a32073c28f850309fa0ae41d1804900e2196432b87cd09ce1774448865b1256009434588d90a7e26ac4c18147019a20ec01887b689cf1994273468b8a42146432c86570cb624ac012802d006a139c41d85dd0a822244340c14713550ae632c8657004a15f447a420d8a3e083415c86c08ccb006432c86570a32147c281850106ce236400586b089cf148432c865b0a32147c32b892b0ede00942818501111a001c42a84e706ce236429f89ab03a2011c4ad44e789ce196432b876f11e5139e28c851f0cb2195c32d892b004a140c28084fd0866245c256853f0a82236441d836706e200dc01a801d0f6e1eb40178213004a0f9c32c86570cb624ac13884630ede0bbc27e82e7025e015c37f80cf0f9a13066018120895b260c4e5841713d5108628c83db8a52145a1bfc0070032002c1bec0250cb2195c281850105da0bac0da836f1076008e01188d88693009432c86570af601643e642d785ea0d5418842b98a0613f41d442b58a3e2f92157c13904e211a40788c830c3d08d632e865b046904be097823985ea001a11ac52b0ab5083e0988204841b0bb4173852103c107ae4ad8991022e260a0e9c2f5174504be097810b80aa140c27e810a825f0bb41738c5703c1029e1aa803c814716bc01240a18a621682012c65d0cae13f417782e7014e009409287ca81230bb41738c9a811b1b3c18240258122023433280a70cba195c3b6850309fa0ea41d3802500aa2fc405080a3122a0c1c46a40258cae197405382e705da00940f0885309fa140c04883a70eda0bbc02c87ab025602f2048c025014e0bb417388a301b1009601286570cba029c3b6850309fa02441d3812b80aa2fc2048c02501220364053895f014e197432b876d0a060bbc176805b0f5602e40168129809a001a08ec5230625042e1d386c08123051404686650d72196432b865d12520a6c32d892701220474085888f0b9a09b411a411d804a029c32e86570eda196c493850305de0bb440c856312b6002c08b803d1322313405c410b804a051404686650d6e195c32e80a70eda0544429811d001207ac3b0810b000d047632c86570cba24a414d80a70a060bbc17680b90f56016410681d28217029c28184fd009e0e9a052c45117b10246012850305da) (q (ReplayFast.packedGroup 6 0xc4079836300d6042c00e865b1256009432686b30e7a16cc2c2808902c6068441d826f0321018e03386590cae1dbc177850305da02e406e82b900c6215206ec6590cae1dbc07a406b803a00b432c86570cb624ac01282ef0a06140427e82ed09da13ac1f383df0f5a23d405c8035006601b4035805710761edc42a87cd04de0a5c45580cf01b903ce018810b004a196432b864d05de140c28084f705da25cc1b389d702e203cc2d983e707b20f7c3d6890f11ea02e41cf83d081e700c401689f30216007432c86570cb624ac17582e70e721cfc39d86cd0d6a03cc3db8037107609bc0c98145025b260c1228233112103ce347892d0cb2195c32d892b04e211a4079410b804a196432b8211042620ec01a87ac8063007401686590cae196c49580250c9a23641f1846702161edc09689f312e6275c4c1812f069a1bb438b873d02e216cc5cc8213107600c43d641718cb2195c28184f70b0a0ef41ea890e825f00b432c86570a0213f417d841d01b904b632b865902161edc32d892b11b2119c01283e3005a197432682eb05ce158c0d081ab006209143d68891042609b404485850a4e16cc2ac87390a361cec0938c768113140c27b82ed05c60222085c6590cae196c49588d908ce00941f1801d0cba193409c827101e61a4434987170d9a1d54377861f069a0bec08585630356049e01686590cae196c495850109fa0bac1738245086e22442e789168217196432b865b1256193413888d908ce007409c80f30d221c5c3aa861d0bd600941f186930d9a1bbc1a587190ede0bbc28184f705c625cc08584ef024e0eec3fd890f026a0f440298bf0824f25cc32c86570a06140427b84d1099a131c093890f123e248c4c883d109261162085c0250cb2195c46c83e3003a196c4958467027209c407986930d9a1bbc1a682fb0c9a1a4438b87550c3e00b428084fd08360372033c00b00cd037621b891681130f5410280dc80cf006401286590cae196c495806711b214fc28184f7011225cc4eb810b13c20f441d9890e8113195c32c850305da0bbc05d87ad00ce197432d84f705c6158c04483d501ba05c410240dd8cb2195c4878025110a163c06e410b8cae196428182ed05de02ec3d680250cb624ac03388d90a7e1dbc4b9894106fa1ac404f852306220e7c4ad40898cba196c342856280cf197432c86570a06140427b80690f5a019c1d5832507a20224005836f0a4e30bc0f180690cba196c281850105da0bac1b783690a36156c0b881af021604b40978bff1276027c4a8412f927e027c4ab412d8002076c1cf8074821725b45ff896680cf195c32c80690f5a1974281850105da0b8c48780670016006400b836f01ba0814293866681bb196432b890f0cba22142d3808112e9021e39e87170d0d01a6177850305da2f72033c6590cae009417682e30b0a163c4428017040900b632c86570cb624ac012864d0b86037429e806718c21edc09c827108d2187c3a787510d061cdc0348057010e00b43d6821307ce16cc05685850042007c46c883b0a9e02244878c850259022628184f7064a0f52016c65d0cb60bbc28182ed017600b40158562810f01a402b86590cae196c49585c300ce31843db827101ba14f432684690c3e1d3c3a887370d0604e4012807b01521eb40438089110a243c10483d90b1e16ca054c21307ce02a2034c6590cae196c49585c300ce31843db827101ba14f432684690c3e1d3c3a8868302720094177850109fa0bac17381250f9a01a43d6821307ce042c097807b002a004c05480ab00b2016c010801f10aa23d446c883b189231142f1412f804a195c32c806700d21eb4109864d0cb624ac2e18c610f6e09c406e853d08d2187c3a787510e6e0f9c2d985850a0613dc17682e30032005c1ea82050f4104b62c788848217002c033406985de140c17680bd001202e2033c0dd0a7a170c32c86570cb624ac32682ef09fa0b9c033801d025a04943e6813700d21edc13884690cc901a632c865705ce13f4177812d024a1f3409b80dd00ce042c1b1801d0a7a01a432d892b0ede140c01980370f5a20ec2ef826f000e04bc02d88f500aa310a097c02507ce084c28184fd05da0b9c05686870e2e1acc0c9814503c20ea4360412d8cb2195c3b78962821701a406e806718f214f42e186590cae196c49580250cba193428184f705da0b8c46c855907c6119c2958527021604b43db803b04e202bc30f83d5040a1d3c48788850ea2163c10487370b6504b632c86570ede011c64a410b80ce196c03486590bc2195c3b7812d0f6e3254443810a825b019c32c86570ede0bbc28182ed01de00ec09480b880cf037429e85c30cb2195c32d892b0c9a0bbc281850105d603ec3db812d055e019c1b4812f0123195c32c87b70ede0bbc28084fd05ce300c09087cd019e245c219844f000e1b2407340678cb2195c32d892b05de0bac28080fb0f6e11a413885c301ba14f4326861f0eaa1c5c348813901e604b43a787510e221d343af86fb0a0613f417682e705f60ad4033830711ea083409280bd0f9a1eb4644801f112220ec04886c0841b00941ef86590cae1dbc32682ef09fa13dc1738057180604843e684ab09de0e5c1b984971246120c242898e80cf196432b876f0c9a170c06e853d05de0bac28080fb0f6e196c49582af00d213f41738917062a) (ReplayFast.packedGroup 6 0x311c173804702460bb428180b912f2267408581b9037a049c096879702021dca085c95f0a0613f41d38393021504b6093807d0f86040c43541278cba195c3fb87f30b1a1f6a085c0d90cba196446e858b108615ec46f40f590b6231c2c688c281e7087c05c40dd86d613fc1b640cf87d230f2066c3f109621412056c6550b6502761fc80b8812304fc092408981da03a4005827d01f501be28d8c7c80d713c427a83a680cf11b426d83eb0a09018e008809480b704dc3288c8080b30fa403783a6803f007c026801f0cb2195c3b78bba80631ab40b5402d874e0c3a011c1f70399007e32c86570cb624ac01282ed05d600c400f8023005a00f44b9853f0a82236441d8355036900f632e865b0a560d4c334402d803e008c016812712ed008e00f8031004601641ad8353005a196432b82ef0a0213f417582e7048a03ec093843711221edc01e898680b3008c00f8031005a196432b865b1256009428084fd05da0bac173824500b222442a0883b036a06c41aa803700c610dc3db803d81a2245a011c01f0cb2195c32d892b004a236429f8023007a016601689f31356196432b82eb05ce04b201ec0250cb2195c46c83e30cb624ac2338031062e14fc1a586ed0e2e1d5400f802d0cba193417582e70a56156428d8245024e1ec444840238cb2195c46c82ef0a060bb400e80bb0f5a027c02d401f828a00c4033802d0cb2195c32d892b0ede009432e82ef0a060bb400f87ad017602e401188d90a7e204401e806b0a56324a01ec52301ea0c42011c02d0cb2195c32d892b004a0d541ad803500d620ec2a089f2803f00c401686590cae196c495802505de140427e82e7003e008c09287cd007a0d541ad843700d6245c4f9898712ba034c2a08059112220ec0a88854807b196432b82e709fa0bbc00f8023024a1f34012809d00ce196c495876f11b200f429f81ab18b607aa011c01d004a0f9c109813b00620c5c32c86570cb624ac02b80ad0d121b34377802311b214fc233834a804700c4033802d0cb2195c32d892b004a140427e835506b610dc48b802300d627cc2a0883b006e0242035c6590cae196c495802d0a0213f421b89170046106409789c9139618544e8805d8a6a2efa011c98712fa262420a8535177e260200fc03100ce00b432c86570ede0bbc28084fd09ee0bac07d87b70046015c02d88d900ba24e44c3801f107601ac1a9843712fa245c20a8981000e103c0228049093501ae01686590cae196c49582ed05d6262443281b280bb196432b805700b6236417782eb0a0203ec3db809d0062019c016865b1256009427e806b0f9a033c48b843706a6037416a405b8cae196417782eb0a0203ec3db802d0cb624ac01280210322251409789388047195c32c82ef05d6140407d87b7028a00c4016802509fa0b9c092810b0f9a033c0668917112210dc291805d00b2016c42a88f502a20c1c41d82350045017617d86590cae196c495802505d60b8c49a8191003e236441d830718461b02018c0670cb2195c3b782ef0a06140427e82ed05d60b9c01880bb0f5a03cc07d81250f6e1f3408580cf00ba245c0b88c4506de1aec00380890d82149c0dc83b88327149c2ad417181e6195c32c850305da0bbc01880bb0f5a196c495802511b214fc0b889731282027c4ad417182e2148c32b86590a060bb4177803101761eb432e865b0d76064a0b8c0f30cae196428182ed05de00c405d87ad0cba196c280836902e2236435886bb0a3a064e5fe808882e3140c32c865709fa0ea43b588f48217252c49c809f12c103ce03386590cae1dbc17784f705c603cc3fd8c03026903ce32c865701e61f3402b850305da0bbc01880bb0f5a196c49580250a020bac07d87b702160bec0c888d906de146c0c9801f1076153c06e896112fe01f403f817117fe26145ce897a832700c432b86590a060bb417780bb0f5a03cc3e6810b0a02009432d892b00ae0bac07d87b705f6064446c836f0a36197449b893f127201f403f817101ba221448789430b3e156a0c8c46907ce084c09d853f004202b41a681178d121b34377410b8cae196417782eb0a0203ec3db802d0a0613f41b4843711b2245c01080cf127103ce033806b8cb2195c3b782ef09fa0b9c26040318cb2195c32d892b004a0074018853f0a82236441d810b006e00d43db87ad027209c423483e700d6325a06ec02d0cb2195c17582e70f9a033c066891711220c1c122815100f101ae32b8659004a196c49580310a7e23642a0883b006a1eb401b87b70a06140429e836700ce0bbc27e82e700ae01ac06e81250f9a0164066885502a2224206ec0570cb2195c32d892b005a1dbc06e87cd0692016c42a88f502a20c1c44889170b9e261a06ec2ef09fa0b9c62d812280d7015c01286570cb2196c49580310a7e23642a0883b006e1edc29e82ed05d606c402e8063805a196432b865b125621944c4405d805a196432b82ef09fa0bac1738125048a1f3406688908063196432b865b125600c42738031021603cc1b1806b0cae196403187ad0276007406e87170d0e02ac05681170e7e1b3435a87390e761d4c32d892b0c9a017441d803703561edc23481270c3d045e02b80250cb2195c326850309fa16cc0b881171389017602b86590cae140c27e82ed05ce064c0a283a903c223d402e885481bb195c32c80630f5a)))) (q (q (ReplayFast.packedGroup 6 0x126460b89c303d2131c1db89e881eb0494193832b024a14c407a8535065e040428882d500f614e417182ed040a073421c852b0a16196c32c82ef051e09c46238c1701da106411385e0865f040428882d500f6049429c82e305da14c410281cd039214ac289850b05d60c8c1978327036205445f3432785aa01ec092853905c60bb429882050a56164c4e181e9056227da07ac2d500f6049429c82e305da14c4102852b0202144c288850b05d607240e680f5036206cc0a8800f17cd03d607a83ab0202144416a807b024a14e417182ed0a62081429585130d1e0c9c2c9810b076e0ac44f0838b04e3049429c82708d1f03d416a807b024a14e417182ed0a62081432e86570b26042c43c858b10f5164e092853113f903d608081250a720bb4295851305d603d4275c1b3065b003c00340f585aa01ec092853905c60bb429882050a560cb4347832709d627dc07a865d0cb6164c19244eb8a7214c429581010a2626f44f884eb06511a3e32e865b104623ec47e82d90a8227c2196c52b06460cb414889f68d17304c1b745938652164c18346078fe201f43d144c18cba196c47d88fd0982208a273c4e71201049609281010a221a4428084f7024a14dc22c850305aa01ec29983d5020213f41478499182e084434581b70cca181a345c50109ee1164332868385b227f2158c65b0561199e03d82e305da081427b850307aa197432d89bd137613b407a83250652164e2c685928653197432d83288ccb277434c8a028c0f197432c88fb11fe15ec42644ed936e0ef44de44eb831a2fc44a143d989ee140c16a807b07aa040428985110716084442b8a00824b0b5403d82e305da0494297820509ee140c1ea85290202144427e81cd051e126460b821109d6181c1b683d9098d13ae34181248423084434a89d8898f197432d886d10de2004260c54113ed0f6627b84fd0932270c27b850300f60f540f489d913e22e9c4f1868f0766059441242b18982131c402853f0ffd04960928a02852f0ef44ee42918cb60a5c349412585aa01ec080851105da0b8c09282050cc908461db83bd13a90496285821117ae144428084f708b2040428982ef09fa0b9c29382910b3e0e5c15883d90396076c5f88007024a10d406f810f023a12643588c170d3613aa1ecc50b036e089c0b042b185aa01ec1778501045608bc1478c4701110a46293851104220404289850b05da0bac0e68291044e2fc40d9815e85230bbc16a807b020214440e6828f0561084628084f708b20b5403d81010a2213f417682eb05c6199c0f182050a4e167c0d8821103960a3c24c8c1707b2091c1cb869b05aa13ac14b89d713760a444f044eb89ee13f424c868b11910f6617782d500f60ac662384f70a021164276429187660aba108c2ed05aa01ec1718667040a149c2cf858503c6140427b84590202144c28884fd039e06dc1178247072e08b41188697092a0e1c60882110d360bb417581b1052e26ec4d5816d0d4e1d6c34e814e84230bb417581b10cb60844158843d136e275c14889a485630bb417581b10cb627ac4dc89a905230c940c584ea8423197432d86590cae230446888cb119e233440a88b30f360f642a0826f04220ac4148813b0d951a5e0808c1705da0bac0d886970d360a5c4fb469785aa1a5c34dc9dd0d3310f44f74697918213364ee83b313d10a5e32d84cd12320a5a34ac3b313c51a4e26688cd0a8220522d4c14f0a1216a434d4691839a05e411742718a62040428884fd09ee0bb41718499051e073413882048d1f197432d88a7114a1504405468b933a27bc24389e88833140427e84350cb627ec5d389f1130a27b44fc84190c2a2442344c28f09091a1e2e5882a8d0b2fc407d80e48d07196c32b8bd881eb197432b80f48d031d243994669890e23e2333c1010a2219960e6828f0c3f27bc30cc0c31339185e4ca83048b27151448244ed85de1404044822a89d717cc40b44c18cba196c26044ab802212aa16cc65d0cae0b6443444e988a21832273c89d0bea23f2266c65d0999134612d80ec8343197432d865903411336416891911950c9632d8657004a2064192854311ad131e2a0854310bd130643e88030a8a2172256c493082112ae09880ec890b097c117448384b608ba234cbbd132510ee012801f083715e406c43df8e4214221dcc65d0cb60ee45fd88930a8222521ddc99d017e26321dcc65d0cb62034407853f10110e5e298852706ff040428985030a022fc41b7437d8a66149c1b6c1010a260dae17682eb17e206ca1a6cbef02d50d262898101000d0ca641388290a7e204a192c65b0cae206441c43078cba196c437886d0a7e216a16cc9010b1a23ea16ac27112f10ae63ad8730855f30140b642978a7e20ba138c1010a262eea11acbef02d90836392850883d71c7428441a1924a20cc2a288d282e327744fb86f30dea1d6c3a486dd0e3e0c6c0b8833b13a50646289850b062105c650189dd175e0c7c500843d056a27ba097c58b0f1a01fc3ee412d86760c02093c19902b9048e1c9895e8217164c2c78024820301340288055008e040428184f70a620f444bc84fd074e126c1778c4713d213f417382ef0246040e4af899d13ba0ecc1c988db0f8e040c3f6410180aa27a4026810112f20edc4fe410180aa13dc026850307a627f402a84fd00a213dc24d82ef009a) (q (ReplayFast.packedGroup 6 0x7960b18191000a0bdc08084fd09ee0bb417184950c3e0a3c08a820f03990646017851682f704c462a417985da0bac17381af03c205de0058c02820304040b2c6890775040601786570cba15bc2d181ff173a04041dd85030b4213dc1e8805505ee0a3c0b28493045e1044070811482cb26e4060897a82af0bdc28b4101805e195c32e856f0b4607fc1dd85030b4213dc1e882f7051e040428b812f85d60b9c28e8519048a08b2080c5030cae00bc32e856f0b4213dc2d181ff07a201541dd828f0396078c1d581cf05ee00bc28b822f045a091c11881570202275c4d2818b02da302c0a44101845e091c17b82af087212b433240f5805e197432d85030a020bb417581af06d21582062c5030a022fc41b7830e81071c2c36b830480fb0bb41758155036101a6281850106160d9a02dc5030a020c241b3402f80d20404289802f02ee001a017c0690202144c17682eb005e14ac275402f82ca13dc28182d500f60f5417182ed040a0404289851105de0b9c0e481cd051e311c03e802f04220e1c6088c2b00b6020c2948297077a276a041c36d00d1016e16a807b05c60bb410280690cba195c2f5853b0a7a153c02d807f0f2204bc4fe405b8cb6020c32e86590cae19343bb87e30fba1f843eb87b907ce084c267812f08ce016c2d988a10e25020e3ef807f0f1d00be03e82d500f60404288816505c60bb410281c909ee140c1ea808306920b5403d816505c60bb410280690202144c28582eb036206cc5eb815110ae001c4f9802f060d020e03e82d500f6059417182ed040a031203ec2ef05aa01ec080851102ca0b8c1768205039a0a3c62381c909ee140c1ea80690a26142c32e865b0cb2195c17582e700fa084427680810106042c1c381e703ca24bc4ec8c1118560ebc3c187710efe1e143c0829b01ea0a5c0d88bd702a227e42e6877881eb17ac2fa853b0ef614f411386cb04da1de203ec2ef05aa01ec080851102ca0b8c1768205039a0a3c62381c909ee140c1ea80690a26197432d82eb01ea05e429481b10366076c05c800702f600bc03e89bb03d227c203ec19100fa1e6429f87a483231fcc29f87e882f326fc0f489fa81eb0bbc16a807b020214440b282e305da08140e6828f188e072427b850307aa144c32d865709fa03d424d8387182205e40bd81910be6038c30341918fee01f43d4417b8fea01f43d340f5820203d4289841101c605e616a807b020214440b282e305da08140e480690a260bac1158bf1189105961be80688237196c32b8165121a046a0b2c5f30bfe227a062c4f70a060b5403d83d502ca0c9c4e182af13b901a6034852d13ee01a407a80c50a7213dc28182d500f614cc1ea81010a261444177850105d6029410880cf188e06440bc817b0d09064617782d500f61444289810101ea01a429c84f70a0614cc1ea80a50422033c62383870cba07241588c110102020c3bf877d0a861dd2062c5390a5a040428985030a021a2a034c9c305aa01ec17182ed00d208142978a0305aa01ec17182ed00d2081429389f701ea0b5403d82e305da01a410285310a4e167c08085130a220314067837f04e20292062c19108720b5403d82e305da01a4102859f01ea14441cb80a50a620bbc62381e30202144c138838b17e21024062824702da1aac38586e10626277218cc6150c050c4e18e833f1291031632d850b0a060b5403d82ef05da02ec19285310a4e144c1dc85f5018a0c4c3584271899a0b520c8c2d500f60b8c1768069040a167c1cb8325014a14c41778c47052217cc16a807b0202144c32d82ef0a060bb45f880bb018a0c644ee40c58fd601fc3ce40a58cba0ca405285450a82230a052c65d0cb624142a188c480d303d416a807b0202144c288865d0cb6195c17781c900d20294298852b0a6a26fc4fa89fb03d20ac4191832b076e279c1c380cf1822311c0978270814b064403480c5014a0d262948a02814b03d432d8657014a14ea062c5270a5e03144fa419180d20b542818501032226fc29785290cce10641b7419180d20b540f48191052f149c5ed4191852e064412f853a832301a40c8432f831a05aa14bc0f500d2196c32b819109d214ea0c8c52f140501a603480190691033e249838a80d3144416a80690202073403d85130a16197432d86590a0613f427b828f019e149c2b183d50322089c2f083d909360e1c07180f50a26140427e85e90819064627b850305aa01ec1ea89fd052e21640b2c65b0cae21cc2fa886e819f01a42f5853b13ee03161cb82b080d3270c16a81010a22073414780690a4e07a42344069820201a428987e680d3270c4fb82ef05aa01ec0808511039a0a3c62380f50cba195c2f5853b0b4e144c285865b0cb2140427e84f7065e10e42068411019e01a411383970bc2064421b406980d20c942ff83b880d3144c16a807b0202196c003806902ca17cc2fb80c482cb131c0b287e500fa1e4a263c7d100fa1e2a197c5eb0a760404289832f072e131c071c0e3000d131e19282d500f6196c177850305da0ee40b285f50fa201f43c580bb0833002c1a4432f872e0a42195c65d0cb62004437854110d90c9e32d865710e617cc4374271804a220c2a08806824b03044c240f5824a14e4176852b0202144c17584eb01ea0cbc080851105aa01ec092853905c60bb42988205039a14ac27e84f7051e) (ReplayFast.packedGroup 6 0x10e413646af8a4e145a356c72d02351a9e236837c8d37109c1b6469988560df21ffcba5081e2fdc63583fe8d2f0ec45d0469587e60dfa349c3ed06fd1a462d785488d1f146428b468b86aa30d2342c18902951a0e5d5867d87620c7a33dc48106f119e65d5831c8ceb0e3c5d04673932a01a2338c46f05dd19a6293866785e6146c28b466597860dd2330c18d17d9194e19d831c8ca3030456143ff860a0ffc1bb46038c061582327c33f0639192e1a18a288c9318542ea464787662f2c1ba464586720c72320c3ab174118fe29181608c7b0fd405d46398186030456546378ba2160a31ac09f00bd18ce19e831c8c630fb41128c408c5f061c0a5461f8666187619c83008c37078c2d685a48c0f2f441ba46038e2a1d9a2ffc523062917ee1ba8339071a0c422dcc2f50b7117a61c983748b73006460145b78462053a2d9c3b3063d00b6179802c819f014c0674059897e01622abc65b0aad167e329861c8b27193c31f45618c9e19022a7c64f0c791426329861a81e304e407844ef8ca218d2276c7170e0913ae361867c89d31b0c33a44e78e1619ea268c70b0ce513363a88702898f1d9438444c18e6a1d0a256c7490e5d12a63a48678892f1d6c39444698eb619c220cc7590e8110463ac8726881f1c8c284440d8e2213ba205c70f09dd0f6638684ee8777197401786570b410ebe1798bb2815704ec05540f3828603ca04ec143013902a609d80a8872f0064628438b85e630fa084c13d02110e2613d8c48870f0bcc61240bd828602f205bc143016d02ee0a180ba824304fc090431185e60c4205cc1430171047e09f811e870b0bdc1c343838cba16e21bfc65d0b6d0c3e179830e862b0bcc18a437d85f210321b7c2f908150cd617a833486630bd4198433385ea0cca1b6c2f9081d0dae17b838286930bdc1c540fb828203ea195c2f707090ca617b8388864f196c31943258cae192a189c65b0c610bbe32d862e826b04f409a42db8cae192216cc6570c8d0a6e32b8644852f196431c41c18cb218da037c2f300dd05e6254803082a300bc61d412f80aa305a081c5331739040636282da81eb12040bd40df831605aa034c38f0601016e2b58374806300c40e0806880632774018857100aa01a417c805b005e145c28e851b17e203d2018c02f0cb6016c32e812f0a1a156c03482f9020213f427b82ed05c60a5c102803109360144147822d038a05440bc4031825e01a4017865b00b61974286855b030e156419c82f9082210e406f82470062270a06fc12f052e13dc17182ef020201a417c80df026a1404207802f0cb6016c32e850d0ab6156428183cf09fa0b9c11781c3037e3194622812100ee25e408189e8852f0134034821185f22eea097c06905f2016c017850109fa13dc28b851b0a3204bc147849b086e103a03ecba90d3901a64ee816509ee13f40348571092a040428a80df052d01a60b2807d0536040417182ed040a13dc28183d509fa084417b8055071601a40e642118536040417182ed040a13dc28183d50a0211644fe866504220b6214dc29b060f0bdc16ac04d17750a6e27e84f7092a040414b828f02f5046e38d850880b7016c4ee4023809a008a071c051051e073202dc16502360bdc02d89c304b608bc00b802f01c509c63308379090209c40f342978a0613dc1e789e918b20b5208dc05b13860704501829700b6270c281810109ee0f3c2808459053608443328683023605bc26042d589ee13f424b850108b227a44f786650cd2267214dc50109ee11642818101079e07dc4f4866518b21a0a14bc10113f9046e08d865b0cae139a148c01709a1084610883b112dd09c621c8bac84db12040f3c2f908210796646831c8383120c17c802f002e096c071c1850382001a062cbc906f1028e0fb8013030901f628084f708b200bc177801704b6061407681f718c6311a034c28f0931016e4ee81650146143c0b18101140627f44fb805b00fa01540f280690872031419281e7063a1b743ad871d04da038c1dc426d8bf62fd20f3c33f03cd0316281850106ce0c2c062406982c6028c02d8a0300fa01540f289f7020227f4287840d00d20a4419285ff0bf2159c284871d0eb61a9c0b5818d03cf2fc44a4407d93ee04044fe81630a06140427b82ed05d60f3c4f48c590ad601f421c831f0dba1d6c38e8baf14020ad462b83670362029203ec101014627a462c850309ee0f3c4fb850f02c613f4206841100d2126c052828f00fa08b202dc0a30a1a143c0b181010a0213dc17682e308b219940f3805500b607345dd820480b70154051850d13ee040428781630a0613f427b828f0932305c1c483d500b61da414841e789fa13dc0f3408d8db61d6404640c58a1e140c280836700b60312107cc8f06350796287836a83233234180417185ee0642082c57102ad028e0b28503020213dc0b88571079e079408282f90cba196c32c80df13d227f450189f718b2028c2d789050be6185447d8a010812177a0b8c1e505f20642082c1e505f20404017865d0a0613f427b85170ae20f3c24d841102e208bc070899d13d227f44fb8c590b5e22d448181050fe505c601781e505f2145c2b88503020213dc1e785650cba19640df89e913fa27dc62c85af02e2213c483857f06e9079627e84f703ca14542b881e7892a187c06fc051051e08bc08a80df000d))) (q (ReplayFast.packedGroup 6 0x104c218830300ba31ac3b74641831e1a1c41842b1805e0ccc3af82b08837162c20d463b8b7e16f44ef805d13cd1866106811b0d462f040a785d10605171632e865b11d60c042e289948417082c2fac12513d1082e28e89fd13ee148c3c6820a86cf04943c7420b8b5e0094281812509fa307c28e85210a46159c017865d0cb6195c32685010b0623ac40d826f0a8a22e41b385f512620bf44718463094a082c4ff85090c121d545cb88dd099e0eb438a420b84de18ec2f6871f0532082c38642fd939e140427e841308620bf402e8c6b13fe17b420745f58cba196c475850109fa18542db85c50b9610c408d805d17820bf44e845b78cba196c47585cb11c5160e32e865b0cb223b440f854111e115e605288408ac30c046358569081d059617682eb001e1cea092c50d024a00c20a8c6ad0b0504963b28165024a05422a7c50f0fcd150e2e6865e82a305444f744c5803e197432c874310e105960a881650a861e520b2c9b302ca1314286805506520e3409783ab02a227bc2b38a030b82046c5d28bc10d02153c0e781d10392257c0f1839f186e274c4fb83050a321054500454f93de280c2e085670e3e27dc28d851913a61d0450044c58ace05442868165098a014c4f78a030b82150c4d9811b051e072c5f1822d039e16da2a1c9ef0cba196c28084fd0a46148428e89d3086228044fb84150b5e185448944c582a213f427b8498894327dc28c8a00811b023418f440b80a6124c19443cd80aa072a1c0c055039905460a8802f072e00c21a2c049073e0e120a8c1510a1e079c1c08007056b00640184151889e00c2053c05d0869029632e8659117215ec45e405980b200bc1cb82f5005e016428b83390f2227a42b480210cba196c28184fd0756102c37b856f13fa1db42d782b50689016619c802f00b20eac3bf4059867205443c8802f08161bcc5cf8059066a003c00d8949065e270a02cc02106721e4405289ef09fa13dc24a86190a0613dc028828f022a044c02c83d30206038405340598cba196c1e6809313fa07142d7805911d5102e4f483b98ad20dd21a2c3a311d505464f7879113d215a4017824702a2280c2e0801906890b4e0ed815c814f14f432e865b0cb2140c27e82ed05d622b445483b90af615e40d8883d1132076c1d340a58a7a1e0c052402180421e64399853f004a1e1426283390a7a193417682eb0f1624cc3a689c305a606cc4a485430942029a169c9e9005e003c16983458c820cca169c38d05ae1e3a053c20d0cc6119c2a283450e2a2fb40b58767057617d2010c7990e6614fc29e85450cba140c17682eb03620b4c00a80a70816321c3d7894900421e241d780bc814f1ccc16980150f3214f417682eb0362153c053840a8a9f1ccc169850309fa02bc1d382d708150b4e3c287990a7a0bb417581b10a86128439982f50a7e00942628339005e140c27b82d3001e0ccc3be83d288171e6429e82ed05d606c42a2853f0cba140c27e83a30f1e206a169c5430a7e00942338545067200bc32e864d0a0613dc17680bb0f1204ec1f2840b0e2a1d743b3801906660f4c2c285610a9e0b4c30a84ee8f331ccc19c802f00360ccc17a850309ee040c09483d28beb17d42c947978a0613dc08181f707a51e4e00687928e67059429e87331406185450082b513de03044c647858a7e00943c285ed0f2b05945014793833200fa3c1c02f05da0bac3c147858f160ce43c28791871a0c443c7c9e90f1b0e3c4e9478b8ad227a23c2cbdf13d11e0e199800f11351e0600a83328eff0064199477d8ade145a3bdc41902351de60c581688eef096c07245438672196c32c81a10a8614fc41b4775846605323b9cc4b13051dc62de85bf13ea01744f5476f93ce27942de840e8edb28043a7840e8ed7302c0b44769848e08c411543bb85ea30c400383bb0ebd180630a86008e83103c635874106091d96017865d0cae0f142d04761981e0c6a3afc2ed05c6005400d8204863316f418c475b83d205a23acc00f066908e600d82388ea328043a7c5bd0b7e280c02e89ee8e9b1d3c501805d13de16fc3a6474f8b7a1d3662b8a008e93265418147438b1621fa3a0c415083a260239fc65d0cae21dc43a858b10cd1cf622b83368b0f161c207473b803606ba39ccc6f02951cde0f584970a951cd61d8856b180e0dd2399c9dd13a60cec4fb42b18562042c052419186760642398cc8d063506460c8831a8e5f1cbc4a0818b12751cbe0c4818f13751ca61768c268e4f09e41894725895e126a391c2cd02691c8601b828101f51c7e2d786ad0b011c764b4896b0a091c6e30a85468e330ce42ae471784b605f2389c43d0cf91c461d883748e1f11c407d470d89de1d7461c470b88721c26209837c8d670e3c3594705854a085417847038c2a152a2e9c6150ba51b7629186dd044a0c441f98c408dff0b1c11746fd84420dfa374c52d0dd11bee1d983748deb0cf451646ef896e0e9a376c3ed06651ba60cd81808dcf0d0c03446e584f606ca370c24304551b7629185bb044a08840ae46d787ea03ca367c41d17611b361ba857d0b291b2628583328d8f12040f384390cf91b162098bb08d870d8c1c346c184f20bba35cc48106d917ee1d985fb06351ade1c786b5974a103c5fb8c6b0d670ddc240836d08260c12358c51b06a60c4230fc675081e0eac635861e84db) (q (ReplayFast.packedGroup 6 0x128417382ed004a0784092850309fa0e9c00f865d0cb60bac171853d1362257c0e88103108a211c0d887fc804b148c01285210cae1434017865d003e16841d580310ea201762b48ba0804b0bb417582e705c60e4c1c78952803f0094085801f022e14042aa85030a460dc401a815301b204944fe805d0152256202ec0250216007c08b81530a021554281852306e200d406c89fd02aa1484500812300ba27da08bc02505d6007c1768555036a00dc0d888e50a1e001c27b82e3009a014409a877681b3011c03a40a9824a148c290851d02aa271c4f289e1072a01762d78146804b17d4012851d0a32146c0928569003e061c286802f0a0613dc17682eb0062059419983d300f6013413781c903c607dc04581af003a27f402e89cf136a1d3c5f6405d8a322804281812509fa146c1d1838f0a1a07240f18031062e147428c853d0cb203642d8823900ba267c3a88bec80bb017442488bd0f3e074423380a9022e0d2a137c0250a3a007c01881650a1e223206cc503024a13f428d83a30a3a146417582e7048a051a02ec5cd0b9631b2012c01f05da0bac01285210362036417682e700ba07820d0c665176100964fb801f004a0554281812509fa307c0a98523140206844e6838f028e08e429f85788473196c32c88f10af6211a105c39117410686500801f004a0554281812509fa307c291850f09ee0bb417582e705c616bc018878307a600540a3838f07262ecc4a941478cba196c32c88ed11d6173444440259402007c17682eb036200942de88651405009600f81250ad2140c27b802500621e0c1d583d30a1e0bb417582e705c62e841c9894d00861ca2012c01f05da0bac0d88025039e036600f81250a1a140c27b80310f060f4c3cb80a7809a072202ec01f05da0bac0d88031008e08e2012c56902362f8c317801f824a197432d89fd0ace082c018805d0b5e007c2be80250ac626ac4f0838f1396147c4f98771041a1a8c3b9402580ba007c4fe85af006200941c980a712b6011c2a740a78a361e32012c33900ba007c2be89fd004a16bc06c8031041604942b3865b0cb2269c4f0851b0a32271c4f2863b0d0e103c1068c6b0d460c0c0a784150b9e277c485832106f9007e4fe8025003e01742c685af01b200c4092865b0cb2140c27b80a70216237c431881f11e20f4c190809304de23a43f785f308ba132c15e859f0e961d8c2c9410b824a140c27e83090745029e32e865b0ac627f4085805d804a03640188317024a00bc32e865b0cb2195c28184f7124a241c41983d304de01ec00a80a70bd61824190856311a6068423389e10b3e1d4c375814700ba23b20a3c3dd071e0d1a053c503024a13dc32c865d004a036448383d30062082c27e80a70a3e0e8c3c788ec814f005403d81250cba196417682e700ba23b40a380a700ae0e4c0f089a703a221420a3c6590cb61974492801f024a149441085630be60c8448d40a7802a01ec32c865d1066196c492801f0a36029c1aa832112360bf42f989af031e251a053c51b002a068414c405d824a140c27e83a707460c2402b851b03420bf2012c0d90062082c4fe81250cba196c28184fd014e0e8c2fa81470a4a158c158802500ba0d9c47588dd0642239c2f98a0280bb00bc32e865b0cae140427e860900ba0c84218890511ba23dc1c785cb139d0ac619c857b0ace28044e987510c3226ca0a3c9fd028e16bc28c89f6828f009428c8503024a13f405383a3041627f42b3865d0cb627dc4e9878f136623ac40d81470a8a0c02053c51f140227f4105803101b2146c28f82b113ee04942b3865d0a0613dc3a789b3174a046c3408411186e029c007801b002a1cbc1e98826814f078c017865d0cb6140427e81811386062c418871b0b96280c053882a8563146c4fe810b8b5e27da06cc03113fa00bc1d585f5076e036428d810b056216bc20d897306121e02158c0310562005428781288563042c06c851f0a3627f42fa83b7075600c4105865d0cb625944b9897705620c2c1aa8641126d042e06c851b13fa17d41db810b075600c4105850d005e197432c801f098a162c3af883306660c241aa88ed07260bf41dd8047129e063c49a42fd92e60a661d7895a81b327f4092865d0cb2140c27e83a305fa036414c858b11d90bf628184fd13fa17d41db80310a1e140427b82ed05d60b9c171838f07261c745e78952853327f4281812509fa0e8c20d820b05fa14942fa83b702160eac0188567005e197440d88610ebe0ccc19c89f71366140c09284fd0746197432d88eb004a140427b818b028e0c04356871c828f09bc2e186d318d612b420785810bda0a640a388890bba238c252846309de31ec28442fd8a06049427e83a30bea00c410589fd0cba196c29e85190ac60d6c19c87150836140c09284fd07460edc1d683b502160eac2b382ed05d60b9c17182fd134226b41c785c485fb140c09284fd0746159c32e82fd0b6e206c415838f0b8d0bf60128503024a13f41d1865d0cb6274c1c788eb0b8a0bf22dbc65d0a06140427e84f70b6e238c39f838f0e1916de32e865b0c9a12942e3838f11d616dc137846312621eca2e3c9cf0b6e171c2e8857f0b511c561db810b0756197432c85030a0213f427b801f098a162c41988ed071e268c386c71d127a0624356c1f713691a1e09289c7006227f42b3850109fa) (ReplayFast.packedGroup 6 0xb2407081350af313640f341df88e611ac19a41dd83ba077c018456198d61caa2abc5bb0dda31022aac56d07960e12130c01704c206122a7c32907de151626a83d48a870664006851d0a5a1ba40af81270a83060c1638273003d1416291815e85fb0034282827d04ee0bf40af453f808e076c0e54505807202743c942d185a2139409a450389660a5a280c1c9000214040c041658a660592280c50b02b912f60ea84bc8373066c28e800102ba06e437444bd83b214b40cd851d036e05fc15f815f04e600c21e6c1db079906be1f681af0392075462043cd8392072c05283cc820712f4081408b8432022c05c44fd89e20ea227bc571059e0b141c044ef88f211d408e44cb8ae20b1c15f8380898b148c02a8571075a05840ae81cb053a0f72081c103052e0a8c0e5446380aa15c4231830a843716842d5821b18811286269803508da11ac08e446780b2136c08e846b0069118e29185ff06520c4423984d5095e0fac01a42b589a60ad222ec391060110ee26f8722879b076c1698389079a0582218c0510395106e0f181c887a700040e581c902ba05841d6829d07a50f3614e83cc882b15bc0e441a1872206821eec57104c607241e9c2c1079b085c01843bb897e02421dac4bb01210eb60b0827b02b9069e0d3815e8713076c169827b02c10e0e26f813486e3027c013436783320d2a101c0130a66080c0c24351896e00d21a5c15d054a057a1a3c45701d50cb60cd815c8643006c19b430b80aa0e12184c12703320bf6285818285e3182c30882ed88de0c9a175c33d06010b9e14080e485c7135415ec4db03cd0a6602681f7002615bc299829900450a7e0e6829f03910aee2b785330b550ad6236806685630edc1bc41078542041c09042998302072414ac2bf050709d411c426f839a08e40e441718ade07e4299828302e20b0c08481c9002e06140c08251047105c62b781f90a660a0c0b881cd059209ba141c4e309ca16aa137c0510269098e2b883cc8473087414f8030836b107418141b1833614b42af4143830205f428882bf039905060a18141001a06c209fc13d027e0a3c08741b1833200e204ac143027a07dc04a40cd8a6a03320d7c3ed0b36086c1c141798636303c395417183f214cc0e680010309059e26d803482cb168c2d58631030105565cf8ba9063a17dc0b540b785560482053c0bd016e0864053415388de0c4a0a3c5270d1d0496228837c82470a0c2ab41178ae207340e4829f043e0782081c2ad052d03662cc837e819b006439e40a988fa0c9a052c04703920b040e54069896212dc1b6401f803e1c12033c01f0199016600f8066807b007c1a84035803e1412018c01f05e100be1c683ab070900862eb8c710e89007e0108571003e05c2010c50309fa0ad401882f50042258c1d34021806200844f481230b72267427e84f70936030c0e989ee8043197417682eb007a274c02c8021006a270c01789f7022e26cc0d8818b115e160c2bd881a805f27a42b48031003e00bc32e865b05da0bac2ad855906b606bc3a68672806b0164010803d13a600c417a82b5006a27dc35d80a912c6049201ac059004200f44e9843b13d215a415a802f0a7a01a41808bc1006a046c0c185ed04c6280a01ac9b300b2008401e89d305da0bac0c381b5115e073c09280a5006a0362034c0310e9a0164010803d13a615844f44059807a274c32e865b0cb223c447580590af60ce403480a9020627da054c01f005e197432d855b0d76061c45789b280d3016419c86590cb623c432e88eb0af602a401e89d3087624cc01889e9003e00bc17682eb1386051c4fb855b06b6061c1c481af1292222c3a68069052a1b446358469173e161c013802904260f9c13586cb05760adc0b3414793860ce44e981171366062c457411793d215a4018874d18bd00f6018801f0cb60bb4175803d05ae27dc4a48117028e270c0d9818d1039051e018803d13ee197432d811711d6040e2d78102822f00c40a3874d003e0c4419c803d13ee0b5c4f4856905da0bac0a981cf02ba061c0d981170207040c4fe41538062051c3a6803d13ee27a42b4811b0e5a16042d7854113fa083433181790206078c0b489c2828f00c401e89f7003e0b5c17a802f0cba0bb417581b5028e206c2d7877d13f9008600f802f0cba196c19c80210ab227da054c65d0cb602a202cc031003e00bc32e865b0ab222ec02c89f6828f27dc4a4818f136504964af81d11365045e0f584970d21042e0c6816880ff1f3c411807f0f0d00960288114803f04944f4810b022e0094023850d0cba195c017801f0b420eac09282ed05d60b9c17181cb1362073c2b48147094227dc28d878f13a60dd43788be317821cb40a786370609051e2b4850d0cba195c017801f0b46040c4e1811705da0bac17382e3136200c40f185a1075604940c5877917da1aac3a886f70a3e1e3c1ba410b822e143432e8657005e007c2d181030062078c092850309fa0bb417582e705c6042c1d1851b0a3e270c3a889f71362062c2b48bec822f009402381250a1a140c27e8c1f03b6072c085c025008e00c4286865d0cae00bc00f85a30b42143c0db80d9065a2552054c23911d5009609182e705da00940f081250a0613f41d386570a1a00bc32e801f0b420eac32d865905d60b8c05489b112be15a40e883751092211c2a186f08153))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed23f2c0550ae207223f1c23b0d9515f6121852102b50496092845104be19942be861901d11f463e8849c8fc3092c00b87df8fae08aa3eec25d0a6e184204ec051013a043a3ebc24d04fa03923e8c49909620c2a2d5c5ab0b4e149c62047cf859208ba280c1950a01004e009817c8f9b08fc1438228897712ec090450183aa1404286815c8e2f005c38b47cb851e01440e247c9851a0b62280c1d503da1402141c24304560a0c116459f8cde06242cf80288f8f0df428f82b48f73066c28e815e81b3066c296817101b205fa3dbc019088e03ec07247b588d6059a15ac2b518690dde1c883768f6709cc13c85e0856b0c5415a836c8f63135401a4351986a0c4423583508f5f0e7c18847ad83a2053a3d5c1cf0bb9049e00681268f1f0dcc3cb46d5808e1e3a17ec2e905f918062de8600800714740014675808e19d21acc52b06b115ce2b686d486b714ac1ad42038a6a15ca04ac203002602523d4c2f718591e9e0fc8533030106be0d785a283e307c401847a587520caa3afc18b0e711c661e28c528a8314742a043cd808e0f320d5c1ab02bd197e02681ca8007000c2a045ad85ee23821b3c5ad17522e7c18d871902d1050e19d841b181e31ac3af4141839e197a093c3670282066409381d502851e8e1f982248287050c018437f8abe0896112837e8e1b1c3455e47a18ace2d723cfc56d18311506296854088371a84355841a8f3b14a4082479b8cc6106a3cbc797166d1e6611180ba8e33061c38c45ad8b5a16523cbc56b16451e5659e85c116591e4e26e82da8f23159c5c146e983b60582276c4ed0d790ab62f282ad0bc11506374819b02be15040ae478f8ade0f323c6c5e70bbe1e2e13f81528f130ce419845978bfa17e42cb47878ad22f1a3c2c2330b8d1e0e28584570c1d1d5e33687568f03159c5c64777815e01c23b9c56b076e2f523b8c56b081d106e0c5841a8ac315843ac40c5876603142d9476f8ee214743b7477196121464586476f8a422cba3b6c4e70d411dae0e88c708ecf2f8c1554765872a074403042ab83a2312a08fc11f0542027615581ca807f00e404e803e8ddb10643764763872a04b20a4cbe30291008620e823300411cc619e87308ebf0c6c017812c8837052c20d87788ebb061413a81808eb3062c34847318e620baa3aac18b0ee91d4e19e831a8ea31a8c3ba474f867a083a3a6c21900611d2e12e860e897f11ac219407180e201d425f81208e87135439247418a1a0a3411782c703991cfe14382a503950d261a4838509a612c424c463d80e218f403b473d84fe0c9a341c56b0d051c7619d871c8e770e1426a84988e6709740bf472f89f60f52396c2a5053a098a1d1c3f507450e861cd83a085cf159c1c7869682cf0d242fa816684a3005c12882e703051ca627884f3086d1c8627d84ff086d1c7e1be81e7095e10da38ec33d14211c5612d822a8aa7154c307471184ba08aa386c56b15651c1619e830286b300641ac844706691bb630985d48dd712bc25b83288dab01241e0839b07091ace19e8c908baf062434281690837073c20d457f88ea0df22bbc20d048e198c0b5435b801e0d6c19a4575851e08b22b9c45700320cd21efc5690d6500861ef8021060a1b6436a86a3098215d40a740218aee15cc01043df87be083430b84c10d46175c2bf814e8d9b0cec3a440cd878a03321d0c3a100691b2e127822a8ceb075c0f881c88ce715a436646498ad219d217ec19905f90f8609d83e08507148414143dd80aa0f72250c2f30941119e1798466822f015408b45d38b7a174a2e3c5bd0c9117161f48672828707d40a140a7817a029a266c529099916de2b785b6865b0d7c2e242998092171a101c2990405036610a80d88613003418441718a3a0cb204ac04d012904f609e8170836314740d842bb83f20aea012c28f0049033e17c80ce8d5b15c4356465b858a196a217c475085d17fe02685fe864314e4190458d8a5616322a1c1410a8504fe028813e824711e409140a9850a02a2277c2f309dd0e062b883808d7f11ec390415582aa152a35dc3ef01711ab602a8328855b0ab425cc4b9052d1a1e14e82448ce713ec27f83eb06220c3c28f8434855f0ef40f482ae893f0a1c2e6449d893e13c424e459783d22fa42b385970d021aa2332c25f04551976288850b07320c441f583848cb7135c16d465980920ca232bc42b06d9133628c86210ab1040608086bf0491103620684cd087d193606983048c8302fc0618ad08c7708540f04637896a048205bc4b5016d0a26144822c8c630a1c116462f8a260024626461984fa11dc07d45db8ade1692185c571061510be13f85db064d02f610f80bc885b10b421780348bff15bc0ff81cc8bef0cd41f583368aeb15d42eb45f586520fa41a445f3847e08b22f6c3550eb1177614782628b9f124c0f345cd83f607bc01845cb845a09cc11745c7873e0caa141c2bf02c20a0c42545c588460e1a2ddc56d06910476179811c84b3096411745b98a52199a2dbc53303f216922d8c1890ed61a122cfcbc117c60c0c068814c81170fbc045459b84f609cc0c1459982f6164e08784b5012116361ad800f0665162e115829d045d161e2b58710815b084c1f380ac8b0711b422c43e187c2128c206416f84ea085c0b781b28afb002c076457b8af608bc2bcc2c3026a112e22585788af7) (q (ReplayFast.packedGroup 6 0x1686315803089bb0864052820489b70b3416380e48943136c26e85a086c32fbc06f42c18582007a08ec0c3145900ee1b0811d08ee00ea233c46307320e742508467025d204612f848508a2196c308c22b03ce0df430786110a5210ba407c051051e038c40881ca874b006417a825f090a14d41d285168fff08f41208030834700c40ee81a302b11b2e11e86ca8f4b0a3c26f40bd83fe01340e480bd01311c0636c86a30da22e7c2cdc16b0b2b1da40a6447d86761a421a9c3bd0eb607a435486810b290c8e1a9832284d70344135841f0b361c02189c0c3159506060c080e685930b24018428588fa0a141894183802e096c0c1475180b20c423a2c2330b8e062c3a887448cfb1bcc5d4867c8f270e6401a477b83162062307c22f0c1e1834297865a8307060c115473f891e13d427881e709b61e920d0c3bf03411c2637087270ff5182e307860b058a1e4a329c44f003209dc1be40b78892109c01a40758b7a1dec2e3407380e602dc03a45d98a161792216cc35099a0fcc21643af8a16183c2ec822a86a30cec3848652866b0f0c1c243238a360cd4199880f0a360d42165c00f06450a9e28f842b1869094e5f9839f009205de286838482430a9c39f81770241080600883ae830b134c24d416584020594165818482ff14dc0cb825302fd1d2e2728b8e83e7096c0f944e58b822e52192cb730b7e2db20f9c59d09060c940f986d504550c9e05f8b2c864b0b3c1938537064a13742728290864f1ffc167859d05b61e4c14d84f304ba1d2c0b886e1064d1ffe167859d036e007c114825d0535167612587fe893b08ec00f447b89b211ec24c849d009e024c2588384856315ac158447b89b21c8a19bc1e706fa0cdc2fb84d5095e077c01a43a58a6a0cdc30884e1058a167416d402d88f611dc27f84f9005a0e92078c26701e116360ea8031058a0b3c0e6447988f20bba1a8c4db06a10d6e28d835b0d860b5c2c6846b096e136c4078034800714740018c20857f0afc0b0815f04ea08e22e7c3b30635137e116881f045d0a861b6837d0916110c01a411189260e7c1cc839d00a6108c01a811109be173a088c11502220a841dd42eb872a0baa39bc5bd0c2a1cda1bac39106e9207e139838104c6132c00f46f58722181a325c64b06761bd2325c64b163520761ca86168f0f079c1be848108261e1a40dc771081d09c61d982708f6b31ac3da481998de05323b8cc0f18d60c74384c4390e120c0a3b1c43903c9187630e877e8ec30ec43b08770805f303c635831b005e0c021d1c4930ec6079a034c069074517563bd85d483cb0cec0f2812c8f6b1bdc1ef47638a1a124c02987b482d30cec0f28762810305a40408026902f0df42458058902b079c3dac7b506d9204e086857b0249204611685cb003d1fd600587f480ef000403b47f9859e0b62236c2e105b102b61b5850d062902ae2368034810f02b404380aa8b3731a407843e789b204d205ec3f5017902ae1f380aa830706140c1859b045e1b5614e82c100611a9e2118034872f00041c2803d06510d6621586d484c30b9416e81cb038a15bc1024085877a07a4042425181862872109c4730d4d06063fc81348157084c055413d83f2025409e8533039a10540c0826104a208e2190c539064217dc26a803484ef039c076847704ed04360928451090a04340f3419f8a5600641cb81d3089e0d6426a87430bee123401a409d851602720cec19d033e00c2407c3e906ba0c423f8c4db06220fa41a8474386fa1d0c0f3445988d611623e3c48106dd0ad615a837c852b30140b4413f827e0a52141c13f05050ad609f82b48e9b04fc3a641f1827e07c21a8c13f06a11ed609f87b482cf04fc0b346d5827e1f1a001c13f0005150609f85408d9304fc36a43cd827e0f321d0c13f074110b609f842c893f04fc24f41dd827e07722e6c13f0b9912f609f84bc84df04fc13743dd827e0f7211cc13f0471128609f84a087a704fc1e94467827e119a262c13f0989118e09f8462803f04fc00f4067827e019a02cc13f00b1022609f8088807b04fc01e4035827e00d2018c13f006106861a78399070a0c4400086c8817b01b405e40f38a0e068205cc0b901e61fc23d8c0e704ef09dc07d4323827e0d542278331066a142c1918c3503a601a41f484230f610c8e28583230621155602785548cff07e420a45e98ad217a209fc13f0cfd20362b78668901706240a6467f933202fc4c54085810a19fc0b44809831205a21c3c353070d201e0cd852d02fd20161de831e868f0bdc402421d80320d1a0d5c51d035506ce10e81b2900b002406d4803896e10d2400c70f0fcd1ffe11d822a8ffb146c2af417582ea08aa3fdc2430a42179210fc5230346087c02047cf87222f12161c2c30f9d1cce29b873285db054c388842f04860bb41be41538626054c2bf41838306085c0c241c18382140c214829688e311c423b837c8fbb2e6c3ee846f0e791f1628e87c48ff30b2407547f7802203aa3fac2f7193d1d36163874c8fe7148c0ae47f1843207223f7c04703b607123f6c1d50fd7068c0ae421f843e057239fc2a7012118c615383b4885310a41b643658a1a011c39f8630852b08ac116815f052a05820fec189181906b605a81ad06ca01020f8c1fd03e1121e58c8b6d090e2da23f4c57100aa0a340fa81cc8fcf005c07247b58dd6) (ReplayFast.packedGroup 6 0x114c05546b788561a2a35acbab0e251a7e07984130d151a4653785bd14e119ee19e85488bef113459e42ef85de1b0413f822a8b9f2cc4224840f181e0be4590833b0d9a173c209845706fa17b621c864e807f060c01f45538762103c5ea8c0f0d8d152618d820f0dbe104c5fb867b06d900fe2c3803e82f30cfc0bc40a9848e02a20bcc3b102f21a4225dc5bf1675115e55184bb14650e96305822e807f00fc596420384be115c1018553074912ee5db8a7288772f8c5f543af890a097c305406580ca115c12f83af07490f162fb88ee807f00fc092c45102490d9e25d836c85730ae41b3403f962600fc59e43558a922caa01fc587161e10ec1aa83c5165a11341798b230ad207ac1068441173e1a8c269855f007e037c2f64667958e1dd458e45ed85e62c6c6148271153900fe123822b0b160914174879f04fa002c6148477007d157e5168a310eaa28521e2c43b161e0d5428f82f30a2e15940c28795088e2c921aac51b165a199c567856506b2113459d8233041a11043518a330eea0d8c361818708261bb42af418588561a6432b83c503090cce00785ed06aa1fc4199468b86da0df424084390b190cd619a869888772c6421d858781822b3a21dcb3d162610ec5968b23161e134c59083bf166113061c786fa88772cb459184d3087615a4260443b85f21134590868f0ade10ec59b44c18d6e2c8a23bc04717e104b61c8812c889b16f459d444987221ad2223c18b0b3510ee1c7858702ae1bc421c8bc10d8a0df21dfc38f03161c0409642d783120d3210fc663019902a611885c6811f039421d80ea80cb115c05483a48077002c29183550d160b5c4018447007611dc1df8065043e039c04786ba856f053434e869f17c62ea424b874709820ada191c01906450a561de81e9052911060c481eb02362e7c5f1830982d61da440542c183aa1fca151c52104861b8411683e30bc104960f3837d05460492006c199001a0c24160817c82e3201c160817080fb01f40a74335889a1124220851f08560f1419a803489a7113c19bc019066d12ce39487248937147c21586570d32179c26984b309351c6e12d86e089430eac25046519022079a25fc651160d102620484be8157134c055420b8762082a284c445006911ce1f58472897314243ab824887f302fc56f43cf817e030c57a43a3817e2bba151c44b0e4906861a783cf03410a8651c8a49031628d214cc2a1091e0db2039c04900e505de1e0871a82cf0a8c25c40598092109c1d1805906d601cc1fc83ef02ee0c4202cc423084e079c0b3829900b20f3e28683108747124c1d181e70ea20a62187c30f062a0fac1e74727854a091417481e08daf0f0c393443589e213cc21a469b89161a6a33ec30b007a1ab22efc56d070a0ca41e085f284ef006413b84d903a517663d880ec8aaf148c16942a98bb20aa42ef4551802202621dfc00f06610dae21185f285530aa414b40b783a2296a056c4410892086c05b836b0a1a02b205bc441077e02dc2f9836c815b1124220821b015a0d3c18840ad8892110410d80b70be602b21b5c1a10be60daa11cc23909bd0f7601a86eb054108e63cf8287051a08e41ee446d8fd200c2229c4b30bbd0f1628f878d0966195a1cec4fb09fe10d419ac34f1869086e1ce8792809f013c19a41578cfa161a066c6f90dad006e29c837d0036079a050c56d0a620f1400c877f019a0284627845307ee086c2a88156843714c42ab846d04351c660618ac48c3702fc57a45a58ada0bdc34744a18216186c26b40a1878a14c42b685a5014212843fc45f3891e17ca2ddca2b017e28722c0c0c301822b122a4c0c11599135e0c6854889430f142b684a109ae1c6400085ba832f15b43344087810e16020cac195032e00c2042c09f01091bb6376811a900730d440183108f231994242823b051a00c23a5c43d0b65197e2b487908bb716f43a545a38c0a12621e7c50d05c60f3c239881706d911ce3758473006913860f781fb003e1b5432f41ed8a1a142c2d185db09c20b620efc1ed050e00c200dc01b03bd166e08d820d17c6198c2cd46a7891e122c353837c8153097c05447fd80aa20523c1c50f18250876238871e8153087405487828fbb104c648415386da146411683e302a51e8e0c587a30e020d463718350804709bc14680228c630db411686310225031634c86570872120406247b78d421aac2eb47a38cc61a8c2cd46058a1a01443a0880e82a70df411585e304f218140a946d78db20f7a04dc011013501b603686d68f3f09d413d822a8f370bdc44b437186860dc2393c3c900691c6e1e380348ceb062451646038d461e6a300c4f705b515662af87a30ab10dfe1bf85588be7122c01a45e18bc2179c23a87268ba700643db80ec82ab0cfc0c6849702a9171e0c48818832716d40c943d9896201ac24d4321826e129c1ec4219842a086403841df895e077c19040bd8ade02f22c6c56b179916262b48bd284d7119413541658a660592281c1d90b19139612e87dc82530054094432180360c82176c59d05d903c622f80f0899f16fc27244cd85ee1e7a252c2870be50f8e1518502863315bc33a42b78b7a0c642e386150e36174c300854b07c6129415b8461063e046c2c484cf0c0510b601881dd034a1fca191c52b064508961888529085a133431084f5044a1ff240fc5710689))) (q (ReplayFast.packedGroup 6 0xd3a1abc2f702550d3e250831a866b030c591430f861e030456b430f96960cac18782f5892612d2029c49306da079c2358053084e044417a430f8f4a2d1a129c0530c8d01661cf8059061e094a198c53b0a2d0cae5878303817e2b5a17ac6d706550ac622886508537030c15b428587220ffa00dc4a90ec9005600d8015009a1b7a13bc0bf15b1074e05f818e834302fc54b40ad817e2c8a00dc01b015a1b3400d40ad815a068435381d2843b02fc57c40338926014c40a401b833e157c0198b8300662acc26985110d8a15ec6008247089e0df4209801b003200cc5b4874306620ce418186d1173e2fa45ac41b38b7a2e120cfc0190f51061623c855a82c3079c259837c806f00dc56040e782be06cc0b0403380660a0c30740a98b7a2c0a019c81300662a9c0198ac10066157c2c982f50152113c00c84d303a60df434c851109021094557837d08261b142bd85d908ee1f3c52b40a98b260cd41b98037174a11045fb844f0032074c1be8481082612bc054849106f215841d58331042600d41a78357141d02a62bd8277043901fe2ba80a918c500de2de8abe806700cc19a860f033e157c1b9844f0032134c0e9837d0d32144424084130d8a15ec0c7874318020cc41238339006e01fc05f8ad480ff062c0b586ab18d61bdc18182b116e100de05f8af68067067c307837300661c2c0c24033833e157c19a837305ea134c28886c50af6063c0198539089e074c329837d090211dc2098b430f9e29d2019c37305ea113c00c81d30ca63004073837d0e86120423b8257050a104c198829b006e00cc03f856b087b02fc57f407f80fe062c5b787cf151101fe2cd843d00fd14c617a85310ef9183e380860e8e171b1428884d28e030dcc366c4d30a221b1413b460f89a61444362857b043b113c00c821d01cd164e1b9870c8a7315ac5a843358a720cd219bc501094a00c2012c28f00a200942528592866b204c19b870b0c1e1bec19a8b548c1f0dcc227801909a6074c1be85310902104c366870104ee183a380c1d30e161244380470b889e1e1a165c56f0d8909de227837d03a61c9416582768e03134c29886cd089e0df40e984af090200645ea83ab0662084c01a834f16a915862b08bd48df72d7c376c5bd16c1187e1c8861e8c1f046c5ea8bc107560cc419c83030c1e2aa233ec4130f8d183e3b98b528bd719f418842a98a160aa213bc44f04ed08661728218897712ec59641f587320c520efc1f503bd102630781e6824f1e0c09342038a56080a092c4af0811043608681248bb717ac2ed46df85f2001a25ac5710ff906861cc81a0820f12d408346cd8ad62d72363c245054a0982362cc63101e0b1c071419f86e6067a29cc539030510a62468428866f113c295833682530bd409446b58ffe08aa345ca5f176e287a2ccc5070d15100e1d88402813b02742cc440383d62f545d48403063d1a2e1ff8401080e2f12340cb9f17c6175a339c56b0aa71a7c2a945cf8b9e199e0c483088cb30bcc5da42258a320d8c112435b941a0d6c548464785e62fc208ac593022917be3a585c117550ede3408673029d016e1db805a8a930ec42b585488b9f0cf43b8455f8a62134a2aac5690f0e0e3c21c8646898315a426042b9877a07a415c4513848e08c440c40bd802202f226bc33f09ad02f61e580bd0aa90dc60c6837089bb0cf401744bf95f6108457e43098d421aac184409f813e0cfc0134457867a00bc3db445383121d4c19e8080868b13740e4403d873e0d1432c851b007a0c42225c4f507511066005879a877f161c59642b78b0e0ada1a1c577045d0ade0c78b2c846712fc0c7c125167a00fc15b818f162614cc29c8b23046617e4055844d16422cdc0c283b116320cec2a4418f964600fc15b82330686063c58f8b110a66154c59a423384661e3a0c7c343056e17e458780ab007e2c8c08d8ba503d62f8c20c8bf71752173c58c8185031e199c1df8b130a66112a1dfc50b03d62ea45d28bf7023610645f1851308a60ad42fd8413077d114e50a87751461112e19f85ef0e6e2cca0c7c0ab030a2c3c2fc803f031e2c8a119c5331625063e0c7850b0a2628cc15a8413046617ec1dfcc2908a508ce5638b1d046601d21a1c2b7007e14e458942b7961e17e40558343077e061459e899713362c8456782b716750efe58c83430bf22c3c59183bf16410d0e58780ab007e2c8c298878f0686061416585f7023611045f1855e86872c6401f8343003a003c2988b3716461e3c28981d3089e12041be87430662104c39283390606112c36886d318022e7c5fb824717d20ddc22b4343807e14c459b8b0f0bf22c8c1a18a328bf302ac59845ef867e1d822b0c3ab0f121d22229ca8d0f0a2a8215bc23303161d1438582b6887b17bc2fc883888771de421d86a486870d0c2b086e686ab10f42e08682815700fc29480ab16460d542938b370a4e14a422987950f1e1ad4596401f803e0732055c03f0a5a2c4c587803f0a522cf459185270a561a2c0558b210f1e144c285844d081e110460786f70d8a28bc61485fb153d1b162938b230f1e02ac22685528d3f0ec434f468b8a4e2cdc59184531632149c3c783b10a261a2c33d84130aa603cc519847714e51b0611e86bb849a08aa2cfc33d0ea6167c36d454d8ad6154a229c52b164102ae285842b054e195c34c835d0a9a) (q (ReplayFast.packedGroup 6 0x47e5918a6f02c22cbc1c8876282332c8c2e1816108720c7436d8bc1036a117452c40a381ba14740c880a31646137c11c84a5051a046459d40a383220be428e859302d200ac06e878f0146047c3558c0f18d61bdc0d5833d0ea618cc1d88439038a29b20d5ca2f140e0ec41ba40a3966628c453783b10145064617c851d0b2605a401580dd0b86064459180550ae21e742fb8acf14662cdc20e833d09a61374648874f0b221aac21c83bd02da1c7c551824708e21fda0c8c5c306e61e3c0b0843903222cdc34f8a728323134c3418a2e82d32c6406ec0dd0ad504de00a8ae881bb03742c641198486046208fc51d0dc2090c123822d094a05ac1468187023315f40ea85a10559037606e82f9025600ac06e83f905f230a42e1810b023202fc0b48a5a823302fc5338a9707220ecc0c88af8821714740d587ed047e08ec080c031051a0bfa06ec02b09660fe40f2801501ba170c05f8a6702d2015411c8571023e289419e84dd0e562be4085818d0a2e135c15987bb0e06152c32a8209026e0464134810082d32bb40b0843902d107961b985c3017e058421c8a670722079457c44b38056170c17c851d0b260fe425980bf0b362894577879d0152159c269459b85f214742c98afe8967170c1b98161087202fc259839102ae2bfa259ca05096629822c9c56f0d5d16361418577817e2c0a1b8c35109d20dc22b6cb210ad70054163c0bf15d101a608680db102501262b686ae805700ac022c0450c0a0a3c252838918c61fbc09982c7006100ae0248523027e08fc11d836703b6011c2ab8539182a00ac11180310c7a0a340fd87ee8093058c0348049014e137c0ed87e50e5a08ec14685cd03e208641024077831a1c0a034c0a703b6011c11f86df00e20d9c034807688eb02fc54e4437951e02fc54c43678c6e0d9a108c5bd16e904960928475086d010e02182108a5f2b0403a8aba87df16f452a41dd806207743f542ff84ae08ba0e2c39106ee19f417f41bb81862b3a0d1c61b165906763498695061505be17c8c1882bb0c2c2d583f30b4d05662b48b7e826707540ae82170389029e37481db008e0d94286851d02b202940e4822b04ea068c0b740638b9a00c40998062813714440dd87c505e1018e026809b00c60fbc053410b833a042a28bc19d065d133e2b5869685bb15c416e44a196fe16fc5c2444f8d8a113a235c05101c60a3c0f181cb039e16c2217c57704510e7661480bc873307c42d3421f8a52087a105c56b04150a8605782a0868b00541ce41b383662e1a0bec17d045502a60548b0480b3005402c43378b3a0cda181c4cf060500e6004803885fb0bf400b40af815e005a09dc13b18fd0cae0238344861b147c298429b884e02842b786c509410a460c98378828f15b40a342558a4e1692125c2f90ada14bc28b824b053213fc1cc85de8497108c18685de83bf0f1c0974193802a064c5a2419d8cc60d420c9c0c505960caa0bdc0151561005e0bd80170af6096c14887e10fce08bc2c5844503be1c5c146819d01f505f61be842f081105ce2de8270811f09541258173032600c200bc017011e05ec235408f8536005e2b887a5002e096c26f8715011e163413d817c8b1b05ec12d801700aa1fa4047826f02f915e63d28b20811f096c00b81df04fa023a2b0c5c11581157e0608ade8ab7078c2acc1cf0f950a6e0bd829a86a31b641a84555988216da201c56b080515262b485ee8a730bcc4b1413d802e15bc09e44af88422b9a24cc1d1072a017a246c56714a1014e0298ad2819b1dac066448383ce12bc1b6447985f21a3a0c1c5330305101e1d885e88807100c20284070b19109e0298b4c82eb17045ba40a3867a1bd2011c04d03ee096c38b80a302ea144413d8022815f16b4057842708d7186c15b444f818600fa213c5ad053602be23c862f030500e6057803886ff2de40608ae886bf030c3ca43038bb62e4215ec5c1160906160c2855c843f13fc311835f06fd014e0298379002a2d12101c5110d8905ee147848280cb080c032413180a2005415e40c580a604c455280c516820de4227855516910316029837908d60c3c29c8131154a03140298ad30a12109a098c12106f1043e25a848f043617aa029c30f06e6043c02983790606318c123825b16862a9c59f821f17d1043e1878053021e0de2090c04d0421043e1d8837316860c0c02682f9051e15d4098817b021e1234090849888eb11d4304405380a60de4187837308d61adc28483038606063a284c051051e15d42e586c688d7014c1bc871504b608bc631858b0af21f841ac824482f306340bc405386060de4029846b056d014e0298b0e80e701cc35642bd8ae20af224cc499146d13f61cd804e8857124c40a42bd8926033c2fa82bd07a907d628f842b0cae1a6434d81f5091e142226ac6ad025e17d427e83d489330e3c39842e58fa204ba16ec0e30c76177214fc57100aa0b741728205053d080626a872f09310276028820102620272269c33d103511fe109842501f21114314847e89670cf42a444af88721f7206dc01105f2036a255cbab0ea5128632082b688f3096c09884ab0fc22002235c2f300950896294851b06c601bc11285590c46200a228c529075e199424286250c421a1a227c373061d109e05f8b0a80b3012402c43ff866a0144323437995ae03045a7434f867e) (ReplayFast.packedGroup 6 0xac012802f02ae056408d8bc10c362c8c56486cf165100be015802d8976047c30d40258146020200cc019004a143c01585230c0a00bc095802c805f181428681db008e0d9429f80a700e2072411d80b30da900b62438325005d009600c83570032069c015802503b6011c1e682d3094a15940c381dd008a0a3403887ef0e9a078c167809b06062fb2012c019005600940168325090e0094015802f8b0229ec5f08b66805b00ac035802f005a00940d387ed0c8e000401d80e7030203e440186bf0fe60d2c0de81e4805f069c3f6813f047e00c41468258805b0bcc61440258fda00bc012401980c6006429180ec803303ec051802d00c616042628019036e137a00cc4c503aa12940158381051a00c411d815f057e0a0426281d5094a00c411d8467060e006407483e709c604ba07dc0a3005a03762528571004a177407181d5059a00c424e824d18b9028e0ed8047094a037428686050e82072405382190145037602384a503b60e24169804500e2088c018828d0dfe1fba016c063005a0374076c6050b010376031802d0b0202061478051004a04cc017c4a5051e318c2e582c8805b00ac0b18523005a076c02385570dd20e24252818d008a03b421681a500e202ec14685cd0fdd00b6291802b00d6037407d87f30c7e0eb40c3823f005e044c01681a5023e00c4084828d038e15941a1402d8056148c03580fb0c7e1fcc0b186e5042e020432f82e101ba08fc0178113030e0eb4179802d023e0d3412382d5026a174a016c02b0a4601ac07d863f02c61fcc37282e1042e020416d865f01ba08fc0178113075a00b40c382f3023e0d3412382d5026a03a407280e707a61444178410983c607c432f8bec803307540ec852305e61e4411481bd17ce2eec00c813501ce03a207dc52303b200ac03580dd005e044c0ab402d8c3203ec016831481cf160c22c8c3480c700ac03180e703b613145b640e780c600ac5b684a5098a075407381a300620a3426582890451039e0158523149e039c0b1817881cf00ac26281d5039e118c1c6846700aa12942b8823b035600c4281828d09960e0430681e309c207c41818781041a19842758a830c6a2ad2031c02b16da00ac291806301ce068c0768123005606445bc40e78a46058c073818d0dd1039e01580630a460bcc0b181090a0a039c13a8b7900322f9c11441098056148c035806305e6058c11d81ab037e1fcc0c386e505c2085c040865f038609bc0e3804d044e04242e98b78838714441d78303069a091c11781c3000e00645bc40818a4615bc04041bf847e08ec10f4113851e01440894081838e14c40e240638a4600ac04081a301da018c091c6e905a6076c023823f085a011414680710fde07ec3cc40638056020410481a300c6141431f81a503b200c4091828d030e197c21740ed89fe0d744014063847e00ac291806b0102068c17981bf05121fcc1e981a518b600c4031828d04ae071c39184db0e1e03b2144c23f0346087e0ea8100837f08fc04081a3037e1fcc0d28100837f07540df81e48247148c1818529043e200c1d7879102460b02104c80d0103148c0b1808102f314140738275045502060158163031a082432f81790101063611f852305a6076c02386e5044601140384081974a2fdc144808116f62a0c2038b88810307ac5d4811b0822083433184e9067e0634330832f09ae193c18d8029048e10e4040858f01de1fdc55b4289948a28242038a4a82f312845c58b8d02f2293a104c23b047e00ac18b85230d9215bc0f8806b038a071c0ea81e585fe00c20e2c52305e6306c11d823f03e215bc14687c9006207540e487f3009a1b742d385c507a106d62df8b02835317040d441ab89de1cf20d4c0651609069e11d81a68347147411d81a902bd06462918345070e1bbc3584169817e12ea0b0c0bf14d1056e0d181578186161a08fc0c3097503761c5849480d710d40358314805f0ed41dd8314805700ac01780dd0c0a0a3c02880250b960b0c0998030823308ec35d410b85de19c42bf40dd847e0a22017c02f00eb00542b6402f80ea00bc291810b027e08c4141802b01ba2cea085c10b0569037615a841314e60be459180dd0ad2203460d85f70baa2cf430a8b3081bb2cdc1c980dc80eb00bc29182b500ea042e02a84b5020a19741b54075850615dc0178523027e08c415a841300560be41d180bf14ce15a41c980dd15fe203460d8af900ea2c1206ec73502ae0ce421c831107b2079a017c01501ba00bc590407783aa06942be402f81ba00ac17c802f0506042c58c812b00ed028e11d803080ef047c08c833b166100be06e8015028a05a4051864b02c201542b880770356056c290876f005e28c4599818d0e5611f20adc1ab09be0a342528571047200ac06e801502c6041429d87e3006207542be87e502b613840c841ab896a00ac06e82f9017a06442908c1b054506465188a6f165e0dc4550407782c215c402a801502d20374051864b005e1cac03b8a33166e2cc40c6847c80ef05842b8802b02d2005406e80a30c960154017872b0d5601dc2858a3314e60bac3688b3117520d3a03bc1610ae205a400a80dd0146192c02a802f0e5613345198191159601dc56641918b8612d4245802b083a06d43a786d107562ea4185863308720df439083a882c300540b480dd0146192c01581190506)))) (q (q (ReplayFast.packedGroup 6 0x7e0008234800b021c00280e5049a00e41154005800a145404f822f045a095c00f81ca813f021c002828d050e00c4059807183ae01c201cc27d04f600e2047c24f0061021e28a86c480ef158455c40378002103a006c00103d5000e4098001001a005403b8037081e000c558854d157a20343da8aae804300040e88086800701dc0068003011e2aac00c8021152614240e940218006003401086c30846146c0874021801a000c04780211555023e2a18016804301dc01b8abf00320a445578021152d01de1ac82f9001a14642c98077011e000400a8aaf15622af4559855314ad023e00182f908ed020601887b30d6901de2b883fb03420562001c00300ee2aaa001c00d002a005c2ce809f0a5a066c001851d030a042c0d8821307ee0da43dc80d90a821fcc11f808f0df901de0008077006e00641488441142501de00a801905222ac450981890b9e2abc34c81f5087201dc118814d0d3a2ea432282a680ef15d424d400d80020204409807715560064148800d06b22afc01b811b17c61dd40768a94810301dc5558019052200340c58a9506b2142423a4077801a005c176809f0a4604fc11f80810a6e01dc272825d074a190c0ca40818002005c0068523027e0ad42098231013e14bc55f400d81022aac00b859d013e2afc0bd80b9045608bc2c5800d155e1c7405d80370002134c3a4841d141902ee03b84e5058a065205cc08104b62aaa04fc71b002d020600a8ab100320a4404f8aad0316020421b809f80320a443d18aba810300641488c630a2615d203bc59d04ba1c443998283045e07cc0b884e4809302fc589404583762bd201dc2771625004e1d481a28003004c00080490aca00ec0228b1300660252024c01300021e840118501094a1674236403b8046015401d40458aca0114011800100aa02fc040803b8cfe00ec2ce8502808b09dc009c0b9008a012400980770312000402a85650f6e0774039c0fd09a2007405e8073101a068405f8133013e299a05cc0450026000402a856500ee1edc02484dd07f10116009800100aa159403b87b70092137405c804508562c62022c0b90002159434d80bb159e0204067840b02ee111402240bb8172000407580bb01b604c2075c001009202e40fa807700aa092c00981890aca00cc0cb8b3b167a2cc40aa869d0ee9012605c801502f2012405c40bb8ace2cda039c0bd0ae60c641cf80bb00e502e61e78077077e004c2b2846a80ef00640d2404980021594019400180ee197c09e865f03f214cc2b280230a0200040dc875d02ca02e401840138026012403bc56916b2006432f8077037a0712072c2df0016093407b80eb070603920c1c01502ff03045ad415f8c060d42093c0c3031e069a024c5650046004c32f81f9009200040dc87a702ca065405cc1d9050e071a024c013027a197a01dc0230cfe07e40e684bd0a6606bc15d40138aca0154009803b0046076c1e6867f0f06123201dc0130092106451d40138092004c01d8095831a2d6a009c03b00aa159405785010026123433f81f9012a0e0427a83c7097a1552009c1990f06049c0af82fd04e607dc009409580aa0254299867f03f20e0425e81b509ee140c0bf82d88077012426f828d0076075419b87a0807715940198049030600ec03381b3144d019e02a806309be205411c8287017213fc1e085df00ce0fd41f98041102603dc3e483988173015440a80b903be17ca0f2c8150be60604313824f0811077e11c821308e20102050ca2d017e287a048c445049a03a2024c0490142047c2b28091014301240608049017e0282091c32d043601ba050c0190522012409180a100aa15940de8b2d1642065c59881430c8e2c620cbc5650a0e149c0cb84791632008459d41bd8aca1b120accab900662a8a024c019037a048c050829100aa15945128ae90016056457a864715be050c57c82f709be00cc2bd881300920a1c14681df03e200c42da81ec83bf09343ef415987f60d5c0ac4123824607762b3843c83ab008c3d041238cbe06f409141c9848e10e415741238ace2cdc0988122837b0c1c0de4099801201340ff83cb022e02620dec077037a17fc14781c583a6069a0e1c0bf007d06fe3f2849f04c506f62b286c5017e1e5a0dac055035e05720d9c0bf142d025604a801683570be41ed40918066024451940238046005a0d3c1a70182069c06182cb159d069e0d38af482c31b140b041a7817e0b2c59641a58ad20c3a0aec7e50b4e08840ae41a3865215141c241918e760ca20c6c0c115b1060622183dc810f0e54043849882f30b1c5904175818228920acc11f1449055e06085ba828f02fc516413585ee2e2c0a38b8c8267087459840dd81ba2a1a095c01908a1048e57f80c11719047e0608a4e82270ac42fb4111821a06ca084c1b515e903ee52785bf14a503e60ba8b6c81db062c2ca836081cf204c01b40dd81820af2053c0190466006432040a384222dca04dc3ef14a5024605f8a248103159c57f40778ad22bba035c2f70091018e24781de808b124c088836e80770bdc1ce402f8902120a00cc019005e01dc12185210dc208b4146828700621ecc31581670ff500be00c8243045a0a1c3328243045a1b8429085e102ce0a5c27c8708805713c426c8091022500961478430803300ac00c860502b5006601580a3003203740ad40198032) (q (ReplayFast.packedGroup 6 0x2f8c2eb81630bba038c10a8a25060e001414f81e0805f1e94032802f062604ac011407d8a52093c31283a480cb007457a405b803a2bd457f80230032014c017805b00ca2be45828adf06460d545744065857a00345d48af9160a1c4c574852b00722894007800702e2299a02dc05b00ca2ba202dcaff003a100c57a404394420014531401d80b6010c00e8aff144a2b7c577801515d201f454b809f0ce6299a03ec01515d2055434f809880b7016c0218023005e006402980b7096a122c05e8af915fe2894581851909be0a3414380050d8211fc53380310be602d40698003002a2ba40e081d1072a0234209837d0bce10e4118807d100902361de80eb0b2e023205ec57100b6005417c80bd01ca12bc57240e585f2016c2b880bd097e008c00c8053096a02dc02180e508a22c02072c57105f2108451186c109be041c143828d092615c417c8421159a122c0118031000a11fc53285f3016a034c001857b03d20ef407281b701ce0fa40e883950fa603fc3de40e783a21f5407f87be81cb0e54072837b0f8603fc3ed40e58fb203fc3e040d380aa07bc36b8550817b00bc1588af680b7016c05bc01d15bd016e011801900a6016c0218a2500de02660028a6680df033c5f181d1072a04cc0a785d101d9016e2e18023005e0064054845115f1010e011801d0032014c00a8ae915be0cf401187710ccd007600e8afe8073042c011401d80720d64011801505f2006404c851b016e0074614836300de1b0c1c684b7008602f429483a707e615740c38003002e1d6c1ec86ab03ce1bdc21c805b052a2b82021c043024502f605480a517ee02f41ad84cf152502f602d8aee816f2894011801900a6005401c8099017a146c1ac80a90a52041417c80b705aa039a05bc1890eb61aac3528c0f0dee2f8c34280b701ca2ba205ec0230216289204cc02f15f100e60178af9000a008c02381e906b200640298a25031200e422880a8808f04840014007808e001a022c13715ea06a4574402f80460064029818b013220641188575008a00bc011801900a6062c04c881902d6198c00a8ae906a202f41ac8ade817b08c4115825f0151026657f80230032014c017818b0ed20534123822f0d3a125c21d82b303d2026454b804d0b5e1d642a386130be202f456f8659144a135c06982bd0c1614d457440d395c62bcc29a860a817b09a42f881090b860d0425c4099804600640298769087607a4017818b029a1a8c123869d1752000c02680150a7a2ba41a88adf06b219640548a250bda05f2017c023003200040294023805e008c280825b0f9a0402011c023005d02560c28c4a811f02f404f809880d715c404c806680c701542b888150be601762b8816f09f2109402e810500d60df43c582a880c3015403183a10bbd017e02a85710f4a147c0cd405d884a1794237837c8093137c146808f0455010e24782e3025d00ee245850b09fe0492017c00b167e02541fd802f02ba05ca017c0d316aa01845ac804314ee0e440178095002a2d5c17c805d076600ea021c00b167e034c5aa8095002a2d5c0308b5900862aac1d9804902e61922024c09507f60572005c02f0016034c5aa8095002a2d5c0308b59021a04f45af86c115b2012453b839100be046c05f81cf0d3e2c4c0bd8b5c8093025417c8c03009104f604a801516ae2d840698b5500c22d640b286ed1556046c0218a7681a700bc04a801516ae0be40308b59034200ee6148aaa805f02540308b59002a2d5c51d802f16aa068455582f9009600ea030c09501a62d5413b8b1301b6094c55580611475034e0ac803a80c304f456c405f85f605fc209806109521b4c02f8b5915b2065c1b68493009101860bf841305f60184069814f15b21a840cb8bb918d62c4c02f836d09262d620bfcad9060a1b4c2548c7304622ee42ba8b1281a7034c56c405f96aa0e444e0830508ba11840bf86a109ce1bdc030805f01fa0ee425383e509860c8456c84c7082e2ee4244417f96aa0e44182841302fe19dc3788ad901fa1ae40cb417f80c2053c3268ad88087027c0218a3a82e70a0c37d415d80d22d6a0acc01516ae124c3fa8173147504662b7815c802f005c2844043867a0dcc0218aab07660462021c18d00862d6a017c33d005e162209ec17f16b2060c5ab81a507662d54060815916b5046608c813c82ff05fc05f82f51625069656c817f034301ec1ac8b5f02aa204c376419b97e60e7c375819082330e3c5ac41018232040208bc57108ad024e2b8809308f604ba045c08b022d06660d3853a832f2d6c20b8b54832b01542b884d504020c2c3e884b1089504960928298831f0a9414e8260830b2f8c067417b8ade014420a81cb051607c20bcc03103ae06fa0b9c33d09050006000844682e3000430f4165800205ca0acc0010cf50556000827082a3000415c413f80020a1209ec0010c0d04ce000881c826300043a4411b80021122087c00105ad042e000844081fb00041bb40f780020d4a076c00102a103ae000861681cb00042fd40d980020832067c001023502960008ba4800b001423b409189be0a1c146857100aa205401982f708ee15cc18c80bd0be600c42bd84710121009602a8571004a1f9413180a504320a1c3bb82048177000425540b98a32164a059c0010b51027e0028bb6800f00140034087800219e201cc00117d9) (ReplayFast.packedGroup 6 0x290c002811b14fd017e02f8036806b008c01285750462171c00c80150242005c52180050069017600d802300320dcc1238c63056e0174022c0bf0089017600d802300320dcc1238c63056e08ac1188025002a042c01b805d017e00bc406805f14f2001451e405f8dee31ac1ef801a80bb033c5f187ad004901660a780538ab605b201ecc630462091c0a7855b003d00c605180b916dd009601180190325006e0118019052201b40118019004a024403585710d8a006c02a80d9002200c43348603028e014a018c06d0ae2006c02a801101b2008c00c8025012201ac301803114a6282c0378a40803701b400d8023003200f40478812807b0ac400d4025801201b200dc06d00aa15c4011805f0036045c01e8025006301b402a8571102a124c011801900120954030806b01410096036800900da15c4011805500be006c08b809b0032023c02c401b804601b401880a3015215c4004866900aa1b1402f86470036009404d818b083616f40398b3c806301b402a8571102a122c24784df00660a343e480090d8200c40f887e5023208840bb81ed00b9018626f828d0ae6018418c8063084a1ffc0a94075800a2862036c02300322d2c0118075148e01b400c82f91852005c1d182b680fb0adc03cc121002d01d603680230222042a038c0bf051e0ada036caef06b2008c02f8b690b9e291c00287a317020064033803588fe0a3c028857518c610a4318824104ae124408a87ff006a03540d640698d8a019e05f82b680bf00545bb85710d8a01d202cc09100cd00460088022809f0ecc37186f90b6609b4604403d82be008a012c025017e1132012c0bf1671006e05f8b308013067c0044013818228aa004c02f017e00242bc4011819e1a0400640098f4a002401e802f00460064062831700aa15c40b1801100be0a7c02784df051a0164009801b034613c42798103086601a40ab802503ae1ad43ff803104f2178a034c02300aa042c08b80f880b3013c004805f0046058c14f857b062e016425a848f06ce137c14680550d8201b401883a103ae01e2027c3170012017c02c802302c60a7c008803d00aa15c417b8069047212d426f857b009e123c146806d074217cc177830b07d60fb42b1406d88e21114074824d00e200c2034c02f0046006406280550ae20c0c067800d17c62e7c2eb8419023d017e0088009007a008c00c80c5062e01542b8802f013e017c0348303019e00345f18b9f0bae047a034c00909be0a34143806905d208f435a827900da146404081670bc901b600484df00d20a3417486b504f2091c11e8317007a004402f809f0046006406280550ae2058c29d810500da0ca41c681030bc6104c03e81e30fca073c3af873903120474150407d82da007c355808301f101b626f80550ae20f8c2f186eb086613cc2d1405f8ae213f417b802302c608e425a84df0be601a410982e9033a017c29d804f020a109411e815280bf18b42b1404f8032058c29283308023002402782b10021016602a85710046058c195806d0a9e0c2a008c05909be008c00c80c500d2093c115823104fe09f4008805f0fee1f5c1d5843901260c7c3f281410db501a6143828d02f1017e02a8571025e0d2432d860c80b3008c2b880550026006418b801b09e6199412f845108aa1cf404482d10c19013e26f8287051a002402a86cb0062075c10c87e480370f54172401389f60e6c0c8400980260ac400984b50916002426f82870046070401e8055051a15c4362802f0032031401d8a7300362c6459b87a3022e0e545988a330a32016404084ff016a034c00180490119006e01185710d8a00ec01e8019018a29cc0178b17072a0744024830518e61b4c063801a8093074406580c9029e1db43b2404183a204cc06580b2807702fc0174013805e03042b886c5064d002601e831700120c1c0094033850e137a009c0230032058c14f82dd032900262b8802f006602fc004800300262cda004c023096a00bc26f8041017e0a1c245803d00aa1cfc3008571006600640628009013a113459e803b09fe013c1e183f50aa2034c0f185cd009201f411881fd087628b201dc571006612d402a80230be606040f2803b0c2206fc0d58247039e1d7c33a873880832a2c00980db000500262b8823900aa002402c84ff009e02c41e1871f07e2025c06b804080b312d4245802300320ea42f9830b0116077a009c4df050e0a3425a848b007a0c5c02a8571004601ec009805909fe08ac0e4871e80b3008c00c8163048a1c9c17482050fc900f60178059017e00f202cc60500b6026201ec08500be01940118019018a01542b8803d068e02f405b860301b212ec226805900d229c205ec5710046146c2dc805b0d22042c503403d810a01942b880bd016e00f453940bd80460064062818b15462cdc2d780f6816f29ac02c8b24810b0154323805f004600640628057013200bc0328085017e044c04ec0cf00722f8c1558a30810b02fc04240998ae2008c00c8163051e0b7404e829e810b12ec5948767019d017e017806500be15c4362835900460064062805505ee02fc59386471456062404282d51535017e1ac805f0ae20582032c0c1005d016e02a85710f5e0e7c40f8bf30a720e5c1e48472805f016c0178aee80a7191c50f402f80ca06ec011801900a6019401782bd001a2e7c2b88055019e))) (q (ReplayFast.packedGroup 6 0x1bcc1db400d8006008c00c82910ef62ad400685c700ee08945094005800a157c0018009800a2db2000c003000a00045b68003000a000419280210012001c557800306e600145fc8549090e1a245ba40098012030400180230002002405f8005064a00641488b6716d62c543d5809480130024002800115b50026001800900460064148800500020c9402a8571002201d2004c0010066000c0118019000a2b7406182dd15890006001800700120004007802f0026015400b80150c8e094200bc0330ade008c00c86050bba038c02d863a802b191c50a40138006286c1ff8aea801f004c00780ac8027008c00c829100aa0054323800301f602fc04a81cf0bba004a00ac003002a0d5c0608a4c802b000c0608b7c8003000c0038001034e00ba007c0230032005a000c02300320a441b980bf002e000c01180190001002600180230032001c1488043005e00e400b8168800f0084003800900460064007856f005e144418381c300460064007856f00fe0312007c6c50006008c1838019001e005405f80018bf212ec00040158006008c084810a801f000c0118307014d00261838021008600bc0118019008603140c480090a2202fc01f828f0aea318c2e582310482091c2e6816b0f961a940e781488013008c00c8068800f00740038003060e013432c80050046002456e80410909003601180d9003e1a8c0f18559029d0026060804d0cb2001400d8718800f0c1c00e802300321a2415b8003018616ea002c00500960024013800d0042005401280450182003c0038a66804b0cd406082cb005d005601080250252008c00c80bf056e0b2c101828f00a2003c003802302c615d40c781150056318c07083c4801b00240118019062e003400e868900521a2401180c3002900360118019001a00b4014802d0046181410182cb0aea318c11882470ef6000c5bf8ab917162e340a886f3098100b601180190b82030c15b82cb005a100c3448b92805b1a245c3400d80460064006802d018600042fc402d801a008c00c8029856e02fc01240098006008c00c8291001200340ad4009800615c43628009005a000c2c285710d8a015401180190522067c010814305ee02e431c8134804f05d401a400d819e2f8c011803d0ae90016002856f00ca0032002c02300320a440018005001a1b141af8038800b009c011800d000a008400c8535089d009e002819f004100360028021033e0032012c00315e900360018023001a00943338b7f171631ac373402580062dfc1c78025000a0084295800d0046011c3334025804600340c4830907561bdc1dc400d80060014010802300320a6a002c003004600641bc805300920cf40118189001a167c3a980bb0e621b6c37184a30cde2f8c33180291016052c0b5846504ce17241498004801b008c0298049004a0cf401b83010946003434e880b0b920624135802909a219bc35586db101205ac18e82b304ca17f422d84c9009d00961d5833d00460124029803706020e3418584a307ae06245d48469173e0c742298029004e20240b5843908b613240778139040e091c02c840d02760f842fe805707221a3401280f080b3000c3fb8970806f062419e86d10db231ac5d48469173e1a8c01b831d005205ac405814b0b92116c26480d104ce17f4149843f09da08da029c049067a008c02586b3031204c4382820f0da213242348b9f005220240b5845f04ce0acc2fe804f887e092433687068097000c011801906f1012619e80490262012419e840519210126200833d07fa021a005c003028a02bc000800a808f31ac30e40458722166409f40318006069c004402180060dfa00ec023003a0c1c0018021006228fc0018a1d00320bcc05f804b056d010600c80708063000c026865916d900860018b79000600c400c8379004200d4001804300822e32021c003034d0106001809f01ba0ec4079804915e900d60018a4e804300640528bf7004202fc15b828f0bfe00d417380031496027c542403581ea03f2010c003143a000c03d809f14ba00dc63580a5095a12a4105812d004100c60018b7e804b000c0208a80803b0c1c00e80c3000600640b1803f0156066200ec0c100370a3c2ff802e802b006415b4005846e107c33586bc8007011c00a801d002a0014012801b0046013c0aa86a30cc6000c018876901bd0056011801900360dcc00a80668063008c0128beb0007006c1b9810d00060be401883590151005601180050036318c123804f002a198c02940158aea08c40028025003631c4027400380460014012801b002a15d46318231048e0484001804f0d46198c02c40158046005400d83730032074a00ac023000a00943d18015003600d408581550236000c02182f9005e02e434540358046001401287a305f200d401780b915f100d600d8373021a02a200ac01b004a001401a815500060134011801906e6005415b810b008a02fc512865915bd011602f80358b7a008c00c801b06e6005415b810d017e2c1200ac5c30046006403c4005806a0054011801900360dcc00282c7056d00160118025003600542ba8c630462091c2e38045148600143bd8a7d019a2d8a022c02300320d6403c40358046006c1b9801900ba00d41ac880d00c601f201ac02300360dcc00c8035056e01140304063817e0072030c0230036009400a810f16ca) (q (ReplayFast.packedGroup 2 0xadc16580030406181419980230032109c2ba8c630462091c2e38a4e800b000c0118001003200ec148830d017e0424001880d00162bc2000c023003200840038001000a00c4021802f00ca019c001802300320a4428f80430062080c2ba8c630462091c3bd800d171a2dfc5c583bd03d22fa40a886a90d3a) (ReplayFast.packedGroup 1 0x43000600040328008800300140328001000a15bc36280230032067c09340058002008c0cf8019000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24171 : (runProg 6 (evenMask 217) (s24171,get4 s24171 0) p24171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h61 h66 h74 h75 h85 h89 h118 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s24171 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z5332,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1192,(R (R Z6708 u61 61) u125 125),Z1192,Z1192⟩,(R u9 Z2093 9),(R Z3020 u51 51)⟩,⟨⟨Z310,Z5583,Z310,Z310⟩,⟨(R u96 Z1456 96),Z7009,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2295,Z3393⟩,⟨⟨Z621,Z5827,Z621,Z621⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7290 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u112 Z2482 112),Z3715⟩,⟨⟨(R Z985 u81 81),(R Z6208 u74 74),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1912,(R (R Z7807 u61 61) u125 125),Z1912,Z1912⟩,(R u54 (R Z2757 u50 50) 54),Z4781⟩⟩,⟨⟨⟨Z159,Z5389,Z159,Z159⟩,⟨(R u96 Z1242 96),(R Z6761 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2162,Z3080⟩,⟨⟨Z356,Z5692,Z356,Z356⟩,⟨(R u96 Z1548 96),Z7079,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2351 48),Z3495⟩,⟨⟨(R Z720 u74 74),Z5865,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1796,(R (R Z7460 u61 61) u125 125),Z1796,Z1796⟩,(R u113 Z2557 113),Z3771⟩,⟨⟨Z1025,Z6362,Z1025,Z1025⟩,Z1959,Z2834,Z4875⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5464,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u89 Z1340 89),(R (R Z6847 u61 61) u125 125),(R u89 Z1340 89),(R u89 Z1340 89)⟩,Z2217,(R Z3235 u61 61)⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5762,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1600 96),(R (R Z7172 u61 61) u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2402 48),Z3579⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6008,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1832,Z7527,Z1832,Z1832⟩,Z2646,Z3842⟩,⟨⟨(R u85 Z1082 85),(R (R Z6447 u61 61) u125 125),(R u85 Z1082 85),(R u85 Z1082 85)⟩,Z2006,(R u49 Z2907 49),Z5106⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5555,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u75 Z1403 75),(R Z6913 u74 74),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u48 Z2253 48),Z3326⟩,⟨⟨(R u75 Z557 75),Z5795,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1645 96),(R Z7257 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2435 112),Z3649⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z6104 u74 74),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1859,(R (R Z7632 u61 61) u125 125),Z1859,Z1859⟩,Z2679,Z3876⟩,⟨⟨(R Z1147 u118 118),Z6608,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u48 Z2045 48),(R Z2994 u121 121),Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5353,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1210 32),Z6724,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2110,(R Z3046 u121 121)⟩,⟨⟨Z333,Z5621,Z333,Z333⟩,⟨(R u89 Z1498 89),(R (R Z7026 u61 61) u125 125),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R Z2318 u61 61),Z3399⟩,⟨⟨Z658,Z5834,Z658,Z658⟩,⟨Z1750,Z7405,Z1750,Z1750⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z3733⟩,⟨⟨Z992,(R Z6228 u74 74),Z992,Z992⟩,⟨Z1922,Z7819,Z1922,Z1922⟩,Z2790,Z4795⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5394,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6784,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,Z2168,Z3092⟩,⟨⟨Z377,Z5702,Z377,Z377⟩,⟨(R u96 Z1558 96),Z7097,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2362 48),Z3501⟩,⟨⟨(R Z745 u11 11),Z5871,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1800,Z7471,Z1800,Z1800⟩,(R u113 Z2603 113),Z3794⟩,⟨⟨Z1030,Z6376,Z1030,Z1030⟩,(R Z1976 u118 118),Z2838,Z4882⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5479,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1383 u11 11) u25 25),Z6863,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,Z2226,(R Z3261 u125 125)⟩,⟨⟨(R u9 Z466 9),Z5774,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1604 96),(R Z7195 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2406 48),Z3616⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6028 u61 61) u125 125),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1840,Z7542,Z1840,Z1840⟩,(R (R Z2651 u50 50) u51 51),Z3854⟩,⟨⟨(R u85 (R Z1091 u81 81) 85),Z6544,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,Z2018,Z2956,Z5164⟩⟩,⟨⟨⟨Z287,Z5560,Z287,Z287⟩,⟨(R u32 Z1420 32),Z6939,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2261 48),Z3335⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5805,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1652 96),(R (R (R Z7264 u61 61) u74 74) u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u48 Z2461 48),Z3654⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6130,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1866,(R (R Z7747 u61 61) u125 125),Z1866,Z1866⟩,(R u54 (R u49 Z2687 49) 54),Z4512⟩,⟨⟨Z1167,(R (R Z6628 u61 61) u125 125),Z1167,Z1167⟩,(R u112 Z2058 112),Z2998,Z5269⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5362,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1219 32),Z6742,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R (R Z2135 u73 73) u121 121),(R Z3051 u121 121)⟩,⟨⟨Z342,Z5652,Z342,Z342⟩,⟨(R u32 Z1523 32),(R Z7044 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2334,Z3437⟩,⟨⟨(R Z666 u73 73),Z5844,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1761 u66 66),Z7421,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u113 Z2511 113),Z3760⟩,⟨⟨Z1014,Z6328,Z1014,Z1014⟩,⟨Z1931,(R (R Z7832 u61 61) u125 125),Z1931,Z1931⟩,Z2803,Z4825⟩⟩,⟨⟨⟨Z184,Z5412,Z184,Z184⟩,⟨Z1307,Z6790,Z1307,Z1307⟩,Z2183,Z3103⟩,⟨⟨Z386,Z5707,Z386,Z386⟩,⟨(R u32 Z1576 32),(R (R Z7144 u61 61) u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2376 112),Z3512⟩,⟨⟨(R u75 Z761 75),Z5942,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1813,(R (R Z7478 u61 61) u125 125),Z1813,Z1813⟩,(R u113 Z2613 113),Z3820⟩,⟨⟨Z1037,(R (R Z6398 u61 61) u125 125),Z1037,Z1037⟩,Z1989,(R u54 Z2843 54),Z5001⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5504,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u75 Z1394 75),(R (R Z6880 u61 61) u125 125),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u75 Z2231 75),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z475,Z5778,Z475,Z475⟩,⟨(R u96 Z1608 96),(R Z7208 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2410 48),Z3633⟩,⟨⟨Z920,Z6052,Z920,Z920⟩,⟨Z1846,(R (R Z7563 u61 61) u125 125),Z1846,Z1846⟩,Z2666,Z3861⟩,⟨⟨(R u54 Z1114 54),Z6564,(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2025,Z2965,Z5205⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5564,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1432 32),Z6944,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2275 112),Z3352⟩,⟨⟨(R Z588 u11 11),Z5814,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1658 96),(R Z7272 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2472 112),Z3661⟩,⟨⟨Z968,Z6143,Z968,Z968⟩,⟨Z1870,Z7764,Z1870,Z1870⟩,(R u113 (R u85 Z2726 85) 113),Z4751⟩,⟨⟨(R u85 Z1178 85),Z6660,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u112 Z2067 112),Z3003,Z5286⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5381,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1235 96),(R Z6754 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2146,Z3074⟩,⟨⟨Z349,Z5677,Z349,Z349⟩,⟨(R u32 Z1534 32),Z7072,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z2344 u125 125),Z3462⟩,⟨⟨Z679,Z5857,Z679,Z679⟩,⟨Z1770,(R (R Z7452 u61 61) u125 125),Z1770,Z1770⟩,(R u113 Z2550 113),Z3764⟩,⟨⟨Z1018,(R (R Z6346 u61 61) u125 125),Z1018,Z1018⟩,Z1951,Z2817,Z4860⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5416,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1333,Z6811,Z1333,Z1333⟩,Z2189,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z403,Z5757,Z403,Z403⟩,⟨(R u32 Z1580 32),(R (R Z7157 u61 61) u125 125),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2386 112),Z3564⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5964 u74 74),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z7486,Z1818,Z1818⟩,(R u113 Z2617 113),Z3829⟩,⟨⟨(R u85 Z1071 85),Z6424,(R u85 Z1071 85),(R u85 Z1071 85)⟩,Z1994,Z2891,Z5059⟩⟩,⟨⟨⟨Z261,Z5524,Z261,Z261⟩,⟨(R u89 Z1399 89),(R Z6902 u74 74),(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2236,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u75 Z546 75),Z5788,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1636 32),(R (R (R Z7226 u61 61) u74 74) u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2431 112),Z3641⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6072,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1852,(R (R Z7611 u61 61) u125 125),Z1852,Z1852⟩,Z2675,Z3866⟩,⟨⟨(R u85 Z1126 85),Z6588,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u48 Z2038 48),Z2987,Z5226⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5573,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1446 96),Z6992,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2285 112),Z3375⟩,⟨⟨(R u75 Z600 75),Z5823,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7282 u61 61) u74 74) u125 125),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u112 Z2477 112),Z3670⟩,⟨⟨Z980,(R (R Z6168 u61 61) u125 125),Z980,Z980⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7781 u61 61) u125 125),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u54 Z2748 54),Z4771⟩,⟨⟨(R u85 Z1187 85),Z6692,(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u112 Z2074 112),Z3011,Z5309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z5336,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,(R (R Z6712 u61 61) u125 125),Z1193,Z1193⟩,(R u9 Z2096 9),(R Z3023 u51 51)⟩,⟨⟨Z320,Z5585,Z320,Z320⟩,⟨(R u96 Z1457 96),Z7016,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2306,Z3394⟩,⟨⟨Z622,Z5828,Z622,Z622⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z7291 u61 61) u74 74) u125 125),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u112 Z2484 112),Z3719⟩,⟨⟨(R Z986 u81 81),(R Z6212 u74 74),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1918,(R (R Z7814 u61 61) u125 125),Z1918,Z1918⟩,(R u54 (R Z2759 u50 50) 54),Z4782⟩⟩,⟨⟨⟨Z160,Z5391,Z160,Z160⟩,⟨(R u96 Z1244 96),(R Z6762 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2164,Z3086⟩,⟨⟨Z357,Z5697,Z357,Z357⟩,⟨(R u96 Z1549 96),(R (R Z7081 u61 61) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2359 48),Z3496⟩,⟨⟨Z721,Z5868,Z721,Z721⟩,⟨Z1797,(R (R Z7467 u61 61) u125 125),Z1797,Z1797⟩,(R u113 Z2558 113),Z3773⟩,⟨⟨Z1027,Z6364,Z1027,Z1027⟩,(R Z1971 u118 118),Z2835,Z4877⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5473,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1342 89),(R (R Z6855 u61 61) u125 125),(R u89 Z1342 89),(R u89 Z1342 89)⟩,Z2218,Z3255⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5764,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1601 96),(R Z7188 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2403 48),Z3613⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6016,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,(R (R Z7530 u61 61) u125 125),Z1834,Z1834⟩,Z2647,Z3847⟩,⟨⟨(R u85 Z1088 85),(R (R Z6448 u61 61) u125 125),(R u85 Z1088 85),(R u85 Z1088 85)⟩,Z2007,Z2946,Z5107⟩⟩,⟨⟨⟨Z276,Z5557,Z276,Z276⟩,⟨(R u75 Z1406 75),(R Z6914 u74 74),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u48 Z2254 48),Z3328⟩,⟨⟨(R u75 Z558 75),Z5798,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1647 96),(R Z7258 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2436 112),Z3651⟩,⟨⟨Z936,Z6112,Z936,Z936⟩,⟨Z1860,Z7735,Z1860,Z1860⟩,Z2680,Z3880⟩,⟨⟨Z1148,Z6616,Z1148,Z1148⟩,(R u48 Z2047 48),(R Z2995 u121 121),Z5234⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5358,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u32 Z1212 32),(R (R Z6730 u61 61) u125 125),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R Z2130 u121 121),(R Z3047 u121 121)⟩,⟨⟨Z336,Z5622,Z336,Z336⟩,⟨(R u85 Z1500 85),(R (R Z7033 u61 61) u125 125),(R u85 Z1500 85),(R u85 Z1500 85)⟩,Z2326,Z3433⟩,⟨⟨Z659,Z5835,Z659,Z659⟩,⟨Z1752,Z7407,Z1752,Z1752⟩,(R u113 Z2506 113),Z3756⟩,⟨⟨Z993,(R (R (R Z6230 u61 61) u74 74) u125 125),Z993,Z993⟩,⟨Z1923,(R (R Z7822 u61 61) u125 125),Z1923,Z1923⟩,Z2795,Z4796⟩⟩,⟨⟨⟨Z173,Z5399,Z173,Z173⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6786,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,Z2170,Z3093⟩,⟨⟨Z378,Z5704,Z378,Z378⟩,⟨(R u96 Z1559 96),(R (R Z7106 u61 61) u125 125),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2363 48),Z3505⟩,⟨⟨(R Z746 u11 11),Z5872,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1801,Z7472,Z1801,Z1801⟩,(R u113 Z2604 113),Z3799⟩,⟨⟨Z1031,Z6380,Z1031,Z1031⟩,Z1977,Z2839,Z4900⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5480,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1388 89),Z6865,(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u75 Z2228 75),Z3262⟩,⟨⟨(R u9 Z469 9),Z5775,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1605 96),(R Z7196 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2407 48),Z3617⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6036 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1843,(R (R Z7545 u61 61) u125 125),Z1843,Z1843⟩,(R (R Z2652 u50 50) u51 51),Z3858⟩,⟨⟨(R u85 (R Z1093 u81 81) 85),Z6548,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,Z2019,Z2958,Z5189⟩⟩,⟨⟨⟨Z288,Z5561,Z288,Z288⟩,⟨(R u32 Z1425 32),Z6940,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2269 112),Z3337⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5811,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1654 96),(R Z7265 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u48 Z2462 48),Z3656⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6132,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1867,Z7751,Z1867,Z1867⟩,(R u49 Z2693 49),Z4620⟩,⟨⟨Z1168,Z6632,Z1168,Z1168⟩,(R u112 Z2061 112),Z2999,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5374,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1221 32),(R (R Z6747 u61 61) u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2136,Z3052⟩,⟨⟨Z346,Z5668,Z346,Z346⟩,⟨(R u32 Z1530 32),(R Z7045 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2339,Z3439⟩,⟨⟨(R Z669 u73 73),Z5847,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1762 u66 66),(R (R Z7422 u61 61) u125 125),(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u113 Z2513 113),Z3761⟩,⟨⟨Z1015,Z6336,Z1015,Z1015⟩,⟨(R u54 Z1934 54),(R (R Z7851 u61 61) u125 125),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2807,Z4846⟩⟩,⟨⟨⟨Z185,Z5413,Z185,Z185⟩,⟨Z1327,(R (R Z6792 u61 61) u125 125),Z1327,Z1327⟩,(R Z2184 u74 74),Z3104⟩,⟨⟨Z391,Z5711,Z391,Z391⟩,⟨(R u32 Z1577 32),(R (R Z7151 u61 61) u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2377 112),Z3514⟩,⟨⟨(R u75 Z767 75),(R (R Z5950 u61 61) u125 125),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1814,Z7483,Z1814,Z1814⟩,(R u113 Z2614 113),Z3821⟩,⟨⟨Z1040,(R (R Z6400 u61 61) u125 125),Z1040,Z1040⟩,Z1990,Z2865,Z5028⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5505,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1395,(R (R Z6882 u61 61) u125 125),Z1395,Z1395⟩,(R u75 Z2233 75),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z478,Z5784,Z478,Z478⟩,⟨(R u32 Z1627 32),(R Z7211 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2428 112),Z3635⟩,⟨⟨Z922,Z6062,Z922,Z922⟩,⟨Z1847,Z7593,Z1847,Z1847⟩,Z2668,Z3862⟩,⟨⟨(R Z1116 u21 21),(R (R Z6568 u61 61) u125 125),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2027,(R Z2968 u50 50),Z5213⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5565,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1440 96),(R (R Z6945 u61 61) u125 125),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2279 112),Z3357⟩,⟨⟨(R Z590 u11 11),Z5815,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7276 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2473 112),Z3663⟩,⟨⟨Z970,Z6148,Z970,Z970⟩,⟨Z1871,(R (R Z7767 u61 61) u125 125),Z1871,Z1871⟩,(R u54 Z2742 54),Z4760⟩,⟨⟨Z1181,Z6664,Z1181,Z1181⟩,(R u112 Z2070 112),Z3005,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5386,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1236 96),(R Z6756 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2153,Z3075⟩,⟨⟨Z352,Z5679,Z352,Z352⟩,⟨(R u32 Z1535 32),Z7075,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2345 u125 125),Z3488⟩,⟨⟨Z695,Z5858,Z695,Z695⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7455,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2551 113),Z3765⟩,⟨⟨Z1019,(R (R Z6347 u61 61) u125 125),Z1019,Z1019⟩,Z1954,Z2823,Z4862⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5417,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u89 Z1335 89),(R (R Z6817 u61 61) u125 125),(R u89 Z1335 89),(R u89 Z1335 89)⟩,Z2201,Z3229⟩,⟨⟨Z404,Z5758,Z404,Z404⟩,⟨(R u32 Z1581 32),(R (R Z7162 u61 61) u125 125),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2387 112),Z3566⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5980,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,(R (R Z7487 u61 61) u125 125),Z1821,Z1821⟩,Z2626,Z3830⟩,⟨⟨(R u85 Z1072 85),Z6428,(R u85 Z1072 85),(R u85 Z1072 85)⟩,Z1995,(R Z2892 u118 118),Z5078⟩⟩,⟨⟨⟨Z262,Z5543,Z262,Z262⟩,⟨(R u89 (R u75 Z1400 75) 89),(R Z6909 u74 74),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,(R u48 Z2243 48),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u75 Z547 75),Z5791,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1642 32),(R Z7249 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2432 112),Z3642⟩,⟨⟨(R Z931 u81 81),Z6080,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1854,(R (R Z7617 u61 61) u125 125),Z1854,Z1854⟩,Z2676,Z3868⟩,⟨⟨(R u85 Z1127 85),Z6596,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u48 Z2039 48),Z2988,Z5227⟩⟩,⟨⟨⟨Z300,Z5576,Z300,Z300⟩,⟨(R u96 Z1450 96),Z6994,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2286 112),Z3378⟩,⟨⟨(R Z617 u74 74),Z5824,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1712,(R Z7287 u74 74),Z1712,Z1712⟩,(R u112 Z2478 112),Z3672⟩,⟨⟨Z981,(R Z6184 u74 74),Z981,Z981⟩,⟨Z1899,Z7797,Z1899,Z1899⟩,(R u54 Z2749 54),Z4772⟩,⟨⟨(R u85 Z1188 85),Z6696,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2083,Z3012,Z5312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5337,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1199,(R Z6714 u74 74),Z1199,Z1199⟩,(R u9 Z2099 9),Z3035⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5586,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),Z7018,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2310,Z3395⟩,⟨⟨Z634,Z5832,Z634,Z634⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z7292 u61 61) u74 74) u125 125),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u112 Z2487 112),Z3722⟩,⟨⟨(R Z988 u81 81),(R Z6220 u74 74),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1919,(R (R Z7816 u61 61) u125 125),Z1919,Z1919⟩,Z2787,Z4783⟩⟩,⟨⟨⟨Z161,Z5392,Z161,Z161⟩,⟨(R u96 Z1245 96),(R (R (R Z6763 u61 61) u74 74) u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2165,Z3087⟩,⟨⟨Z359,Z5698,Z359,Z359⟩,⟨(R u96 Z1556 96),Z7091,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2360 48),Z3498⟩,⟨⟨(R Z723 u74 74),Z5869,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1798,Z7468,Z1798,Z1798⟩,(R Z2574 u118 118),Z3774⟩,⟨⟨Z1028,Z6368,Z1028,Z1028⟩,Z1972,Z2836,Z4879⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5477,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1359 u74 74),Z6856,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u75 Z2219 75),(R Z3259 u125 125)⟩,⟨⟨(R u9 Z460 9),Z5765,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1602 96),(R Z7192 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2404 48),Z3614⟩,⟨⟨Z883,Z6020,Z883,Z883⟩,⟨Z1837,(R (R Z7538 u61 61) u125 125),Z1837,Z1837⟩,Z2648,Z3849⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),Z6536,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,Z2015,Z2947,Z5137⟩⟩,⟨⟨⟨Z277,Z5558,Z277,Z277⟩,⟨(R u32 Z1414 32),(R Z6915 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2255 48),Z3331⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5801,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1649 96),(R Z7262 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2437 112),Z3652⟩,⟨⟨Z941,Z6116,Z941,Z941⟩,⟨Z1863,(R (R Z7740 u61 61) u125 125),Z1863,Z1863⟩,Z2681,Z3881⟩,⟨⟨Z1154,Z6620,Z1154,Z1154⟩,(R u48 Z2048 48),(R Z2996 u121 121),Z5255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5359,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1215 32),(R Z6731 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2133 u73 73) u121 121),(R Z3048 u121 121)⟩,⟨⟨Z340,Z5624,Z340,Z340⟩,⟨(R u89 (R u85 Z1503 85) 89),(R Z7038 u74 74),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,Z2328,Z3434⟩,⟨⟨Z660,Z5836,Z660,Z660⟩,⟨Z1755,Z7408,Z1755,Z1755⟩,(R u113 Z2507 113),Z3758⟩,⟨⟨Z999,(R (R (R Z6232 u61 61) u74 74) u125 125),Z999,Z999⟩,⟨Z1924,(R (R Z7829 u61 61) u125 125),Z1924,Z1924⟩,Z2796,Z4822⟩⟩,⟨⟨⟨Z174,Z5404,Z174,Z174⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6787,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,Z2176,Z3098⟩,⟨⟨Z379,Z5705,Z379,Z379⟩,⟨(R u96 Z1560 96),Z7131,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2364 48),Z3506⟩,⟨⟨(R Z747 u11 11),Z5930,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1808,(R (R Z7473 u61 61) u125 125),Z1808,Z1808⟩,(R u113 Z2605 113),Z3810⟩,⟨⟨Z1034,Z6392,Z1034,Z1034⟩,Z1980,Z2840,Z4903⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5482,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z6866,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,Z2229,Z3264⟩,⟨⟨Z471,Z5776,Z471,Z471⟩,⟨(R u96 Z1606 96),(R Z7200 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2408 48),Z3620⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6046,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1844,Z7548,Z1844,Z1844⟩,Z2662,Z3859⟩,⟨⟨(R u85 (R Z1094 u81 81) 85),Z6556,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,Z2022,Z2959,Z5192⟩⟩,⟨⟨⟨Z289,Z5562,Z289,Z289⟩,⟨(R u32 Z1426 32),Z6942,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2273 112),Z3339⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5812,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1656 96),(R Z7266 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u48 Z2465 48),Z3658⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6136,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1868,(R (R Z7753 u61 61) u125 125),Z1868,Z1868⟩,(R u113 Z2719 113),Z4720⟩,⟨⟨(R u85 Z1175 85),Z6640,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u112 Z2064 112),Z3000,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5376,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1229 96),(R Z6749 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2144,Z3054⟩,⟨⟨Z347,Z5669,Z347,Z347⟩,⟨(R u32 Z1532 32),(R Z7047 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R Z2342 u125 125),Z3452⟩,⟨⟨(R Z670 u73 73),Z5849,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R Z1763 u66 66),Z7446,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u113 Z2516 113),Z3762⟩,⟨⟨Z1016,Z6340,Z1016,Z1016⟩,⟨(R u54 Z1943 54),(R (R Z7852 u61 61) u125 125),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R Z2810 u51 51),Z4848⟩⟩,⟨⟨⟨Z186,Z5414,Z186,Z186⟩,⟨(R Z1329 u25 25),Z6799,(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R Z2185 u74 74),(R Z3181 u61 61)⟩,⟨⟨Z398,Z5728,Z398,Z398⟩,⟨(R u32 Z1578 32),Z7152,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2378 112),Z3515⟩,⟨⟨Z774,Z5956,Z774,Z774⟩,⟨Z1815,Z7484,Z1815,Z1815⟩,(R u113 Z2615 113),Z3823⟩,⟨⟨Z1041,Z6412,Z1041,Z1041⟩,Z1991,Z2873,Z5053⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5508,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u89 Z1397 89),(R (R Z6883 u61 61) u125 125),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u75 Z2234 75),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u75 Z544 75),Z5785,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1628 32),(R Z7213 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2429 112),Z3637⟩,⟨⟨Z924,Z6064,Z924,Z924⟩,⟨Z1848,(R (R Z7596 u61 61) u125 125),Z1848,Z1848⟩,Z2670,Z3863⟩,⟨⟨(R u85 Z1122 85),Z6572,(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2028,(R Z2970 u50 50),Z5214⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5568,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1444 96),(R (R Z6958 u61 61) u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2280 112),Z3359⟩,⟨⟨Z591,Z5816,Z591,Z591⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7277 u61 61) u74 74) u125 125),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2474 112),Z3665⟩,⟨⟨Z971,Z6156,Z971,Z971⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7768 u61 61) u125 125),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u54 Z2743 54),Z4768⟩,⟨⟨(R u85 Z1185 85),Z6668,(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u112 Z2071 112),Z3006,Z5289⟩⟩⟩,⟨⟨⟨⟨Z141,Z5387,Z141,Z141⟩,⟨(R u96 Z1238 96),(R Z6757 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2156,Z3077⟩,⟨⟨Z353,Z5681,Z353,Z353⟩,⟨(R u96 Z1546 96),Z7076,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2346 u125 125),Z3489⟩,⟨⟨Z697,Z5859,Z697,Z697⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7458,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2552 113),Z3767⟩,⟨⟨Z1021,(R (R Z6348 u61 61) u125 125),Z1021,Z1021⟩,Z1955,Z2827,Z4865⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5451,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u89 Z1337 89),Z6839,(R u89 Z1337 89),(R u89 Z1337 89)⟩,Z2203,(R Z3232 u61 61)⟩,⟨⟨Z405,Z5759,Z405,Z405⟩,⟨(R u32 Z1582 32),(R (R Z7169 u61 61) u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2388 112),Z3569⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5992,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1822,(R (R Z7488 u61 61) u125 125),Z1822,Z1822⟩,Z2628,Z3831⟩,⟨⟨(R u85 Z1076 85),Z6436,(R u85 Z1076 85),(R u85 Z1076 85)⟩,Z1996,(R u49 Z2895 49),Z5093⟩⟩,⟨⟨⟨Z263,Z5547,Z263,Z263⟩,⟨(R u89 Z1401 89),(R Z6910 u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u48 Z2248 48),(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u75 Z548 75),Z5792,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1643 96),(R Z7250 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2433 112),Z3644⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6092,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1856,(R (R Z7629 u61 61) u125 125),Z1856,Z1856⟩,Z2677,Z3874⟩,⟨⟨Z1133,(R (R Z6600 u61 61) u125 125),Z1133,Z1133⟩,(R u48 Z2041 48),Z2992,Z5231⟩⟩,⟨⟨⟨Z308,Z5581,Z308,Z308⟩,⟨(R u96 Z1451 96),Z7003,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2287 112),Z3380⟩,⟨⟨Z618,Z5825,Z618,Z618⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7288 u74 74),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R u112 Z2479 112),Z3708⟩,⟨⟨(R Z983 u81 81),(R Z6196 u74 74),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1901,Z7800,Z1901,Z1901⟩,(R u54 Z2750 54),Z4774⟩,⟨⟨(R u85 Z1189 85),(R (R Z6700 u61 61) u125 125),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u9 Z2087 9),Z3015,Z5318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z5339,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R u32 Z1209 32),Z6716,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u9 Z2102 9),Z3045⟩,⟨⟨Z332,Z5597,Z332,Z332⟩,⟨(R u89 (R u85 Z1497 85) 89),(R (R Z7021 u61 61) u125 125),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,Z2313,Z3397⟩,⟨⟨Z654,Z5833,Z654,Z654⟩,⟨Z1749,Z7404,Z1749,Z1749⟩,(R u49 Z2499 49),Z3724⟩,⟨⟨Z989,(R Z6224 u74 74),Z989,Z989⟩,⟨Z1920,(R (R Z7817 u61 61) u125 125),Z1920,Z1920⟩,Z2789,Z4793⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5393,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u89 Z1281 89),Z6780,(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2167,Z3088⟩,⟨⟨Z374,Z5699,Z374,Z374⟩,⟨(R u96 Z1557 96),(R (R Z7094 u61 61) u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2361 48),Z3500⟩,⟨⟨Z739,Z5870,Z739,Z739⟩,⟨Z1799,Z7470,Z1799,Z1799⟩,(R u113 Z2602 113),Z3793⟩,⟨⟨Z1029,Z6372,Z1029,Z1029⟩,(R Z1974 u118 118),Z2837,Z4880⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5478,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1360,(R (R Z6862 u61 61) u125 125),Z1360,Z1360⟩,(R u75 Z2224 75),(R Z3260 u125 125)⟩,⟨⟨(R u9 Z465 9),Z5767,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1603 96),(R Z7193 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2405 48),Z3615⟩,⟨⟨Z894,Z6024,Z894,Z894⟩,⟨Z1839,Z7539,Z1839,Z1839⟩,(R (R Z2650 u50 50) u51 51),Z3852⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z6540,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,Z2017,Z2952,Z5157⟩⟩,⟨⟨⟨Z282,Z5559,Z282,Z282⟩,⟨(R u32 Z1419 32),(R (R (R Z6916 u61 61) u74 74) u125 125),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2259 48),Z3333⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5803,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1651 96),(R Z7263 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u48 Z2457 48),Z3653⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6120,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1865,Z7741,Z1865,Z1865⟩,(R u54 (R u49 Z2682 49) 54),Z3885⟩,⟨⟨Z1165,Z6624,Z1165,Z1165⟩,(R u48 Z2050 48),(R Z2997 u121 121),Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5360,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1218 32),Z6738,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R (R Z2134 u73 73) u121 121),(R Z3049 u121 121)⟩,⟨⟨Z341,Z5649,Z341,Z341⟩,⟨(R u89 (R u85 Z1509 85) 89),(R Z7043 u74 74),(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,Z2332,Z3436⟩,⟨⟨(R Z665 u73 73),Z5837,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1760 u66 66),(R (R Z7410 u61 61) u125 125),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u113 Z2509 113),Z3759⟩,⟨⟨Z1005,Z6324,Z1005,Z1005⟩,⟨(R u54 Z1930 54),(R (R Z7831 u61 61) u125 125),(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2797,Z4823⟩⟩,⟨⟨⟨Z177,Z5405,Z177,Z177⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6789,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,Z2179,Z3101⟩,⟨⟨Z380,Z5706,Z380,Z380⟩,⟨(R u32 Z1573 32),(R (R Z7136 u61 61) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2375 112),Z3510⟩,⟨⟨(R Z749 u11 11),Z5938,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1810,Z7476,Z1810,Z1810⟩,(R u113 Z2612 113),Z3813⟩,⟨⟨Z1036,Z6396,Z1036,Z1036⟩,Z1984,(R u54 Z2841 54),Z4948⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5484,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1390 89),(R (R Z6868 u61 61) u125 125),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u75 Z2230 75),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z472,Z5777,Z472,Z472⟩,⟨(R u96 Z1607 96),(R (R (R Z7201 u61 61) u74 74) u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2409 48),Z3632⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6048,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1845,(R (R Z7551 u61 61) u125 125),Z1845,Z1845⟩,Z2664,Z3860⟩,⟨⟨Z1095,Z6560,Z1095,Z1095⟩,Z2024,Z2962,Z5202⟩⟩,⟨⟨⟨Z293,Z5563,Z293,Z293⟩,⟨(R u32 Z1431 32),Z6943,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2274 112),Z3351⟩,⟨⟨Z565,Z5813,Z565,Z565⟩,⟨(R u96 Z1657 96),(R (R (R Z7271 u61 61) u74 74) u125 125),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u48 Z2471 48),Z3660⟩,⟨⟨Z967,Z6140,Z967,Z967⟩,⟨Z1869,(R (R Z7758 u61 61) u125 125),Z1869,Z1869⟩,(R u113 (R u85 Z2720 85) 113),Z4732⟩,⟨⟨(R u85 Z1177 85),(R (R Z6652 u61 61) u125 125),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u112 Z2065 112),Z3002,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5379,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1232 96),(R Z6751 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2145,Z3073⟩,⟨⟨Z348,Z5671,Z348,Z348⟩,⟨(R u32 Z1533 32),(R (R (R Z7052 u61 61) u74 74) u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2343,Z3460⟩,⟨⟨Z676,Z5852,Z676,Z676⟩,⟨Z1765,Z7451,Z1765,Z1765⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z3763⟩,⟨⟨Z1017,(R (R Z6345 u61 61) u125 125),Z1017,Z1017⟩,Z1946,(R Z2813 u51 51),Z4851⟩⟩,⟨⟨⟨Z187,Z5415,Z187,Z187⟩,⟨(R Z1330 u25 25),(R (R Z6805 u61 61) u125 125),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R Z2188 u74 74),(R (R Z3206 u118 118) u125 125)⟩,⟨⟨Z401,Z5749,Z401,Z401⟩,⟨(R u32 Z1579 32),Z7154,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2385 112),Z3528⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5960,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1817,(R (R Z7485 u61 61) u125 125),Z1817,Z1817⟩,(R u113 Z2616 113),Z3828⟩,⟨⟨(R u85 Z1070 85),Z6416,(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z1993,(R Z2890 u118 118),Z5056⟩⟩,⟨⟨⟨Z247,Z5513,Z247,Z247⟩,⟨(R u89 (R u75 Z1398 75) 89),(R (R Z6900 u61 61) u125 125),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,(R u75 Z2235 75),(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u75 Z545 75),Z5787,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1629 32),(R (R (R Z7214 u61 61) u74 74) u125 125),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2430 112),Z3639⟩,⟨⟨Z927,Z6068,Z927,Z927⟩,⟨Z1851,(R (R Z7604 u61 61) u125 125),Z1851,Z1851⟩,Z2674,Z3864⟩,⟨⟨(R u85 Z1124 85),Z6580,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u48 Z2032 48),(R Z2971 u50 50),Z5225⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5571,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1445 96),(R (R Z6970 u61 61) u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2281 112),Z3372⟩,⟨⟨(R u75 Z599 75),Z5819,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7281 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2475 112),Z3668⟩,⟨⟨Z972,Z6160,Z972,Z972⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7775 u61 61) u125 125),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u54 Z2744 54),Z4770⟩,⟨⟨(R u85 Z1186 85),(R (R Z6672 u61 61) u125 125),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u112 Z2073 112),Z3009,Z5291⟩⟩⟩,⟨⟨⟨⟨Z158,Z5388,Z158,Z158⟩,⟨(R u96 Z1241 96),(R Z6758 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2159,Z3078⟩,⟨⟨Z354,Z5684,Z354,Z354⟩,⟨(R u96 Z1547 96),Z7078,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2347 u125 125),Z3493⟩,⟨⟨(R Z718 u74 74),Z5862,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7459,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2556 113),Z3769⟩,⟨⟨Z1023,Z6352,Z1023,Z1023⟩,Z1957,Z2832,Z4874⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5453,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u89 Z1338 89),Z6841,(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R Z2212 u11 11),(R Z3234 u61 61)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5760,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1599 96),(R (R Z7171 u61 61) u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2389 112),Z3572⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5996,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1828,(R (R Z7500 u61 61) u125 125),Z1828,Z1828⟩,Z2645,Z3832⟩,⟨⟨(R u85 Z1077 85),Z6444,(R u85 Z1077 85),(R u85 Z1077 85)⟩,Z2004,(R u49 Z2901 49),Z5094⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5548,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 (R u75 Z1402 75) 89),(R Z6911 u74 74),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,(R u48 Z2249 48),Z3318⟩,⟨⟨(R u75 Z555 75),Z5794,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1644 96),(R (R (R Z7256 u61 61) u74 74) u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2434 112),Z3645⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z6100 u61 61) u125 125),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1858,(R (R Z7631 u61 61) u125 125),Z1858,Z1858⟩,Z2678,Z3875⟩,⟨⟨Z1138,Z6604,Z1138,Z1138⟩,(R u48 Z2044 48),(R Z2993 u121 121),Z5232⟩⟩,⟨⟨⟨Z309,Z5582,Z309,Z309⟩,⟨(R u96 Z1452 96),(R (R Z7008 u61 61) u125 125),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2292,Z3385⟩,⟨⟨(R u9 Z619 9),Z5826,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R (R Z7289 u61 61) u74 74) u125 125),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u112 Z2481 112),Z3713⟩,⟨⟨(R Z984 u81 81),(R Z6200 u74 74),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1906,(R (R Z7802 u61 61) u125 125),Z1906,Z1906⟩,(R u54 Z2754 54),Z4780⟩,⟨⟨(R u85 Z1190 85),Z6704,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u9 Z2090 9),Z3018,Z5330⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24171 ok24171)
