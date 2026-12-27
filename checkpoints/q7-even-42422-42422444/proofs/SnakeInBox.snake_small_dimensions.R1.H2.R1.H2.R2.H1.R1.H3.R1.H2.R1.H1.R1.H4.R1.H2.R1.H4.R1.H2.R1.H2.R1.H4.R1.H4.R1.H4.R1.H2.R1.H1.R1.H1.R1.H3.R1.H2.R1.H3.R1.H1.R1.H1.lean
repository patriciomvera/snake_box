import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s36659 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3522833) (lf 108861986488346) (lf 1138821)) (node (lf 1342130966965354539) (lf 6420178592157042720796) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 48933166964745) (lf 9372062999808240975958) (lf 48933166964745) (lf 48933166964745)) (node (lf 14967070927) (lf 693635708220506120) (lf 14967070927) (lf 14967070927))) (node (node (lf 7526974222789667537028) (lf 3244363) (lf 130857453863016) (lf 7526974222789667537028)) (node (lf 7583703087) (lf 9371729702649489375262) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330891) (lf 1157559254048997388) (lf 61029271330891) (lf 61029271330891)) (node (lf 16040943787) (lf 1071964470836232200) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 3187075) (lf 9002893903664964468772) (lf 117110136283269)) (node (lf 12416639129) (lf 8043618180232095678508) (lf 12416639129) (lf 12416639129)) (node (lf 64327672045651) (lf 17248977012) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028021) (lf 7305658327697637818380) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551960982613844549658) (lf 6641530507245635469328) (lf 9224317886243199926314) (lf 10551960982613844549658)) (node (lf 12819292335) (lf 9150485882748046737466) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 1157555959272161348) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663447738) (lf 9076743918260092289038) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 581641) (lf 3473693) (lf 134151425392676) (lf 581641)) (node (lf 26941055131685) (lf 6862963500321660567580) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296258756) (lf 141303619682337) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1827037) (lf 13288128520) (lf 1827037) (lf 1827037))) (node (node (lf 113810124955787) (lf 3391829) (lf 7231871359099246788634) (lf 113810124955787)) (node (lf 12550856885) (lf 8043681222930297585694) (lf 12550856885) (lf 12550856885)) (node (lf 122609439694991) (lf 1157536164438687758) (lf 122609439694991) (lf 122609439694991)) (node (lf 138554170245292) (lf 1126010965704917000) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 50029859676187) (lf 900827137522073616) (lf 7305676356389798494246) (lf 50029859676187)) (node (lf 12685107371) (lf 9371783754641110941742) (lf 12685107371) (lf 12685107371)) (node (lf 134704738771141) (lf 1125984577896005658) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537855774774) (lf 8560181039900245147660) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1351717) (lf 9371765723749927010320) (lf 8560235113882099269700) (lf 1351717)) (node (lf 1564861) (lf 9150666026733141884986) (lf 1564861) (lf 1564861)) (node (lf 121510733439131) (lf 945866983227408458) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598973) (lf 137448886583316) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 10403045515) (lf 3195179) (lf 115460130095146) (lf 10403045515)) (node (lf 11879686285) (lf 7600896313666168111132) (lf 11879686285) (lf 11879686285)) (node (lf 8043708269824413548682) (lf 141298250317832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925315) (lf 1107970178647539720) (lf 1925315) (lf 1925315))) (node (node (lf 114910844559503) (lf 3228003) (lf 9076680874462378754074) (lf 114910844559503)) (node (lf 12685058213) (lf 7600842277067709333544) (lf 12685058213) (lf 12685058213)) (node (lf 5436448841) (lf 1157533965818052628) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485263) (lf 81373255860236) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120409073868947) (lf 1135014320159031342) (lf 8781559997477323096102) (lf 120409073868947)) (node (lf 4094124077) (lf 9372026949020989390894) (lf 4094124077) (lf 4094124077)) (node (lf 12618104422856315822150) (lf 765703206922960934) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955257345633878072) (lf 9002677718788222386190) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691323431) (lf 9372080975723843518480) (lf 9076743949046417866822) (lf 3691323431)) (node (lf 1614019) (lf 9371927884122838220872) (lf 1614019) (lf 1614019)) (node (lf 9224362949183415074970) (lf 1157559260223012968) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204310388959) (lf 7231889370199221420052) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 95117487743115) (lf 3506497) (lf 127556637229126) (lf 95117487743115)) (node (lf 131403519221927) (lf 8855419025868775440412) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 135250735710216) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033337000) (lf 1098969576328445960) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 1243039680132481045) (lf 3506545) (lf 7748380198661611896868) (lf 1243039680132481045)) (node (lf 12416639143) (lf 8855364989270316662824) (lf 12416639143) (lf 12416639143)) (node (lf 1728595) (lf 17248370730) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 111060070252556) (lf 16175194321) (lf 16175194321))) (node (node (lf 85837127663781805736280076) (lf 963883583041880142) (lf 7748524317148222898218) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 9297996782744185028662) (lf 12684992669) (lf 12684992669)) (node (lf 5973401625) (lf 1157533967294447658) (lf 5973401625) (lf 5973401625)) (node (lf 68727731871803) (lf 9002704740385986658318) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 128104447402149) (lf 9371765728147973521432) (lf 128104447402149) (lf 128104447402149)) (node (lf 918844288368394372) (lf 9298140911126400680014) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14832853149) (lf 765688905285599240) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 8781541973183208931348) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 3326229) (lf 130852219371546) (lf 1597579)) (node (lf 102815948431499) (lf 7526983236581629083676) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 9298276025712291807322) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114587351) (lf 891794094777597960) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046286980976582788) (lf 3391821) (lf 135255903092846) (lf 7527046286980976582788)) (node (lf 7583703081) (lf 6863008537417445982238) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330831) (lf 725160913396727822) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175161549) (lf 909835981346619400) (lf 16175161549) (lf 16175161549))) (node (node (lf 7822230218758660702340) (lf 3309947) (lf 8560181053094384680996) (lf 7822230218758660702340)) (node (lf 16711622837) (lf 8855364991469339918380) (lf 16711622837) (lf 16711622837)) (node (lf 64327135043605) (lf 1157515274522755098) (lf 64327135043605) (lf 64327135043605)) (node (lf 138555110105268) (lf 9076545758776975998988) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 999903581619609754) (lf 8043483056850111528976) (lf 9224471008630530801706) (lf 999903581619609754)) (node (lf 17114325167) (lf 9371864826031473524794) (lf 17114325167) (lf 17114325167)) (node (lf 67626206978123) (lf 909835981346619425) (lf 67626206978123) (lf 67626206978123)) (node (lf 1144052309766652090) (lf 9224480000436622770190) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 1677860873) (lf 3473695) (lf 107763280150566) (lf 1677860873)) (node (lf 11068316686594672508940) (lf 9371720694350722990108) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 50033081294923) (lf 76968028635144) (lf 50033081294923) (lf 50033081294923)) (node (lf 1826977) (lf 15972810760) (lf 1826977) (lf 1826977))) (node (node (lf 927828394321764490) (lf 3359063) (lf 7231889373497756303386) (lf 927828394321764490)) (node (lf 102266796671122) (lf 9371873817837565493278) (lf 102266796671122) (lf 102266796671122)) (node (lf 131405532684431) (lf 1157555955648282638) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574767) (lf 1108000964973576200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1270064576834289691) (lf 963877533110681628) (lf 9224137740059081523238) (lf 1270064576834289691)) (node (lf 138001394393243) (lf 9371846805035894243374) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510330671253) (lf 1157518573728776228) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310192311) (lf 9224263826554996965388) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413531813) (lf 8043681215233716191248) (lf 9224317900536851087428) (lf 99517413531813)) (node (lf 2105535) (lf 9372062984415078187066) (lf 2105535) (lf 2105535)) (node (lf 122610245066907) (lf 1071967772794011722) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 7748326146669990330388) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13624369291) (lf 3326251) (lf 135251339690026) (lf 13624369291)) (node (lf 12684992653) (lf 9150422815860589019164) (lf 12684992653) (lf 12684992653)) (node (lf 1679437) (lf 141300398063624) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 909817289648668680) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 3178857) (lf 8560181047596826542106) (lf 10403094675)) (node (lf 16443154597) (lf 9371765736944066543656) (lf 16443154597) (lf 16443154597)) (node (lf 5436416017) (lf 1157552657516003348) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788374734) (lf 7748299120674179547148) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 8043618172539944263826) (lf 981891933633462330) (lf 9002956955159259398182) (lf 8043618172539944263826)) (node (lf 4094074909) (lf 8043618184630142189620) (lf 4094074909) (lf 4094074909)) (node (lf 122609976631495) (lf 1157536166049300518) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641238713) (lf 91268994875406) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11678318759) (lf 6862891440528599253016) (lf 9224471024023693590598) (lf 11678318759)) (node (lf 1613893) (lf 9372062992111659581512) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 1157560360137310318) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 8560054943508725055508) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 112711552835723) (lf 3227973) (lf 137452242026566) (lf 112711552835723)) (node (lf 105015105904783) (lf 9372026939125384740892) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432133) (lf 1157506477490077708) (lf 14027432133) (lf 14027432133)) (node (lf 8255299691) (lf 891806189405683720) (lf 8255299691) (lf 8255299691))) (node (node (lf 117108257235091) (lf 3309941) (lf 7305676355290286866468) (lf 117108257235091)) (node (lf 16577388711) (lf 9298140890235679752232) (lf 16577388711) (lf 16577388711)) (node (lf 185823505580115) (lf 13288874054) (lf 185823505580115) (lf 185823505580115)) (node (lf 16174948529) (lf 134149814779916) (lf 16174948529) (lf 16174948529))) (node (node (lf 121506572230797) (lf 1117009268907638868) (lf 9076689890457726533674) (lf 121506572230797)) (node (lf 4228341807) (lf 7896134305132256542774) (lf 4228341807) (lf 4228341807)) (node (lf 8120901705) (lf 1044928582843695146) (lf 8120901705) (lf 8120901705)) (node (lf 67627146502203) (lf 8781397854696597929998) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 128105521160357) (lf 9371846792941266337816) (lf 128105521160357) (lf 128105521160357)) (node (lf 47834058006599) (lf 9372026966613175435342) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353229) (lf 945832893064773640) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 7748542319452104507412) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 11074117765) (lf 3522841) (lf 91270471270436) (lf 11074117765)) (node (lf 129205167055019) (lf 8043492070646436053020) (lf 129205167055019) (lf 129205167055019)) (node (lf 128106595147973) (lf 9372063014101892137072) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114587295) (lf 1071938082556772360) (lf 17114587295) (lf 17114587295))) (node (node (lf 43432789811215) (lf 3359055) (lf 137455463252086) (lf 43432789811215)) (node (lf 11879702673) (lf 7600896314765679738910) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967755) (lf 1157509776159227918) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772262573) (lf 1098987168514752520) (lf 15772262573) (lf 15772262573))) (node (node (lf 10330573028833030774792) (lf 3416479) (lf 7748542328248197529636) (lf 10330573028833030774792)) (node (lf 1531963) (lf 9372062976718496792620) (lf 1531963) (lf 1531963)) (node (lf 119311307530437) (lf 1157536165243994138) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 9002776796880513089548) (lf 2023543) (lf 2023543))) (node (node (lf 270367) (lf 7822176171160722800656) (lf 8781541999571487998020) (lf 270367)) (node (lf 516145) (lf 8043735281518988918842) (lf 516145) (lf 516145)) (node (lf 67626341195803) (lf 1157540566243360838) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025499227619420) (lf 93468420816916) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 22541666230281) (lf 3260709) (lf 127554489745446) (lf 22541666230281)) (node (lf 103915460059301) (lf 6862999529118679597084) (lf 103915460059301) (lf 103915460059301)) (node (lf 1486246157188972619) (lf 88520215609352) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1810593) (lf 747682203089190920) (lf 1810593) (lf 1810593))) (node (node (lf 1187857) (lf 3408225) (lf 8781415875692177211418) (lf 1187857)) (node (lf 12483739794) (lf 9150566932148176764958) (lf 12483739794) (lf 12483739794)) (node (lf 8781650092566125297806) (lf 1157562552718147598) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503521126143666798638) (lf 1108016358136594440) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 120407060603027) (lf 963877533244899358) (lf 8781532975879558823974) (lf 120407060603027)) (node (lf 138001528610987) (lf 9150512897748741242926) (lf 138001528610987) (lf 138001528610987)) (node (lf 8117540287063797563540) (lf 909817295487451172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139654554370230) (lf 9224281840953506480140) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 810742502202318980) (lf 9371873810140984098832) (lf 7748542346939895201862) (lf 810742502202318980)) (node (lf 2105533) (lf 9150512912042392404040) (lf 2105533) (lf 2105533)) (node (lf 138003407855819) (lf 1157560357721391178) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634616894) (lf 8781388850795878055956) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 24740957921293) (lf 3391797) (lf 115461874925636) (lf 24740957921293)) (node (lf 25841409253391) (lf 9371846795140289593372) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493458500) (lf 111059332055048) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1621357445551554600) (lf 1125990074983677960) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 14161240211) (lf 3244399) (lf 8781695098869074690074) (lf 14161240211)) (node (lf 103915996881045) (lf 9150422822457658785832) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948559) (lf 1125988427461771284) (lf 16174948559) (lf 16174948559)) (node (lf 1144045712696787118) (lf 9076464693983683182604) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1286173) (lf 981894683016511560) (lf 9224443984833743274022) (lf 1286173)) (node (lf 8389107741) (lf 9371873829932193398836) (lf 8389107741) (lf 8389107741)) (node (lf 999917878962176198) (lf 1157552658723962918) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854497302006923448) (lf 111060204470286) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 22542605918217) (lf 6862900447727854010392) (lf 9224317903835385970762) (lf 22542605918217)) (node (lf 178125984563269) (lf 9371927886321861476428) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369941) (lf 1157562559563251828) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 9224137730163476873236) (lf 1056893) (lf 1056893)))) (node (node (node (lf 95118293082253) (lf 3211591) (lf 134153975529546) (lf 95118293082253)) (node (lf 7010555477762724118670) (lf 8043537107742221467678) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832738445) (lf 765700456734605324) (lf 14832738445) (lf 14832738445)) (node (lf 8255266859) (lf 1071950177184858120) (lf 8255266859) (lf 8255266859))) (node (node (lf 86321931657349) (lf 3277175) (lf 8781415881189735350308) (lf 86321931657349)) (node (lf 8120639543) (lf 9372026945722454507560) (lf 8120639543) (lf 8120639543)) (node (lf 981902380739748034) (lf 17248632906) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727597867061) (lf 6272586616372495335436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6936696433977169445004) (lf 1135039060579942512) (lf 8781559999676346351658) (lf 6936696433977169445004)) (node (lf 8523341879) (lf 9371909859828724056118) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 1157559256062263338) (lf 14564384969) (lf 14564384969)) (node (lf 13946306040904549089338) (lf 9076563774274997141518) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1044936279962468516) (lf 7896161310237346398232) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118211393167559) (lf 9150566961834990714964) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087631) (lf 1125976880843948040) (lf 6376087631) (lf 6376087631)) (node (lf 3383707) (lf 9224281845351552991252) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13221798021) (lf 3293467) (lf 111061680865316) (lf 13221798021)) (node (lf 1053937981860438154) (lf 9371657643955939688476) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107668906181) (lf 141300532297761) (lf 128107668906181) (lf 128107668906181)) (node (lf 761945) (lf 11006148616) (lf 761945) (lf 761945))) (node (node (lf 113809185431691) (lf 3227987) (lf 8560027925209495666714) (lf 113809185431691)) (node (lf 16174686381) (lf 8855274911780210950174) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 765700456868823054) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980222125) (lf 1044946171204288520) (lf 16980222125) (lf 16980222125))) (node (node (lf 118759605141657) (lf 3539325) (lf 9224317882944665042980) (lf 118759605141657)) (node (lf 67624193450027) (lf 9150404811357684154414) (lf 67624193450027) (lf 67624193450027)) (node (lf 121510330785941) (lf 1157555956453589018) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826975031351) (lf 8781532961585907662860) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319071) (lf 9371729694952907980816) (lf 7748542345840383574084) (lf 1319071)) (node (lf 466993) (lf 8855419042361449857082) (lf 466993) (lf 466993)) (node (lf 67626072629275) (lf 1157555959406379078) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025498824769596) (lf 115458653700116) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 9597722763) (lf 3326247) (lf 137450094542886) (lf 9597722763)) (node (lf 12684992683) (lf 8043600157037493141532) (lf 12684992683) (lf 12684992683)) (node (lf 120410282221707) (lf 1318920) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105553) (lf 945840589646282760) (lf 2105553) (lf 2105553))) (node (node (lf 82209907429036952849072136) (lf 3514795) (lf 7748515301152875118618) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 9372062969021915398174) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465229) (lf 765700457271476244) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090799) (lf 7453124193896525578252) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102815008776339) (lf 954870334929666092) (lf 7748524314949199642662) (lf 102815008776339)) (node (lf 16845856923) (lf 9371909855430677545006) (lf 16845856923) (lf 16845856923)) (node (lf 9003002018649834291348) (lf 1157555957124677668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528440393785) (lf 9224317869750525509644) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 98967590576260) (lf 9371909838938003128336) (lf 9224281872839343685702) (lf 98967590576260)) (node (lf 1450145) (lf 8043744296414825070664) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029675210) (lf 1157559258746617938) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889919) (lf 7748380189865518874644) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1207006483456327693) (lf 3350935) (lf 135253084520516) (lf 1207006483456327693)) (node (lf 61026049777679) (lf 8043708243428550230044) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432139) (lf 130852689133576) (lf 14027432139) (lf 14027432139)) (node (lf 132506789159081) (lf 909818389160312840) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46731190542357) (lf 3408241) (lf 9224470999834437779482) (lf 46731190542357)) (node (lf 1499191) (lf 7822320299542938452008) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 17248321572) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132323012656) (lf 91268860657676) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 33537051025421) (lf 1144024269602144328) (lf 7748515309948968140842) (lf 33537051025421)) (node (lf 16980091067) (lf 9372026952319524274228) (lf 16980091067) (lf 16980091067)) (node (lf 1108007568553951430) (lf 1157560355305472038) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827377979483) (lf 134149948997646) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 89464347826477860678582280) (lf 7822176175558769311768) (lf 9224444009022999085138) (lf 89464347826477860678582280)) (node (lf 112713432342661) (lf 8043744299713359953998) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369885) (lf 666609712007053320) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 9224254823753788719124) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112710479093893) (lf 3490121) (lf 130855977467986) (lf 112710479093893)) (node (lf 8781505959783715618958) (lf 9371720695450234617886) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806795) (lf 1157540562351046668) (lf 61028331806795) (lf 61028331806795)) (node (lf 1925323) (lf 891820483057057800) (lf 1925323) (lf 1925323))) (node (node (lf 117110136316053) (lf 3424633) (lf 7453367401470543560740) (lf 117110136316053)) (node (lf 8120639529) (lf 7600842279266732589100) (lf 8120639529) (lf 8120639529)) (node (lf 981902380672499858) (lf 17248878696) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1675407239156768820) (lf 6272631652368769122316) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1302559) (lf 7379382255796850196496) (lf 8560235099588448108586) (lf 1302559)) (node (lf 12819325111) (lf 9372062982216054931510) (lf 12819325111) (lf 12819325111)) (node (lf 16711885013) (lf 1157562554597195818) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791611) (lf 9076707889463073259534) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 32438747504683) (lf 9372062965723380514840) (lf 32438747504683) (lf 32438747504683)) (node (lf 117661570228418) (lf 9372081013107238862932) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523604055) (lf 909805195020582920) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 90170288537626) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 1204357) (lf 3178773) (lf 111061009776666) (lf 1204357)) (node (lf 1342130966965370923) (lf 6641539521041959993372) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 57729259986953) (lf 9372081014206750490710) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114587355) (lf 747678904554258440) (lf 17114587355) (lf 17114587355))) (node (node (lf 7527046280383705464964) (lf 3260747) (lf 135255500439656) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 6862999530218191224862) (lf 3288702993) (lf 3288702993)) (node (lf 52232104534031) (lf 1157560353560641548) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846250187) (lf 1098986069003108360) (lf 16846250187) (lf 16846250187))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 9076680879959936892964) (lf 6641530511650192507012)) (node (lf 16711622839) (lf 9371783753541599313964) (lf 16711622839) (lf 16711622839)) (node (lf 64327135158341) (lf 17248993398) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 7748380185467472363532) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 86441664369572614550798350) (lf 6862891436130552741904) (lf 9224416965435002257450) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 9298059835337991585850) (lf 12819292319) (lf 12819292319)) (node (lf 9150562459341049888920) (lf 1157559257807093828) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1144052860663316666) (lf 9224317870850037137422) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 319503) (lf 3490077) (lf 135250937036836) (lf 319503)) (node (lf 33538124898341) (lf 7822194192156302082076) (lf 33538124898341) (lf 33538124898341)) (node (lf 1044953874766045382) (lf 134151224172660) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1827033) (lf 13556596744) (lf 1827033) (lf 1827033))) (node (node (lf 113811198697611) (lf 3424597) (lf 7453232287984164061210) (lf 113811198697611)) (node (lf 12282405011) (lf 8043699237328807100446) (lf 12282405011) (lf 12282405011)) (node (lf 131405532717199) (lf 1044923633766301710) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554572898476) (lf 1044950569250865160) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 50031738724379) (lf 963877532842246168) (lf 7748398214159633039398) (lf 50031738724379)) (node (lf 12685107355) (lf 7600959373956556062766) (lf 12685107355) (lf 12685107355)) (node (lf 119311307415701) (lf 1157562553523453978) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204444672215) (lf 8781541968785162420236) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 160531650773029) (lf 8043618164838932889616) (lf 8781596042767016542276) (lf 160531650773029)) (node (lf 1564857) (lf 9298239979323086733370) (lf 1564857) (lf 1564857)) (node (lf 138003542139035) (lf 1157540566511796298) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980549853) (lf 6051225691885624573972) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11476787339) (lf 3244331) (lf 127554758180906) (lf 11476787339)) (node (lf 103915460010125) (lf 7822257242551085383708) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634004080183119200394) (lf 91270269943816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1917122) (lf 1125984577425457160) (lf 1917122) (lf 1917122))) (node (node (lf 7674638256168252850316) (lf 3260771) (lf 9224254827052323602458) (lf 7674638256168252850316)) (node (lf 12685058197) (lf 8855220874082240544808) (lf 12685058197) (lf 12685058197)) (node (lf 7583965261) (lf 909815645347594260) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 6124985642184786214924) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120409073868939) (lf 963877534855512118) (lf 9076707902657212792870) (lf 120409073868939)) (node (lf 4094124061) (lf 9372062977818008420398) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 1157518573862993958) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 9224038647673139658766) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1324087980348211239) (lf 5829873772398985314328) (lf 9224317901636362715206) (lf 1324087980348211239)) (node (lf 1630403) (lf 9298239987019668127816) (lf 1630403) (lf 1630403)) (node (lf 9224371956382669815962) (lf 1157560359734657128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106334) (lf 7305676346494193844244) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 112709673787531) (lf 3522881) (lf 130855172161606) (lf 112709673787531)) (node (lf 105015105904807) (lf 9150566931048665137180) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832738507) (lf 137449758998536) (lf 14832738507) (lf 14832738507)) (node (lf 136355079848104) (lf 1107976775717404680) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 1243039680132513813) (lf 3539313) (lf 8781397866791225835556) (lf 1243039680132513813)) (node (lf 135802102669479) (lf 9150512894450206359592) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033618231379) (lf 13154656324) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194289) (lf 115458116829196) (lf 16175194289) (lf 16175194289))) (node (node (lf 85837127663781805736230924) (lf 981897981551394894) (lf 8560181056392919564330) (lf 85837127663781805736230924)) (node (lf 16980091053) (lf 9371783759039157452854) (lf 16980091053) (lf 16980091053)) (node (lf 5973385289) (lf 909820594022334506) (lf 5973385289) (lf 5973385289)) (node (lf 69827243630683) (lf 7748371179367729233934) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 128104984289447) (lf 7379535382582227583000) (lf 128104984289447) (lf 128104984289447)) (node (lf 954873085387358340) (lf 9371927887421373104206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14832804045) (lf 882782497342062600) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 9002902902068126203924) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597587) (lf 3408153) (lf 134150754304026) (lf 1597587)) (node (lf 129205167038635) (lf 7600770212876601507868) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 9372063002007264231514) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 14967038111) (lf 909808493555515400) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 3457357) (lf 137454926381166) (lf 1171471)) (node (lf 7583703057) (lf 8043600158137004769310) (lf 7583703057) (lf 7583703057)) (node (lf 100948774286038799349235726) (lf 1157506477624295438) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175161517) (lf 945864778902454280) (lf 16175161517) (lf 16175161517))) (node (node (lf 7822230220957683957892) (lf 3342715) (lf 8781541981979301953572) (lf 7822230220957683957892)) (node (lf 12416524441) (lf 9371873825534146887724) (lf 12416524441) (lf 12416524441)) (node (lf 102762089264516544363790356) (lf 1157518573057687578) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135043461982617780) (lf 7305676342096147333132) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 8191210140627843104910) (lf 9371648630159615164432) (lf 7453376426261984362564) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 8043708259921224646714) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905947) (lf 909835987185123398) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 84672327663636) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2751602697) (lf 3490079) (lf 108862791794726) (lf 2751602697)) (node (lf 11068316686594672459788) (lf 6862972507520915324956) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12175328519692063703115) (lf 88520081375240) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1810649) (lf 16375513096) (lf 1810649) (lf 1810649))) (node (node (lf 927837190414786698) (lf 3359067) (lf 7305676349792728727578) (lf 927837190414786698)) (node (lf 12483739828) (lf 8043735266125826129950) (lf 12483739828) (lf 12483739828)) (node (lf 8781650092566125297862) (lf 1098966829294845966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 1126015363751493640) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 102815008792731) (lf 981891931620196380) (lf 7305793449980110340134) (lf 102815008792731)) (node (lf 12819325099) (lf 9371864819434403758126) (lf 12819325099) (lf 12819325099)) (node (lf 134705007206549) (lf 1157532867380150308) (lf 134705007206549) (lf 134705007206549)) (node (lf 139654621749462) (lf 7748542315054057996300) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 95119098552453) (lf 9371846788543219826704) (lf 9224444001326417690692) (lf 95119098552453)) (node (lf 1548473) (lf 9372080998813587701818) (lf 1548473) (lf 1548473)) (node (lf 138003676356811) (lf 1157555959674814538) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243729007) (lf 8559982885914686996500) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 13624500363) (lf 3391789) (lf 137450362978346) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 9297996768450533867548) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 108862456250376) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 1044925280483049480) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220755) (lf 3211625) (lf 8781541976481743814682) (lf 1220755)) (node (lf 16443154581) (lf 7379535391378320605224) (lf 16443154581) (lf 16443154581)) (node (lf 7583965201) (lf 1157555956050935828) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374702) (lf 8559955859918876213260) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 8043618172539944263818) (lf 927851487487967304) (lf 9224317884044176670758) (lf 8043618172539944263818)) (node (lf 8389107765) (lf 9371846808334429126708) (lf 8389107765) (lf 8389107765)) (node (lf 135804116164807) (lf 945847186716147745) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360920) (lf 93468018163726) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12215189671) (lf 7379400274593406222360) (lf 8781596046065551425610) (lf 12215189671)) (node (lf 46734412161093) (lf 9372081006510169096264) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369947) (lf 1126030759531855982) (lf 8389369947) (lf 8389369947)) (node (lf 9445881518900173848766) (lf 8781415872393642328084) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 86321394720901) (lf 3260741) (lf 115462277578826) (lf 86321394720901)) (node (lf 131403384971407) (lf 9372062967922403770396) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432077) (lf 10805673996) (lf 14027432077) (lf 14027432077)) (node (lf 7449960523) (lf 909820588183601160) (lf 7449960523) (lf 7449960523))) (node (node (lf 99516339626131) (lf 3162487) (lf 7453250307880231714852) (lf 99516339626131)) (node (lf 135802505322663) (lf 9371927866530652176424) (lf 135802505322663) (lf 135802505322663)) (node (lf 185823505596499) (lf 13288611910) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445818464106941382832) (lf 135249326424076) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 121508719730843) (lf 981902379597906006) (lf 9224263843047671382058) (lf 121508719730843)) (node (lf 4228341791) (lf 9150512902146787754038) (lf 4228341791) (lf 4228341791)) (node (lf 5973286937) (lf 1157552658992398378) (lf 5973286937) (lf 5973286937)) (node (lf 13946306041455445885018) (lf 7453250295785603809294) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 828759099802173604) (lf 7822338305145354944536) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5839069255) (lf 9372062995410194464846) (lf 5839069255) (lf 5839069255)) (node (lf 14832738461) (lf 1044912086343319560) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 8560199058696801173524) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 13221601413) (lf 3162395) (lf 93469494558756) (lf 13221601413)) (node (lf 129204361715851) (lf 8855148809891132719132) (lf 129204361715851) (lf 129204361715851)) (node (lf 128107132035271) (lf 9372081028500401651824) (lf 128107132035271) (lf 128107132035271)) (node (lf 778333) (lf 1107966880112607240) (lf 778333) (lf 778333))) (node (node (lf 43433863553039) (lf 3457359) (lf 7231862351899992031258) (lf 43433863553039)) (node (lf 16174686383) (lf 7822257243650597011486) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 738678859104550926) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517069) (lf 1107994367903711240) (lf 16980517069) (lf 16980517069))) (node (node (lf 84628054252200188107194376) (lf 3441021) (lf 8781559996377811468324) (lf 84628054252200188107194376)) (node (lf 67624059232299) (lf 9372080991117006307372) (lf 67624059232299) (lf 67624059232299)) (node (lf 134704738771155) (lf 1157540563290570778) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 7305793435686459179020) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270365) (lf 9150341744470226436112) (lf 9002902928456405270596) (lf 270365)) (node (lf 499769) (lf 8043744288718243676218) (lf 499769) (lf 499769)) (node (lf 67626072694859) (lf 1044943976006484038) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619388) (lf 107762072190996) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 130853024677926) (lf 40133852274697)) (node (lf 95119232770189) (lf 7822230220953321111580) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 81366075211784) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777873) (lf 765696601867108360) (lf 1777873) (lf 1777873))) (node (node (lf 9346855575561) (lf 3440993) (lf 9002776804577094483994) (lf 9346855575561)) (node (lf 1482805) (lf 9298140884738121613342) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125265038) (lf 10805739540) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584176538449985582) (lf 1126030756914511880) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 102814874558603) (lf 981891931754414110) (lf 9002893904764476096550) (lf 102814874558603)) (node (lf 138001528610971) (lf 9298086850338686091310) (lf 138001528610971) (lf 138001528610971)) (node (lf 9003002018649834406036) (lf 1157536165915082788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 8781596011980690964492) (lf 2039929) (lf 2039929))) (node (node (lf 98967590600869) (lf 7896161305839299887120) (lf 8781560015069509140550) (lf 98967590600869)) (node (lf 1515697) (lf 9371873840927309676616) (lf 1515697) (lf 1515697)) (node (lf 120410684874907) (lf 1157562556744679498) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186097745982) (lf 6272640663966070390804) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42333143965709) (lf 3424565) (lf 127556503011396) (lf 42333143965709)) (node (lf 61026049810471) (lf 7822338307344378200092) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249052440094493458444) (lf 141300800765960) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621361843598065704) (lf 765703198936973320) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1728659) (lf 3260783) (lf 9003056027753991962650) (lf 1728659)) (node (lf 134702859460773) (lf 9297996775047603634216) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448465) (lf 10805788698) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 9224038646573628030988) (lf 1974385) (lf 1974385))) (node (node (lf 15944730714125) (lf 1080973874818842696) (lf 9076897053841562697766) (lf 15944730714125)) (node (lf 12685107381) (lf 8043735278220454035508) (lf 12685107381) (lf 12685107381)) (node (lf 1108007568621101266) (lf 1071947981584711718) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854496202495295672) (lf 115458251046926) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57727112241189) (lf 7379409281792660979736) (lf 8781695125257353756746) (lf 57727112241189)) (node (lf 178126521434181) (lf 9372026965513663807564) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241820701) (lf 1126035157578367094) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 7305793440084505690132) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112710479126669) (lf 3293511) (lf 135253487173706) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 9150341752166807830558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 1157518572118163468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7181262891) (lf 1098971775351734280) (lf 7181262891) (lf 7181262891))) (node (node (lf 99516339658901) (lf 3309943) (lf 9002776810074652622884) (lf 99516339658901)) (node (lf 3825639449) (lf 9298275998224501112872) (lf 3825639449) (lf 3825639449)) (node (lf 8043744303020015894674) (lf 14094180434) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528305913909) (lf 7305604284502109274124) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8117414157133615939732) (lf 1144046259834699888) (lf 9002920928561263624234) (lf 8117414157133615939732)) (node (lf 4228243487) (lf 9298140897932261146678) (lf 4228243487) (lf 4228243487)) (node (lf 16711885015) (lf 1107978977626996778) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140459) (lf 9224137726864941989902) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1044936280432255142) (lf 8043735262827291246616) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 963883583378350274) (lf 9371927890719907987540) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604059) (lf 9529573384) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 8781695095570539806740) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 882795696851353733) (lf 3326235) (lf 115459727441956) (lf 882795696851353733)) (node (lf 1053944578930204810) (lf 6862945485923151052828) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262142083443769540) (lf 141300800765985) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 761937) (lf 11140382728) (lf 761937) (lf 761937))) (node (node (lf 96217938927759) (lf 3277139) (lf 9002749782979330211866) (lf 96217938927759)) (node (lf 11879653521) (lf 9150422816960100646942) (lf 11879653521) (lf 11879653521)) (node (lf 131405532717255) (lf 1157518572252381198) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554573144268) (lf 1071967769371164680) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 972878685320454292) (lf 3359103) (lf 9224443983734231646244) (lf 972878685320454292)) (node (lf 67624193450011) (lf 9371765740242601426990) (lf 67624193450011) (lf 67624193450011)) (node (lf 134704470319301) (lf 1157559254988521498) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537923154006) (lf 9076680866765797359628) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1319069) (lf 7379508356586416799760) (lf 8781560013969997512772) (lf 1319069)) (node (lf 1056825) (lf 9150566947541339553850) (lf 1056825) (lf 1056825)) (node (lf 104576584825608357357961242) (lf 1157559257941311558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599029) (lf 130851816718356) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 10403029131) (lf 3506473) (lf 107763548586026) (lf 10403029131)) (node (lf 11611234445) (lf 9371765730346996776988) (lf 11611234445) (lf 11611234445)) (node (lf 129206375243915) (lf 2105352) (lf 129206375243915) (lf 129206375243915)) (node (lf 1712289) (lf 1044919782924828680) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849055752) (lf 3539297) (lf 8560172040397571784730) (lf 82209907429036952849055752)) (node (lf 12416622757) (lf 9372080983420424912926) (lf 12416622757) (lf 12416622757)) (node (lf 5436465225) (lf 1157518572655034388) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735759) (lf 7748272099076415275020) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120407194820755) (lf 900827139535339566) (lf 8781541983078813581350) (lf 120407194820755)) (node (lf 138001260044443) (lf 9371927869829187059758) (lf 138001260044443) (lf 138001260044443)) (node (lf 1761367) (lf 1157559255659610148) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 9076870017950147264524) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1368103) (lf 9371927853336512643088) (lf 8560235114981610897478) (lf 1368103)) (node (lf 2105521) (lf 9298122893429356281928) (lf 2105521) (lf 2105521)) (node (lf 8191345281055680184474) (lf 1157560358258262098) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578824415) (lf 8781397857995132813332) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1207006484530069517) (lf 3408193) (lf 137452107808836) (lf 1207006484530069517)) (node (lf 97318524510375) (lf 8043735265026314502172) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 141303216979976) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 945847186716147720) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46732801155093) (lf 3441009) (lf 9224480007033692536858) (lf 46732801155093)) (node (lf 65424767508519) (lf 9371846801737359360040) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 11141390374) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 93467883945996) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51129237069837) (lf 963882483530252364) (lf 9002893906963499352106) (lf 51129237069837)) (node (lf 12685058221) (lf 9372062981116543303732) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 1157562554328760358) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 135249460641806) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 89464347826477860678565896) (lf 7379481339386699038744) (lf 9224480053213180903534) (lf 89464347826477860678565896)) (node (lf 117111478853765) (lf 9150548944137946316878) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853205) (lf 9395339272) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 7453376399873705295892) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112711552835717) (lf 3539273) (lf 134154512400466) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 6862972508620426952734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232104534087) (lf 1157552656979132428) (lf 52232104534087) (lf 52232104534087)) (node (lf 1925291) (lf 909834881834975240) (lf 1925291) (lf 1925291))) (node (node (lf 99516339626117) (lf 3449251) (lf 7748515306650433257508) (lf 99516339626117)) (node (lf 8120639513) (lf 8855220876281263800364) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 15973228654) (lf 1744981) (lf 1744981)) (node (lf 1675405039931916340) (lf 7748371178268217606156) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 34636696870927) (lf 7822104113566684741648) (lf 8781596028473365381162) (lf 34636696870927)) (node (lf 12819325103) (lf 9372080996614564446262) (lf 12819325103) (lf 12819325103)) (node (lf 14564368537) (lf 1157533969039278148) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 9224281842053018107918) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 58827026571307) (lf 9372080980121890029592) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646665) (lf 9298140915524447191126) (lf 1646665) (lf 1646665)) (node (lf 6375989279) (lf 945833992576417800) (lf 6375989279) (lf 6375989279)) (node (lf 3440913) (lf 91269800181786) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1597573) (lf 3277077) (lf 115459056353306) (lf 1597573)) (node (lf 102816082665643) (lf 6862900449926877265948) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 9298239996915272777818) (lf 57729259970569) (lf 57729259970569)) (node (lf 14967070879) (lf 765693303332175880) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046286980976582794) (lf 3293515) (lf 137454523727976) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 8043591150937750011934) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 1125988426924900364) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250155) (lf 1107993268392067080) (lf 16846250155) (lf 16846250155))) (node (node (lf 7822122132367603810436) (lf 3244411) (lf 9224254832549881741348) (lf 7822122132367603810436)) (node (lf 12416622761) (lf 9371846803936382615596) (lf 12416622761) (lf 12416622761)) (node (lf 46734814781461) (lf 16778535034) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664330421) (lf 8560036924712169029644) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613844549646) (lf 7379400270195359711248) (lf 9076870034442821681194) (lf 10551960982613844549646)) (node (lf 17114325175) (lf 9371846811632964010042) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 1157560357318737988) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 8781695092272004923406) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 581647) (lf 3522845) (lf 137449960325156) (lf 581647)) (node (lf 24741897609229) (lf 8043555121041219354652) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874766045380) (lf 141303753916449) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1827025) (lf 14093533192) (lf 1827025) (lf 1827025))) (node (node (lf 113811198828687) (lf 3473749) (lf 7748380193164053757978) (lf 113811198828687)) (node (lf 12550840467) (lf 8043708244528061857822) (lf 12550840467) (lf 12550840467)) (node (lf 131406606491847) (lf 1157552657113350158) (lf 131406606491847) (lf 131406606491847)) (node (lf 1957999) (lf 1071972167417741320) (lf 1957999) (lf 1957999))) (node (node (lf 50031738740763) (lf 878288799225069596) (lf 8560054953404329705510) (lf 50031738740763)) (node (lf 16845873339) (lf 8855337970971087274030) (lf 16845873339) (lf 16845873339)) (node (lf 134704738771093) (lf 747687708901818404) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204444672183) (lf 9002902897670079692812) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 160532187643941) (lf 7600959357463881646096) (lf 9002956971651933814852) (lf 160532187643941)) (node (lf 1564849) (lf 9372026955618059157562) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 1044946175029739594) (lf 122610245066955) (lf 122610245066955)) (node (lf 16980549821) (lf 6272586620770541846548) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13624270987) (lf 3260715) (lf 130853293113386) (lf 13624270987)) (node (lf 12684992677) (lf 8043618171436002656284) (lf 12684992677) (lf 12684992677)) (node (lf 8634058123378647646346) (lf 93469293232136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1908841) (lf 882795691481792520) (lf 1908841) (lf 1908841))) (node (node (lf 936845490254913678) (lf 3309923) (lf 7453376403172240179226) (lf 936845490254913678)) (node (lf 16443220149) (lf 9150368779262130241576) (lf 16443220149) (lf 16443220149)) (node (lf 5436448785) (lf 1157536164841340948) (lf 5436448785) (lf 5436448785)) (node (lf 131407411798191) (lf 6272559594774731063308) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 6862900449933387776138) (lf 1144021519950659638) (lf 9224281855247157641254) (lf 6862900449933387776138)) (node (lf 8389107771) (lf 9372080992216517935150) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415315) (lf 1157532867514368038) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 84671925010446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100617059377319) (lf 6198808653873847435288) (lf 9003056051943247773766) (lf 100617059377319)) (node (lf 1663171) (lf 9372026963314640552008) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 1157562558757945448) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106302) (lf 7453250299084138692628) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 95118293049483) (lf 3547567) (lf 134153707094086) (lf 95118293049483)) (node (lf 96218744414351) (lf 9298140883638609985564) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849485) (lf 141304022384648) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117024664621220008) (lf 1125991174495322120) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 86321931657363) (lf 3178869) (lf 9076545771971115532324) (lf 86321931657363)) (node (lf 12819292327) (lf 9371873823335123632168) (lf 12819292327) (lf 12819292327)) (node (lf 1522266157846528083) (lf 17248583748) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16175145169) (lf 127552744914956) (lf 16175145169) (lf 16175145169))) (node (node (lf 86322065875085) (lf 1135020368882270286) (lf 8781541985277836836906) (lf 86322065875085)) (node (lf 16980091037) (lf 9371846809433940754486) (lf 16980091037) (lf 16980091037)) (node (lf 8120901717) (lf 1157536166317735978) (lf 8120901717) (lf 8120901717)) (node (lf 69827243630651) (lf 7231871352502177021966) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 128105521160359) (lf 8043618169236979400728) (lf 128105521160359) (lf 128105521160359)) (node (lf 954875284410613892) (lf 9150666037728258162766) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16980353237) (lf 891789696731021320) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 9076689878363098628116) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 106662426919044) (lf 3424537) (lf 135250265948186) (lf 106662426919044)) (node (lf 129204227498123) (lf 7822131141761518780444) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455614661) (lf 9372081016405773746266) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587343) (lf 945837291111350280) (lf 17114587343) (lf 17114587343))) (node (node (lf 2080514063) (lf 3490125) (lf 135256305746036) (lf 2080514063)) (node (lf 11879702701) (lf 7379535385880762466334) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 10805690382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980467917) (lf 1044943972181000200) (lf 16980467917) (lf 16980467917))) (node (node (lf 7822230220957885309060) (lf 3375485) (lf 9076689887159191650340) (lf 7822230220957885309060)) (node (lf 16711622825) (lf 9371927868729675431980) (lf 16711622825) (lf 16711622825)) (node (lf 102762974726248130400632852) (lf 1157532866709061658) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136355885252788) (lf 7748398199865981878284) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 999903581619609742) (lf 6862900443329807499280) (lf 7748524331441874059332) (lf 999903581619609742)) (node (lf 516157) (lf 9298086856935755857978) (lf 516157) (lf 516157)) (node (lf 67626341195851) (lf 909835985037639750) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732084829) (lf 90169885884436) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 2751668233) (lf 3178789) (lf 111061815083046) (lf 2751668233)) (node (lf 97318390292645) (lf 8043564128240474112028) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246156383649867) (lf 76974471086088) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1810641) (lf 16509747208) (lf 1810641) (lf 1810641))) (node (node (lf 927837191354318991) (lf 3318163) (lf 7748398207562563272730) (lf 927837191354318991)) (node (lf 12215287954) (lf 8043744273325080887326) (lf 12215287954) (lf 12215287954)) (node (lf 8191291231262545068174) (lf 1157559254183215118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438094895) (lf 1071984262045827080) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120407194837147) (lf 878304192522305566) (lf 7453367402570055188518) (lf 120407194837147)) (node (lf 12819325083) (lf 8043708253324154880046) (lf 12819325083) (lf 12819325083)) (node (lf 134704470204565) (lf 891802896977936420) (lf 134704470204565) (lf 134704470204565)) (node (lf 139654621749430) (lf 8781559983183671934988) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 99517145063557) (lf 7822338300747308433424) (lf 9224471022924181962820) (lf 99517145063557)) (node (lf 1548465) (lf 9371864833728054919240) (lf 1548465) (lf 1548465)) (node (lf 122610245001371) (lf 1157559258209747018) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826975227999) (lf 9224065672569438814228) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 7453250302387237781643) (lf 3457325) (lf 108864805060676) (lf 7453250302387237781643)) (node (lf 1433647) (lf 9371783744745506291740) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 141300532297736) (lf 51132458688581) (lf 51132458688581)) (node (lf 66527500509225) (lf 1071946878649925640) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161191059) (lf 3309929) (lf 9224263834251578359834) (lf 14161191059)) (node (lf 101716973625493) (lf 8043618178033072422952) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448525) (lf 1157559254585868308) (lf 14027448525) (lf 14027448525)) (node (lf 1080995317913600174) (lf 8781316788803793485836) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 8043618171440365453450) (lf 954873085252239432) (lf 8781695105466144456742) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 7822338320538517733428) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068487) (lf 945847189870624806) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360888) (lf 107761669537806) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12215238823) (lf 8043483061248158040088) (lf 9002956974950468698186) (lf 12215238823)) (node (lf 1459212463857270853) (lf 9371873843126332932172) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241869853) (lf 1157562559160598638) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 9002776801278559600660) (lf 2105473) (lf 2105473)))) (node (node (node (lf 95117487743109) (lf 3293509) (lf 127556905664586) (lf 95117487743109)) (node (lf 105015105872015) (lf 9372080982320913285148) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738501) (lf 17248124940) (lf 14832738501) (lf 14832738501)) (node (lf 7449960491) (lf 945849385739436040) (lf 7449960491) (lf 7449960491))) (node (node (lf 117108525670547) (lf 3211639) (lf 7748398213060121411620) (lf 117108525670547)) (node (lf 1107989974287311014) (lf 9150666016837537234984) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410953392339) (lf 17248600134) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 137448349712396) (lf 2007157) (lf 2007157))) (node (node (lf 103914386137229) (lf 1135024766928781398) (lf 7748542331546732412970) (lf 103914386137229)) (node (lf 8523341883) (lf 9371873831031705026614) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 1071950180607967274) (lf 8120901657) (lf 8120901657)) (node (lf 13946306041455445884986) (lf 7748398200965493506062) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 8560118009301034123428) (lf 9371864807339775852568) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839118407) (lf 9372081009808703979598) (lf 5839118407) (lf 5839118407)) (node (lf 16980353181) (lf 1071933684510195720) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 8781559987581718446100) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 11074183301) (lf 3244315) (lf 107763145932836) (lf 11074183301)) (node (lf 837765199746654346) (lf 9150296715071022415900) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128107668906183) (lf 9372081032898448162936) (lf 128107668906183) (lf 128107668906183)) (node (lf 778329) (lf 1125981278890524680) (lf 778329) (lf 778329))) (node (node (lf 3154370575) (lf 3162451) (lf 7453223280784909303834) (lf 3154370575)) (node (lf 11879686313) (lf 7896044219945569435678) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967751) (lf 747686058359308302) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517037) (lf 1126008766681628680) (lf 16980517037) (lf 16980517037))) (node (node (lf 101165808427156) (lf 3473789) (lf 9224281854147646013476) (lf 101165808427156)) (node (lf 67624059232283) (lf 9371756733043346669614) (lf 67624059232283) (lf 67624059232283)) (node (lf 121510330785989) (lf 1157552657918656538) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 7453367388276404027404) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270361) (lf 9371702673355143708688) (lf 9076689904751377694788) (lf 270361)) (node (lf 499761) (lf 9298122885732774887482) (lf 499761) (lf 499761)) (node (lf 50033349713947) (lf 1157552660871446598) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658288700) (lf 108861583835156) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40134926016521) (lf 3326245) (lf 134151559610406) (lf 40134926016521)) (node (lf 11611234469) (lf 8043591149838238384156) (lf 11611234469) (lf 11611234469)) (node (lf 113813212455051) (lf 81372517662728) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105561) (lf 882790193923571720) (lf 2105561) (lf 2105561))) (node (node (lf 44531361882121) (lf 3473761) (lf 9224137733462011756570) (lf 44531361882121)) (node (lf 64324987297813) (lf 9371927861033094037534) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092016033906830) (lf 9933168660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 1126034055449444360) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120407060603019) (lf 963877533915988008) (lf 9076680881059448520742) (lf 120407060603019)) (node (lf 12550758555) (lf 9371873826633658515502) (lf 12550758555) (lf 12550758555)) (node (lf 9002984002601856041108) (lf 1157552658589745188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528440393833) (lf 9002956940865608237068) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 94569275629700) (lf 8043735258429244735504) (lf 9002920943954426413126) (lf 94569275629700)) (node (lf 1515681) (lf 9150539933640156676168) (lf 1515681) (lf 1515681)) (node (lf 138003407855771) (lf 1157552661676752978) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578889967) (lf 7231871355800711905300) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 42334217707533) (lf 3359031) (lf 130855037943876) (lf 42334217707533)) (node (lf 61027123585067) (lf 8043699236229295472668) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249052440094493409292) (lf 141301337702408) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803273) (lf 882796790993436680) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1220629) (lf 3285391) (lf 9224416956638909235226) (lf 1220629)) (node (lf 134702322458773) (lf 9371783751342576058408) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 17248239642) (lf 14027432137) (lf 14027432137)) (node (lf 62129856913489) (lf 84671790792716) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 33537051025429) (lf 1117002671837872200) (lf 7305793452179133595690) (lf 33537051025429)) (node (lf 12685107373) (lf 9371909858729212428340) (lf 12685107373) (lf 12685107373)) (node (lf 1108004270019068102) (lf 1157555957258895398) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056315) (lf 127552879132686) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241161) (lf 8043492068447412797464) (lf 9076870052035007725642) (lf 57727112241161)) (node (lf 178126521466949) (lf 9372062994310682837068) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369933) (lf 1157562559697469558) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 7748515297854340235284) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112711552868493) (lf 3424585) (lf 137452510462026) (lf 112711552868493)) (node (lf 8781442908838841073806) (lf 6862963501421172195358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 1157533965281181708) (lf 1695823) (lf 1695823)) (node (lf 1958123) (lf 1107978974740693000) (lf 1958123) (lf 1958123))) (node (node (lf 117108525703317) (lf 3375481) (lf 9224137738959569895460) (lf 117108525703317)) (node (lf 8120639541) (lf 9372062974519473537064) (lf 8120639541) (lf 8120639541)) (node (lf 963886882651390098) (lf 17248698450) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 68727329169461) (lf 8781343810401557757964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8117414157133615939724) (lf 1144050657881211000) (lf 9076707904856236048426) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 9371927874227233570870) (lf 8523341871) (lf 8523341871)) (node (lf 14564384921) (lf 1157560355573907498) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140411) (lf 7748515294555805351950) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1044936280432255140) (lf 9371900836136794882072) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 113263121064130) (lf 9372026969911710318676) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087583) (lf 693632409685573640) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 9224416953340374351892) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 122889) (lf 3375389) (lf 127554355527716) (lf 122889)) (node (lf 1053944579064422538) (lf 8043537106642709839900) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 972891882211819716) (lf 141302814277665) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 729169) (lf 11408850952) (lf 729169) (lf 729169))) (node (node (lf 113810124972175) (lf 3293523) (lf 9224110711864247484442) (lf 113810124972175)) (node (lf 16174686377) (lf 9297996769550045495326) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 891801246435426318) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554573144236) (lf 1098989367538040840) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 1269787) (lf 3383707) (lf 9224480012531250675748) (lf 1269787)) (node (lf 67623924883483) (lf 7600896323561772761134) (lf 67623924883483) (lf 67623924883483)) (node (lf 117112149942421) (lf 1157560354500165658) (lf 117112149942421) (lf 117112149942421)) (node (lf 1684415537923153974) (lf 9224254819355742208012) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1319065) (lf 7822230214356251344912) (lf 9076707919149887209540) (lf 1319065)) (node (lf 401441) (lf 9298140900131284402234) (lf 401441) (lf 401441)) (node (lf 121510733439179) (lf 1157560357452955718) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245789) (lf 134150351650836) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11476770955) (lf 3522857) (lf 108863060230186) (lf 11476770955)) (node (lf 97318390243469) (lf 7379535384781250838556) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 141297579147272) (lf 129207314800843) (lf 129207314800843)) (node (lf 9445732885817342951584) (lf 1071941381091704840) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 97316511015053) (lf 3162467) (lf 8781532969282489057306) (lf 97316511015053)) (node (lf 12416622741) (lf 6715398561528040243240) (lf 12416622741) (lf 12416622741)) (node (lf 7583965263) (lf 882786895388745748) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735727) (lf 8559928838321111941132) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120407194820747) (lf 954870335063883822) (lf 9224263840848648126502) (lf 120407194820747)) (node (lf 9224227824150619963546) (lf 9150666020136072118318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 65426781003847) (lf 1125990077601628196) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 9224470992137856385036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 30239724216359) (lf 9372026932528314974224) (lf 8781596043866528170054) (lf 30239724216359)) (node (lf 2105505) (lf 9371909869724328706120) (lf 2105505) (lf 2105505)) (node (lf 9224371956933029675162) (lf 1157562557281550418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578824383) (lf 9002758786880050085908) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1207006484530167821) (lf 3440961) (lf 111063962566726) (lf 1207006484530167821)) (node (lf 97318524510351) (lf 9371900838335818137628) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793849541) (lf 134151224066056) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355549880520) (lf 1044926379994693640) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 46732801187861) (lf 3457393) (lf 6272640672762163413028) (lf 46732801187861)) (node (lf 65425170161703) (lf 7822338313941447966760) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027399313) (lf 17248337958) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161131920359472) (lf 107761535320076) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 85835946946058649289785356) (lf 1144026468625399884) (lf 9224254835848416624682) (lf 85835946946058649289785356)) (node (lf 12685058205) (lf 9372080995515052818484) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 1157532867782803498) (lf 5973401673) (lf 5973401673)) (node (lf 68727732002907) (lf 137448483930126) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 97318121824421) (lf 7379508360984463310872) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747289221) (lf 9298122896727891165262) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853197) (lf 693631310173929480) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 7748524305053594992660) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112711552966797) (lf 3162443) (lf 135254024044626) (lf 112711552966797)) (node (lf 3288719405) (lf 7600842271570151194654) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556295) (lf 1157555955514064908) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846282987) (lf 945863679390810120) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525670533) (lf 3473785) (lf 8560172045895129923620) (lf 117108525670533)) (node (lf 12416639157) (lf 9371729710346070769708) (lf 12416639157) (lf 12416639157)) (node (lf 64327403610195) (lf 17248927854) (lf 64327403610195) (lf 64327403610195)) (node (lf 1675407238955171892) (lf 6272640659568023879692) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 52228882915343) (lf 9371630615761105649680) (lf 9002956957358282653738) (lf 52228882915343)) (node (lf 12819325087) (lf 8043681238323460374586) (lf 12819325087) (lf 12819325087)) (node (lf 16711885001) (lf 1157536168062566468) (lf 16711885001) (lf 16711885001)) (node (lf 138004481663163) (lf 8560235084195285319694) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10994736881380318609451) (lf 6198817663272125448220) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 57729259987013) (lf 9371927891819419615318) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523603999) (lf 1071934784021839880) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 93468823470106) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1204363) (lf 3293461) (lf 127553684439066) (lf 1204363)) (node (lf 96218878664843) (lf 7379409283991684235292) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527527676485877828) (lf 9372026973210245202010) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14967038159) (lf 882786895388639240) (lf 14967038159) (lf 14967038159))) (node (node (lf 7527046286980775231620) (lf 3342667) (lf 134156391448686) (lf 7527046286980775231620)) (node (lf 3288670225) (lf 9371756724247253647390) (lf 3288670225) (lf 3288670225)) (node (lf 61028197523471) (lf 1157562552583929868) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 1126007667169984520) (lf 15772246187) (lf 15772246187))) (node (node (lf 7822230220957885309074) (lf 3277179) (lf 7453376408669798318116) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 7822338316140471222316) (lf 12416622745) (lf 12416622745)) (node (lf 64327135158293) (lf 17249026170) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105300) (lf 8781397853597086302220) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 122606218076303) (lf 7822122127965194256400) (lf 9224443987032766529578) (lf 122606218076303)) (node (lf 12819226783) (lf 8043699252721969889338) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978131) (lf 1157562556342026308) (lf 67626206978131) (lf 67626206978131)) (node (lf 1135045110511911098) (lf 9224443971639603740686) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 581671) (lf 3359007) (lf 93469628776486) (lf 581671)) (node (lf 11068316686594672508964) (lf 9297933718055750565916) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1663051) (lf 137449759055994) (lf 1663051) (lf 1663051)) (node (lf 2105567) (lf 15570108424) (lf 2105567) (lf 2105567))) (node (node (lf 783713206245908618) (lf 3539285) (lf 9224119719063502241818) (lf 783713206245908618)) (node (lf 12550856851) (lf 8855364983772758523934) (lf 12550856851) (lf 12550856851)) (node (lf 122609439662223) (lf 1071945231530573838) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574799) (lf 1098993765584617480) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1270064576834273307) (lf 878304192388087836) (lf 8781415882289246978086) (lf 1270064576834273307)) (node (lf 138001394393259) (lf 9150485876150976970798) (lf 138001394393259) (lf 138001394393259)) (node (lf 134705007206597) (lf 765702107411333156) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 9076689873965052117004) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 160532187676709) (lf 7822320286348798918672) (lf 9076743947946906239044) (lf 160532187676709)) (node (lf 1564833) (lf 9298276008120105762874) (lf 1564833) (lf 1564833)) (node (lf 138003676356819) (lf 1157552661139882058) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345000124) (lf 7231817312605183361044) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11476885643) (lf 3309867) (lf 134151828045866) (lf 11476885643)) (node (lf 11611185293) (lf 8855274910680699322396) (lf 11611185293) (lf 11611185293)) (node (lf 8634058124478159274122) (lf 141298653020168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642313) (lf 891802890870751240) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 936845490254913676) (lf 3342691) (lf 7748524308352129875994) (lf 936845490254913676)) (node (lf 12148056213) (lf 9371729708147047514152) (lf 12148056213) (lf 12148056213)) (node (lf 7583965257) (lf 1157540562887917588) (lf 7583965257) (lf 7583965257)) (node (lf 140203773255855) (lf 7453151215494289850380) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8043492070650799079562) (lf 954870335869190202) (lf 8781596026274342125606) (lf 8043492070650799079562)) (node (lf 4094074925) (lf 9371765743541136310324) (lf 4094074925) (lf 4094074925)) (node (lf 135804250415303) (lf 1157533967026012198) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 90169483231246) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100067236446375) (lf 6641530511643681980440) (lf 9224444002425929318470) (lf 100067236446375)) (node (lf 1728707) (lf 9298276015816687157320) (lf 1728707) (lf 1728707)) (node (lf 6241869909) (lf 1157559260625666158) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 7748398204264028389396) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112710479093899) (lf 3178821) (lf 135253218738246) (lf 112710479093899)) (node (lf 131403384971431) (lf 9371927859933582409756) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980237) (lf 725160913262510092) (lf 13758980237) (lf 13758980237)) (node (lf 1925227) (lf 882798990016725000) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190675) (lf 3277173) (lf 7231889378995314442276) (lf 99516071190675)) (node (lf 16577454263) (lf 7896161319033439420456) (lf 16577454263) (lf 16577454263)) (node (lf 185823237144659) (lf 13288128545) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175145137) (lf 130851279847436) (lf 16175145137) (lf 16175145137))) (node (node (lf 103914386186389) (lf 963886881576763476) (lf 9002902914162754109482) (lf 103914386186389)) (node (lf 4228341815) (lf 9371864823832450269238) (lf 4228341815) (lf 4228341815)) (node (lf 5973385241) (lf 1157540564364312618) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 7305658328797149446158) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 128104984289445) (lf 7822320290746845429784) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (node (lf 14832803997) (lf 909804095508938760) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 9224263830953043476500) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 10000375941) (lf 3490073) (lf 137449289236506) (lf 10000375941)) (node (lf 102816082649227) (lf 7895918118056491204636) (lf 102816082649227) (lf 102816082649227)) (node (lf 119310502125765) (lf 9298276037806919712880) (lf 119310502125765) (lf 119310502125765)) (node (lf 14966972575) (lf 1044916484389896200) (lf 14966972575) (lf 14966972575))) (node (node (lf 25840603766799) (lf 3539277) (lf 137455329034356) (lf 25840603766799)) (node (lf 11879702697) (lf 7527109338470707314718) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 17248141326) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980467885) (lf 1071965570347876360) (lf 16980467885) (lf 16980467885))) (node (node (lf 10330573028833030774804) (lf 3391869) (lf 9224263839749136498724) (lf 10330573028833030774804)) (node (lf 16711622809) (lf 9372026947921477763116) (lf 16711622809) (lf 16711622809)) (node (lf 102762974726248130400518164) (lf 1157533966220705818) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138554908508340) (lf 8560054939110678544396) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1318945) (lf 8043492064049366286352) (lf 8560181070686570725444) (lf 1318945)) (node (lf 516153) (lf 9371873833230728282170) (lf 516153) (lf 516153)) (node (lf 52232909840411) (lf 1157536168196784198) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732084797) (lf 91269397528596) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4899151881) (lf 3227941) (lf 115459861659686) (lf 4899151881)) (node (lf 11879686315) (lf 9371729701549977747484) (lf 11879686315) (lf 11879686315)) (node (lf 1486246157188956235) (lf 141296639508488) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 2105565) (lf 16778215432) (lf 2105565) (lf 2105565))) (node (node (lf 927837191354310794) (lf 3375457) (lf 8560054946807259938842) (lf 927837191354310794)) (node (lf 12483723410) (lf 8855419026968287068190) (lf 12483723410) (lf 12483723410)) (node (lf 8781587041621250719886) (lf 1107974028549603342) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13503584177088541573166) (lf 1108013059601661960) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 102814874558611) (lf 900827138461597726) (lf 7748515307749944885286) (lf 102814874558611)) (node (lf 16845889723) (lf 8855364992568851546158) (lf 16845889723) (lf 16845889723)) (node (lf 9003002018649834406084) (lf 1157533966891794468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136356019486902) (lf 9076707888363561631756) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 99517413499013) (lf 9371864802941729341456) (lf 9224480030123436720196) (lf 99517413499013)) (node (lf 1548449) (lf 8855365006862502707272) (lf 1548449) (lf 1548449)) (node (lf 138003676356763) (lf 1107996569813041226) (lf 138003676356763) (lf 138003676356763)) (node (lf 69826975227967) (lf 6272631656766815633428) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1155085) (lf 3506477) (lf 111063828348996) (lf 1155085)) (node (lf 61026184060971) (lf 8043681221830785957916) (lf 61026184060971) (lf 61026184060971)) (node (lf 42336231399437) (lf 111061479538696) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068098120) (lf 1098968476816801800) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1269907) (lf 3211631) (lf 8560235090792355086362) (lf 1269907)) (node (lf 134702591025317) (lf 8855274917277769089064) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448521) (lf 1157560354097512468) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788145326) (lf 9002677717688710758412) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 8043618172539877081226) (lf 963880284506996808) (lf 9076843010646034153510) (lf 8043618172539877081226)) (node (lf 8389107757) (lf 9371864822732938641460) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 1157540564095877158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 108861181181966) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1384489) (lf 9371648634557661675544) (lf 9076743951245441122378) (lf 1384489)) (node (lf 1459212463857270853) (lf 9371900864724097204300) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820749) (lf 1157560360539963508) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 9076563777573532024852) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112709673787525) (lf 3342661) (lf 130855440597066) (lf 112709673787525)) (node (lf 131403384938639) (lf 6862945487022662680606) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758931085) (lf 1157509776025010188) (lf 13758931085) (lf 13758931085)) (node (lf 8255266891) (lf 1044928579017981960) (lf 8255266891) (lf 8255266891))) (node (node (lf 117110136283283) (lf 3252619) (lf 8560054952304818077732) (lf 117110136283283)) (node (lf 3825655833) (lf 9298239969427482083368) (lf 3825655833) (lf 3825655833)) (node (lf 118211795902611) (lf 13557309514) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867093) (lf 6125012663782550487052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121508719730837) (lf 1144031966183538774) (lf 8560199070791429079082) (lf 121508719730837)) (node (lf 4228309023) (lf 9371900852629469298742) (lf 4228309023) (lf 4228309023)) (node (lf 14564384981) (lf 1157555957527330858) (lf 14564384981) (lf 14564384981)) (node (lf 13946297033705294348346) (lf 8781415869095107444750) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1044931881915957412) (lf 9371873814539030609944) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1468220762757857351) (lf 9371909876321398472788) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087639) (lf 1098955282677071880) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 9002920916466635718676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13221666949) (lf 3277083) (lf 108862657576996) (lf 13221666949)) (node (lf 1053944579064430763) (lf 9297870667660967264284) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128107132035269) (lf 88520082333708) (lf 128107132035269) (lf 128107132035269)) (node (lf 778321) (lf 10334978056) (lf 778321) (lf 778321))) (node (node (lf 43433863667727) (lf 3195219) (lf 7748371185964799000602) (lf 43433863667727)) (node (lf 11879686289) (lf 8043618172535514284062) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 1157516373229092878) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174915757) (lf 945866977925742600) (lf 16174915757) (lf 16174915757))) (node (node (lf 972878685320454292) (lf 3506557) (lf 8781596025174830497828) (lf 972878685320454292)) (node (lf 34638576050203) (lf 7896026214343152943150) (lf 34638576050203) (lf 34638576050203)) (node (lf 134705007206611) (lf 1071945232335880218) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 7748515293456293724172) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270353) (lf 9371720687753653223440) (lf 9224263857341322543172) (lf 270353)) (node (lf 499745) (lf 9371909862027747311674) (lf 499745) (lf 499745)) (node (lf 67626072694811) (lf 1071965573770756166) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227422780) (lf 111060607123476) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 135251071254566) (lf 40134926082057)) (node (lf 103915460059277) (lf 6863008536317934354460) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314784459) (lf 141297176444936) (lf 129207314784459) (lf 129207314784459)) (node (lf 1777825) (lf 891797393312530440) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849072140) (lf 3490145) (lf 7453367395972985421850) (lf 82209907429036952849072140)) (node (lf 11363716799950966136852) (lf 9372026940224896368670) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1712209) (lf 17248190484) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 78074720927756) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120409073885339) (lf 1135014319756378152) (lf 9224254833649393369126) (lf 120409073885339)) (node (lf 16845856939) (lf 9150548926545760272430) (lf 16845856939) (lf 16845856939)) (node (lf 9003002017000365523092) (lf 1071946882073083940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440393817) (lf 9076743917160580661260) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 98967322140804) (lf 9371900831738748370960) (lf 9076707920249398837318) (lf 98967322140804)) (node (lf 2105529) (lf 9371900862525073948744) (lf 2105529) (lf 2105529)) (node (lf 138003407790235) (lf 1157555960211685458) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578889951) (lf 7305658332095684329492) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 42334217805837) (lf 3506491) (lf 134153572876356) (lf 42334217805837)) (node (lf 61026049810447) (lf 9371864809538799108124) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082885) (lf 141302814277640) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803241) (lf 891803990382395400) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 29139004497941) (lf 3309935) (lf 9003083049351756234778) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 7600959370658021179432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948557) (lf 11007172644) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913457) (lf 90169349013516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 51129237069845) (lf 1135017070347386952) (lf 7453367404769078444074) (lf 51129237069845)) (node (lf 12685107357) (lf 9371927873127721943092) (lf 12685107357) (lf 12685107357)) (node (lf 1108007568621101254) (lf 1157559255793827878) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827377979499) (lf 130851414065166) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 57727112224777) (lf 7379454317788934766616) (lf 9224444004624952574026) (lf 57727112224777)) (node (lf 117111747322053) (lf 9372081008709192351820) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 639588113840177160) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 9002893894868871446548) (lf 2105599) (lf 2105599)))) (node (node (node (lf 95118293049477) (lf 3457353) (lf 127557442535506) (lf 95118293049477)) (node (lf 8781505959783715651726) (lf 8043555122140730982430) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523139655) (lf 1157536164304470028) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056427) (lf 1125993373518610440) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190661) (lf 3408249) (lf 7305793448880598712356) (lf 99516071190661)) (node (lf 3825541145) (lf 9372080988917983051816) (lf 3825541145) (lf 3825541145)) (node (lf 981901281160872082) (lf 15570575464) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1675407239156768852) (lf 9002704739286475030540) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 8117414157133615890572) (lf 1144052856904466556) (lf 9224281857446180896810) (lf 8117414157133615890572)) (node (lf 8523341855) (lf 9372026953419035902006) (lf 8523341855) (lf 8523341855)) (node (lf 14564368585) (lf 1125993376136511530) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 8781559984283183562766) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1400875) (lf 9372026936926361485336) (lf 1400875) (lf 1400875)) (node (lf 117661167575234) (lf 9372062998708729348180) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376054863) (lf 747675606019325960) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 9224470996535902896148) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 319497) (lf 3391773) (lf 130852890460196) (lf 319497)) (node (lf 1417261) (lf 9371702679952213475356) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 141303216980001) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 106390194915959185433296928) (lf 13153894408) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113811198713999) (lf 3342675) (lf 6272640667264605274138) (lf 113811198713999)) (node (lf 16174686353) (lf 9371783745845017919518) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491851) (lf 1157533965415399438) (lf 131406606491851) (lf 131406606491851)) (node (lf 131957100478636) (lf 1107996566926999560) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 32437673631771) (lf 3539327) (lf 7231889380094826070054) (lf 32437673631771)) (node (lf 11585104751533025091610) (lf 8043618181331607306286) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 134704470319253) (lf 1125984577425514522) (lf 134704470319253) (lf 134704470319253)) (node (lf 1684412239320891446) (lf 7748524300655548481548) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1319057) (lf 9371756716550672252944) (lf 9224281871739832057924) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 9371927876426256826426) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139091) (lf 1157562556476244038) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599005) (lf 135249863294996) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13624254603) (lf 3162411) (lf 111062083518506) (lf 13624254603)) (node (lf 11879686309) (lf 7527109337371195686940) (lf 11879686309) (lf 11879686309)) (node (lf 8634058124478226456770) (lf 90170758299656) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2900074) (lf 1098962979258581000) (lf 2900074) (lf 2900074))) (node (node (lf 114908697059469) (lf 3195235) (lf 9002893898167406329882) (lf 114908697059469)) (node (lf 16443187381) (lf 7379481348182792060968) (lf 16443187381) (lf 16443187381)) (node (lf 5436465169) (lf 882786899482673172) (lf 5436465169) (lf 5436465169)) (node (lf 132507191861423) (lf 9224011624975863758860) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 120409073901723) (lf 963877534318641198) (lf 7748542329347709157414) (lf 120409073901723)) (node (lf 1548349) (lf 9298239972726016966702) (lf 1548349) (lf 1548349)) (node (lf 12617996333166656897094) (lf 1157562554194542628) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 113643749955258445145505848) (lf 81373390077966) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3154452519) (lf 9372062961325334003728) (lf 9002956972751445442630) (lf 3154452519)) (node (lf 9445588753034933305504) (lf 9150566955237920948296) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956933029609626) (lf 1157555961688080488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578693311) (lf 9076545763175022510100) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 86321394720907) (lf 3473729) (lf 115462009143366) (lf 86321394720907)) (node (lf 97318524477583) (lf 9371909845535072895004) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980293) (lf 141303619682312) (lf 13758980293) (lf 13758980293)) (node (lf 136355549880488) (lf 1071947978161569800) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1243039678521868309) (lf 3482023) (lf 7231871364596804927524) (lf 1243039678521868309)) (node (lf 1396149973103861798) (lf 9371864816135868874792) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 16174948497) (lf 11409825834) (lf 16174948497) (lf 16174948497)) (node (lf 16175194345) (lf 108861046964236) (lf 16175194345) (lf 16175194345))) (node (node (lf 85837127663781805736280084) (lf 954876383787122766) (lf 7453376411968333201450) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 8043618185729653817398) (lf 16980091061) (lf 16980091061)) (node (lf 8120901719) (lf 891806195512819754) (lf 8120901719) (lf 8120901719)) (node (lf 68727732002875) (lf 7748326143371455447054) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 101716168335525) (lf 7822230218754297856024) (lf 101716168335525) (lf 101716168335525)) (node (lf 954875284611965122) (lf 9371909873022863589454) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16980353243) (lf 747674506507681800) (lf 16980353243) (lf 16980353243)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 6346382602072256233604) (lf 3195211) (lf 137453047332946) (lf 6346382602072256233604)) (node (lf 3288719377) (lf 8043564129339985739806) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 1098966829160628236) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 1044942872669356040) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 3539321) (lf 8781532974780047196196) (lf 117110136348821)) (node (lf 12416639145) (lf 9371765739143089799212) (lf 12416639145) (lf 12416639145)) (node (lf 51132995625029) (lf 16375881844) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 7231871351402665394188) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52231030431771) (lf 5829873768000938803216) (lf 9076743933653255077930) (lf 52231030431771)) (node (lf 17114325179) (lf 8855337977568157040698) (lf 17114325179) (lf 17114325179)) (node (lf 14564270233) (lf 1157552660737228868) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663447770) (lf 8781596013080202592270) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1342130966160048171) (lf 6346391615862070296604) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 40136939708425) (lf 9372026971011221946454) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070935) (lf 9932275720) (lf 14967070935) (lf 14967070935)) (node (lf 3490065) (lf 107762474844186) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p36659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c3338677089211bc32e83fb26224c5c383870901f203fc4f08a3b032a0bec2b685d90e82058c93b88f6a62f360c98ac3d110cf18fc4339313920222f2988c7d70fb62de43ec8b7b128a0ec41d486ef0de22dbc5a380ef0562052c19e530f8fae1f6c5bc87d916f61f7431c862f07760ec4125869d0d4619e432e847307ae1c1c5b786ef1a754c363ee87d90c7218bc00c869d0d4619e42394b1b8fae1f745bb86390c4e0eec1d486a504ee12c458d86ab16d904d63eb83b10c5e0ef40bb8a3b190233340a981351a354c1e31783bd076205dc0648174826b1f5c4a2862f077a0edc1d88135199a05dc51d9307001a4c3416b8d3b066a0aa2986c7d70c6a0ef41db923b16de046c06c89e09a7735c464087d707760ec49868d3aa60f32040209306826b04743eb87d916f630843e680d5026a28ec2ec835102be4c2641187ed122e1e6209ac7d702ca04d4078930f13c104d63ec87d716f625141dd83a9001a04bc9848047008204d45b18b75039a1d8413b8dd10cfa1e12987cc810fae18e41de83bb076e0ec400a8c5f018e4c1c69d89a100622b240f592d504ca35c4986c24b044a2bfa985c0d100194c266ab87d707760ea402380411ae232b4138825116354c1e65687d70c720ef41dd8c5f018a02cc4d053058672033c15853039b3e11f46e653018082053a97fc7dd0fb219d434d52fd8c7218d40098424a5f71f643eb877f0b6a49aa97cc0d125ef010400652f5856a069a979c21f23d94bc63ee87d90cf61a6a977c6570ea54bb62e685ef25854bae14a81a903d5289e97583450682289a975ca21069e292a974c7d30abe17bc30f52e787860fe2970c4d525c14b0e9618162a597189c3eb92ca83170ea4313818a825f04cc097800ca5cb00ec04152bf8c3e4afc28752e386ba066c075813102e54b861eb841c829700ec00641498296001c0a452cf8782133c30092db259e18f4219857707c94b7e3138629077d4b761eb85e308e54b6e2ed85dd07c94b660648102a5af1a04365485b90b60e7a8f6c63f23da07fa967c4cf259e18f296ac1cd03d54b4e1e083e2a5a306a40fa52cf881e12b2966c3c300194b2e25684b30cfe1b2a964c03b00fd4b1e3f788baa58b1fa447c52c38c3e207c48888b09097244442552c1833617ac03e8174a57f22c495ec911114122de3f688b70c3d4aee1a792b98baa08ac22a884f111b22e4446491b923a246a95bc4330b754ad688c859522294ace4888850a56315f43a852af913220564778814a55b0b9415552ab8cee1a82954c32f05ca0ac2953c65b0ea549ee93d884ca54b19dc34f52a3852a0d6c0d4824a9a7b34f469f83bea54306749468635077d4a7e32d8706a53b1a14321529b86b60a541df4115833a045294cc57709aa350e1eb84249a8335046a183be859b0b3494bc1df036d4a56081923d0af715ec9464cbb858e040a65cccb919760efa949c42d2523486c100528f833a15fc08c528d833a0462945c47f23194a264408898a50f2064942c8ad121149e61a89278a5070f143438446a5031ed4398527f8d0a0cdc10e527d8cfa190a1f9c3c307e549ee46f8820a4f31f442ec839f02c6216c93bc911103d326e1cf88dd11be217a5f3c899159f23bc4824acb81960032454c91d1151224648e8890917f0b540dc4769917e18fa3b2c7dd0fb21f5c5f686a917cd1d7e129825919351d763ec87d70eba1d7c3b2876918191d8e3ee87db15a22b2c3238ace8ebb1f643eb8763173e1d745d547638ec61d5c5ce4873915a21ca5dac7db0c6a18bc37685390a122ed293ac47524211f963f28848a4e719cc938c4312436080a41cc7e5107149be00a800ca4db1f743eb86c8910323bc440526b8fb21f5c33b926b0efd210e42181a30fc220ba461c503249d20d63f28834913719b48fe47e38fb61f6431f88bd11861f7c3f1882d1136069427482b309f61c2a935c62f0c4e49142dd9269878a499e33b8642a4cb0f14009846107c9498e3ef882d034d49863ee87d908c21a6a92fd233107d4976274925b87aa49669058894a4af005c00652498fba1f6492452558202204e077800c81c7054c09380e31026200e4808802a4a7054c09352518a7613aa44ec8ad11394936926863ea49f18fc274924d9186492e46a889aa49308d434e524788221972922c6772439490e6e4847d1b394906009800ca47f036c666523d802a042a91dc6350c5e005400c8538a473054c07152378046009c64f5235918618fa919c901105948c68f58880a45f1f6c3ec851f0e0d48b68f78200a45700e4055522988924852913c7191685489638b8beaa4471f6c3ec82c90e1148469088430a44318fc23e88c5243f4864218521d878e190a90dc847243322b444252179a56074c6bf5215a42210ba909c0132405477e33691de95db1f743ed87d715ea2bb43548ac4a42347e4440520f885e48361ea887d2417240443352098fb61f5c2a5872aa40f034c158520582a60172901c039001948060138d6090e3240c43851ff908608028fec63f23da080a8fdc8ef108547e63f091f7918218fa8fac0271b3547ce6cd8dad08fa371a8f8c5510e55477e8ef91ef8c7e47b642191eb91de23028f4c02719d920de4818836a3cf33f41298ce0a3cb1f743eb82670d95478e12991e18cda080a8efc2530405139629d84e4a3bb0eec1db81c503d9) (ReplayFast.packedGroup 6 0x2f461e88bcd9476068a5c4c7db0fb21c2252bc81f1222202a038c7db0fae2f543ec8bd700e21bc499a8b4e80e31f643ee86a30476091c3ed87d717aa2f4c1dd83b700e207d456f86491b821a6c33b86790e12371499c803b266501c63ec87dd0d4608ec02787d717a61f3431c862707760ea4322869b25fe19dc33c8b8914ae01c44d781970516132c36e88e10fda1ffc05b808b04ee12c4595809317992e263eb87d917ae1f34317862707620ea40c985d906a21e6448b87ed1046058408e833d0b7e2e240918bd0a6731f643ee86a30fb61f5c5ea8bd717a61f3417c82890c924ce40388a570bb20d445bb87990c3a245436e933b8fd6237299cc7db0fae2f543ee8bd30c920a2417c93310f9a18d41de83b7135e020426586dd11b61fa447c87410aca15b45e789ed01fe046a99ac7d70fb22f5c3ed8bd50dde2f3c1db87dd0d46091c1d886ed05ae03fc52b83510bb21f340c980d5009e058c41187ed122e1e5c077823b2662257434d867902964cce3aa87d70fb22f5c317862707620ea419e85bf17121d845e853318fb21f7435187db0fae2f545eb87cd0c6a0ef41db83b1266201dc0078a57266a046c99989ed169e15b417d8b770dda4cde00882d6a66b1f6c3eb8bd50fba2f4c322864725fa2eb2999c7db0fae2f5417a87d917ae1bc43e68635077a0edc9988077001e295c08d8b770ada27b2998c7db0fae2f543ec8bd70fba2f4c3e686350c5e0ef41db83b1265e06bc0d58015169e2b7c08d81770de20bd432489ed14ae15b45bb532f87760ec4996d2f104954cae3ed87d70e594ca66268c4907fa315a993c2470d394c8601e800ca63f0f2498ec0d50a7120f63f7883ca62f18d41de83b7022d4c463ee87db0cb94c3e3ed87d90e0d498e007800ca45f00fc00651f585161b7269dc5991b45333e14584cb0db92de61a5879896ef0d442ec87410f322dd647b8b719222243a5b7c0f902352db631c83bd077601d40634b678dde15942e887410a1a4af447b4ac995920f525b2c7db0fba197a58dc63f24c622f2564c86f106a069a51dc83313c322b44364945a3ea355a09ac1350fae251432149a191f6244a408c6450c7218d421242b98fde204209ac7d70fb62de43ee8b7707760edc09a82b90c8a19240fa8ac890a711bc04042b990a604d415c87db0fb219ec33b922f0e0e1bb43eb872d0cf21f7431a862f134219744f0853108de1a8c5b88b6693c3013c37683b10752034c28d82b1067a04743eb87db16f21f645bd87cd0c7218d41de83b7023610744f0819505f615b43a088f711f21f9c3f4881f121e236c58d813714762d8e2ec835102c12c6e3eb87dd16ee1f645bd89450f9a2dd427c85cb07e21e645b68395097a1b724d0c3b70fb61f6491787070fae18e431a83bd0776268428d811b03ea109462b931f13c126866d38dc50fae18bc31385b91b6a164c5ba48538fb61f6433d8677057204d491787070cf21f5c5bc87dd16ee18e4317862707760ec4125930f0d4611cc96e851b16ca16e43238b751b8a369c2c98db4826b0ae43eb87db0cee19e433a867b16f21f645bd89450c6a18bc1d883a910a604d437686ef263a2dbc91d853301a60ac419e8aff134236fc97b8b1a93431f5c3ec8b7b0fb62de409a86ef16de1bb498e88530cf21f745bb86390c92191c56489a116c92d1e667873519912bfe33c87dd0fb61f6431c865f0cba26860d492dd0d4504d615c89a1026a488c66649a18572488c57f41358572488c3eb83b10c5e0ef409a485385721f5c3ed8b790fb22dec31783bd07622d1c38486f1263a333409acc8102ee04d451d80cf02a6346a15cc7d70fb62de43ec8b7b0f9a03544d081a1002a2d8c5a381b90de20d2c17a869105722d9c42985d50fd2244c3cc4b63858e268606a87d70fb62de43ec8b7b0f9a26845b18b470de20d2c17a8d3b0d222d9c2ea879912261fa442982b69a771f5c3ed8b790fb22dec4d08b63168e1bc4384800f0cf6199c3ee8b770d464c44224846f1b82191c98b49a18cf219ec3ee87db0fb218e431783bb0762092c3518473134214b438349a18cf6268469d4b638cf219d433d87d7128a1f6c3ec800f16c61c1c4d08dc70196480c58d4b63801e19dc33c867b0fb21f5c5bd862f0c4e0ec41d480ef01fe28ec990833d0b7e2d8c5ba932582464c8e3b08d229343035433b867b0fae1f6c5bc87d916f618e41de83bb076e0ec41d486ef0de22dbc5a380ef01f203fc08082b113c228ec19e819505f615b42ec8351023a057c40f87e71016044c990930f018e07d44d0803115914c863eb894502954c7e5b2803715914c7657f800f048e4c6e16381b895ff19dc33d804f0fae1f6c5bc87dd16ee1f645bd87cd0c6a18bc91781a1048e2bfc3518285069e08ac237884d0a721fac5b789150dde17443cc522f876e0ec41d482d7055a0aac067833c96e31f5c3ee8b7709861f645bd85d5009e1f6c4a2862f077a0ec43838b71245e28ec0328077263305cc976c0cf001948be2ea87cd0c6a18bc1d883a903260d443cc8915122e1fac3f6888b104611540b083c9023a14c419e920696e31f6c3ec87090e0e1f5c5bc8b7b0f9a18d4317862701aa48bc07c80ff0b72278451d8b75032a15b41a892c325da17c45b88b6d07e2153a988d30f009e191406a87d70fb62de43ec8b7b0fba1f3457f869d0d46)) (q (ReplayFast.packedGroup 6 0x19e4255865f0b72268422887e711b203bc1ce80c704964a8c57f88a10de22512450c7dd0fae1f344cf91f516b10e762ea80d50fae1f3431a8627009e115444587eb1042245423b83970aa22d5407f8a5e872f0d440b140ef8c72189c25587dd0fae1f341ce8c191836307c36e847d17d101860318645002e0f241e087dd0fb61f643eb87cd0c7218d43178627077a0eec1d488a125c2147403886a30d364bfc97885d50cee19e4255865f0b72268422887e7116223644ba80c700c2013c22a888b001a1fac06480ef122a062423b8b57150e06441cb49758abe1f743eb87cd12ea17dc30f8197073a1b744de497597c626c40cb839688a326842ea87d70f9a2224487847712ea1154228804f08524a8c5a849a18fba1f5c26184b917d125d63ee87d7180e2d5c26192a3009e1152450c53b078203543ee87d90fae1f3431c862f0c4e0ef41dd8bf526ae117c23780c7136e065c265828b0dba236446e87e70fd6207c45a839717e6143c2dc85bb0cee1e0408e813714ba17641a8815e8a1f033427a44778de22de21cbc5cb25d104f699e935a80c71f6c3ec84fb00c61bbc3838d0081ef1f743eb80f70c8e4d2a07bc7dd0fae4d245e240f387760edc96840e58c922f3a031c13d00c60392075c61f01cf203447d88b281cb1f5c3ed89f90fba304431c8635077a0eec20e8bc9098e039406389bf00664cc499440e58fb61f5c4ba9355009e119c00780e500ce0034075933316b61bd468040e58fae1f6c4fc856701e6174427d80d50f9a18bc3138a6b020a0d4406480cd08ee4b0c2dd8c010bde302a031c0f30fb61f5c4ba813d26aa174406a86390c5e0ef40728a6b06a20e5c37a8b5b01ce03dc00688a11572143c239806900c64b2401c818a91471fac3fe48a18fae1f6c3ee8c110f9a18e431a862f0c4e10745e48563098e143c239804f00724b0c25685fb17d5143e3ed87d70c6a18e420e8bc90092143c6868d0f07fe30f21cbc7db0fae4d5409e80e514d60d4407989750ba213ec06a87cd0c7218bc3cc89170fda208c0b1815f009e11cc1cb80e701ee0034287c11d0fb61f5c1de8439008a302c0c5812115710e5e3ed87d90fae18e431a870b1b06366c20e8c5f07fe2f22072c7db0fae25d431c862f077a0ec407280f1001a019c239804902e903ce3ed87d70326065453589f9267e03cc61086f516b504f69aa87db0fae18e41de83bb08de0e5c09e8197018e26fa09ec7db0fae0e5c31a83b7027a159c94689f888ef18d431380cd0aa104f63ed87d7072e1f74608935508be005c1e483c10ba21f3431c862708ee143c09e88a10c3d04f69aa83c10792005c22f839708ee228c3ed87d70c72189c06489a1181604f455c85fb17d64bdc256413d819204f400649a18fb61f5c31c86270be217d45f58ab9095a028400648a38ba203543ed87d70f9a18bc3138b11181616ec2df84e10eaa142c3cb89a111452c463ed87d70c4e0ef41d485f503122ae2450c4bd09962fac4df84ab095a027c3f9c6750d95143e2e880d50fb61f5c3e686350c5e189c45887e71142243c285879709c21d542dc8c0b09c6154460044778fb61f5c1d88351068a0d3c5358ba9162204bc9604397a6aa11bc22f83c90892174406a87cd0dde159428788a111461f9c3f488b112261e643c8839706a20d3c9a687cd1b3636b4640866f08ee10b43efc87d0fbe1fcc02e447788ee11ec30f535589f64d549aec3c126ad4d6e6bd8d7f080631229aad34d0fb21f7403887db0fae18e4313869b25fe19e4255935b0dde2fac99893551af6360423e8d7ca6b718e431384ab0fae18d46cd8d831b8e36b41e5847d083a2eca9acc73f0e22155a9abc01707c94d563ed87d70c7218d41e483cb08362f229a9c11314ae058a476c90311d94d463ef882d03454d3e01d818a87d70fac1e9533da652101499e534d85962e2251dca3b07a54d2e3268af0a693192456d533f8fb61f6407a80f30e1527a631c8635084a1f743ed87d713ee27e499f89e8a68f00d462b53458fb21f5c3ed8c150fba304c31c8635084a2f2c323803318ad4d0e38b8bfea6831f6c3ec87d7182a1c5c601533f8c8e4ca46bf933d87fe365299cc2fb16ed4cd63ee87db0cca1f5c60889f715e22f14326803718ad4cce3ed87d901da03ac38553318fba1f6c31c8635247f107432e52318e2e340a8ffc6f1247d2146378834b056e1d04428891111ed47965e983d097ab0f545e9ca3b03491fbe3f78800979f00c462b47e18fc247fa5d6c639077a0eec0448087007203125b7c68123c92d3e31c8b2b877a0eec0634aff8fba1f6c0f0865e95bf219c1ea49ed917a18fa4aec63f246210b2038c7dd0fb20eec1d886a300e2257497889afa446092a4aec0710fb21f7435183bb07622cac99687d70fb62f543ec8bd70dde2f3c038895d0fba1f64351869b15fe1f6c3eb8bd517a606a456f86490c7218d41de83bb076e031c62b89af00622dbc4f64b2b92ba01c43ec87dd0d461f5c3ed8bd517a64cbc0d48adf0c92197c6e0495d80e24cc43ec87dd0d461f5c4ae87db17aa2f5c5e986390c6a18bc1de83bb169e2e243788c81265e08d434d92ff036e19dc33c8dd126662cac0f080c718be37044d7864701662eb4656842500820f9400680c901a214ca595cdc71ae21f5c1dd83a904e6355c1298b2aa65f1f643ee932f0d45) (q (ReplayFast.packedGroup 6 0x17541e4804f12e6484c4118454979f191413e87d70fb61f74608858b13ee0bec2b687d9182625cc3e686350c5e0ef41d8853101a6003401d817316ee29a25dbc19526a52db63ec87d70fba304c2ec85d114d203fc5fa4b63a6562b963eb87db0fba304431a86271a06154c9a148f58fb61f6428d870690ab0e7c088885d05bf23ec406427d8fae1f6c3ee8c110b1627dc008800f00262b9437682fb0ada1f341dd83b716da07d4322874111f21fa442e88f50fe221545c48b11156e27e40dd827d026a0dbc16f4ae58fb21f5c3ee8c130fb6304431a862f076e0ec45724b118fba1f5c4b98b1116f200340078b110fae1f744b98b79001a004c008858b13ee1f6460987db182218d431783b707622d8c5724b798c4e0ef41d480cf03112d8e5c492230dda1f5c3ed87dd1822162c4fb82fb0ada1f3431383bd07760edc1d4800316da07d4322874111ee23e43f387e9103e217413e82b103121f5c3ee858b13ee065402787d9182604740958b6314d109f64fc87d70fb61f74608858b13ee0bec0ca87d918261f3415081c5174a2d041a28369073e09fc13e89bd00da2c3a5b6c58b0fba1f6c99a865f25f903a60748d9a96b7003c064800c96af29a42ec80d716ab0e5c52b810e969721741cf4b11877a00e49a74b05876e0ec406582d695cb14e416b8bf523fe2d6256dcba514bb1d8460349f994a229744fc8ab98cf64922543c7dd0fae4b5a52eccdd0fba1f5c6708a5d191e2a1c5a091e709521b3a543ccdd19c2297464787d70fba0eec1d4827314bf12a44504a5d8fba1f5c1dd83a9011609441388b4094a347a466e49f9987633743ee87d707760edc0f58cd903a22bc24fac7dd0fae18e496586ce93d3065408980bb12eb203447d87fa92b32fd407f8b5890471f5c3ee863907760ef406289bd0c6a189c25f84c9098a2fa45e28071095a118420e481d8fb21f5c3ee8c130fb6304437786f117ea03e45ac47ed8fb21f5c3ee8c1306a217640c987cd0c5e189c1b7895902c2207441187f10fda209c48b81810f2a17d43aa85bf180d25663eb87dd0c5e189c0908c0724d616fa407c635077a0edc007811a8b170eec1db83b107524a8221cc06700ca1a8a21ac7dd0fae18e431783bd07760ec42398439008a012421a8c07018605d40c58be9137a29a455b809102423242228c8b9101d100614086dc81cb351c6b082531b3101863ee87db0c7218d4030841d0cba039207acd5d1b02094c6a240e998be0ffc6c140e58c6a18e4030841d269a018c3ee87db0fae18bc1de83bb027a25645e28bc9176e14bc06680e91b821bc45a580f9020227a407a8adb01ca26ac0639203018903d6030813d0c6a18e420e87d70fb62f249a680e91b821bc45a587dd0fb20eec1db81f501e603d434e40e98c5e01849a686350fae018c31c841d027a2edc29780cd0fb62f244ac87dd0fb20eec1db80f703ea005407480f50d361a745b680f3048e26ac5a584730de232040598cad050b011400640f58fae018c31a863900c210745db87db17924d3431386750cf212ac5d980f516961bc48f940f583421f5c3ee8bc501aa1f6431c862f01fe06a452886a3160a064c2ec835108e60a14027822b24f60e5a074c7db0fae2f2462f86f1058e2d2a030c7dd0fb61f5c31c86350c4e0ef41dd83b70782005c030842307c20f8c22f846f0a3a031c2288c11179226fc4098af503e603d40748c4d0802316c33a89a1095a1b22200c7db0fae18e431386a512ea12ac5f540e98fb61f5c3178627080600cc63a8d911b1e27e405980e9193e003402085bb1a1e165460540f587761f6c3eb87dd182218e431a842317920ef406389bf0516065c26380d50f9a18bc3138d9518ae36d463d86dd080202cc01988d911ba32944fc87e70fd603a407c80f5103e22d40068b5b14d601041a585d902be16ec30f858b1815204e325934688a3005c1e086390c6a018421183e307c211bc22f87dd0fb2189c22884ad095619d434e83b7077626840f9881293431f743eb826f0d95204e3ee87d707760ec436580a304d6092c40981b688a31f743eb8451114319d43644451a69a018431c86350846005c1e083e307760ef41f0846f018e228422f87dd0fb61f5c1db845103e625144d08bc51356065c14589f50d562ca40e28a5d08fa366c39a872d1b3929763ed87d71b5a1cd43968db093eb1f5c3ee8bc5097a1f346e38d991b561b64378873b08f623745a587eb01fe22d452885d90c3d26863ee87d70c8e26f44d0840312ea316a4d0c7dd0fae366c62686f100662d6407c89f692eb100c23e8c52928b36546d3847d1b7d22863ee87d717662fa44d8864718ae370401986f113de03e45a844518c7218d421187d701ee365462b8da71b7e11f45d98ae5006a26c2030c7dd0fb6197400b83c100c61f743ed87d90fae18e431a862f0c4e01845fb92e10a3a01c434d92ff0cee19e425585b917d6302c2148d8f1b66368c6d58597090e344465080ef81924bda030c64500c61f743eb87cd0c7218d41de83bb076e0184077807108de4b840638bf517de26dc265828b0dba236c3f488f91142251417d8450928b1f3431a862726b122863eb8635076e15b4228d28d13e90e7637882f508ee18643a040ef8c8a0f241e0934d0fba1f6c3ec86390c5e189c1de83bb0762112435193570d364bfc978851d0cee) (ReplayFast.packedGroup 6 0x1f5c0c08a2e903f0c7410041818fb21f5c5a28b3b264a2c8207ec0fd103d015e0c0898b00ae265a0c0c05300aa28a207ec0490c7201043ee87d9261e4b740c080fd0d39202e313862f0b7218e41dd83bd01861f5c63d8da718ae32946da8dc50166164c4dd4181878618e4313867509620fd207ec3c301f31a4432140f18cee1e1202fc8f700be03e40788c8081f3208c02f87d70fba03e45349307076218bc1de81770fb225cc3ed80fd10160604385480b8fae1f7407c8a690762017c31783bd02ee03fc98740fd8fb61f6407d80fd0e1503c641187d70fba18e41dd83bd00be031c4de88f70c5e0ec407c8a6902ea05dc4b9863518be02cc656804101e227dc0198bc51016005c239841d0cf21274223812d0151202e3eb87dd077a017c31783b101f229a40ba8041260e202a078c05f0fae1f7407c8a69260e0ec431783bd02ee25cc07848238fae1f7431c83bb077a017c06389bd11ee18bc1d880f914d205d4983817712e64d3462f8c81016632b4411804115e200c44fb80f181e2003247bc3b100be18bc1de87d70fba03e453481770fb2304c3ed8c110dde1bc44ac48238fae1f7431c83bb077a017c06389bd025e0ec431780f914d205dc9a68175260e1f6460989730fb630444118b590de2317c64080b3195a010400680152659208e97892a2903f488c99741018fb61f6431a862f07b614c429781010e112076125869c901725cc006427d87620eec125812f8fba1f6435140f98fb21f5c3ee8c1306a217640c9805f12e61f6c60887cd07760edc1d8812f0fce207c48780f908ee1e643cb8b590dda1bbc58282d717ea0354080815f023a09f4587824b001a1d543ec87d70fba304c317862700960824405427d8fb21f5c3ee8c130bb2064c09787e7103e0edc07c87cd0fb63044487847716b20ec41a887990dda0b5c06a83970dde2fd40808b0500be25cc31c83bd0776087c02889bd018609f4006480b974a16fc52e47f18096003221ac043001909f63ec87d70fba304c1a885d90f9a18bc31383b10752010c02080450d3a1e5c33b85bf067a2b6a07cc12f0fce207c3ec87d70fba304c2ec819300be1f6c6088639077a0eec06389bd0fe22fd440e86ed0de22d6421a839700a22c3c0d4827d178a4cd407c880a84fb017c3eb87dd0c720eec1de80c7137a1f6460985d9032604bc3f3881f103a1bb421a839700a601c43f88bf50c6a09f46a144358fba1f5c3f88bf50c720eec1de805f018e26f4444881f0fb2304c2ec86350c5e035421a853907920f5c0388053098a115240ec7dd0fae04bc3f3890f0fb2304c1a885d90f9a1e6221ac7d70fba0ef41db863501aa046c4fb80d716b218e41dd805f018e26f45e29335086a06a40288b0e90171f5c3ee863907760ef402f80c7137a18d41db811b186e00cc4fb47f18fae1f7448787d918260d442ec87db18221f343778798886b1f5c3ee863907760ef402f80c7137a1f6460983510bb2064c31a83b702c630bc06a8033023627da13ec7d70fba18e41dd83bd00be031c4de812f0fce243c3ec8c130bb21f6c60887cd0cbe31b40288b0f035211dc5ac412f8fb21f5c3ee8c1306a2064c02f87db18221f3431c86350c5e0ef41dd880b11ee04bc5ac827d13ee15b417d8111021e035406c80c717ea26f4018803315e22f142c581a103522c3c02887f1084a10d429c47f185060f241eb8071098a4ae22c5c7cd07760edc1d882d703ea10d637686450e8109f63eb87dd025e2d6431a83bd076e045c40e82cb1a0106062968180825f1f5c3ed87dd1822202c097858b13ed060621a800c825f0bd40c9856d01ae043a02fc7d90fae1f7460987db1822013c2c589f7032a15b417d805f16b22d5c13e87d70fba2c4455b858b13ee06544b9862f077a0ec44fc8173023a00ec0978823001a2e94486813106d61fc460388270bea06024fcc7d90fae1f7460987db1822017c5ac86f104fa25cc21c800d26663402411c7d90fae1f7460987db1822017c5ac86f1069609f44b987cd007604bc0068ba50262301c2e587610f2910e63ec87dd08711fb6090932280bf1f5c3ee83b100be18bc1de827d12e627e4032882315ca003401d817314d200fc3768b11156e013c3f681350542335408f8ba495cb034c1518ae50269208e68089f900ca017c411827d0fae1f745888ab70fb2304c4b987db182218d431783bd07621bbc5fa853301a6003401d817314d21fa408f8121174a301c15084ed026a48c45ff47e99a2a1cd468e4067968e3332032c7db0fae0ba4396405f904609f43eb87db0fba30442c589f705f615b40ca804f0fb2304c4b980d501960b1c5b6800d00722d54089880b101a1f9c3f4881f0ff60e5c534806500be019c58789bd00e20a0c26280ba96ab1f743eb8639077a0eec1db81f5018a2bc401889bc904709f44fc87d70fb61f74608858b13ee0bec4b983b70762191457f882305ae2c1406a800d007600fc5b18b5517e92d8e3ec87d70fba304c3ed8c110f9a18bc31386ef16ce346c6d684e10b2a16ec6034b558fb61f744fc87d715fe208c1db83b105ae2db406a8c110b1627dc17d856d032a013c3ec8c1301fe2d5453448238c8a1f5c3ed87dd1822162c4fb82fb0ada1f643e686ed05961d04383865d11ee1f9c4448bcf082223d41eb882305462d8c09a48238fb21f5c3ee8c1300e2)))) (q (q (ReplayFast.packedGroup 6 0x4c453684390c6a017c3ed8c15009e0edc08d89fb079220045e5842301d21f7461b89f90cbd20062b684cb0516065c32380330176102c400886510f510e63eb87d9077a0edc31a811b13f6040431c862f083a14e45e58bf90066036461b40e982021f643eb86390c6a004c008841d132a03a45e541318fb21f5c4bb81310872003403c807713762c4a098c7d90fae28645e5863907760ef406289c1019604043ec87d7077a18d43178627076e0ec408d817313f6034409880330a6615446068c5517f2138c6014a198fb21f5c4bb86390c6a10740098439001a032c31a8639083a004c3eb87d9077a25dc31783b11431287e3ec87d712ee0ef431783b101aa28660b9803b25d927e606a81010fb21f5c1db83b114da036406b8bf916ba0f5c16b81a9011127de08087d90fae0ef431783b7076203540bb82d714da035c5ae49bb8fb21f7410f86a2935f03642e98bb69357332416b82b516b9265e3ec87d70c72189c352848709662fb24acc1010fb21f5c31a862f079214244ac490f8c72189c1dd83a9121d265608087d90fae1f6c60a86350c5e0edc1d882d70a7225ce5ae86f317f1256629c8bf8921f12cc13c88f78fb21f5c5f6805f168a1aac3ec87d717da1f745a286cf012632a242ec8e1104722e43ff47fd8516132c05b44bd91b6333a080c8230c7218d447b8101083a0f6c987410191ee208c3ec87d70fb6305437683bd076e4d3431a811b13f60bec3fe86450f9a15b43a088f911f62174459819500be0eec04c8b6500222e240f580650e0e040425e87eb16f60a840e28bab168a0a041b4839f06860d045368077162512f602f87d90fae1f341f884ed17da303425e85f10c3e17342e48a6d00f22f5a47bc8230fb21f5c3ed8c150dda0ef41db934d0c6a046c4fd82fb0ffa19143e6856d0e8223e447d88b3032a25dc02f862f076223dc04c8411121e0fc45f684bd0e0e14c427684ef181a00342f8803b0c3e05cc2e68a6c921f1ff447b8823082202643eb87d9269a18d44bb87db0c7218bc31392e70e0e190c29880d3001a13e401f803b007216fc33e84b091ef208c3ec87d70fb6305437683bd076e4d3431a811b13f60bec3fe86450f9a15b43a088f911f6236c02f87dd0c72189c1d4841d11ea154438383d717ae130c41387eb16f60bb432f81c508022d12413c7db0fae1caa411c7db0ffa1f7432e47fd8fb21f5c3ed8c1500be208c3ec87d7077a4d341d8862f0ffa05dc0b9803b12ee4bf497647fd8fae1f643ed8c1500be18e431a87fd084a208e4118bca90170ef431a83b710151ff63eb87d90ffa2f2c02f87d90fae1f6c60a88238c8e33e23fec7d70fb21ff45ae87db182a017c31c8635084602640098813175a03cc57b864919f1204e3ed87d907ae1c1a405c11b13f51ff61598b888ff300ec985415d832e02442fd80b70ff21ff448e88df104e20840c1838d02b91fb602f87d90fae18e431a83bb076e07d42118af710262f2a1cbc19306a20282105c265015d02862ec9309072d026610580a101320f0c09787ed0fb61f64067870707ba00323f6c6390c5e11cc33c843a8fd74d04681420b87620eec10589ae8fcf0324937420b846a0f0c07c932e81430f0c1d883a901420be4105833c85f30f0c933420b85f2082c32147858f0a299c526812514311e164b98a9f02422e7a050c0a10f0719ec11344378d0e089e1e18642818731ec68a81531991028606187d90fae02841d883bb2446092c31787dd0fb2189c2df86a3086e10ea061c62f07620ef40ba87d70c4e0ea43c192230f0a089c5cf80c31499089e1d892230c5e0ef40ba809907861f5c31c87e714ce25cc13e818b16f2089c006930f07ba11ca3f3c3b10776092c3ec87d7076e0ea40918a6d14521d846bc8c87044a34f23c2c3b10776092c3ec87d718de342c6918d09044a2c4c586876116051e0e3ec87d70f05089e1e1849d0cf2111a061c12103122a7a04cc3bb0762030c02189af013106060928d2281fb1f643eb862f0c4e16fc050c6770f010266061804500864d3431783b1077a03f40ba86ed07861f743ed87d90fae18e431383a908761c1c351867708e64b742df833d11ea0fd404c80a10146060411387850fce31dc6398c6f18f207e42ca8b9e8fcf017c3ed87d90fae1f3431a83bd076e046c02889bf138226ac4be86470ad24ce23c2c7d90fae2c4c53c8b0d0fda2c0a113c7d71452089c0fc8a4c88771f743ec869c818703f43ee87d901861e14097843b0d391e1602682f98fba1f6433d869c844f017c3ed87d90fae1f341dd83b714d6262c5148a4d1432289c0cb84cb05160dac1068a1f05f2243c48a87e70fd6236442686dd044e19140d081f485f31f643eb8a6d0f9a18bc31387990f26172c3aa85bf14cd083632482f90413326c36e40c381fa0ef431c83bb018618bc1d8817500be1f6c3ec87d70c4e0edc411804b040e08341048a870962256411a932f08e623dc47a81ed0b761e144058995132e29ac3248a1e932b017c3ed87d7137e19244ca49978c5e189c2dd83bd03161f5c405899712e631bc64880b31879265e02f87db0fae2ea43248ad492e7048c08f8ab491ef0f0c3ee87db0cbe0fd420888f692b3208c02586270c72081c54384b107860eec1db83f5039223dc208823503e923de31c862f08e64cbc0d48b8890470ec41dd89ae8303) (ReplayFast.packedGroup 6 0x197c3eb87d90c720eec1de815d018e270403383b70c6a04644fd9345083a03a43ed8c150f9a15b417d864504fa23ec47c873f0e221d04061804312ee189c1d483db15fe0404176800d16f64c1c3f58a6d0aa6033408d43db8c720eec1de80c7008618bc1db81eb04ca02ac24e847325e1040608087d90fae1f6c60a81ad247625ca13ec7d70fb218e41dd83bd02ba031c4e08067268a191402f87cd0979030e061815d84fa057407480390fb21f5c4bb8aca84fb1f643eb827d023629b213ec3b10fae1f6431783bd02ba03a401c8977263105760338011001e09f208dc06702021f643eb86350c5e14e45fc8cb701b2202a07acdbf04a63542061c0670fb21f5c3ed8c1500be1f7431c863501862f5c07a84250d362f2c33c86471b4e35fc2278c7a81eb19143eb87d901862f5c31c83bb077a031c4e0819700ce03a4045805f0fba1f341d883a90d46333c125869b25fe238457f8679117209cc3ff8b450ffa03d42278d651a92094c6d540c38c720eec1de80c700ce03a43ec87d712ee1f7431a862f07620ea423980450cf2030c24e80ab24da09cc1fa842515fe2072061c7d70fb218e421c806781d2022c3ec87d700be1f341de86390c6a18bc1dd83b70762019c322856507b6030c01c804102ea29b40c980c713820a2c2658ccf11c222e43ff80b90ffa014c5eb815d080e046c4fd803301b22f2c9708bf882bb1f5c3ec862f01d20f6c061804107620ef401c817514da18e41dd87db0fba019c02180c71382017c0c9808b0f9a191466788e111721ffc3fe80511626014c5eb80070aca18d40ae865f25c24a8c085440781d20f6c061803918d2040466687d90fae18bc02083b1077a05d4536804300ce15943ed8c150c7218d41dd83b7018e046c61b89c113f600c4019805300a22bdc5e58bd716264b84951897287b704043ec87d70fb630541de86390c6a18bc1dd83b70762004c00c801702ee031c16b811b14da27045ae89fb01ae333461b86f300662fe41ed8bca81871f643eb8977001a032c65b87d90fae0ef431a862f076e0ec406a811b13f6030c5fc80d914da287c0bb40c3820218d431780c282bb4c44033c06719f1030e069853280cf019c3ec87d70fb6305402f86390c6a191c2118bca80cf0f2407487d90fae1f6c60a897700be1f341de862f0c4e0ec41f380671796131c3238569080e307443a887711f6237c45988a502ba1df4909800d18f601040228d1502ea369c53680c302b6054c30f858f181a16ec270851d0a162fe23bec15d0fb21f5c033810112ee18d431780d3019614cc1f1415d80320572097c2650439019e3eb87d90fb6305402f8cf90c922bdc08083bd0c6a18bc1d8812f01a6033c06593170a66019c0b989fb17f20364536412f876e1f5c3ec87db182a017c67c864915ee03a40ae801912ee0ef431a862f0762484c006804102ea29b43be811b00ce27ec06c80d717f204bc5ae477d876e0b1c94a415d81d21f643eb87db182a25dc02f83bb076e0ec40fa8af70c9234d40ae801701960034909804318f6092c6b58225162515963ee87db248d0bc65e683d281d3323c1de8635076e04640744131801e4c82074c7d90fae27ec3eb87d90c720eec1de80e9026203144e08627076e0ea40c68abb011e02445a28bed07e2209c3f58c3b16f600c417681c515ed09f608087d90fae0ef431a862f076e0ec416b811b132a14e45ae89fb199a036c5fc4213849611cc35141318262017c3ec87d70fb630545e586472622315a0aec1011b8234d43ec87d7076e0ec44d541318fb21f5c5e583bd0c7218d41dd83b7018a2704019811913f504be1eb80f3025d019e08087d90fae1f6c60a83bb076e019c03281f281d31f643eb83bd0c7218d431783bb076e0ec406289c101d2057408d817713f629b409880d913ee2fe43be92e108462bfc97f890e82bb1f5c3ec863907760ef406289c10fba1f6c40087ed02ba09f432e415d81960eec1d487d70fb218e41de80c51382189c25988f704ee05744bb87dd001a081c109869c84fb1f743eb87d90c720eec1de80c5138220043f687db10f6197c32280e900be132c1458c150f9a18d431386a513ea2dbc36d81c511ba2dec46f82f104fa23f49708bf90aca1cfc3888557268121ee3eb87d90c720eec1de80c513821fb43ee87db076e07ac32f480182ba1f5c3ec863907760ef406289c112ee1f7431a862707521df42118aff121e27d413886810d9212b40258aca8efb03a43eb87d90c720eec1de80c513821f6c60a805f1796191c9888ca518ae02cc63d44398fba1f6c31a841d1796197409e415d8fae1f6431c83bb077a03144e0815d002e005499887ec82bb03a43eb87d90c720eec1de80c5138218d431783b70762046c0bb89fb14da10e400c89f7026331a461b80b3191503a63ec87d7077a189c1d480e9031a2aea074c7d90fae25dc074800f026200fc565413181d203543ec87d7026229b4027805f0c720eec1de80c51382132c14587dd0c5e189c2568bed01220574650811d0242047c6068bab0b7e327c23e877d0d9232a2362c461007e0202074c7d90fae04c4536804f0c720eec1de80c513821f6c60a805f0c6a189c1db811b13f603a421c83c910022f2c43d803115ee27e46458cc1011e02444cb8b4517da332c25686c524c121ee3eb87d90c720eec1de80c51382)) (q (ReplayFast.packedGroup 6 0x1946cf8d9d0cd21eac33d80670c7e2314456886d168e12cc64f8b61078a012c221844908be35ec1ea850500c633025b0cd9f1b221f5c31786271b1e16e452e859317c52d1e5148b0f23d2351c33d83bd0c72189c1d48b4704ca04bc2558b1916bb0cd40c4420b8086082a097c043025d2c3e587806514a12d66023833504392d5e3ed87d70c6a189c8f84b478d0e2cc259bc02519612b5e31c8627095636cc9818ad6961f2c3c5548d0695af189c31785bb0c6a153c6d98dbd158a2b5c6914aa98d0a2aa2536c585242104d609a87db0fae29b2587cb370d0e48745874b458f56340a5a0c7db0fae017c5f58647176522163b8928511092cde8f48b0f168a18e4514862709562d1c1e38755077a18d431783b10752034c59b82af0aae13e427a85bf008e2d040c6814501fe05dc5aac67b0476086a5a3c7db0fae18e431a8d511ab235243d5847d00be2fac39a86471aae2ecc47a841a968b28a467e4b41877a18e41dd8265015608540068b3980da031a59bc0d3078e18d43178627066a16fc2ab84f8965f29a431c8a290c4e12ac571847d19e12afe31786270eaa16e431a854f157e352423e8ae2961f19ec5878b31165d2cce13281cc965f18d4313854f145218e42558a690c5e189c3aa85b90fae2b8c4cb847d066a36c457b87ab17f92c3e31a86270a9e28a45878b2f16630f143214b2f945236dc3aa862f0c4e16e46d5859312d6190a57dcafb1b852c86334866f1b55243e51489fa91bb23744ac87d90fae243a58cc043015d2c5e067862f076e0ec41d4814d001a0bb403b8b17055128a65b787d70fba1a04365826b1452008c5904aa98fb21f5c58c49b19ac235ac1fe8d5c8e332aa404789b0826b1f6c3eb8719244a04d238cc7130e322daa596c7db0fb22f1c3ac8bbe964f0ef431c83bb01892c4e39a871e93f31f744fc8b130c9a19245d74b138fba1f6c5f2864b176123c646a88f0920f23544834a81804635424ccc99901222a02536ca6d17bd2c3e5878dc892171f6c48549f98fba1f6c4fc4b0d964635d2562cd9f1626375255fcb271ab1297658e8b0d1b31242e4858a5d158a191c55f4b279a8e14f46a74b239ace14f46b04b21804a351a58ec485090e363a58cc3370f012c5e07d8176962714f46de4b118c4e18e404584b31b9a36646d58b0f08fe2b8a587cd990a7a36da586c47f1b552c163359220960718fc989882c95f71eac57cc0f719f12bde57b8d3b1a252bde2cb85931a212bae3ed87d700be302c3248aea95eb18bc31385bf01a216e24b9c97312b21f6409a89730eb62dca578c7dd0fb2017c602875b17312bbe39a8bf095cb1f743eb87ec95c71f643eb8bdd17be1d645ec4ae18fb21f5c5de8bb90eb22eea4cbc7d90fae265c4ac8b970eb22e5256dc8ef11a12b5e2ca8bd895ab19a43d58aa695871eac3b84abb866a16fa55bc66f0b3210c24cbc7d90fae265c5c94aa78ee247e44824a878b2e28ba485c7dd0fb6242a534cced14d2340a53ecbeb16621aa45f24a79844a0802536cb690e2a2f6a534c53d19e927de12691fc8ec703dc3ee87db12ee1d6c3b18ba10c9a2dfa4bbc7dd0fb61f644bb40f78fb61f5c02f80f713ee192c5e44a678ee22f9c2754a5d8c92192c593490b967a2b0c3268b24909321243b888591215293629e8a2fa49a13aa514d237192d287e33987d90fae2cd45998a198eb61d6493849fb804e35524fccae115c6191c56b49f78fb61f5c07b8af493eb094c6ad49c18f561aca37ac7db0fae1bd238bc7dd0fb62cc4597864716451bd637a87170e2a1c4c58b47178fae1f6c37a81350e2e2ce24dec21f0d39233e48188ce937711d421849ab9b9e36ec47a8d84932f2fec3ad8bfc932b0c448fe48c7918e18fa4bbcc0f15de19345e149738fb204d45af875916c125663b3876100cd243e46e8be30eb62f8247cd2011a8123de979869c91bb1f643eb8b8b171e1d645c648d78ce62572452c673114922ce339929290171f5c0338b3b0ec22c820c5cafb0d4e2be20c0c25123d9025e1dd808b075209dc213862f0c4e0ec419e85bf0302025c58e8b8b04ae209a04bc4270c5e189c2df83bd0116062c2428827152e025c58f4181884e18bc31385bf077a022c0c587d90fae207412b848510162cd45998b2d0eb60602452c44912b921ee1fe83d090ef1ab4355805e904f34642cc8dcc903b346418e8dcc901b02440498a7e90171f743eb8aa9154e1aa453e48018b321ffe33792148fdb2c8c5d986a9175d1fae0c980d905ee044a3bec66b0d6210b490c88d68e7f180c3e546f59632489c59b44218d5e192438e441f883e18cc21046db89aa177431e45698faa1b6a285c7050bca1e9a25ec7d906121c043a74177833605da21cc3bf0576092a203c0d309f104361a88796820f0434001810687b715c430384cf0c790a0633a86d082bf064c1a1812302bd09f613e8999050226f213ec28b04fe2d020aec015036d046e0cb80530bae058a08cc193069a01440b141018fa2174437a879881d30f1c066851f09ed039e17d856d0c3e039c08740c3807e1102033c7d70fb218e41dd83bd02ba031c4e0819700ce1f6c60a87cd0c6a0edc08c89fb05f615b49a2864504fa23ec47c880d0e82030c5e580331892044c06a895881871f5c3ec83bd076e18d408c89fb0c720eec0ae80c71382019c9a287db0fba) (q (ReplayFast.packedGroup 6 0xf52656c01f1c99326e066851909ed2d9e1fd8b669923009c8c64c8b8042396a639cc7309ed169e2cf85a70c79320600983e098f3146c27a8c7380060f92637c0bd00fd31b63fb805c98d310c462fd28909d1315e0108e1898ab0984624c1e3039130f67e98507232530ee00e8f4c986f42fc2838fa69843051c0cd81690c79307e28384e6977316545dc4c1b8e9e197a60cc01f1c8930563f281fe98270bec4314c11881a0fd2607c41107e930360e881a2980b095c0ff4c038042386a600c47d07dd20ae415839e97ff007c72342dd85ba0b6c4314bfd88220fda5fdc6610cba0c345fcc5730e9d2fde92f81fe97eb0c4416c82b097e709440ff4bf18032227490c8595161e13a45f7c44909f60f925f6c2d9039e072a5f4c4051c6d2f9639a86fa96b72d6c31f4be3864a0aba5eec32917b92f86167929697bf11d44ae4bdd86660efa168c2d103712f6e2f6836502ed2f66188820097af07740e44bcf85962d8a5e6c53d202d2d9e5b383f49797075c0d14bc3a3ee47ec0ff824d13da48cc0e481cf03452efe4888431177b14ec5b44bbb8b2a0fd41fb84750a762ee621892891221247610081a7062224725dac1cf03912ece44e8832976300ec9204baf84de07225d6c4a907e9210e0e681cb049a073c4214bab88ea0fd2421c84303fd1e763ce8786974b068c0ff8ba1839e2e5e12681c8972b00ec00983c100192e4e1e08642971f087c0dc4b8d8e6a2dfe3b488ed0e3d2dee33e822696ef140c2734b7387f60fd25b6c2c916c52dae00c83e496d311d49734b6788ea10b25b1c33916bb033c1574b5b913a139a591d24d12212c3600c81b8937700ec0648165029926c62c289ba935f1654218491d85660aba488c59509d5240e36c8289a67622c2106c289041910e61ad84389203064c961409783ee025a073c19501cd02860c980a090a31f4442848fb8fa22dda477c0d51769239e2b389ae873b1f4c1ce48e5832649e246fc063136123560318b0c9197018c59147eb8ace1faa086c7d1021911de3e9847681cb018c07244018faa1002030c06100cd22e601d8b5a915b1f6c9774879860a4a6a432c7db254d1d063e9874082c3064c0b041638326058a3d8c7cf0f611ece3e787b28f271f443c940bb832e02ea05bc197016d1b763ea86dc82270654089410f832a043a088c19502211e563e887948f331f443cc47918fa21e423cbc7d10f2d1b663ea86d8904b21944124859917221e2415c8b91055206e42c881a901321644044819915a2062403c8ad100d1fde45687f69127237c449488b91be222a426c8df109921d647d88749113244444448ab923a22aa464c8d511cd205e46a8816900b235440247f591de1fd2462c903119522ee48088e4916b2404464463f918a18fa30fc8bb0c3d22c645a861e915f22c430f4861915e187a1cfc861073d217e42f839e96ab0f0490941838322060a05cc197017106160c881848e7f1f5c39f450b8fb2142a362c7db2561101e00986c487c70f1c203434b80320f8a061c3c5018504061a58100917f005445f47fd832e1ff20afc5cd02bd2d1e3ea8cce96730044986450f878e143a59bc3c125b52cbe2bb92e0962f0c149754b1189aa4b72166c01505991d9643b8764818f067c06340c5833e03120b9c19b02e50f861e083e082e3066c0b84175833605d2221c3c5088506360cc818c831306640c446eb8fba1baa1f2c3c107c913d61e384f489e70f1c27944f1878e13c2587c673085d0f7e1e083de87ef0f0c1fb43f587860fd227bc3c709ed13e61e384f8887f0f1421f4447878a111a08bc19d022d11061e28440888b0f1422247538fb61d4a3e5c7d70f951d463ed87508e9f1f6c3a7474d8fb61d323a5c7db0e951f263eb87c88f8f1f5c3e347c58fae1f123e1c7d70f851e9e3ec87a695af00f45aa4ac58bc24b8a55fc361258128a6025928292c3018c6b04863873e187c9638862921f0e7c432886287f30f0c25483f8837f07fc0df81a291a314f425ac59308624a2427544af8c7e47ac468427b896a1894257427584ea0e9413d40638cf6018a460c66b085922f633489c080c7487403143bd826a21dc37a4063955233b43ed87d70c6a189c8f88063077a1a1c45e4063808618e45148627077a1a1c25580630c822414132820b266202ac5a78b7924250ef65ab83bd117a28a4031804b078a189c31c84b3118122f659b8a29117a18bc31385b90c6a153c59748c188861f743ed86390c6a117c91f48bd8c5e189c2dc86350a9e37245888ca8877b0ef431c83bb008622f41e2890504ca2ccc0978219054e23040068b39014d24160138cdc917b28a431c8627095622f4097820b11830ef431383a916b922f631786270b7218e451484ab008618d42a7890f117a2b146d98ad726060cd44b08b17043522f63138639145212ac0138abe905b36c429e8da280c72aa433d8b0f23d2351c0328b0f16c6327c3138639145212cc6cc8d9f0cd2018c1e38d950c6a36743d592491a5e2d1c52e804b0886111c22f8585083603dc31f81cf118222f44778901120a20b43b881a30622087c10d4b479b2a1f6c3eb86390c6a2fac5a08735168e106a5b1d1e9161e351c13281c9039e010c10c821f145236646cf8669249234bc5b0cb0303452d1e47a8d9a90db16142184063961e36445148d9923d2351c31c86271552) (ReplayFast.packedGroup 6 0x1b563e6805f00ce1b5c36a878d0f1e218a4fcc63f2432231c3f287dd0fb22574218844912b236d435149ef8e6a1eac39cc71d04ab23c491a424f8f9a30746d38d6b1b8637143d5923500be019c478878d0f1e1c7439087390e6e14ec5b491f715b618fc90c895d086222f4261858d04aa093c43149a5a43210b2482c5650fb61f5c5a1805f07760edc32481f3158d236e023833b0439207640e8db90a0a333240ec5030a12331a3b2c3bb076e4b523afc3bb076e0ec41d4875f0eca35021cecd790f5635d21a7c1ab16ca10920c5c66b12b903b63b488c50ca5039631383a9015602b4059c0410311025e07292db1b3227ec96d92e301ca36ac0318d6f0fba02cc31c862709561f6431783bb07620ea457f8d39012e297465480ed18fa2d3c125822501561a740208677104e20742df833d160103b607292db25c6025c52e8ca901664cc431c862709560e7204bd2db01ca02cc57f8d3926624b8c6d587db0fba197c0e786390c4e12ac03187d907760ec4076824b08de004c34d83e5073a031433b809681db018c6b786730fba1f64351844908de10b463e887d044a4d42072c0b325c618e496d86270956018c1dd83b101da039457f824b03160d3c4b08d2f044a31d21a7c34f004230bc1128c40869f008462340e5920a4b6c059834f25c64cc446d86390c4e12ac66580e491b711f46a3801f18991d9612b8253192d03964b080e5143e367a076c34f0fba02cc31c92db0c4e4b8c25587d907764cc423780130d360f9433b839d018a03b44b08c9f1b3e2c7412b8a1e81db18e431384ab00c611f404bc09700260f040768bb0812f189c1d883a9258e0cf446e8d79012e32c2076c62f0762001c04080ed019e05ca1cec03916aa2de4057434fa5c6363c0108c5283171f743eb818a81e7087c0ff40b3a5c618e496d8627095602cc0798daa827b094c8f640f39b1e369c31c863518a6108c2018ae481674b6c079813d0c72189c97184ab069e00041ce8ca914ba02ca38bc22517850e761a78007027a2d541ce440188921a8a1ced2db008218e431392e309560eec1d480c7031202b2059cca91b7e366431c86350776108c62d80c507c2100c23789a5016631f21a7d2db01e636fc09e83c10c72189c97184ab0c6a0eec1db834f195229741ce800d0032108c0fa89f8873b018c6b786390c4e12ac66580cf012d0d3e09e86390c6a0d3c009846f08460f821a7c63925b6189c97184ab165602aa079d2e30c724b6c31384ab0c6a03cc2118ae481eb222422a40f38cd64b8c31c92db0c4e12ac03183fb167a11f407987171ad6287c5848dc481e72cf423e813d0c724b6c31392e30956018c5a08d6b01ea07240798ccb1aa903ce0318d6b049e095460e87650fb61f5c3e68635076e131c354840117d6238c46c88db16e24b141ce8b5100c203cc08b8b0b13de0d3c17d890e9aab371402f87ab00ca370a5a0c63925b6189c97184ab0eca2cf423e83fb0cd604f42018b41199631943ac921099970f049334b3d87f604f41e0863925b6189c97184ab1b2a2cf438b8b4101ca499c6cf87ab00ca367259ec9610cd61f743ec88770c82191c02f8b3f1612367c3ad91fc96131f743ec867711ed190643b87dd0fb61f5c59e86a7168504f632086350c72106c96d862725c612ac09e8ae48c834b8c03192db1ade36046d58d991b7e0ff43208d3916121f743ec8449089e1a8c1238c7c8c834b6c6c08d9907fa018c6b792e31b5619cc0d082130c82371c57e8b030fb61f640d282b30e11190643387dd0fb218bc31383d107a6112427d85090a061a6c6658db70c8219dc06684f7117216fa584c6732629084e3ee87d90c7218bc1dd83b104252bf60e981cf039235520c5cb0903162bf2584c8770fba1f5c58486a916154bae33c803f08ce110a572c7dd0fae2b9443b8b250d4e2ca2974c22516c14b8e1e292e18cf2190a96ecc5b1b7e07546aa52db8fba1f5c3f952d78cf2110a965c3030ea14b261ab8174a58f176c2df52c381960b1c15752c180320f8295cc41507ee15cc32e41e583ca072a13ac27504ee0a3c0e552b1803e387a953c5b501a213da950c0af01524a6e14880c6a52f007c73e5295854606c2949c60d09554a161fd83f699ef33e467b83bea50700847184d83804e360a93dcb7110b549e627d858509ed49b60f081ca9ed33da4930c01d1c51492627d84f0a48316d406884f88ff30f1c3fc523f878e4be291bc189015d48c600f8e90a44f0d6c14683bea44b1e2c37c5221803e38928dfc027237d484e1fa85710aa5480676485091e6947fe39a8652a3f3161458751f58e0a1e1a8f9c26f1ac147c628186fc8df31cd437c51eb803247ec0ff821f1aae06e27dec5031f7947a61608be2a31b007c7454fa7803e388271dc6d30ca1322e0138c8a9b6b087c1004d9b87fe38ea6c8c21f2635360e00f8e369af713441fa4d6183c207226abc30503e5354616482ac9a9f16548fb863f110222745df4d43977a244269dc53b25cd34d62b8860b0aa5348e00e8e569a3300449014d1589ce344e1fd853b07ed344622483e4982b30544434d0fa5ce14ec3904d0b991644e25d5cbab08613426224842e9a0709341014089811200040424d018f0e1e041c2873e99db0c0c3a74cdd892a336620983f4999f034c1574cc98fc220ba660c2d90e3932de2c284f709f6))))) (q (q (q (ReplayFast.packedGroup 6 0x241c422424f88920f420d7c05f0fba1f643eb86a3029708143c040e58fb21f5c3bf40978a062d6a02fc05f0cf2039202fc0970786017c0a0c67b0c85040633d823b007a086207ec44f12b903961138096813b05040a5405f80be025c1e186430cee341a02fc05f25b633f203bc06703fd01c600181af055d017e96d8b210eaa025c3ed87d70f9a2d1402f4067843e100202fc75525b618e41dd83b1075201dc19e805f00ce48fc03880c70fba1f643fc40718eaa0ea41d88077067a025c96d824f00be019c91f80412412033c1e186350c5e029c055813f09f213dc1f88071171214e491d88b9042501c604b83c30c6a18bc15092550a72488c988876501ee2bea033c3a90c72189c258818d164e323c3eb806713322cd2033c7d710ee1c6202fc75507520ec403b833d013a0a8431786270b72033c033805f049e025c1e187dd0fb61f643eb8635077a022c020800d01ca0fdc07e804f11724bf429886450e1601c4037807904fa040436e8b470c3a26dc4cf89bf1316037417a88508203238446c882316e21ff44db8101133d01c6027806700be1f743ec87d70d4601c403685d5098609f436e88e1104622343fe8455103a26da07ec7dd0fb218e431a862f08e6084c1a786a281cb025c1e180cf0082003431a862707760edc2a982e901ca0fc407e801103d62d9457c40fd849e1f743ec86390c5e11cc10986a3262206ac57c40e5812e18e41dd83f501ca03f406343bd819e019c127809725b61f5c31c86350c5e189c25887e307ea4b9c2a982e90ebe03f459d8b15166a11cc04c86f100e210a46d6412d96e222ba04ec6270fb61f5c31a872d0aa61d541d483b100ee0cf406782ad0fb61f5c3968097039a093c1e192db0fba1f6431c862f013a0fdc07e8041001a11cc10981af0d4503f61e183bb076e00ec00692fd002207ac5b2409d8c5e1d5431385b90fae18e4258875f077a2cec6d885931b7501de67080770562481c06780fc80ef33843aa824f012e0f0c96d87dd0fb218e431a862f0c4e1cf448281c9013a16e42a992e7096203f40678041055e00340a68077025903f631787550c4e16e43eb8af7173e0c7466a409d920a025c0e48ce1049e0f0c96d87dd0fb218e431383a901a6333c096809d01fa0624405887711ba12c401c80a7001a1fe6036858b80de1a8a04ec24f039204b43ee87d90ff2027403bc07700f21a8a04ec24f039204b401d8627075205340a2809d031904b63ee87d90c7218bc23992a30d45027631787550c4e16fc08e80970392017c12783c30fb61f643eb83bb076e0ec4045923f035a084c02788b9101e0b5c0fa87070c8a13b4973890b013a04b447e858b13722d1c42e87fc91fb019c02f87db0fae2ea453589bf062623f22c5c3b7077607d4322806700be1f5c2af858b07260bec4e7897d11fb17640b08b47267620822c5c3b7077607d432283b105ae1bb4033805f0fae23ec2c5898b11fa4cec5a3490b8082051403580a6920b1cf41db83a905d91cf667092db16421d5404b862f0c4e482417485b9101621dc12989f91a911bd627d86d590ce0f4a320d21f108d093e04b856507760edc1d883a919ee025c36a81cd0fb61f5c39683c30c8619dc33387dd0fb21cf41278db11aea37546ac8253120a27e446386a70fca2cfc3ad8202849f1cf404b86d5039a0f0c32186770aca0eec1db824f0c8224143d58dd11ab6488c69f81ed03a62bb438a8abc8c831b5439e92db012e07341e186430cee199c1dd83b707620ea443b91e713dd093e3ed87d70e5a025c0e683c30c8619dc33387350c82093c4fa87690fc607342b283bb076e26ac37a890507e20e748fb890b23d607b24d5c8ed118a26ac0de871b1a26194a4fac6770cce0eec1db83b1075227be6ad8d4913f235024d5c39d0f5627d23f1c6410fba1f6c3eb8a7c8e7b4b6c3ed87d70daa1cb404b81cd0786190c33b86671b5635bc6e68dc90e7a371c39a876913f2231423a83f50aca0fec96e86528dab025c1e186430cee199c3ed87d70daa1f36904872b0a7633c46839235249633d43c7c59309d51e362c98a2e8dab0b6404b83c30c8619dc333856525b61b546d58d6f1b7e37346e4873d1b8e1cd44fc923508ea23c469d871e8e7b23d49118db71a72164c57e87e28dab0b6404b83c30c8619dc33385650fb61f643178627049e1b546e08da71ad6370c6e2870911ea1eac15085b913f221dc40546d585b2093c04b83c30c8619dc33387dd0fb61f6436a8dd11af21c2491182b31a7e2c6c10f82250d4611bc64346d5812e0f0c321867705b2093c36a866707921f6c3ec862f0c4e1cf46e789ab1aea1c2447a859313f20a842dc8af110ee1a9c405473d812e0f0c32186770cce18bc31387ab0e7a35c447a92230b72359c694859315d6073c3f1473d8f56025c4fc923508ea23c468746d58786190c33387db0fb218bc3138d651b6236cc6d687ab0e1223d491182b305420a8c2dc8d331016095c58d8ca1044a2d5463b424f812e0f0c32186770cce159412786d51b6227bc6d946d5812e0f0c32186770cce1f743ec83bb076e0ec41d486d51af2375439a88c7246a27b432088350fca23c445a895d0e3a1124351821f18ca07fc5e586a91a7a193c39dc3fb25811b563ee87d913de30946ba88c70fca27e443b86410902080c39e873b06321b543ad86a7167d) (ReplayFast.packedGroup 6 0x19dc21d4719a41620fa38acbd11a51193e3ed87dd0cbe10ac0e08aff039e1f64351869b043e199c33b864f16c234a2327d2e30c9e2d84699464f80be09341dd83b707620ea40ff883f2466068c3af8d3c88771d7c6c3442ba5c61f743ec86390c5e19ec34e869b047611ca079d2e31b4e1f743ec8449089e1a8c11d8c7a81cb4b8c6d3867b0cde371404ed2fb0139026604c867b044e018a04cc0f301ca0262079c09900be0eec1d4867500ca09ca072d21d00ca07045ab4099a5c61f643eb862f0c4e03cc27080990cee0392127c673085507f602f8b6f04d6356c0118cb080ef017c12687dd0fb219cc463895d0fca01da04cc0991a0d03ce04c87db0fb2093c6de80f31ba223d46c38707243a13ec33386d481e702641278dd501e6017c12687dd0fb21cd421d8d790ce647dc3b491fb118a23b40ff86530c9e087c0e786a30892257423a84ef1b9a07f43538cc089df1f743eb88a0887702641278dbd06770f1c0a0424f81e61f5c3ec86770f020c4402f824d1552338433991fc81e74b8c04c8db30cee03cc90e8da284270b6415982ac81e74b8c33b87d90fae18bc31384e101cb1e043bf83390b75027633b92e30c7218bc31381af01ca11cc2dd833b15ad026604e8099042603cc188867123de340c02f40f38ce24b8c02f824d0fba1f64079875f1b621cd412787ab1b5619d447b442b982a10b2079c67125c6017c12688c70ebe1f946d680f3073b1f743ec88130d45093e127862f25c61d5431384ef0b7219c43b488ed0e3a0b64903424fa5c61d7c6d84213902202720e0c05f0fba1f5c1dd83a904e6297c1384099813a191402f86390c6a0704031867b013210ec10392cd084a0f649784099838219ec02f87dd0fb21cf4971875515ea070455c80630c8a017c1dd83b715ae4c1c5bc81490132084c1ce81ed23ba2dbc4b98dc91b561c54413824e873b1f743ed87d9073a25643ac8ba3174e1924569439d8fb22bc4127864915d21d6c566424f8fb61f64604875b1735084e3ae92e30f5636c468e859915e21a9c9084099813213bc3eb81490f0a1fa468d41c1813a1d5432292e300be09341dd83a91aca35d433781c11ae2084c13b8d6f073a093c1e1809925fa00e4006842b25ce11d437bc4af117913be3ed87d7181625645d4442b8fb61f6438c84ef0e0d0f3631a862701a6154a127c7550c7218d431786270836258425588f508fa16e42a788cb15c5084e97f84490fae19d43ee86c908ea4b8c6b2866f12b907069718d650cde017c3ee87d70c72189c39a81c10f5635bc33a86c908ea084c13784ad07e24b8c6b2866f23ee48d444088c9086216143ac85930dee49246b3421387760edc1d883a904e23504254802712c1070639a83bb076e0ec41d492350ed223c4462871d0ca60b640e781cb038235020fec3bb0752072c139409d8eaa1f6c3eb83cd013a19d433d82130ebe35bc6ba839d0e6a2f2204ec42b079a4b8c02f87dd0fb61f643eb87e3013a35f46d88d650e6a2f1c5e4875b0eae2e0431f820513c2093c351409d8fc610ac1e686450fb61f5c337809d1aba361455c873517921da43d588c51b02194c5b792171a8902763f1842b079a07f41e1875525c61f6c3ec87d70c5e189c1dd83b707620ea43fc8d750eca1cd45e38bc911de1d6c5968cb9170216fc007809c8ff319bc1e6875525c61f6c3ec87d70c5e189c3fc8735178e2f243ad8b2d15762e023fcc7dd0fb218fc4f083d10892113c351823b19051f8e0fe81f70ce20fd423a89f904251f363ee87d9264d1d9697187dd0fb218e431784730d35084e0fe842b079a0f0c3aa92e30fb61f643eb862f0c4e35f46d88735178e2f24477875b165a33145c085bf028622e43f38212885707f41e187dd0fb21e0c21586750eca1a72215d2e3079a07f43c183f707ea11d421586710fb61f5c4fc8db11b561cd43d58bc88ecb03e437ac7dd0fb20eec1d886a325820f84009824a88571d543ed87d90fae18bc3138d651aea19bc39a91f7178e2f244408b2d0eb210ac2dc84ed08920f7a1e6d2e3079a36b4337875f1ae247dc44086f51a124bc237ac67b00be1f743ec86f50e7b081434e43cd83fa0f0c322805f0fb61f641dd83b70752050438486430cea09cc1e686f50542488c0fa81ca879b07f41e1873d0c8619d40a083f70fb61f6438384ed11ea1d543eb8bc1079a0e746b7473d83fa0fdc38cc6350c4e154a37ac9590fb21f5c5c28759170507f603186f507821f6c3eb873d03fa35d439a8bc90f561c620fec6f50e7a4b8c02f824d0fba1f6c3ec87d70ce21d7c4638db10fca1cd45e38bc90f561d6c6d581fd0cea26f239ed2e30eaa18d431786270e7a1d7c6d688f50b72153c3b28ae08ebf19c431f88c724321f943af4765905a363a39ec0630eaa18d431786271ae223d42dc854f11aa2b8237ad2e300c61cf41e68d651aba35c433787db0fb21bd438343cd8ce24b8c02f824d13da18fc463920b24321f943af8d7d1b5a03cc3ee87d90d464c3c22484fb07991d7e338805f049a1f743ec81ff0406087c4ac8d090d451cf603192e30fba1f5c39e8db11aea19bc4fc84751142490a39ec05f049a1f6c3ec87d70e6a2f1c5e487ab0eae1d6c46387e504061f6c4aa80630e3335bc30ec6750c85130e334863e885310941fa4401893a4baa1dec21f03450d3e424820284fb)) (q (ReplayFast.packedGroup 6 0x268617f8992933f0e0c305818c93330df40c649978c1e184436840a58d0e02924c9c29506aa0efa4bec5990ee125de28483d292e7078433149618332066c19a814492b3067c0cc894492ab00540cd819d019632ea4a2c265014d241629788bf0a6123f600c835f0d26142c1f248f98d3a1a7c1af85e90f4d23de47a84d10dd612ac13d829f0c1e029a47ac4d10d7e0a4c37548ef8d4223a634e88df89ae1baa46ec2670399236e2b788d58c0e18f2465c5b1088921e61be8605027e062243bc2c9055521961b0817290a30114341844490931c9c676482d8ae61d42414c35b06aa333c2a94827861a219240ec5d916e249dc425879702c20c7411448138c12204a059c0ad0156182c1c180b290270e1439487c69023117c96b40598052016208bc581061e045a407c29f018d202e00781028ff3295c08747e98b62111400384f68fc7099c08047dd88de32023edc6df0fb20e2436447d98dbe1b323ebc5dd0bc613da3e6c08701020a5c06247658cea11c43b1c6df0d3d017e02f92268ebf017c61045a780be169a3aec05f17b91b6e02f86da87b7017c1ed443980be10e23abc05f259d1cf602f88788c7b017c31e43bf80be0efa38dc53d07dd1c5637582930deb08bc10c439d873a2aca36bc1211495193e25786b28c970f544f088e88c731bf4274889d11d118d65d984e88c5f2f4c1e946278b0a49422b2c507249d153e52a8aa3023e2e1a277c0d10b6a051a263c9ff14ee048c53a4429918a23b43298bed0e3d0f3600c81b487772274218847524a24b9a1dbc53b24ea4b9a1d8c31d04050ea634288da873b2e7408f8a64854b166418e927284ab00f404141fda46606920f6c6f1160606920e0c59509d106be12a80628317087c5b04183801e2b2a0a5c045015d03de3d58a6681e7482c1ea40e58eb22a7a052c04b0435028e03780c6813b012c10e4099807e118422140778a7a2d6a033c233002206d2032c01707c1018e3d5871a80c322ec4f6405f80be4b8c678405f80be01dc670405f80c60264032805f089211d44ae866f155207f202fc061013a2ae403383bb076e01945b781ed054a0fec07b867500be1f743ed87d90d4606bc10281fd0ec61d6c325864715a10276031809900ca12a40338ca500ee35ac5b78a8080cb019403083fb01461bd4224809d00c62f7c04c407780c6026423a80768147018c04c92f108922f7c04ec05f0fba1f643eb86670ce619ac337869d1ade052c6e6406580ca19ec051866b0cde02746e640a380c6026423a80a301ca47dc686888124d610c42cc8d868147018c032806107f62ae403383bb076e18e404c92e30c4e12c402f826503da028c07b811d013e02940458475049a1f6c07291f7118e36046a28adb1072485c35881c3098e191c36b8371003e29cc4c985fd030602e4451882881cb017c03180650c72026497186270962099403380a300c22ae41dd83b703da0a941fd80f70cf611d43ee87d923ee220421684310892113c3ac86a3035e08ec64340a380c6026423a80671afe0394079895c80cb017c0318061013218e497186270962028c1e1806707760edc032800d031607d467c81c1073a19cc031809908ea018402f824d0fb21f5c1d48c650cee1dfc3c08585062249c21d4c40519c9070633783a88317018c04c847500ce2ce40e081ab0cce062c1d48d6b0c9e35fa1d4c063013211d403083fb00be093407b82a514320e766ae8405188d0a961fd87db0fb225dc325864715e5062e0e0867700c6026423a818a83831f343b2418b80ee35e2032c063038201841fd83f700ca0f3204ccb7300c1018e02f824d00c6258433980991612367a04cc0630ebe2582031c099054a13bc033806125c6018c4a2847d0806316a031c07701320a94277806300ce01841fd88df0dea11240c58d6e854b4b8c31c8627095612b433a89a08133018c02f824d0fba1f641dd83b707620ea4139867509de4bfc34e84750892087c12788f880cf01841fd931080c31f743ec83bb076210a404c856500c6018434e869b08de092c57f8a5080c30a9404c84290fba1f6c32f81cf25c61594031805f0fae0eec1d486670cea19dc1398aff038a1cb40338db11b6636b46998dab0f56231c0308835198a04d615a81a480cf10a404c856500c619d41ce80670ebe258423e8d6e80cf1f6c3eb87dd0852026432f805f0776159403183a90cea09cc0e2872d25c618e431384ab0cce153c09a8d7500ce47da2a7c7db0fae1cb431a86270aad0e7621480990aca018c33a86771af24c0c03b42a5885202642b280630fba1f6c32e865f25c6017c3ec86390c6a18bc31383bb075223d41ce8b89162e4a8c0e2846f26564bfc34d854f04ee12ac33b8b55054a16e453489971b66375498181348877211c90c8b0e8857089497a4099813233e2214c6390c6a10ec38a842b08ea10a2215c099087610ac6b592e300ee369a033c67300be09343ee87d923f622040ff806708591c5604c842b087635ac9718da700ee4b8c23a84ef1289193e9718da70ce6017c126821f048e07fc63d8847089e269221dc7dd0fb618e431a865d083a193c224842b03822bfc3ee87db0cbe073c97187d90876199c34e821f0e7a1c545e886731a651cf66be86731ab910ee32784490fb61f7432f805f085607040e28aff25c61f6498a8d7d1aba34ac421821f0d3a) (q (ReplayFast.packedGroup 6 0x29c45428703104d328631b83b50332247c48c87b10e221d3c37686ff196130ae31483a70e4630aa3fcc1991266066c1b3836d15161e5665c87848ad30bdc1438031073e1fe44118ca0897b06640cd811f126632e43c2819f131e132c1a18637076a063c25e875119da320455980f10c8a1bb46e98795122a245c99d88b70f5a15a265cc629074e1c946154cb18f2a2aca654c033099232960898ca182a602ea3fcc031050e1fe40894c9f81a60ac439483e2992f1c0c52d4c8f833e06644c6828b1531321e0cc819b1536048452446d78332066c36b4c83833e06644c684cb097e2a6435d8a90939306640cd819d139204844e84ab18ffa054c0874a6394c6047c5584c81823e176455949d58332066c0ce89d5023e2732415c2ef030b20ac0c24c7b8332066c3b3875b07392a760cc819b0eb21b5e36b8a9c8d930ba433e86c918fa0ab2364c2e90cfa1ed463d872d260a4a0418486c919021dfc19785ff0c860f141e385bb039a18c413083be8d931ed4174872d0e02072c17487b50e5a4a042b987530cfa32041978c7b149622b40f186430d920efc96f83c5078618ec2564c8185d20ac463ec00b0c8531ee1928b4f06be0aaa04cc461002602642228abd0eae0f8263bc2fd05d91e762ee879c98eb0fd497383fb0a762bf2432c5e110c931960678323055d316e21284db09aa1a8a629c321055e001c10d4c4d844a068a625c0271f4d2b866048ae08aa317fc2a84c4784ca0722620c6810d9930be12b866d0d6130ae3e3927d0f953096305818893ff1a1c4ff4c2186121c0c3a94c1d852e031a293c5210a4e18f260ac45f0889302e340826b043930261fb84cf25cd2fb61b1828d04952fae33b878897cf1114266844697bf19dc3cd878697bb134437548fd848e2d04237869f11fa1a8202cc05901bd21ae28283d310d6492c5c44bd38c221f1a5e4c66d0c7d2f1e164870e978703442d984f8978309a412e83be97631c1c184870e9753033c5d3c2af05fa0ac25d1c461088126861bc81b9134206da46dc4cd0fae13e446d84f6971314142744b858cfe111a418c2252472069c4028830970713a45f3876e97032044300844496f3104433049d9800602024c8c991006627625b2c2c9036d03de33480f696af073c3314b4b833e066405449e3833e06644eec49d01512586067896093b707445e849d787fe25e2277c199033619bc3358dcb09de345a4e9c7430e11272e6af83ff1889266e0cf8199014d26165878673252125e631b819f033618c40ce8b5718d6004400789cb130a25e44e980d901ae269c4cd85390e06067c0ce8979033626141da83af07720e9c66b8c3919c618bc0e781d70cc633da4e9cc6b001e32ca3fcc2df16950e361c6838f02c71fe40b149cb98d62dbc0ce819913a6066c4e580030002275c0a289e3023e334a4ebc00100060044002819d13ba0acc4ed89d7005630e24edc19d0332274c1da819f077207ac15681c5014e2d944ed49dd86220ed41dc819d13ba0a8466b8c3916f2073c96a81a5049a20bc32191fb0cce08441018cde96f306744eb81d10396336a5b9c03118712dbe0148c3896cb023c6464b61806230aa317c0d901ae18ba5abc01318d52d4620283fd18952d3e1928780968b0c1417e81ca9687142457b402f900e2784070802f07a52bde202873507a62bdc3294b418022091c0dc4b3f858e057259ec59709d52cee19183be9673051459ac5e102ed2cb617e81b68ad30a2c265856892eb0f0c1e286bb09a212aa2acc2fb0ada04444ba80b88aab1564311855496570bfc14781c503e52c9e308818c9643008c6914b1d8b2e13a258bc1cd03960ab4158837b051e0c1416283be962b15dc2b783f6961717042df8601161315249734b038e621cb42a3875295ff188431684b08487091411f83be847b08f412183be95fb139c92c83d295f70e1430487290f952be61af850a95ef27844664abd808a1274221434b87860fc455e92c10bc60d2a57ad2e70d9a1b3c33e881295e729446bd86ea95e30fd4973857108492bb614988f514a20fd2575c67f0946110a574c80910dd2b9630084b295c7072c1c082fd00bd2b8621283f6953f06b40e442078602072a102c20704b6081454f420783c200040da82071ac12a7e0f08219043649b40d9826305fa2a7a569c2350d3d2b46343838106f20272565c60d158f0e143e34abd87b6181c1a5856f0c792aee00c83e5088a4b042bb86010bb6133c31e4ab98d0e27fc5148aa987ea4b9c36dc5ff0db529ce26c80c694bb113c1e84233846a1a82033c0110466019c52e8a7303712a7e1a983be9503011c10d4a7d8b2613a253ac21b043206d40dc8a6506a629d2539c35314e529de34380a5043229d61bd8a73851e0efa535c5eb02ed29a62f3817694cb06e418281b494bf10141e84a5d8466004403383050371295e2b7855694ab206c4434a5189b61baa525c26f0399287e2f1863c943306d41ad81b691df19ec11883ad0742085c10d8001008606e40da827906be078447749ff8096110a4fdc4cd096127e630687c893eb0ff41e949ef8086099434089ab935604ba4e7c53d177126fe2d884f8937b099c10c49b98d021b4236dc5710db5234e47888d2934b177423942558392269410e408584762b5c042825506ae04dc0078172936f1174207863c935707244d2c21906f2) (ReplayFast.packedGroup 6 0x67c0cc818f033618ec1dc819d12922a5c4f289a302aa0564050816314c61f4c2b680e717be2e6c3c28377021e2e640bf864519c9046e42f88631146056c05b40e7833a27940b18a630fa6067c4d18199152e2524662818f075e18c408d8b9901ce2e741a4d2670f4d046e0cc8a9712923314314819b074e046c1bb83730f0a2c7c35e812da4ce1f2208dc19d13ca058c531856d0fa602840ac8155033e268c0c7819b0c760ee40bf86450dd604b4487811b12322c040288c7f01121a4c1ce85d90f3104b60ce89e502c6298c2b687d302b205540cf89a303322a5c662818f03360a0c13f8b01163e0d2434b86bd073a2e1c3c285d90f3213142fe812c82ff1f4c47d8741173a23fc34a890f05062c020b1c0a102b205540cf89a3033a27946628637076a063c1b7816318461d4c3228209173222b4566803118b9058e662836f014205640aa819f134606744f28199152e25240c7819b17be2e6c3c287cf02c62e64145810f121e18642b3891917221e6437f8b9c82c706640cd8cc512922f7c5cd8cf10f0902860ac8155033e268c0ce89e503322a5c4a48cc5031e066c1cd82ef05f60bcc51b8a63169232e43c285fd02c61c04381839d172217642b380d90f32028448b805100a622dc580854f09961a5c5cc4163833a279417d8a6305ee2b341cc89490c6e0ed41d78631115a499c5cc87a707260e720acc3af0c621bb40b18b9d0f4e19dc0ac4163833e268c0b18b0100a20a0c0ce89e50bb21afc531856d05f605fc06a838d11c905fe35f8a630dde2e443788b49033a279417d817f033e268c0b18b0100a20a0c3768155198a18dc1da83af0c620b5c29c81a107ae08ac5be8cbb109d1afe376819f1346058c580828307262e643e88155033a27946628637076a063c3a9836f115a19545668b7d05ee32ec1cf417f8dda067c4d1816316020a0c1c98b9900a206744f28637076a066c5c3808902fe298c4568b61159905fe0cf89a3098a058c580805105061bb40aa819d13ca066454b8cc50c6e0ed41d786310de21bbc2b682fb16922e440bf80d505ae14e40d083c9257505fe2ec87d111ca05fc48041638dda05540cf89a3033a279431b83b5075e0d241ce85d902360e64143828b159a2e64456869714c62e1c378856d00a62d240d482d701aa058a08dc349073a17640cf89a303322a5c314863b07262e6434b8b87098a014c08d88a3111602dc229808b011e02442138b1f17161afc258411b833e268c1a4839d07262e6434b8b870d1605540ce89e50c6e18c4410811b01aa03645c8921d0a650e4e2ec87d102aa067c4d1819d13ca066454b8949198a18dc1da818f0336039c2658a630ea60dbc3228b4711c2238c99d8823121e33f41778acd146e209c65c8b7d0f0a15ac2fe88b086931a3c0acc9490c8505566628393072a0d340ac834902aa0d445808b49173a1a545cc8a83033e268c265819d13ca18dc05d89e91046159c2b688e11722298c36e864518412a0e0cf89a3033a00a44f24a618f32131409642098516132c1044a1d8d262a72144c4cb05122d1a453c4c500a62226457888908a502d60cc819b198a2f7c3c9850d024224b45cd87850be61f3c0cf898d0b9a2724376818f033a1bfc380810715262a0c2b380d905e602d2286ccc50f2627245ef86ed033e06640c7819b033a249c4c18a05173617d43c287cf143a1bfc3808107148628c42e3856705e6036c05accd10b32165c661850d0cf22ad445392bd18ce0ae445780b5022528760cc819b140a0ddc2fa819f1306272431b83b50dae2a742e58791121a245448d933b0f621ecc38886a50ea219145a38a470cae33d450d479397be1bb46628637076a067c0cc819b033a048c092897f124a270c5cd87850ece17cc1b68a1d142e0d143c9890d122a246c99d87b10f661c4435287510c8a2d1c509865719ea27f250ec199033a066c4e186ff0e02041c5068a0301b6334215bc199033633145ef892b17361e14508836b13aa1bb40c7831518f61bfc3808a5b146a0bcc06d885b25660ada4d4c1990336298408f8aae8f8f06640cd8cc50c520e9c3e387850c6e0ed43a889d5033e1b7c32b8655143a31840188037135128760cc819b143a047c5384cf199e233e267ec03105ee02ec0ac890e99f318dc1da8751033e268c0ce89e50dbe195c5668cf5806231866318c610f563162678c63b07721d0c672c61d0dd52e6e31483a716bf18743e44a63998a298c5cd439d998a06640cd839c951308d410b4a638332066c5314a37998a06640cd8b5f1512048451b4ce193da22ec37e4cd58e6a075c07644298e6a10a258dc225163504f6336813c8def19a437b4ccd8cea1b7c3654b8589462e12663c28b0db1240e14584cb120533160cc819b0292334a609c56d182533063d58720994b19e455ac03f08ce1112285c0d3199e142c27b4ab18e8619723fec26703911d862c9921484a309441274451890a095c12740e581ca1d843ad8ab481cb039454b417b85721fbc652415783320fc424d8a8d0c8e3692087c17b09960a2c431839f02ae1144087417b851605ea073c28b0ada0bec1a880e702f705fc0be839f1046114455840e786a21764265828b0ada0bec431861f02f61fbc3fe815301cd0dbe4a48199152e066c1bb836f0f0a32e45af4cbb88a2208c2b58ca8996318dc0cc82f705e6)))) (q (q (ReplayFast.packedGroup 6 0x9ca08fc08f198a0284090819902462a6c496819d13a2067c4c6819b14de00c408f8bdf173602d43c28a9d18c5047e662808f0142048c0ce8199024227440cf898d00620a1c54d892d0c6e0ed40cd87530236047c05d805100a6131c07c8a8e823f06640cf898d076a18dc3a9811b0c8a06744e88031050e0bdc31887fb10460b7c43a88e10fd61b745498a990caa2a342b5840b263e044a08dc4cb09922a6432a8a8c8143023c662811b0142047c4e4819f0336260c5b98a1a823f0ed431b808f0a1a1d4c3228cc5033e06640cd83af033a04944bf89c313fa0bdc1438031023e284c32a86df140e316462e856b0992056441d81db03b206840ad80b90ff60b7c08980d5056a0b5c501415b837606640cd83b9074e022c12c8279140105660cd819f033225fc264819d138615ac314863b1046216405c840901160f9c24384b31415047e0cc819d0336331404781251386067c4bf8031050e0bdc2658b4711c2238c411883d0172008c0ec40a1998a023c08d83b50c6e14343a986450142209c08f819f0332066c4e48983140a291c51e828b09962d1c01988e11046023405c411f876a18dc047850d0ea61914662819f0332066c0ce812512fe270c5098a070516132c5a3856b00662384411885901720094204411b8332066c6438125142902860478637076a066c0508a490a1a22b2050c08f198a18dc1da81990336049450a87931159023e050808f198a066c522819f13120a2c4d48283144a1a2c495864281d705f40758110821f15b417d8854811f066c0cf80a113120664508808d011e066c0508a45198a0664508836b033a2734495818f075e18c40878755062a1e9c5cd87850f9e17f415b815a821f066c050819d139a067c4c480290336067c0508989023602e4411819d139a043c2ac8a62821f023c0cd80a1148a0664508836b1256063c087811f073e0d0451281558d1e190a08fc19b014224ac9338c26821f06740cd80a1139a24ac17782f3147228d465c810e811f023c07881551a09023e0cd8199014228440cf8989125618a41d3815914b2047c0478a2d0d8e04b208fc0a103360e7408f81990c2629141a287d114220dac0ce89cd1256063c4158a391972056e53182fb030905660cd80a1073a047c2e88a5b033233142ea854f0c2629141a287d1023628441b5819d139a067c4c4892b031e02444158a391972298c17d885f1146224c05c80b70066013c5278b11165e109c1f3848a82ab0e740cc819b014229144958cc50c520e9c3aa875b16be1e1208fc19b014229141ce83450fa2046c0cc8a1106d606744e6819f131224ac662818f023e1d6c3c2815514b202442fd882b182628e465c8a6282ab1d5431483a70332066c662839d014229143ad87850f9224ac3608642823f066c0508a45068a1f4408d819914220dac0ce89cd1256331431b83b5031e1e5c48689171232246c48782ef05f60bcc51c8a63146a32e43c285fd0f6222dc3888567192e1d3a08dc19b014229140cc819f131224ac66284c50996153c4d481198d12190a072c7850d761f22050ccc5033202844ea811f0232046c072838f06361fe4531856d02aa0e74640810d12260b7c0888cc50142047c0cc819f131e275408c811b01ca0e3c18d815519020e74086891719762a8448a933b06d229fc1b38a8b006229c459586450cb22d1c4d44155998a02844ea811f0232046c07287f914c615b40cc819b06da1e141b48a7f06ce2a2c18b819f131e0d0c314818f0c7605544d484cb02b2131c34c8aa300a6175c0ad88e11046223445b80b708a6120c0458427154a1b1c258415b833e06644c784cb126618a41dc83a70dba331c32486a514e21f240e2929d04e5056626580510452213c425882311b202ec36e80310c8a2cac5384155833224cc0cf898f0c52066c1d386930d7a1a5455180890f92014c94e8c708237067c0cc8cc50142047c4c7819b0faa1f444d48ab30d261a54551808900a6305a08cc19f03323314050811f131e0a2c4d4819b0506131c34589330c8503960cc8cc50142047c499834313aa063c0cd83af0c62039430a86190ac2159c2b6856b155a2aac5318aa1185632c43c2890f19421d5463d86ff0f4d03960cc8cc50142047c49989d50336039417782fb05e62a2c5318a8519721e14087839d190203c463d810d122e243448d81190bf22ab439387c7097a26a208cc19f03323314050811f131e063c45b84cb0f6226a438887c6821f0ebc318870101cf2fac3d340e5833e066466280a1023e263c1a189d50c6e063c0cd863b10be243c42d839f109a222c99d891924ee32ec55080e70ad2043c07288631902175c2e9854f15561a4c1eb89a9084a191410440e5998a028408f819914e22a840cf898f068618ec1dc861302361b644d486590dd604641ce879701ca1aec35e880d154904660cf8199198a028408f898f068627540cd86950d26131c55180510456046431784548237022c0cc8cc50142047c4998629033618ec1d386a509122a9425983f1155a17e40968784821f063c050834310b6039c487891910be4cec451819f0332331408f898f0c52066c1d3811b016e184c0288053098e153c34c8697073a26a43cb8cc70eaa039435287c881cf067c0cc8cc50142047c4c7834303361314265854f13521a4c34b839d098e014440e40a1998a) (q (ReplayFast.packedGroup 6 0xbec2b6819f12fe1f4c0c787670be60db40468a170b960d143cb8917123222dc48784c509960a0c5048a130d2e131a046c03306da023c2f98767014233140918199033a066c09289c305f6067c4bf87d30c6e063c31d808d0b92171c5048a0d0d261a6450984c705160d04104890f0c8a191c48f8a070f661ec41eb86a70e26106c50583f1141d0236662808f0066048c09280b506da17cc3b387a9014206640ce819b138615b43e9818f075e218448d87b10e221c4c507808d0c6e18a42a940b58336067c0cc897f098a132c5048693142502365f5850a8067023c0cc819b198a00cc5ef808d024224b45cd87850be6067c4c685cd0dda02844e4856d0fa6063c05a8449098a014c45388b70b32245c64287910112055436b40b5811e331404681210332066c0198bdf125a2e6c3c285f30b9a02844e482fb0ada1f4c54780b5023206640cf898d031e2a6464784cb025902d60cc819f00522632046ccc5011e27240cf819b130600a40cc819b198a00cc5ef892717361e140478a050bea067c4c186ed0142272417d856d0fa6063c04680b5148e02e41ca828314421a5c34a8a3f14c21b5a05cc19b031e27240cf8983033228142fa80b5148e0ddc08684c501ce287451f40b58516132c086408d8332066c5028cc500662f7c4938b9b0f0a0ddc047819f1306272405087d3031e172c2e485c7023e1b5c51f8a43148e1a64382828b144228c41a3810e8067023c66280b5024227240728cc5011e02ec05a81210336172451f85c71486067c4c18033148e02844e4808d017103960cd819f0052260a05cc19f0336260c265828b05f615b431b863101721fec41182df11c2044c5a380d50c8e14e41eb8a3c8177067c0cd808f198a02d409089830066291c265828b0bea02844e482fb0ada1f4c0c7861f0fde00a407580b88067067c0cd808f198a02d409089830bea02844e482fb0ada1f4c3148199031e0e9c08f80e51436044430f88b1116e1fbc15c888b122e00cc5108283017628fc349811b0dae289c3aa875910c61e141b987c90d7a28aa019c11f033e066c4c189c905f615b41da83af07721a5436b8477146206a416b80d5022600cc0fa8659147902ee0cf819b130618dc31d828300aa02ec22a8033079228f432c84248237047c0cd86970d26289c3cb86d68223023c66280b50242066c0728a1b033e260c05089c905f61f4c0cc84c5097e132451f8a41147a1a5c32c8a2102b20a0c3c2837702c6039a072ccc5011e048408f819f0336260c2fa80a113920bec2b687d30c5206640c783a70236131425f8a3f14821a4c36b81110eaa1d6407241118242066c0cf8983031e27242fa811f0236131451f86930dae1a5c51380310f2e244c16f8110823f066c2e585c90dae1a4c51f411b80620a1c086c0eb0c3e1fbc05c40e7833e066c4c1818f0c36131451f86970d26289c36b890f12321e5a05ac0a1198a023c4e482fb0ada18dc0cf8199033618c44c68a050b9a04345378031016a1e140738163098a132c5478a990d2e1a4c26380f1069a014464288e7176e11bc98e8a92816b06640868a6f033e2634050808f198a18a41d380b5098a132c6418a8f15321f2434486930f0d02d64e48199033e26340188287033628142e6892d05f615b43e9818f075e18c40bd89190c3e164405a410d833224b40cf898d198a066c31d83b9021a323c141827f098e29ec34b8a8f098a039c08f86bd0dd504360478199033628142e6819f131a028466289c905f615b43e9818f02361e142f9815b151a055c0b180e7098a132c25f8a8f15322a4434b869311ea131c36b8a7b069a1e5c1ba927a81cf3314047819903361e140b185f3140a173405089c90ada1f4c0c783af0c6222dc48b810d01ce1b5a0b1c3af0c621d543d38a9c82af06640cf898d031e191432c815682b700cc264812d82f6187a08dc08f0332066c50285cd125a067c4c680a1198a272417d856d0fa6063c08d812d0c8a047c0abc2891531047e31483a7023d04b60cc892d033628140cf898d0c6e063c31d83b9025a2a6437581590d4a320c35e8a9110c2187c53d88910fde0ae4049848d19520f9c0ad412d8c52063c1d389030d4a04b208dc199125a331404789c9014218a41d386170b1e17c42f78a91152a046c0ac8a99025a06640cd8a05033e263417d86370c761a940ab8cc711c232ec0adc4231519056631d83b90d761baa08dc1990c2e24b431483a70c8a046c36e8a99023f1b7c096411b833216440cd8a050b9a24b41d7863111b22dc405ac10d06921b5a050c08f198a18dc1da819f0332063c0cd819d014204842e68123131a27444968a9b023e02d44138753115a2a34322811b1532323c2b587d5168e238465d88b705de17cc3ca8a36816b047c0478cc5014204840cc8123153624b42e6819b0c760ee43768bdf173602d43c286d70be62a741a88799121a246c0ac8391191e1ecc32b86a50dd5056637680a1198a023c091812103322a6c05a86d706a217343cc89152676243448d819b17be24b45cd8785153a17cc08f819f131a18dc1da8159071e1ec438887510c8a195c08d86dd1531056637680a1198a023c091812103322a6c05a86d706a217343cc891903362f7c4968b9b0f0a1f3c08f818f121e05641b88a3682b31f3c0cc892d031e0ee41d3890f06ea29ec0e2861d0282) (ReplayFast.packedGroup 6 0x27be4f490450cd640fa4f4c66d0ce641ba4f2c01d1c5d278e23a8c6893bb002c93349d58af214c24e8d2cb0e1927360678ffa862f141418b49c98c121f221dec3bd0429062e0c5821493870c7456a46278c4e11024dcc49d25cd24360838cb2882b10543a3865c90bf12a45d7885f121a19641fa49b781963e7a18bc007062d26ae0658f9a9353033c806498fa46a23c466047cd8bce1f324c6c683088d262600e8e1a8b7b18b431284d50b7a11024bfc2670d0209524bbd219112125d60658fa092c31d0c38649598cfe190a4a2c24d06220272499c4eb0b0a1102496c0cf201d24ae0678ffc924f008c7a8492581963e5a48fc6850439246e2cc842e9233072c15181b6846f08dc10a49159ac207840db8ae30369244e26a8af0921f007470e4849968a017a395c72f0e562124973490d895209bc57a8a4a92071c3c3838309105924060118f52868b19fc1a248ff8196033c7c548fb819e400a47ac01d1c45239e011902c91cb034c83c48e381a641aa470c01d1c49236e29d8b3c90970fdc08f872e821f1424087415782ae212a238c46b08e11b5e22786d68ba7142415a85d291b314247e348d584ae4782465c4a7092e18f2458c54d094e4b9a456c3d10c7d224e2ca866b1125229e33588a3890a4842449c891113a350c90848918cd618fa445c5b7088921d62cb924e90bf0fe4254826f14962ebc3c280b282af055c13584a902722c6242ec89d11e5216e0118f4086eb05541ba4859893a055455c48558a0a18621c9c50510460fec1c9484f84ae080a426c6110311212e00384a902ae0fe413580af06fa30920b7c16f020d21261c289f88a8f151c1fb4375957a12741ba483d81a641423fdc0d30ff520ee28384e88ff3034c3fc482b88ea02ba413c9ed24161f4a411c5050da92086339881d8b2a18fc908889d101f0fb4488480d8a06070236bc6d724711fee0658f988913142424447f9819e40123f5c0d31dc5183e30781888fd3074c626475f8a0a140c3af47db86fa06223e7c5050f9d1f6628285031d9d1f4e28189f48f9f140c7e647c78a121b523d9c0211ca51ec60108e2a836307cc0d847998e66194a3cac0cf1ffd1e4e0108e1e8f23032c7c6478585361c023afc0cb1f391d6613289ab16651c4e1fe8e4a8e0700840138e1a8e0307240e682ff03e90d3e0eb834e8de72ecc09a46ef87fe25da36ec0211c451b6619b821a8daf2ba41ea46c780423892360c50915bd1afe7f08ad51fc91aee2cb8669249d1a661748b328d2b0ba439746498a0614147f14647804237fa1c3c387031117ae17081cc80ff01fc04185eb02e511c6238863c8c5f1804963461b90660f464f0921916ce0f4230cc9e1113a185e68a83d28c2b0c243a94613804237ca2fdc3070bf315d494645f590ce043a2f9c19b033e01fa2f8c67113d917662ca891107da10c22ebc4430c0216f22e9c48913d917362ca83508b97073c0d245c98702017a2e3cac5010d170e33688c68b8318cc2ab445b86f20efa1a3c45b068d164624c8b088b1f0de42b0457b906a09345da81a48adb18b457f8af08ad31ddc2b4456b8a862c5427a456986b21e9a2b3c44717ce23522b0c37b0399153e31086230a7114de31686330a7114d63da877e898f13d426384f88a1b0e1c0c6450b892a1b8457a44cb833a066c08144c985220312263c5db0a7113162a1841507ed12f643783d489370e243e4448d849209041df446581a61192245cf510ce63d2a244d233241622ec0d283d30c9a1bea243c595085d120e065846585d20ab2229c2e9019e0ab2205cf490813007c6f943d7804e3d3a1cfc0d305590e7618e91e287370c4466743998a860fda1cac3ff07a50e4e1b783f68723176c2f18444871f19cc218438d8f161a8a1bbc00f02110dae31f89e106de0daa1bacaa9088d063e2d8818f11b6111a1b9c5db0c790dc61fd86d486df14ec5ad436d8b0a0f8a1b5d28507a50da619a8b5c86cf14dc315853486a3317c217434f834a1bcc329434d87fa1b521a4c5930cde493a1a3c4650c790d1624d834387ea4b9c22186db088d0d0623a92ea8637040c2bd810a862f493c56f8585062b112422242fb82a2087c04341af8cd206ba0cbc19712050bde1bc8b3a85e719c41a742ef80761d7a106c7d30419026601f8098840b084410242df809629da042c03d0109019e1bd8066857310344db425584aa0732145cabb0885039e26680e681730a2c05c42b785fe2cb2144c45f17010a0e13181c884ff096c5eb42798cf62a220f8c679182907be0f883b303dd09c60128b20845701144ee4229807e2e8a104c6750fb1076e4f78a4a83b319d43ed418f8d06232a0c2c04312b105fe021894482fb1a0c3f4417b84ce26e20b1c673085903ae34380ea82b70e0c61241598af230820abc0431815055602289e2825b18344ba412587162f4a091c38b164d04860238960823f15f4413411b8ae6212208cc4df101d044e06984f4813b1a1c04e41118cf608d40d981b90002000c10c8b2b0559043e20283d2821b06d4000821a81d7012c22240e7899e0f82072c51b09ea000c96940bb86422f0205cc4cb016e217466340b58b8618842e040a18bbe1e9a047c28d04e102360088247036900ce0cc819b198a02343c2808f00660494091892524ce2e6a046c0a1198a023c0198123033206740cd81251386))) (q (ReplayFast.packedGroup 6 0xffc5e881cf03ae19846d24ca98a4614a431e4ca1852a07ca64bc37f0679323e0ef81ca990f18b42114c858c0e154a641c52d0e1932061fd866298ff0b243864c7b889e483a5a4c0d306fa2d2263ac32d00822d72638c0191746264c0dc4c698c060f8a633c3e3173615bc303855698c70ba462f4c618aae131a416c751105a15e427a4c5f83960a3c0e64c5d8cee3402615c25f03911cfe3e5873f0c120f8a30ac72d16fa15cc30a415d83c20572613c29b018d308e0d4870e8bcb15bc2f2863c98430d7c3d34a6f9842431453791b0984330848e18599218d30862ca85932199305e26c86a296eb0de4176474196ea1d025a3c38106f22d1a596c2c91659305615080d307c62e6c07f8149029a01044cf4c1386ba29a2605c51709ed17e618085f898030c04946445b85fa116a5f5c00b162d2f5e33a86e311f11b6612f8bd68b930bf436c85c924fd2f4e3cd867717be1e0430185db0b7505d608181090bce05d20abc04302ae00325a1c1d516852efe00f8ea0976f2edc5df85950b2e467a5dfd1a90b3246625dbd0c32172164c85b4bb5976a427484b859321292ed695a85990b2e44425d9c2e503112e8e00c81b6973b000c0dc49fd93fa452c8528599227d27f64fe85970b26428a4fec9fd214d2e6e06984f695d30e4457442338cf608ca219c5dd086616fa5c8c00104312e2e025868704312e1e2ee85be97030b240d94b7d85d21cc25b9d20718ee333a5b8c87f117b233c45e4b6796c244bc89985071f692d865b08fbd1f712d86284850522912d7e909855496bb033c0a28b4987060ac2118c231058206e400182ae8c1f029c30780aa968f19ec10e4b3b89be1baa597c335008e0852596c9a1055d2cae1c08293077d2c9e0f0868b03652c8636f8b1b8d3e1a6c588c363161317943d34afd8a3613d2574c56f0acd14d633e853495c7176c2b785ff0c792b3695186608db71b6c9694ac5889e10ba561c4db0d352aee17e83030e11121e4889289090d1b6e1f286db09ed2ae63d99120943f4b4c1f0856f143d2ad62098d7b0cb927e623083e091b3140c46c40fb85aa06da03cc07901f629aa3eac01113f116f626785bc832f1f540cb490b8006242a0c7c683031d0e5e3e88396903f19c440f43b18ce20ec236cc6850db10a2633c82889117012444547f1878a1fc23acc3c3240506160c280430eb12ace31185ba8eff1e6c3bf4aaf889e3ca2556c01f1d112aae70480151c8d2aa626d8571083909561328185008619ec12a4aa5a51a18ac0ba4aa38086086a550c00512292a7633c8374850b0f141424a9b893a0fd21bac04506e92a6629e8a978cd611f431f8b5b10e630041e5895c952b1e6c9554a938dbe19722e3c003000e171a548c66d16352a3e339866d2365275634189d4951b19ac53841db830a076a545c3fd151314f457e4a858f16087c350488b8d06222a18bc9dd062d064e005929c81bf064c06f41958a0a0faa06fc19501bd29d6282834894b315bc39749f9836e06e40ef823c92eb0bac13681cc89370734396872f0c12126a495c0211ca1139e29e84e691ff3e1c3358f7a9127008470e48758a7a03da3c8c7430e0d1d7e22792148d772b5483144478c5a1baa18bc31711fe0c5c52c80cb1f2225d465a86710b2e0c74927863f23ee230c27d875f103247ec567812704021dbc3c58bc70f2208941cb4317888e0c5c2828a59125624b433883ea888f0c5c067889320010c5e52c8a75062e1414223903f20ea19c443a4447946e207218bca7514b20c5c282844713f20fae4f68b5b24160faa223d04b0d76411218bc0070cfe111c18b84a314ee19c40128f5c94ef00947a54a758a0a29644498a7714ea29fc9274a838cea1a8253fca7f237219cc8b54a7f8ce219bc8af4a779126296453b8a7b0cf20c5a53dca7b238e19b48b54a7b8ce219a48b24a778cfe29644498317207a19c48344a758b2e16548dc4a718a7a11f45dc4a6f8b2e46e2531d13b0cd244f2530c79b0d35296e88a866922251dae3d5876a94b319ec63e4893801605044494a4f8f4a1a8a524c247117d278e33789e2948f0b240dc45c7994a119c12385c71681031614d80c4948b18243e1472b8e861caa44fc595113e221c5df450b89520fe4525826f07ea15c428584249127002c4498a438cce190a520c9f9208a19a4825489391260e4c4d58924947f1eac17949ab8cf231f2449ca391356224a4f7c2c9168126ae21389ef0725224e44989aa947b13742124893912623fa51cc00b0c3928de339866f209528d633788c693ab1e6c4ea4a3187161f2a516c6730cd64112515c66f076d2756387870907222752513c6691585263e334898e944b4abc92944478a0a111c2214a1b8a0a127455e8447888e11242c28a1a94431e6c3874a1da2ea19b48ea4a1ba4b62e2250bc01d091521762c98cc110ba13aa50ac1e10369284e82286691ced26f633a823513791d961238764942328448c0866922f52846338866d23b1283e506916d0cde4602506c6710ce64742502c67b1409282e8bb866922e1278e2c989e318e90eee90c83ba8f330acc3cc870c8c2f140c30b4a098a1247322a0c8a90a810ede2c983b70f19281e0118f42940b000c003823514e9280e33785931185280670c801d1e8d27f62ca914493f319b4338908a93eb27d4337866920dd27d683a866b2115) (q (ReplayFast.packedGroup 6 0x112466b8c3900622f52014c19f033603e4646802918d6004c01c8852930306640cd899c8053013c4da804f00522fcc659819f03360674669815313022dbc4e349f381a216cc3f0402981f232340148cf317e632cc1d783a7056a335c66780d3136a00640dc89f3067a023c2d8845f10a127ce1e08434936b31ac0148cf3199e0c445f98cb316c604846828cdf0ce210ac66b80190372023c2d9804903e110ae2158225199126760208144805303e40144987804a33a24bdc19f033606744ce898701ae25ea014c63117e61bb431b84e10a6632cc2838c8d187200a4669812116c61a4441f4029987200a4348c1550d2100a608e84e10c52067c318819d19de16ec2ca89b5005227ca5fbc0cf25ed101e203808e97e7005c06584ca97a318dc0cd8631033a041c007852f019a132a5a8c23503690ee61da83b903e52d2e0cf8199158305fc4edccdb003e30e24ecc337056126be33589ae8fc306640cd87e093af089460649cb85b20c4490349798c6e18ec1f389789383067c0cd80698be601a40404979883a275a43fc2252459083e342820f04ce3402421c45f07c11ad61ee84f688a71cb435a865c84b318a40cc819b0c62002400583c70b72051a048d26705dd023e047825901220ba40e581a908a60ab44ee82ee84b3067c0cc819b049e210c43f82ef0082034405380a9028a051c12684750622161412c927319bd09660cc819b049e21fc1778041108603440a38585028a0c44047819f014e093412c84ef1ac636bc83a8a3f1b5121fe9228843849e20fc17c824f107e023c12c800924cd20fe3148199033618c417785b9019e1f8602081468e57121412b86f68d9b121412b89c08d2f30e4348c02119d1131e33981fe811f336c047802719d1023e04782f905df18a41d78631074e0bba047c08f07861a4430e84c68d23023c1e180230c3a354a320c3c30c3913be0cf8199095202a2263c19f03320ee41d38273194e0104053408f878618a41d78631074e023c34880410c8619dc177c33d0b7e00ca047c08f07720e9c3528273033e0664128c0a7191902460cf819b075e0ee4125809105de018c1e0801304a20202178c66d18090bbe0cf819b000e2762031c09107720ebc125819f0336018c040800904a300ec933869680c733bc00283b9075e092c000884305de161410f8ce304a2187402786290332066c31d863105e2131c32192670cce1a3c3458697028a0c44277864109624b9c2dc853b0b0a13b42a5870f0e0e0acc39986cd04022104423883f11da486468292330862018c0d38d3680c7018c2428cae8d9b35b46b981af1aed19060cf81990152029c23a83f1049a10c4395927310fe35b46b988bd1aed13be314819f033218ec1fa866108ea12c40e78431014e21f4126923324e6068c69344c7800218dc314819f033218ec20e84ab12f202a41ff89cb193a365c3398257090a19040ff42f1800a0ee41d7824b10860bbc00786370c520ed431d863105ae0bc432192670d161a5c2dc84c70a96114c20e81eb0cc10bc61da83b9075e092c00780050002210c1778585043e338c30e86370c52067c0cc819b0c7618c43a7892f0d2e16e408e814509de131c188899b0d16197432f83fb083a0fc40e780a919ae068c178882f0fc235b2178c2f103461b344198485243d266e0028642925f001493342ef87720ebc497824a84a3187461f8c4f188a316433982ef1336069c419882f243247ec12884309337311433982b3055e0c441008847243210c42c2892fa4ce01ea177c19f033211d424282ee90870ee41d7824b19c6013c31b863b084a25e442184051871210e1da83b9075e0e9c67b46cd9956142464446978c5218c42df807a812302441d783b9049611bc6714691811e3232177c0a91861093e64680f9803a30e2048c0690c6218ec1e48473078a03e201bc03712f5023e00e8023188501a6123806880f700cc31b862903320ebc31d83a7067a033c177406980d201ec047844908ce1a5c658408f8792087c22486290c7618c42138473048e08ec348869700d2023c11380911a4e34b412c8ac1192612b423f824f049a1b3212cc629033e066431d80a7015209bc2554091844e013c0cf81990c860964048826f014d0246352863b079218dc20e84270c52067c0cc84ad0d9a09344218661133624bc49089531296024405c499b93962d441278ca308fe364a421c1cf038a2f444e586731085096621386290c760ee41d384ab169609dc0e481cf03462f44419882f139648648fd8673161e09461008585062200ca047c6310c760f24213847300d21a5c348823b048e087c22483a704b2266c04786cd08ea276c6928d2704a2324a4edc21f076a0ebc1dc83a703d62fcc6a08c4513b610141fd86611ad12fce33988b3062229b4019499b8c6218ec1e4842708e601a40cf81990152112431d86310792109c2398247047601a412c821f08ea12a44cd824d049e32d46934259833e06641dc83a704e6029c10f83b507722b040f582589583349c69b845119250966314863b084e12c41dc83a704e60ed41d78bf31ada31146a08c99090a09640e88ac097e719cc5fb845118b2354c606925f17e52fde6538c31192a094c5fb8c0c996b0ed41d783b9074e31146a089cb13b532c610f8d3119620f0c006831701a63682658cc4f079218dc31d841d1b16) (ReplayFast.packedGroup 6 0x10a2529c3ff03a24792523c3fd080a3a2a51dc5a119351bee03086fa8bf741cc2a5905c820b17ec0824a33a5163dd20aac15509f1288e2d884f6943f147c27a452787c6149c5cd4a05819e0abc5d4805e93e7011c98284cb06d127ae1c5884c93bf0a7417f819893b70cbc3c483850561271e1d083ad04ed270628a8c72936b1a6c5f6869e936300041f249a1a48e2de41868bf917f926762b8819a93270d640cc4029805235424c3c30d0331143e28f850e930b0a7432c8a508d8b158c1e592be8cab1954362498188324b4a2c0c74703350c3e1878581251901d626c807492ff0d4c1bd819892f706e40db82a90ac315841a24979803207240e58ba312ab06d41c085c8879f011c1e7419f902207c40cf8842922b14440cd490da4ca12d411448d988c20a2a465c4d3184d2306267819a8a9b153497348b3a29a075c87148af89aa2b0a389ce470e263912437d04d20c210147104853a05640dc29e902e892b12540cd4849803e38b241fca3b034d202633988c28fc323648ac85071f811d063e7915a8de3211c40c812688ef0a5434e42f585ea11dc3788740860f0c1c08a47d5819a005c28e85e48ebb16d49828c1516c51d5e30092e68e7b08940d346db8c0a182c1f146d78d0a1a043e446b5866a0ac22f6c669090a2dc42184365863a0bca0b9c5ed06ca05ca34bc4cd0d23105c1f0462f89ea18bc27c463d8a36179231dc01506e518de1d5830502e918c62c992108bcb179427a462986a60662014c029165917ce0148bea8bcb00a436d45c9805221222d3c029143d15ae0148ca88acf00a42f2453980522caa293c02915d113be0148566899700a42e444b580522b8a22dc02908b512360148c7088e300a4550443980521f52203c02908e10f6e0148914879f00a44bf43bf805228121a1c02906850ee601488ca831f00a40c7434780520d1a1dac02909190ebe0148526813300a404c40bb805202ea11ec02904790bde01482f6848700a412143a780522f021b9c02913410d460148b16869700a41a542058052081216fc02905bd0d16014899280cf00a403342b980520ae2145c0290515017e014805e85df00a42d3425980521d72128c02907b5093e0148438833f00a43ab419d80521cf20cdc0290c79066601483be82fb140c1a8415580524b9c3008c0909ea15ac1b941438052117c1f283df00021044207840d05120d140f8863d0bbe1a6c350829914a104860228b8480eb01d460e40f9847e0a740da40f5808a0a2206bc041030e4a82048c45f102200041f0408f88fa2ada03dc45f0cf21a6a034c0030d69018e07a88ae80b3087c54a4055808a2baa029c22519923132028c44f161d00f633784b4806719e43504029806600a4671831701a633ca019c033005300a4127403380aa33bc0198449033e066c671844f18d602241238052805301545a5802919fe0f0401984490c52067c0cc863b011e2a54177883f0082146c63c83df01520fc430e84aa806700f4019867919dd00f60198b3119dd00ce213803d011e00cc0289267001200142f94051806600f4213808f005233fc31d86310cee1e6c3508b9308e500ce213803d011e337c0148cff0332066c177805900f631ac06781470002018c01e842705de016401980cf0fc232341888d0519be01440148cff130a22cc100859308ea11fc4238cf319d227845cd83f509f6146c1fd83cf19c5016601e842705de337c02886290c6216142dc8b0f01a2221c3f280591302093a02cc2ef04b2337c0cf81990622050c101824d00b20942031c225148e335a02cc2570c3a33ea028c67319be19bc6828b4b191a4a741e18986807b2d2c12740298dda00a40288c6b00c6016401e823b0be501660288c6b0dda00a403180590072093a031c3b5075e003c99b4059833e066c4e085f3080e338a028c19f033203e46468ac100aa33bc02880f9191a00a41598cdf00b2255466b40598ce6067c0cc8225034e20cc417921923f608042638311049a00cc4d880ac80ab03e402a8c8c80a303e4646805100ab055434b405199661bb4014804f056618dc0cf819b0c7618c4677805519c614e42398509089e1b5c4d68a5319a60144090808f160d015602a86ed076a00a41d782d701f2323403481a900b2018a034c019036a2d4404740638782067c0cc83b902fe024202cc019142a276a02ac6ed076a00a41d782d700320f0407c8bf71919014e11d80628053093c42980290dda18dc31d863100d2013c2658cb30a72014c06b847300aa27cc02c40d7833606745a68a5301ae27aa02cc0530052338c4298cf3062e49742c287e080ab00a4671885300d2014c1ea886f101221a43fa86ed099632cc669815300b230e2029c6ed0052338c4298069099632cc31b86310a7225ec0cd83af074e1124227805300aa33bc5198a23008a19e415a84450886335c2c284a3046a33ec66f866d0aca33cc4f9817d067a333a265cce30c6e067c0cc819b0c620674083852f019a132c00080a9187211d4277844f0d2233ba277c3d510d222040108ce902aa13bc67788c119f5214e0148ce30336067427d8509121901a60148ce30dda067c0cd8c6b17a200e4659899d19ae0ad4429815519d201a467189791871267600889c090a71bb40148bd1196618dc318853919c614244bd8039033e066c0ce89df1696023c4e080890022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96434d8291066603ec1e083c5075201f41da847306721e7207dc00b001203ec121808d14d60dfc1c5814480fb002c00483a506fe0e2c125807d02890cce1e083c50cee1e6c3c0877f066617741da847285231e6c33b870714420c24002835b04b20a4419c8780852319dc34d84d508d618cc1848291033a19843a887252609065e4a7894d129624ec49089530bee156c2e886ab032d00de0e4895712e225944a089370d5600da148c3090f720e243a883a91599096633b879b053209640cc87870f021ef43df87b90b460a4431986e50ea10a462c086ea825b19dc3cd87810efe1774302813f0b75001600286770f3604b43c088790efd04b651080050f361c1c33b869d13d64c1433b879b05420e0c3c387810c061c940968a30800b1e6c38386770d3a288400282a10f0e1e0430183850e4a1f2c096c6e306ed01ce2ee85ff03350016510879b0e0e0c2454a86770d3a499c03984ad000901ce1e383c3078a135c33b879b0aa201cc3c0812d0c02287c25586e304b104b600480af01520a444bf407389ae0f141e085dd08e60f1c0058009025a180c3bd80a90b7601cc0a2455180121dfc5ef812d06a60dfc05780a905220662256c3c7078615542b985510e461dfa002d26707860f1454a86770f361a7426b8629095a001220dc57d0835001693383c700160f041e1800500120f1454a86770f361a7426b844914420acc16282cb178e4c14158832f0be60ddc373829d05260a7c03f8473083e17746278a250d8a06f4389c71312a2258a0dec93f128606f449a495187820f0c38984e312bd1b164a7894d09c62542314ca950cee1e6c34e84d70e0e288418486c50dce18a43018781065e0dda362c6230d8a1cc43a846298efe2f7c3df86288d8b188c3624a25a03640bc82f905114a6389250fc5dd0c024ada502cbe50b52066a382c46505d22f52175c5ff0aae18ac2df4047808e0cd45ac8a0504350b8e17582e30331041608284f486ef0afc1628198826f16d49538b6306724c1438291f501e20e1433e8c9f0e7d03a616582af143e147c074810706ee04dc2f092c8917b1a0c2d8843e909f117c421857707c9019622f8811051201923b9c7731725169e00185a707ed1bc6334884f04ae22f4420461793c2227430b46398b2e289458e4635903e0c7437844cf8c722a1431a4065a6ba0194267856a8c6b18d497a45c7807e00442e3800c80cf2b5c0338100989f0f0c622cc032055310e198819880eb09ac021821900ea02aa61fc075184e279e26e83e093330a3c1c081c504e51d1619b927f000e0aba32ec5b30092110424c848f09ee13e44cc856f0bce066a20ac4110cba10543a289a0934f0ae41f2469788221a5a459c79b0d391eee3b386b2870f02a41c380aa8f6f001c000863c8eeb1dd47ce90570a0a41ea3bac7751f32142482847758a0e140c7c9471387d221ba194c3290f011b163db87bb0ea20ecc37541d58e4a1dd4158403787820f0c3f080370e2610141ff9108806f391487e81d521bd00d626085cf0d8900c60188037134d00c601a803113cd1f863f088b31cbd1f860e881d31d591d063f0874122f901e61ae80789873033c0144c3180320f6a549c5710ae62a4a60bc6090efd303612883e088af115c0cd41598af2056496582ac95631d0c5588663053a07aa604c7a50e0d1dfe33b877e980b2f541cf4bf38a3613da5f6c48f182103d607a8045075e124c4084beb855a2f56903880b86a6163c62f8bd489db0594405413789da04dc0834be9808a063a5f2c4f909ee2de62a48515033501860308be48c73141c15a863890cb032c00b82c716f10206040886501052f565a2819897a30ba49824bc1899e1374054469787ee0fd434b85a68c630fdc64283f480d3146c1ef806925a512963378630892b129424a44d3867a0aa204fc4d3013d14be2f3852e973b0b2c1564a8b8a062a2a0b6c16d063525560e581b712aa07225c2c2c7055e2de61b982ac96df25d462f819894330b8418d4483858e120a3e2c5ff0b7d1d4e1bc8383028905ce04486a125ca05ca361c03918dd1af60f381b48d2b0bb40ee819884c30e9417281f280e32dc41c480710d2a1af4361826103320d541ac869c8d2b2e141c48b7114321f244e487c50c460ba434a926d0ea60b245ce8d50943301c41c48b7905262e143bc87750d3901c61c48b7100e22e1450c82c103320a3c5b782b105d21f1449781b496df0a8c62f4a1985560abc0e28b6e80e30e245b8826103320b0415582af038a2dbc0388a189757002c93e4b8587122dc41214b79864a0cdc0cc827316e30b846474b6f80064a52486d2e7182224325a6c0031697152c0aa48a9a5ce302430085db162a066a37ac67b0de9116e1a9845a8a7f2184454853e96631804266819a89e71f0c301860909e52cb62be874e8b4f181c2d34b2b88e2190a58bc03f031d29662bc8a58960f097c0e34aeb913222045d54ae9866e0276157809d05612b0e5fe8c0f082213263038ac2813f027c26440e7994a4bac30084670026210c07383e50aee2cdc0cd40ed8e6a03b2568c225098d10b6242866b089e10b204ec2fd013a0294568805e95c70a8468040fb802a03ea561c01707c24b4c266856a86970fd41fb84cd06952b0605388cb015d137e26f8c1695432a841fe8d9a95432fa48644999828e26640a644298a76) (ReplayFast.packedGroup 6 0xcac1a282de8b77240c2f485df0b75103620683df099a304222bc4570a2a22f446083e094d3104403444ef908e1fdc9024463870e031c94d83a5246d115e22e845688b319e4231845900e613ba4e2c6e517f512d60638c2702320ecc60d41178cf2050c22f8bed096a07c421f800107e2210a06ec5ff0c0e10fa06dc4fb01aa0acc06e80db0e1a1c3c08b8bdb1389299e1fd80ec94a708d45864a318a3600124dac50919c1076633a876304121b7c0ec826b048626d2512c31d0ce2165c5334a218b2e19c418e8b3d14ce22643d491fb0da209341d84a1f85ae0ab21a9c2b106a60ab23b0c5a50ec127e6231845903351af635e819893d707740ef81989327170c4c4c225106a1f945d24987808a117c42781f107ca2cdc07a853292e3046c1818b2d07ed25860768d1317191d261648c7f1aa20abc4b0874916e925be1a88c5505c20b940cc8377055e0d64387496da0ca140c82f486987aa2b2443482b323f62f64667496585960aba4b1c1a7159220cc27d921923f22e6a397c0070e5d257e14a898692b70cac0cc495981a62fa24abc0d30786073415882110c85193e335864e872344dc2c9912e84d30e442bb819a84bb0974134805f12fe2a8a3edc6db0fb5254e19081988af315e40894951802a2e121a7c8b5246610140eb834f15ed253e00f8dda929b2e34774494b899a11ca4a1c2af05622dcc17e83a105ad05be161851902dd25063d08b4e9277140c54449378332030c3d08ae2926b00846ed493181fe29a237ac32100861bd40cc49298096149a297c0271e49040e0848103162a14ba445c5490a2e066a2dbc377018503c6158878701e219f457d40798006000419c8b63111616dc03c814c924714f4543491f9026247a490c2e911b9247e56592e6921b0b0c63248d1973603449038ccf029a305460948af8c2e18fa426c50307d520b65d08ad09017113c339861b07a2073c42381c9049a2b4230dc673089e186c626470b8a0a165492e44f581a613d41cf870b06061c9c41647e18566489457147258e4a0ab23e8c37b132514fe2fb83e90aba14fa3e6c041015d1f2e26e80c68f7f0bfc182839e8f730e943dc47638cea1d8a3dec3c5245d1ce6242825724e5150639a873889930fd426483f6887b1e8434e40c397c60ab417081988133000c003846124ca150404c80c3162a103424e84990f9a066a04cc099087a24322a6cbe7088a118c0cd44a18942066a2a2c5130a8a13c215cc5470006001c1fa854d0572066c59b84408733103c1cc449f893e066a3dcc29b0c1d102e20580231311151e2078546840f0c2c103479d938e1c023c8c3a303e91dfe00e8e1e8de71bcc41d477b856a2a423b5c5951075042e1318198820b041408547618b3a066a214d2e707f610a23a3c7090e1e15e4965472f85d21c9640582b08e470e0c0c447139d7608947b142e384be0b8c5b746c583ae069235acbd3000901d634080748cbb034432e469583421f8231dc2ff0d2918a6337876081af189406b461585d21852304c67516410df61be8b0c8c0319a43b54261874609822fec32d16b917ce1bd82428bbb19bc4684035860a00d2276c0c909d9171e1e285c68ba3135405140e9819a03a22ddc51b18e5168e06786b48b030b5431d41438cf2050a07cc01901f115f633d8ad28ad30f144ac45518596320a2a0c01313f110ce300843284630c8411845358bba2cc2256c5df0ad1106e39786090e590ea63ee846f048e02345a08985254a0df2062c4dd01890e2e2e187e505e10e2657681c886fb0f3400c83e525822be435186a10cea2612199c3c124ad0cc6001869681b3000c00380af01520a4406c929a852f15cc0cd4291800e2f04950427b8ce6451212cc6070c121b42125c0271fc50906112813c845f134425841eb8ae213740cd41978a0a01da0c8c29f167505c61d6827281f7009c74640d989b20f8203ec2ef09f100de2a08860800b00149334035852a4b42002ca21000a0d6c3cd870706120acc33b83c500120f0c1e083c700fa03ec06c8171006a14ec0c883a50532090411f828d052a0a5c34d81c90892096430781bd0ea214d413d8037144a1c4c0cb41bd8c5618cc23941918612066422d837f0efe1cc43a8862b156505c633b87870f02180c2dd862b0c5a17743a8869b0f6a04b614c86ea81b322bc20d40358f3628843838309000a01f41e383c506b619dc01a837d03320a6434d884d025900d63cd8a210e0e0c24002807d06b619dc0c8822f037a05c434d829903320dfc08b879b0e0e1bb4256803512ce24a406c8922837b1e6c184800903d608bc95183c707820f1412c877f0496072415084ad037a313a12cc5dd0b761894239422f865e0ed20c8c2cb144103ee3cd8a210e0e0c24002835b01f60a640cc832f045d00d6498895b12da259c4a7896f032217f401a422f81f61e6c36f8791001619dc68082b0806b1f4401a40fb8f3628843838309000a00240f583c1078a19dc34d80fb1846090c046866109aa11cc2ee879d06fe1dfa0f5c35b0cee08bc0cc83310f02092c48f40fb8f361c1c3a3800514420c2433b869b01f619840ce8295254607ac203858f0f7e1e0207dc3c10786135420e407d944200141ad879b0e0e0c2433b82590d360a44199824b075203ec1ad819d035201f2125c38900bd03ee3cd870714420c24002835b0cee)) (q (ReplayFast.packedGroup 6 0x138e33584e2899700e4931411b8236132c55483708997046c3268fff2006132c3d690db20060fb62c9866f0c7e484444e83ed0f1d1eb65d2900e8997132c1b8478584be3122265d0030996279a271c47d152e0fac271921089970c5c3c2820f8cee0cdc4ec92a9055e083c265478597b214f403b809709f60014805464d8c9a400202cc6b506220162326cfff02360be480183c3201e193430e90088c9b193439bc485094919362c98317098618a444e844f17122f9a1decad513da0c4491983bc823740141b887050235172e17489d88237401408d900c8abf19bc46387e50ed2233c12b88d5114e12143dd453582fe09943c28c4682373ffc801811b248a14d459e84fb201e19bc2e54535878e05041b880d317d60b9416c811b248a3fe48039003166e2a1429d8b8d078e18742af9003166e2a142a1854901a614d427d851703362a1429d88c716fe2b7c36a883508920fec32683f503460694268821f05661a8c38e8cce8abf43644c7855e8e3b1e9419e4601a16a263c85840c18b3e326a059c5490a86066c548825f018202ca107cb45041e072412dc19d042d083e12d820f0f4206622e5caa10da9171605f83868af71ee4380455fa1a22e3486b411ba00a046c7ff42f588fa15ea08dc11b18b23fe41b8900d0676400c8078b371ffa0f1c069861d17d60b6417a90cb004238f217ac6450f56170c4c78769246a20d429d88ed120e044c1f1871d09f61614399855f15be1b54300844d07f60bd42e586628237046c802459b8b8647f441a8311034a0acc154411ba01a316408d90c306e20f0c0698a850c3a2fac29d8c4d21790c7e66e84c501a62a14445896e82371e0c7fc837118b231ac80184c50786034c542861d17d614ec2a4811b05b22ad40cd85c5063e40221cdc44f044a47bc100839b12c50c7e59b898f0ed218fc4638b7f21b2347c69090b511da1f9439b872107a21ebc3d6844b116e218442b88ab0b36484435691fd098e088c18f4c6b87861874069835105b24024542853b131e403a62cd2452009313e1e3861c910b19bc442838e989b0b644c74c238336104c5584c1ba49e13ec5ea4c1589962762609c47d09493036237935c8a8b18ac31185bf0a892fa65aa8ef697cf3e2c76a852d1e892f6e23a84a497b319cc7fe4059800a13ec8fb8adf23f6112402c8200801300244ec4bd5a4520f925c3c3fb170929a63148bef069103961d292d480d3146c03480e507be17fc5c344338822146c5348c0f08660f7a5e9c47d0bb91f161e081408b770f0430e44f18a362bf45f985bb0f8907460e892e8881b10342784bc7894a11d469d878e974b19bc5a74acb86f20cf41d582ec841308245658ccc970b2d741fb4b75889e0f425aec53b0f1d2d3e29e878c8ecf11f4327c2530cde47f490887670c9d2cf65cd82eb02252cee2278ade906f113c360437196763fea106c37107e504f63b488ed119e20dc3d58253027a1c7435791fd041a070a59dc01f1c2d2cde33786732169083611183190419064e227921524f22b7a004c19300110e6e159839a8013132c004929c966300e40c144cb866e132c1574aed89f616145cd4ab196620fda549ca930c6123f61d4867511f91a260e6807116050d2e1a592c08a432dc41218b8086ff0ba41e081cb18c6190c0fa83ab168a0c341bf82aa882b10441e086430c62148420a868907bd16de95485b695530c5c4e9c2e90e491e6646389ed0daa20d445a84fb0f3206923b9c50300ed1bd615782ad0e8e0c443c5876c8aa307240e5824d05b21bdc5de898e8a5b003c3ac445386ee0aba210c1cf0392072c12682d90841106e1e087430c862ac433183a305fe0c1420d872d08a6274c3b987c886ff106c1bf40bb81760cac37a41098196005c2a882cb0a5a042249dc3ff12751dde1648d51199e1d1c1bc87770f4a044419e45f383c22dc41648b81199e17cc6b046ef90ce1bba3bcc015058e0dca36bc1e10cbe2aa44b94535920613dc0028aec86ff1cb41bf87790dae325a278c4f118f20e6429a92e6881b152c2a485430a3616ec206819a96632a441fa4b218a962a1257dc54f258d2bde00c86968af719a437b857b118d2bb62ef85be86e70e7c1b98cce95af0b942c7887684c30b246a8874704c218ec569c359055d2b365bc8630959314f45c64ab38b3e302a44dc2571135078e0cc81e305d92a8e62692330be1267672b80251bed0a5e2ff8296861f17fc4ce4109861e0422548c54307710e461c8912c8c1b18343e149e7804239023b0c0231ee51bee1b883f48d9f08d4551449fa51229f2248cbfd181e14ec23a803c887f140c37d437b848e1d8a0b8c37b02e20cf21b1c3810d9d094633f843f0922127a048c4d109b60242114c51b18f209441ef40818cf201ec0f883630d3d00fe01f851515221474114876113ce0202114c51504512a462d9822987c630341144a89882e0f7a250c6791635124e24984a086c70d8c0504a8797ba02421a2c0490b660d142204a8581a60552535c5770ae2044a4e0c6210c4614ca48ac59d13812306839906d0e6a41c226cc3e3022616a448a40a385361364051409d81a602723b0c5110ec122f60a9863489e3146c27847bda53e240a32ec09900261ef21a3c0450ec2066c22083470fae034423142df85be02721a2c49d0cb907ae022838703d60fd216fc7bf0642) (q (ReplayFast.packedGroup 6 0xb645a583c713ca179c4c781412091179e0a090448a973d743668f568867121433289cb0de1017e02f80d302aa0f1c2a5861d086513462cc89c28867320c819405f989e10cc213803d00be323a258c5df0ace2e6a02fc0d316962fac542854300be0c7c184841388260fc45fd86b7044d104e1fa84130cb2089c35c81c888272bd40e2865e80bf034c5f582e505c22a142a485431696109c02f83f109622bfc4fd84d116162e6c4e28ab50cc21bfc0f188290d45017e21380d3169630745f582e505c22a142a485430a760fd42098c0103361f5c2f38c0b0a2e177c38787070f7a195402f81c88bcf034c3eb83fb17d60b9417086730bce1ce428c8c9b02de177c2f081e3020e072429c805f80be1a8a39ccfa120b61f1c84745e781a62fac16c831d0b32179c39c86cd931e3d6a2f3d2611ead10ce21985e7203919963398cc111a61b322f3c6730cca303c2f3466581a62fac17282e1150a267c2a485431696109c23a83f1190a134433282e505c23222332c99f0ce60c2433281e3064631941ae8a6d0291179e0698beb05ca0b84542899f0a92150c5a583f507f6104c0cd85a1173613ec2f3814906220c8c0f181c9049a080c42389e107a64052219c433078e1874647ca8501a62fac5a58c5b85b214ec502d0812106263c84245c9940a16845f244d585ca109431684d509b6323c1578c2118b6172401a81c8991f0b8419182f70f4e1a8c14a828d039110ce0698beb05ca0b84542899f0a92150c5a5867308660fd460783fb0826066c2d08b9b09f6179c0a4831106460bdc0f18c550392093410188470fca27841e98c8d8b864152219c0d317d60b941708a85133e15242a18b4b084e0fc464284d1086633b4644c66103c60b146324c858962066c62a85a105ee06640b58148886711d42688665039e078c1918c6505660d740d281491066161421949a18dbe26820f2c74f19da079261dcc3b1c3d31060688c40990740e47a4872b206d31062d08c0a983b2ff4607854915fe27ec25884d104522682368c4fb15bd09ae33e83f90da209643da8b5e82af2e34880406d8786055c2548bad008609ac62080ab0432136c0368c1c9823125c6084c79803e386251ec0272361020e2378082870f29ac51e8549070d31ce7f6852d1e5931c60018c1a98df033c01e4c6b8b2a306a62cd1f713da47ec91984289893007c7374c2f803e381a611c1d325d1305e6a7803c97d315948324be7804e462a5ecc54918452f560138aac969f17f41da86c303312ce601382f91f4d2cde00f8dfe910f007c70e45e3803e3812298c5e30a6113be11284ef15a106fe41a87e5037d046e08d8aed110d2c8e00f8e82962b007c74e4acd8a7a2c8a554c53d20b12a86013904c910f19cc562887d110e48cc3f28428952f009c81e49e7808630524eccb39029d1df633b8a9511661124369877c895f12bc35849afa41a058a4c3c6d3185d25de92085b5026e2d8c98283390eba03c417e87a105ad25be23e89ae92c7008c6f9491d9eaa3d6c5c68f58916f19cc10148ab803e388a25ec44f097922961658b9d0f361d1a445c5051fd51eb633b87ac885b25dc21648618a0a140c7f74857804e2ffa41fc02723191fe634f83fb1c7501e602480cf00f11eee00f8de08f5f008c6fe4079878a01e40064075894601d402a47ad86ee1b8c4594083876a020a326c24d015518067be87e91d7515ee0118f4c8adf0114032898681eb03d4002451d8f360b5a272c1bb0815115e2d883e3173615bc34185270002117c06e84568993008c7a5447f839e4ba2219d219071d10a6112891c841b11d4106407d81a62acc3cd800509f605642898709056620fc10f8a951166135c177819b182e01f208dc673044a113c434403d82361f1401e4415988e0994021857a86131d3c676830905590dc66238b33092e309c0ad817e807b10543d6803d06e210a4801900f20020ba42528c1308fe40245258f44885300f41b887052009105601e811b06e20dfe1bf833113a500f63d68415007a40348018b3720022d3c8074415a01a00f43d6811b06e210547fc900520062cf428e900b0b7640047c59009201e0ad417a4415807a1eb408d90050a362cf201ed00d02361eb48018b37086610542148601007a1324805863f118e227441a84e50b262e142b283fb1f56335470044e59c863eb443090d48993046c2149003166e005c06584c907f619343d785930c7e22742528bd508ea13ec27292e68f5f390c66a90d48c9b400c59b87ae807b2ff45618c0f0a7611d401e863f094a227460f8fac807b00f486c4601966e42d48598e330b26180485781d70aca03b47d283fb099118068598ac30aca3e92214c4e106e2400c59b811b213a2ed484d86012132159425287691f4611d421484c88c0310445618fa315d620ea20ac11b0f5a10cc2709003082a3fe47fe90071c2e2cdc0eb92e9201e3b542c98013183510ce3d6811b1ff2400c59b83c106e210cc300900b0f76215c3fc88c7106a193471c8fa9219e21860eb81348c9b2a145f5853b05b2193242bd00317fa104460789c508ea215c45283de90af10445fe8b1515991eee3ea8ac3099238e486783fb19a9180685680d3150a18745f5853b05b21802219d005086610323d7ce3f21a600740eb8f6125d22fa23d6cccb023519368069007171a402a08dc11b1ffd) (ReplayFast.packedGroup 6 0x6c212861d188204aa212c05f07c6044c3ab851303360ee405f80a9169221e45b9412b80be01042a185491522066c05f80ab01522d245b98273027e04ac1468b9b0da20222106c3e3041a044a1b1c05f007a316c2548bad07f20fec535842509ba136c2a4862d06c616fc18887db173602b427d824d07a61c641014c5ba07240b42689032971b034c02f8a850a161c9429d8beb05b22e34502c97b14092e3602f850b17d62a14069872501662e343cc8c5a8b3f034c02f872505ca0b8454285490a86142c1e180390306167c20383b518d22bd457984b10d4502ce069805f0e4a0b941708a85188202cc641c2f708a52e36069805f0e4a0b642858a850a7613d438b894d9bda263c6f844f581a6017c39282e5150a00e42cf8c690c5a12c427a42ef80fa40a4069805f150a142c392853b05b217ea03ec45911662e34177902d2062386c339840503ae03b433b807d20690bbe069805f150a142c55980f10e4a14ec4f4803905b20bbc2e2c94d1dc9167e02f80390a86152454885c503350e1e1c3805e85df034c62c40f181a6017c39282e1150a152495481890a8631a4061819905420d7c078859f05de2f045584c6984be0a3c0e44b8d81a6017c2c8905320522a1455987250a760b644bb4ab381a6017c3928ab3150916463368673225a217c8cd445981a6017c22c90dd21de2a1428581eb0e4a14ec87890eb05b219ac5c6898f21e62acc87a445998d207ae02f8591093a2a1422c8af10c5a07aa634c0d300be409c821903f1c3a2a1428581d70e4a14ec51682d912c22e44559904688431084285866495672acc05985b6983b28dc81f4c018ce62bb62278adf15da485252dc673073513d61bb851709e917a60c98f088a43148452d4345868a17a232ac655228219a48a24a459cca330472f460d948a183497342818f520a025fdc54b21d50336066926e868b3104068805f0b660d14558929909ed25f63d5897c8bd3017c022849d137215240f5859d0a2e11042f4890297d719cc5054ba1a0ea40945688eec891f131402f849d1372123c2a483468d6f034435b805e96d314ec5b486f6954f1664553461b953a017a277c44f0c362e842774bd9889e20025cec59915a92e4655a9048902f0c748ef4095a3fa48d440b80950251081e103928c95f7034c0f24a0b95f6282c33691d691ab0c7446a4b79a0662b5481c448f891e336222cc5b3068a01241f1854308b11f0e5228c690f852d362d980490a4d1b4622486d080bf017c473c3c325c117ee82a898f20b5017e320805f1ea217ec02f88e68bf7017c1f38a85169a17ea5a8c0d3041d2d3602f8a850a76034c39282d920de263c17c9074926327dc4984b4b8ad240fa585c6710e2d2bfe596865e95f719c45054813932641ba3c8c669132509d662f81cb0f2209d21b1c0d305622dcc4098362933f267c1584af58c5a14dc2df8b9a933f267c0a44a1f85da287a565cacb15e9250e069894295eb0ab41a982d707460cf24e5c3e315f6044a48ec1b7194206e2204c67b046a2e445a842618ce619bc8ae405f84c2102402f46658ce619ac33791868a9719cc33790f4881b109c20645218cd619bc88d440d8cde23fa130c02300bf034c2058b4b0e4a0b9448e805f03cb0984290405f8816079448e840d01a62d2c320872505b22a1429d83c305f2050402f82270cce152c4e58ab515ea38bc3328e2895eb2bd41b6905b0f32409257ad0550f32407a55ad04b131e4112543ce15131e384249bc2e105ca24da48ed2451239246e069872505b2246c5c690231dd6046c8244a6d811a2d0416089ea93a30a540e4491d8c82102c069872505b22a1429d8b4b03ca0f0c0a086430cce281448e897b13974244844855f2091271613f819905820c84667497b971a421c4c7908e8f3b0eb43ce4977a0b22e3482b496583320b0415747e1855e1f84158451f8a3e143c2a186f105962742106c4fb0b0a08349084951844a2f2a3ccc1d7080a1e62456c44f115924c60e681c905b2073c4b0491ba042411c4c48ee8884319cc3379128835f47dc56d87350f5606bc210853b250a47fa219c6731ced079648d81e508150db621982570a760db42f647638dbe19d43b1869b048a1e9a0f2c3c303c2131493681c907b62d342f98b710c86079432f8b27058214e2494c44f0dfd246e322924500bd1dde06987768d130ba4344426183c2098229fc4bb0a7d22965b8897a8107004c04145cb81962292107c5cb041d078e17f81e2807f004c01f47b988be1282040c45f0101122615a8488851f0a3c3dc474b8196254231bc30b0c6d12c631084b083cb07943a549158a222de2469ca51150d153633c854c81874aa406147578bfe1d5a459c0cf12ed1b3e33d86ce8067117c01942df81a60b7a22ec45d12291f1e34389288f7b19dc45946ff8cde246a378c0cb17391b361ae89308d73032c4b244cf8a0e133a082c0cd0209172606885c88d6f31040aa86598a862f62036c68100d908be1178c0e8cab19bc335915088270074743405f80be104c32a9030808f168c023838116b119561e38c8f20861a04321441380be104c20545e7a06e263c81944138bce0c7e0698beb098a2d2c542831f03ca104a2f3c3c70bce19540a08f728cab034c5f582d9150a14ec5a583c70caa263c0a08f708cab0f1c0a08f6e8bcf2a1429d80d317d6)))) (q (q (ReplayFast.packedGroup 6 0xf40ad90730786290c824842521210306059805f01a6055432c8549098a030408284a902e21c94172820702de055a059c0b3019b01f442440b3819a03c430d8a85016601f408d8371206d046e54280d300be279c036812b21ca19547df9135229e174c8a940cd80fa017c078806d01a6279c30d8043078604c40668a850256212432a91430bd244d2078c07d109203c43bc80b3023605a41a3819307e505a608d80f10ef201f402f80d3016640dc5b88a850a161c9436c831f05ca2bcc2a1854903322bd4414819b09621f5c351411b81e2017c069807d061240da078c07d109207ac106807d01a640dc82480f120463bac08d907281e32a142a4854301a6017c39282e505c2142c059803901e2101c2cf83b509aa0fd4558849702d212c404481910d4503c645980f0841b01f482c40b3867601f4059820d0592333c0698d5106f22bea059c07d01660836424903681670d1428f807d0166083401e902320b241248398eeb042713bc7cf420d816613d2087c31d00a501f61e18141070e098403e810f00be034c1e1848f1a3222ac32186670771043e130805f078601f410680410fce0be41a38213079614644f6920b1c4641b47cb810f20e10f2e03e805f0786034c68c82f9070e098424483b995da253a109c20d00fa017c02083c30fce0d1c1c388ab00fa017c10680411882034c1e18d191aa20e1c0dd82c9199e0de4176830318fe144c1dc80d7079614ec17c864118ca18ec5c0821f06220b642448b9104021f9451a81ec841b0e1c130807d07a21de410683f30a76064c45583d109690836130807d0ef20e1c1e89269041a388c8368f97168641c2106c07d0ef20f44130805f01a60f0c68c820d0c3a28b2106c2130a760832109c0d304250f4617c83d08a33190450544b580be034c1e18d190ef21224109caed1dca3b0477485c50a12084c03044898c8219921c3c3c302820e1a1b8c54900be034c1e18d1904ca255c18f837117662c621c3c26100be034c1e1807d1a320e1c262848f02aa190c32c86670c5a0d8c21084b5205a122402085a11736234427d83111db2409c22791ef135e22dc23a864c8913017c06983c31a32123c3bc8155098a190c32c8363084240b4333924520723fec76c8f8f206a16642848c7a8843034c28b8748870f017c06983c300fa0e1c02087e7063e10841a3902c884301f402f838701a60c7c1e18d1905f209842108aed1db10e1e03e85190ef20e1c24483d107e640b40c9c05f008a12740c9448980be2a1428581eb0a76282c29a438780fa017c06983c31a3214643bc8261084e10841c3853b091214d603e805f01a6142c39282d905ca2bec502451984c2017c06983c300fa34649348309205a122676c8c01204d0d1e5e185490a86017c24e8345068e16cc29b8b9a87e7186c4e543d181a60b246a88ccf0e8e0de438e43cb82260f8c02f82c90a26333c1dc819b10f22f041f9439b859204421c3c3e30eee272a130d2b100be01f413084c5044e40a41b1cb7103c2358436c85f30e9e197c136819905822c9a130c26103d6413a130c07d04c240a44ab8b7105ca271218fcb710e4a1b6417b82e512c9098603e831f04c2034c8299029150a1c9429d82d905ca2bec4bb431f80be034c8148309a3d22dc495482ef8db2066213dc31d24a507b600f8e2e83270e1c1fa407d867601f2095c05f04ca255c62385350e02056c14a8b2e80fb0f0c30e812b032601f406981550a76007c0698e2f1c52263c5fa91de83272ce403e412b910e01f61e1861d00f9041631680d300be14b451d85191936118c2f08001020901f60c9807d091e49140f6827b00be034c0aa8659098a0bbc0b8812b0d6e16840b5830912862e6c19684fb143e1efc64086d48257017c06981550cb205c429d812b1816161418f82d905620c445bc431f8bce40e20b8c62d01a6017c2968a3b0a32326c2f0810500020c7c1a982b10fb605c419e80a7074a031a18fc5f902b6041c15e82ed074a0e0406380a685df064c81441eda04e064e03e924500be034c0aa86590c5a12c42a4853b091e1314392820705b20b940ab831f02de0bbc18485fb02d600f45d98ab517d607b406981550a760e6c1b18192873741d44c7906e86c7017c06981550a760e6c1e5898f063a16641b180391dcd0f2e8458bc907a21ce48478fa107960ad401741ed80be034c0aa865902d600f418f872505b214ec22c81ed1c9a263c72844599d42263c74d41ed81a6017c39282d9063e055429d8a870cb205ac2a48bb30c5a12c417784ef129a00e40f68425863a16641b1d1fd2422093441541ed9d6a142415a86d516fe26d41fd8b5703d905ae06980410b420c8c0b5814c85df145c162870e82af1c9417081e31856066203ec07d2022055c03e845900be142c0f58beb01a6017c39282d9150a14ec2858193a46a23c48128cc1203d055e03e901124d2116403e80d300be2a142858ab30e4a14ec16c8157032619b433991128327017c45980f100722a1429d8ab324d2034c39282d9118e2dfc460891b2039055e87e859102ad01f630d807c8257034c565894280fb116403e82ef171a09ec095836300be010413d83c313da064c818834f2069064e4f680d31cb2397473081930912377c0c18e0286c70d8c13dc67104f504ae28f845900fa0bbc5c6805f07860d8c020923f1882) (q (ReplayFast.packedGroup 6 0xc4423a8ec1121604ac973411b87b2274c08d8131209629d41c7903a826301ac81f411b87b201ac0ad885f17d6217c08d813107250e3e5aa8bdb01ad04c64e9885f071e04c453a9054826312440988a7502823b72248c9d314ea4162098c59313a603dc53a85650622415c1578b450e4a0b9464180bd17b604c21c7c59310be2d5424880d708ea0e3c43e9219246622448408ee712a238a21c9c85f023605047768b550726416a2f0c9931e5d046e035906f02363b845aa8393209d046e3bd90710e4a0b841728c8304be046a2e8c6651a9d152671186c520d9056e1ec885f028e407a035c06b02b50f664e985d120be174481e85d125c629fc32c854907b229bc7ca803d20d216b4104cbaf149609bc76f8039051e082438043d98a924b8c2e88a7f0cb241a47ca8baf039e41742c986f314960b94020826f0bd62ebc8328c8305360f622a4d2e30ba229fc32c86610a9200f4537831d0d7e0c742d68571063a29d42f08ad51e462d548c845e19e4e2d548ca4571a3662b548db45498cc24b8c2e88a7f0cb23e5453f905d0b2615c453a86450a9241322b8d0610bc215c2330c5d120d11966886910f220e2f343c64655a43222744078ab68c9b20842e44631839a072c12681cf0b35186e23e83f08bf7008473845f38ce62ee40b4c169144917b658291da8bd3344490245d9a43222742ec45d18ba2224a2f3d03f2092412c5e990448ba31b1c2e892e30b761b7433986470042065470f45d18ba21b1a2f0c78506a117464e985e10b6617442ee84628bc34b8c36e45d39e623cbc4c78f2c8ba311f405145c980423a822d9c0211c5d16b611288bc8b473c6c8d78225103d134e0e581cd18be07d413683ab168a134a2cfc31d147d15265aa8a7b207a418476f8e2103ae4ba21a8c54906a1164617082f68ae32fa47ca454985ca0b846414543a0821c5c771453595fe1982051c0211c51015602284a304de028c02a45338042384a28fc62d0c6614ca26ec4dd164a2ca435387ec89bb09343f686ad0d562f12253c2d30e1d118e0108e2c814702ac05181c8860b090c34f419d860a07d40ce82d7053a1ef20a3c14700be12d20a3c463167228040a384630d0a0cdc097901088c71a942318a00828f1a9425a82f9028d08be2088bfd181e18c4303822f257111fe6a790ea88c731e42314237808609946348c4716662eec2f582e50332183c19084dd046e309a231c14704aa40421eccbdb0155051e0a3901a86e31f941ce42818a0a0a021b7c49d008a1974231428186de26e20a3c14702af31e4808414786e212d40a384270502305c80980cf13a6408c7a3902504ae055a140c147084e0dc425a8c17028e0dc48098281204a3e3453a901485030a0425a40d7a5ce035c5af42819822033c4e983c317ee40947c690230b260a0407b83890622159481082af0e4a2ea416282d905ca066442e825f0a76072497383f7052a129c20783d903361e8c3514147828e28021ccc6790889051e25a81470882406400389b9093a147c5af83990c16147423f451f893a0fd44dc837f05d225d40e589c90e5a13543a1811e873326e429d849d062e2d7c305851d0732441228ec49d0cba0362220d01902b7274c14289b9093a01141fa87250ae2056c2a98c69045617fc2e88440828f4064035c0cf13a601041e18bf7137212741fa81310ae2154c2d6818701ae01ac0a345198cee4c1419c8b6305c23404289c35f0a39142e312818887130e2414e8af289eb16645628a5524a513561fa85bd15e113169299287144d12d662b90168967045c0f888a902850da613285a306d22cbc172819d188d12b62cc8b04883316a42554363809619ec11481f10512117c1b1859d0666144420c83de892f19ec0234493800631aa247c5930ffe2fbc927448981020244259447fa1ce0c5c87643f3a1f644141f98399a2060e6484944618dca066a1f8c7ab0b320fc222ecb9b14ae0f8a212c3770559108618886b887e743ec29e910287e30c7444243d5808a124c4c643d18b0a07c21e5c003000e15bc0cf43b9863a18e21ccc7ab14490e1e06789d28453117c3db845d045108ee233823b0d410dc61b8911b0cda43d21b8c6710cd243c21b1c04b0102024438a4347895a1a82114c22910210c562c2867906290d16808834517fd00fe230803f24c90d160139010866719e4022849313f2110a18fc891061322745e342818b2610445758b8484d7050478e40f78b261eac07b8bbd11090986000869684271a140c2420d81920cca0f5c05f1c49064e56081c88183164c0604171889e18a20b7c225071505a623a828082af164c2f64155915a3b220a0c8c725d21f9441641318082017c97380a90257061c5af411b88fe0722082c0231ed503c6254826a819b19bc33591d8809b2d040dc823500990306227925c816722b479a407d9d3619a47504073803e392202fcb2101a6017c03e8b55150a0e6460885490b922f9448a807307ca0f7c00083f108c501f61e181410166123c03e90730166033402f80d300fa055406083c31a321964262822706c6108482c90491f3e3bac846844f0a120f544f08bc90c3a4222066c0cd0166123c03e907300fa40dc02f80c101e2006c059848f247e00f403e90591dd6408c109904881e3017c03e8039206e017c069807d0166123c0aa92450cb21c94172815702d6) (ReplayFast.packedGroup 6 0x8340b6812504d608248248ba5207d08263388645041109ae326904a82db00e4007828f03320b0c0b6420d807a0f6410690e9220e44345e685f2841b40645d29022841704ac4e980d700aa02d4035811b096a0e3c105803d0b2e0834135859702560c7417b800f0996252439282a106f20cf41ab8a1885ef04ac1c78570841b04ac1c7892313a6422460990728417035c02a803d20d204ac1c789d307e50826338831d1246014c7974169968e010c132860f1196309c285820a81732f64785405580d6035c08d8285001e01544e9812b096a08241068597017205a453d826ba2d2459456a88c306221ae48b3416982d2195205cc59713a60c7405c8b0b1e462b5479340b9863a19c405c420d9ffa19c410687171de50836338871700423772104c5b320d105a633485fa81fb45a456a91648173248c43f8eea80d7035c08d89d3025603f4296885f00d600f41c780b502d202e45db82091a9e083207bc31d0b4603dc53c8f18841b455c8ce919b1e2a0c7413e4209871e467c135915c817304ac29689d318222b0c26982e5041228ac01e859710be0e3c306903f063a27dc42f8389011607243808c27075a0a5419e831d173e2c7c58089a31732089435480b88413217c01e85d120e905a606b80fd00d605a4095885f071e305a0b4c0fd01ae110207ec9d301ae046c07e80b502d200f4210855504122edc17b904d0256274c554896b16620834337904e841b413c2f6820d207517b64918f1a84132ebc0e7812b13a62d542f6865914fe40f45d781cf063a014c10446598cb219c4337903e8cb318c4322865592464122322c20d12463baa318c92320e517b62f68a7f22d64ba479445ed8bda28dc2e445ed8b922b3484844218256274c1c784210bba17b48c59155232213448ca45ed93a616e22eed197233e46ac53891ae884304ac1c789d316aa10842b8903d124645d460991848ae3165c4e9831d0bba15c42f6887f1e4d17b62f6862b89a23c8a2f6c31d0b2e29e44228907144e418a2eec9d30bba08344918c131e75177618e892310fe3cba210c38f20d20fce2e48595159a17b20b4c0d701fa04ac4e98bb507e600f4210826f0b7643e488190f721ce14f40b485dc884300f409589d318ae442c874910d09a2441a1f9d115223a443c2a58a4c81fb04ac4e980d702360f1414280450306005c02a82f701fa3ffc81d85970ce20c741f991911e26465413eca7904fa289a1f9c3f31e3221d478d43f38ce229e44228021120e3a045138e8486d3313431840fd82360a1400b80fd21cd083618e8a790caa211a09ac53d20e5041e00b8c1a81fb035c08d8285002e015487b83f321fd035e08d836913a6059c083885f00d6035c1c78475026a0834210862b0c8a3c3407e916c8c8b01ac322880b1dc519167958791239518ae8c08f3910164742210c36910be0e3c77d80fd2221083609a8369020e01ac42f838f0236059c020820d22b243ec78b8141233104d64e9811b02ce041c06b847506d201ac42f838f026a10843158645208a3b6c81f8b750985191632284a51dc1191640588128c5741d4825880b1dd9108609a836910be0e3c812836913a6059c42f901320323b5c80f9023089e164c3d5817d110a108481041358082083409a84a5209d04d6020820d20b5041e08d816706d2041c09a83f10d8e458438b8f1e87e32844507838d80aa0a1209ad01b020f046c0b38369096a0fc4083812594fe0e32083c11b02ce274c1b485b30c5609bc5d78135030e04940838701053a1fca315c38f13a6179c38b8ee118263b9a2dcd04f20aa2f4c82c43f1896a0fc408d45919cd2297c8b144918ce231621f8c16713a60da424883f104be16442dc862b1dbe2c2c81e462b8c56376c775893b1dd118ae58590491c3a24ec82345b9850a01542dc43f1850a01540b389d306d207240e681cf05b216e41f88a7b1dbe4ba481e43f18c563b9c1f88eea8c572a8c82283f1209116e62d98a7b22d6471c4c98f28892301040b3820d0922093417b85b91db9164635c85910de116e6142805506d240ec338822503fe1f9464644918082083417b8167008207240e7820d06d240ec5518edc87e314f44c742f78b66465a0b3c041001e05942fe8725121a0b840cc825f13a21b0a083ca4b05ca09bc2f58baf13a601043c281e305ee0b0c0b3810702990f66495910e819b03348e8866923950e4e8bd8ad522fd081e1c791771e62264c8eb410784de17ac18d80550b7218ac2ed8207020d0e3e3328a0a871b231c81e89891dbd04d602087cd014e232c0e4411b823604ae1b4804304ca2ccc62385eb05ca0a3c0cc8321055e0d6c10a411b82363e6408d904107b2217c08d907907b2217c035811b1422051c095803d016a274c306813520fe41f40adc599063a1eac1f88a3f08ea1aac12683f5180e26140e4413580d641aa095c9d3025641fc83e87ab0b8615443189235106a073c16c89070346263c10f853b25ce0fdc23a898511ae1bdc22481f9071a1db2098c1411e7104ae03589d323a2473c3d585c30aa248d441a81cf120e04d40d291cd05660ab463286f505ca078a08dc3d900d6046c01e885f0256174481f412b807a217c5f58d4f13a641d42cb831d20e62b54837411b87b2056c42f811b1f2201ac5f58f971f42164c1e18bf713a63e6c7cf855115aa12940a08631038a))) (q (ReplayFast.packedGroup 6 0x19b44f68c59025a41341a78e20810f021c4ee8054810f224c4e98055010e15545d781cf14960b641c6826f255212d409285bb018604bc3d4813120e619cc06b8aa92106209c84640d793da1da431f923311da22740d282b316c600f4488802101ad04c652582d90a7a1c8447588f1246648d45d781cf04de068c0fd893f24f904be33e86cb1282277a061c67d175e292c4e992a90f0a1b7c0f180c30f420d6c34e412582422eba043c89313a612d402a8087024a04bc3398a1c825f274c092812f007a18fc90c907312de4222097c9d3024a14640b38c591dd504964f4863f18b2227429e80f5024a00f448890711dc22ddc5aa904e824b14f407a89d30cee04a4982851905b2059c2e240f58cee04a44e992a90b6e00143cd8125075a05643848ae3033a2c1a043c9d300aa19dc094808701ea04bc3369088825f19dc4e9863f18b204bc846908313c204b43e98aa881eb19dc09481310cda03d484390811516415207ac04500ca07c422f87b101ea3e6a098c53d025f18fc44e80450cee0f1462c812d0f62307c09781830c8d04be76e88271dc904b60228b5500ca07c422f8ee91d8203d62c284ce810f011403c867713a616dc3cd808701ea2754571828f160d04a64e98785126e1c92092c9d30b6e1e142e541218cfa16dc3cd86e308ed046e4c484bc821f25b482640d79d3e3a7406b8e9881ef1e8419440d78a7a2c4a066c1f91271021e00285250a560ccc2d583d4806700cc096807a80ab03dc04381db00aa032c08f8121019a09940038b33188e0a9c0e7818a810f03dc820812501ae015407b808710be032c08f810f019e00f441e80b5000e31a483c87fb20d613bc2cc84d10fd641f4458897505d21f240e681cb0e5a1cc4186857302360b8c09c907b0eea0d9c1ae82b516a5049607b907e821f2a7406bc055147203dc82080f700aa033c090810e810f03dc82080f700aa035c09283310006001c06580cf06fe31a401e8701049a09b483f831d0762211c40c921920d6166415286ff024e04a423a844902a205e41fa92e707ca0a4420785531382021c1bb82270d1e09243a3833d0555047e0a3911681af16ec07b904101ee035c02a80cf021f00f483f905f021e0ba40e6824d0762211c90c906b011e2392087c8e511c6186c83e40f780aa001c18b810f10be04bc07b8265030a21646238667039e032c0678699029600f45db905b046e466c1de919c81ef04bc087885f00aa0c5c003813b02620e3c01e8c6901ee22c44ba82e90f92072c396811b023e2eec827411b85d2072c186874303e903de02a8317021e217c097813b026200f41c780f71a9e455a07bc055062e043c097813110be0e3c09d803d176e416c0038c69063a0c5c065814b02b62eec44f83bb10361f9448480f70762046c3b7824d08921e2c0e481cd0e02173432d82a30e121dd20adc317209d052e0a390fe8277033c02a41398006001c20383b5010d04c654e810e825f043c02a8007066204bc1328c47082a1c0414d829502fe04e410a412f80aa043c092833110be001c09780cf007a0dfc6348701049a28ac2cb903f20de0c7451f9072825f0154087812510be0e3c00180cf007a31ac83a4125982212744dc851d07ea0ae469a410f80aa0c5c087904d00aa04940ed8699062e048408785b920b5049602a8317021e413402a8121021e002c30e8317019e2edc01e812505d20734126812ba0b60c5c81d812b209d04961c783170b721772087c12100aa033c0878125025e29bc0018c1b20b904be02a8121021e049434c80cf007a04bc2cb8c710c6104be0908055019e043c01e812509261722092c265019e000c0038667025e0864080832b054e183c61f81c6821f01540678121021e04945378a7f18e104ae1d88365108e1ea444e8b5d16f90496090905d021f0494087866f0b2631c402a410f80aa002c30e8055024224940928055019e04848018597025640fc837831d0b5a21d47709073021e1f72095c1212031049602a81210b92033c2dd838f092600f2090c9ab00a9046e0018007063a207c17d8126821f318c174849b03960c3432d81f481af0154001856e80d709bc5258121094619fc0a5813b132e1c8a02ac11b01ae0154087852d10be01ac0928169019a00f44e9812b230245ec8b68f0d22fe1664098917d0d720c441c94131900248d43b4844f11e223148ac81af158645e2095c9d30c1a033405a812b063a04c40a08f3302b63cda098c0cd040d04ae066813123a1043e09580552082035c02a806b007a049408d820904de292c5d781cf0bd60b940b6907f07e2043c7714209a0fe08248b0917b095a45b2104d07f07e202d4104872505c20b9483584cb001e0c742cc894905420cf41ab831a84130c744e98209237a3c7c537827d2381082618e89d3040e082c1048a7884173ccc30d8f3684131f9451a420790fe3caa092c055203501ae02a811b203604ac1e284cb07e2150a02ac0d702360154296885f00d600f4092812b071e081c6a785970256274c29680d5207e0c7410485e123a9082656a871718e5081e2e8820682d3010c5998169188d049602a885f00d6148406b803d1a9e035c220805480d7015408d852d00d60f2406b8045093a26e41fa84d50b7a1e14063822b015609b4612405581ae046c02a89d30256082c1378a4b175e17ac01e82e5039e) (q (ReplayFast.packedGroup 6 0x438201fc1a1007d015602a812a82ff19b42cd413d8cd204f209dc671027505ee064800f02ca13b4180831a82df11b4294935c820f19bc2c98106822f15a40a181170f722ff44698033075a2c220b4c56b1302066a0adc0cb0551020622f86df0c1226c40404095924202520a0d01b00be405a09dc5930ac904ae01f8f47007e05fa02cc679169900fe01f80590253017c06ec6131e9d02561e7856903f6025201fc025007d0256069805f04ce1a0404a82eb022618bc963860302f5025602f83e304b2117201fc059189e00fa03dc0d3092100fe09480dd007e016402f807b012a418a03dc05900be418c24b803f0cd60374213805900be01ec01e40dda48a016204ac05f20d20db481e407ba0d21664103403f80b2017c01f905d00f6017c04a9063027640f201fc03f00b2034c09581a50e0a0372095c05f0e22417406ec0d300be16c45118b170d062ba44df84fb20c6117476f903d01ba0894336844910d100fe01f812980b201ee069805f13a6419a01fc07b00b2017c82e805900be0254090904d00b2017c01f906302de3b7a090c05f2079025602f87c7013a161418886bb20d101ee02c80d300f61c4423281a50e5e063a03dc05f16a2417406992a90e7e017c2d8868308ae1e248c8812b22a9016602c8f5311c2016604a812900b201ec0908141174a3d72094c121012a0164971807b0252056c3648f5a82b7138c7ab4129825207ec245881d0ee6065401e8f59179e3cfa094ca991ead048602c92e31ea1025602c8f4f25c6016404a8f51025219cc090412980f60c5c4e980591eb6016409481eb1e9504a69718059012a07d47a88121876e3d7204ac05905f23d3a02cc02500f60c5c4e98059012a1904833409580b202540d7807b062e274c02c82f920cd025602c807b062e4b8c0d24059804a07dc03d92e300b204840948a7f20ba02548348a03062e419439282e505c2320c62a90610f323882094c64100b104860928b7b00b34b8c0c28059025207dc03d83170242498439589e482434b8c1c7906f20ea095c0b44059830a1c44971807b00b24c144f4833916c62ea417c905d20c604841038c5d02b63b7c2c287a113760b5a02cc03d00b22a3c82e8595040f228c831405993d2353c31f80590c2e41c20fbc02503ee01ec971818503f60f3c0f5905d20d229bc33787e30ebe3b7a0f5c1fb0d02099c388820a835f083484441a593a641ca0c2c90f00f60c5c971820f0f0604a6834812920b905a65b4836882830c5c4e98f5a8277095c1c5822520d2082476f412f8ce222ba023c687008d04ae188889a80f7061403d4083810619bc21940839d4219c4735407b80f63d3c03d80831e9a3d4c66585691eba28ac7a8408380f63d341038083025e08ba041c07b02561e0c0a0813b05ca0b843ce819905b207ac1038f571eba3d547ad8df30f56170c8fb81d702d2154441a8acf25d206947ac829b1d6e0acc04180070de905067b98f6f1eda0c7c4738f6a8257332c7a640918c0a063203dc09100f606ba04ac03d20d2025481e4091835e02442b4821102820ba410389d3039a033c126803d176e04aa0a0c8e1035e05043bf841115262ff20a0c1411456050410881af0ad2413c2b48b4b0426025447d42138ce215a44f69233012a00f45ca8212812b19c418e85970129084e8368ee1044a2f2c7114141842206bc0488213082615a48258a371a9e050401e892d172a3bb2109c56920e908460d780911242099c340820b8ffa2374172891f0d96277c1908239042d06be09281af040e30ea0d7c8e7035e08bc828809111ce06bc1178218835f239c04881af05d2274c10381cd019e093401e8bb7041604ae095883c84170ba40e581cd18c6089c131821105562d141bb8b031392212a0d7c8e701221e0c0d7903b20b6413c2af9054835f06bc83c81af208241ac2af907e835f084c1c7820b071e27b43b491f7246622d447691fb159e06bc2428d4f094a00f4496904b172a095c5d041afa0ea41b481f85490f5623540d782b311f61bd48384219a0aa416c39b904e84274224839820d8e6e4242105d08b076e41ba104c3410ded081e1c3837e83f72eac954867d04ce0cdc3fe825b0e89024666582f9209901ee2dd904c806701ec048803283f3152c5fd8671222905b6427816c83eb103447f86691eed07ae0f58f6f0ce23e1a0f5c66d0cd23dca0b6c45f07ca13ec0b641e3878222e20cfc049033d0676009846f0c120f920c5c6711d650616012861282ff007470c4173818a05ca094c593025105e6334866b1d41046e339811a82db13a4294858504a105a60eb896082b719dc24282570efa087c178845110821124467898714c10566009863c81ef19dc07b413b84ea073209cc003000e1a0c5f683430932169c13489a68263051c7d8412f84c212ca096c01d03d504a600e88a71d1d049600e8e20824310b483140f58b3216b206bc1472215021e33c921c80d701ac1c6405580aa19dc11380868187219c52f407f817a01fa043c0550426021c82f86c7010f01544ee808700aa035c81e92a904de292c5d7812f0f52048406189d320ce292c16c838d20ba419483086730a81035e04384b5207a015407a867701ae2a3c09489d320ce4174832906120c6224491a8c59113a232476f87e116aa0ce4826880d0079035e33b812913a6419c832906120c6) (ReplayFast.packedGroup 6 0x17bc2ae8587098222220b4c0b300fe05540ca81bb071e02345a0824702d22f5c15d81f28167068c03f8155209e018e3a580630166009c7f1816f1fcd02ce0138a7520d1018e3a580b31fa61d2c65f8cbd1fb23f5c027817f09fa140431484a5097211ec031417f86923f620aac1a300fe0554105807f034605540bf820d0ce22134556417f834601fc5f381558e9605540bf824b1406009c7f3417f82fe08240e8852e82ff19cc426850506922abc56f41558e9602cc0138fd2816702cc01391928167141c1a4817e80ff084c059807f01fe28340aa80ff118e1f940b4801f1d563a941ce8e3882ab00441e180ff17ee240203fc01f00220f0c07f874b037602345a080231aae0b0415d8dfb074a2fdc03f40b3842603fc50681a302aa473407f80b3234905560aa80ff20d505563a580ff04262834132815501fe142456f844f1dc5099607f81a3252d084e07f8a0d03461d2c1328213233246c48e68fe90dde3a5a109c0ff0e9609d407f91bf01fe2834145826b01fe084c8c686c108921d9c3778ea50eca1d8a135c0ff0a121b54523826b1d45099607f8a3d0e9603fc1328275804e3f72132c1a301fe46fc07f8a0d04ca324436086ef04e90a2e07f8c9084fb0aec0f481b684eb113c78f426ba3761bbc8d042659cfa20dc6f441a38376009c132826b207a00640d1802884d7099481f826b04ca1d2c2f1904b0cde164c00f85651ce509ae132826981fe41020d1c3310592006461c81a312390996455826103da19cc00c848e83470e8c15b81a310ed098600f80ff1c49096e1608c6484b33c840308f2681c7166418e80e2845b08b40f38b8084af0a4c4bf40ff804e017c7d340d9802223f406c80fe83470cf41d5833d0582068a12ac25100be0bac4e542519736153c0fb424980be318203fc039002208f403f819884830cb4158423ba4a64abc0e042398b2620ea11bc67908be0a2a10bc0190c79083e284836a83c714241a641d3808a286a0e8c44f0a0a127c11541c3837a14c20d8c6710ce63fc2079c5f10a1203ca0c0c3fd0301068e1d68355036105d61958952826704cc0ba419f91f21bac46f862d184208ca0cec4db0cbd06061ff8e6e82ff009c8cb4169848e05a45a0416f8b2620220b6c89d170d05a633a86df11f104ce552831a80a3278490c844f196e0142083c23d0369019659c806481ff11bc123808d14ca4a9407c81f281b303641d440c58d062362044c0ff018a022206cc46f06f5020612186bc80cb1f5404080d900960192082c0432599039e036840a81b3032c06c8081002e0f0421a892681b3488400f81071c5d020604081331895020608480e70102045c54b408181ce410408480e702d20e3c04092352496032c06c816f002e05b40e9810502fe412c0c0803d0472165c27d8c1b25a645cc53391748303010496685e7207905fe1c781e3041e123c81f4105871e005c082848f0ec105b61c7801702d905a60738c1d01ce05a4820416da306123c8b7416981b202040738675002e31240e989ed246622d482581a3043e05a42248629207d05a63fc83e081cf020408480d902de005c0b4845f10864d7425080e7006629441d687a681cf117c084935d0942045c36980e70ce2084c00b884307f642140e98651119a22740b640e7802e213c22f935d02de09442c284fb0ade039c927818082d3020406c81690b760e3c0ce819f0196005c0e881d31846231c41c8217004e3c8c129817f05b2070a10bc8c70fca0f045fb8237007a0e746a78f3083c722c42a38c11033507460dd81d104821a5497441d1803e37aa0cfc017033e308c0118eb9091e3afa0cfc0231f0a090475e41818302008c389416982d207440f1819f00463dfc7c188171ebd07460658b54833f05a41c781e3002e008c00f8df918d637d20b4c081002e032c3ee8c0d0a460424237867516361b8427287590845020600b81690ade13240b481090102045c0cf802714f5067e0b48109002e020408b856f033e009c00f88c71d2a3a3c1b88e3682d3009c0b480170d2e40f20cec9ed246606741208ee2833b3a944eb8f3282d3009c00b822f02de05a43118109033a29fc10b838e833b067406c823b15863a2c0e88f1e84771f74208918c833b03640ce8ac30b76007c6f282411d1d06760848c0d09f61f74208819d03c629bc274889d1792418a11cc1c1163a45da0c0c9ed030248cc300423793da48cc11b87e91e5a353c77a4237a1a2353c8e94169802e05a2117c4690d2107e601183d682672b0c47e81bb002e032c1638ba3123a07e417f830b25b2056c09992cc84330b1c06582188457164c587421793421b7c24a87c1114107e600b821681df008c7ae40d9940206ec07780d9068903be42b801703f208ac50083c101de406c01e847f007a2804117867509520fe429d8a20845f08bc51590ea845f0c7451591df222508ae0fc9119222a280400b83c1183603bc5da4217842e2e8a10cc865055d085e31b891c8427009c8e14211804e41a2103c8db07f1036600b849d050a197410380d90c1626e2103c3c1002e03bc103420f804e45aa106c0272371082e01391b48413009c8e4420797da0dba026c001009907ee5b8868882cf033c0b341f780be11720fac67714c103c602f80f083d7017c63340d798ae035a0d7c6790475069631684b0831f0954095418580aa))))) (q (q (q (ReplayFast.packedGroup 6 0x40ca0bcc1af026105d65b880a504fe05d2098c667044e04c20a5c1b7037209144f5413180164172085c07d204d029613f80a504f223bc085411783a6052a07cc4fb000a2d9a077c505141102ee08b9120814b099c13c409d80be0d2c02a4095803e0252018c03113222b6204ac021026101f600f800880170084004c07d00c6002c04a892700fa018c00580090cde03ba03ec07d012a00240fc8e5880fb02540c5818f00fa01360ed8267137a23741e782790542013204ac0950176002473286690ad2397a04ac09503160024333805504fe012c4de823517160294102809d0fa2077c0d982cf033d027611a88e90465025605d80090316199c04e82df012a05e4204823503662e0407c40958316017c05d8095133a01d40c540bb80c615a405d420988be14441ef40bb817619a400587af02f302ec334800b0316063c7b440bb8316063c0049039001203bc005c18b031e02ec0bc80751cbe216400541f98cde39920bcc07d031605e4337818f205a05e4337818b00da2f520bcc18b031e002403e8e6500da084205dc18b0176199c0c783750cd2002474a80271cc902ee00486a513e9010e02180bb043a0974157407d801205e403e866f1d6507b65a281b283d30c9c62141e783ce14dc27b41e789ee13e42a78566801300240c541b186ce15545b3885312cd06be2b48a40831706c40d78569031506fe73a8e6f1cd239cc7368a8b1ccd062e509866d031506c693481af9c4619cc70e41a793d6090c16840f184de03c20d1c01107b5060e02080aa82ff00645f08243079a2c3416989ea8287015486e413d80be04ea041c0ef00da007c0dd8569010504ee50780372301020e7328083006e39da098c2711ecd04be11281a7106220cc27d87f70bd1045e59c916a82031114572844281bf175c222409fa43211f44368bf2810b012c408828908ae08a41b1848880ff04040d78467194a4bac2ef809f010901ce5f6811705120ebc0a1404f90b240e43348f68806f1394039812f189601fc1308401003e2ce40f683c30072060c320804f07ce231c3f2863f113a037c7088e0b186a30cc129864f0f1e22dc3148349098e11e4240855b06260c642e78221006e218c16d813c81bf18fc44e880714ea141406f8b8918a22b7c36a817f16b501fe6258073025e017c46381a3003e37a40988de70ad20a0424e8ded1bb201fc1298def132a1ae2098c8c70346007c6148b391be230b402f8de90c7e22741f3878f14fa18a425281bf0a76156c2fb84ff0896088c11083f9006e0b7409e8dec825f312c130812f2562197459c81ed145622aa097cc4b00e60984097801f0362378a097c12f003e2ce431f88c7113a068c09880231bad04c66f88deb0822303c5c2849d1bcd04be00f8c231bb501ce625807300c6280409d81e7093a04c403f812f0d720c448ef80630ad232b2098ca010ad20a0409841e780c607a42b482088277018c02f901a80e7018c5008c4b0276079c105831700e614b40fc4073841a018c039420d8416018c4568ed68417082403181e88413018c0fcc14700c632b20f9c065028d079e625813b00c6079c03941e980ca30620f3cb7b00c628041fc853b0c7e22743c790248363231c0d1c225037d05ce3ec920081d31bc407485f90a1d05be4238833085105a62348a8882ab033c6c14141808a0ccc2ce854c8277018c0138140825f018c00f8e4e82230044046824711fa11bc3ee867702e502ce164811101662754000800700510446164879b0e1200144f78b6d0d6a0cbc192811103862a544af892f16c904465d1830d0919018e59c8062820f0aec15b82ac8017009c7474009a53a002c00440ff8022041a079c1e7036a0a6429a406787862fda031c0670592018c079822d046a0efc33d8b8118a60abc0f4895a81e7019c1cd806280cf018c0dd806701e6102a07cc2bb04ae23e2079c231046a2e2c1d382bb036607a408840678e9603fc03180f9046a19ec09d806702aa24040798927025e140c28287d917b23fda07cc06302aa03e42bd815502d103e60dd80f90af505a657b81f881f319ec11a8a53079a23e407c8d5682ab018c11a83bf0d9e02ec15d81b305fe0ab2079c01f01e504ee19a8a8081e7400c079844f1bb903ce80186291c85018e9718062816700641e580288067117c01983e516220df203fc5030df5018e031903f00c61d2c2f180f300fe02cc031904b0a0a0c5c01480110cde164c53e889911022b143dd40f381e6004403f80b3062e018c3a580ff03461d041a4802722d61d643b040f3834603fc031874b01661d0403f904b0cde164c53e889911022b144618f10816709a4031c8ab0e962cdc031807f04c20c5c0148011003e07b40e88dda80ff068c95840638276018c079801100fe0c5c3ac80b3124d04ee09d80b381e60044031807f0e9602cc18b875902aa216c0aa8011062e1d643a5816f140d05562828011062e1d64097c34901dd03ce0798b1500fe03cc0aa8063025e2efa0aac0f30277068c82740f380c601fc3a58673016603cc09d874b1f3904ee2818b3b06923b4a079ca750ce6083c2828b3b1e7902ce03f81a301661d2c61740b3964604ec82d406380fe068c3a5815500c602cc43080f31fb606c436a83ff1c1503ce03f81a302aa018c3a580b310c205a453f91b51b1236348dc804f012e230c07986d502ff) (ReplayFast.packedGroup 6 0x2d8c98282fd076a013c33b822701561ed43d680f705ad02ae19c8b63260a0bf41da86770222013c02a89f300f2033c59c80f9015609cc22983670c86409c49e80cd128d02ae17e8677075a0b5c3cd8a950f7a1e042358293053e4a4c915840a809f033c33b804f0192276c536803a809f033c8f48b6d00c619dc0888b63260a0bf41598079067204dc0278bd105f20664121902d007640d407c85850b5e2cd409f86e3015504fe1218063060a1a74224878b027d02ae14e8293053e1ba40da84ab000202ac048413f842609940a4912e826f19dc06791e916c64c1417e81372552090c4f5813e826f2db40318136829321f444188bb249620ec8f88fb4827f266c0da40c98b0a03240468b6d019e47a403193050c764aa409bc1ab24cd032604680cf23d2018c33b8b63260a0bf403c804f17a240b44ef80c9060900ee33b811116c64c1417e8339019e2f7c3c4878713b60d9c3cf87a105ae048c0bb803b002202340a7808113be18441828407026e075439482f9060e107c2c1413796c631dc98241238672033c0a681490082048a088c339019e04dc2da81e70f0d027e6258c0280d31f1428d8b9b01a6161408985ff00be059c4e982290aae29ac1ef844900d208f482e40698a36044c08880d302ce274c0b2875502d20b14481822900d22e6c3db85ff00be313c10b85570c6612ac09587d502b22cd42fe837704be02bc09f920705b229ac1ef869309e614ec0bd80a3013e23cc660846282f741bc26e906d0806388a0b3c70302cd01a6088851b1736044c2ff80d302ca1d5402f84f100d216fc2a28c8682cf017c81e80372055044628d811114d6044c2b9870707be1a345c9411182ce044428d8b9b022617fc02f855682d3146c5cd81130e1e1c341cf81a50ae60a5c181872702d21d420b3c0d3042e146c5cd811302ca1d5402f89d302561e141a8822905d50446069821708361d0c0884165946216cc0adc05f20d10326224823c801f032416182bd02ca00ec0078b4f02b6102a064c0c902f60ab20adc15b02ce04aa17dd02d089e0bec12b8629047a141489485951f662f3c84f42cf8a0a0b3a17fc503059d0bee81a82f78a06095a0c3c05f2055034606885a9030e4c02178c08f2436207a004c009154d00de004803682df00240b7409f8012027a0cbc009032d0b9e004922c84b3002412c42e3801213d2061c00901850b7e0048c6a85bb00242ec42db801212ba169c0090be90b460048772859f002459d42bb801224c215cc00912f90ade00488ac854f00244bd42a58012306a14ac00916fd065600481948523002436a428f801210fa145c00915910186004806085130024562428180122baa076c00901d909e600491fc80a70024029417d801205f213bc009085509d600483ba84e3002424340978012025a135c00907d509a60048d4e84cf002446142658012483a130c00917050976004856484af002456f42538012273a125c009249d09060049210847f00245ad423d8012485211ac00912b908ce0048bba845b002491a4223801247da10ec0090d61084e004842e84230024218420f80121dba106c0090ee1082e00486ae840b00243594201801208020ffc00903fd080e004820283f70024411412f856a04ba0fcc009118d077e004884c809f0b9c027415b819e004401d8165058e06dc27681b9061608f4196875302b502460a68091028906c60048a2e83570f1c1e083c3036105fe004881c8137026c28640f396e20ba415681cb0556000c2b081b881cf03cc29a8293153d01c693682c90c2a01c40e6403381ba00cc7ac80e702562b5c0bf40e781ce00cc7ac812b035600a418b8f4c8357017c7a940e780663d64095800301e101f60738d50806b00248f64033a5c61bb401981f901ba01f41c482f90256077c2b681ab12aa00d40a5858f255901f6095926d05d201f20d5c12b000600cc06e82f90dda07e41c481df0ada07ec0e48a9f03561a8c56987a683f704ac2be89c70f4e1a8c11f81ab04ee079617281ca806b308401a86a283bf07944fd86070c462b82019c0dd025630c47aa800902560be40fc801918621bb40198979039e0d2c1fd805f01da07ec7c48f81091e3de2052c1df0cee27ac121843c80fb04ac0f0807d24da35844b883810149069e00a82cd0486069c0da41f98c8203720f6c009262907a6172824283cb244c1fa41e380121da203bc00900ed076e91981d3801227b20d7c505033f18640c5c0090c7d05e6004924c8263066455d84248223034c28d8afd17e6105c38381a5061d04365fc85790e9d042e069812b01e3354417480e785ca0792044c111168202343ee846f048e022460640a584ee1b9c32f407d83c209fc11a867b021a49b422d81b2809f033c120404d80120c44667920705660b6437c875b0a81002e0f1800980120134005818f046a02940ef81ec8017013c03e800b0cd640ca005c00b00fa40ac0738008809b013c337807d207200240278427009a27d2004c10b0016013c3358673084e002451b903d208a03c450b40a584fe07a4052404d809e109c026818e8217013c339810a809f04c42b4804f148205e4098818b00aa2564095418b8316013e0989269033e05e40c7804f0261067e2b4813082f304c40bc83bf02ea2ba42b4804f801201f4010804f14c505e6098926902f1062e03e90270cda)) (q (ReplayFast.packedGroup 6 0x7aa025c6db0311011e0c7817500c649a4343804b008e280406b805f00e6045c08f404782ea01fc0b7828302ea063c42c808508be011c06f821f0206009c9188174850713940ba416f80c6006c0b7421b804e05d200fc01f02e9063e59b817482030b940804175831e05d410d427f85ca06a210ac6250c660852139c09f00be000a0c7c18f0435098e00c80288437300c10d42618b2a099a124c3fb0501010e33d804307460ecc1d58125057e07c4098831106061e2c38684fb04c108c601d9038845311d4120421b8f0640aa0edc3c100320032081c1db25e9000e00181028123000c0484131800604c2021c003008503c600180f080fb000c03e405180060142083c003020d04ce0018132842f000c4ec421580060922082c0030209084e001849083fb000c22941f1800610920f3c003133d0756001852c837f000c4e941b780061c920d8c00306a506ae001862e8353000c45241a580063542014c0030051063600185e4830b000c18d417d80062f8a0bdc0031a3105de001875882df000c3f8416d80060a120b4c0030fad059e001926e82cb000c8f4416380060aba0acc00325510516001814482ab000c91e400d80060032080c003056103ae0f683fb1536102a06fc0eb00961a1c1a3821a808f000c023804b182a1a1c039845f03e2037c31685db0f4604045d8804282a70054701414d9e06003c7dc40dda27a017c06e40e783c2039a04fc09f2519021602f808481671d2c059414780761ad209cc063205904960018ba681e7000c15440e98d721bc42c080e900a903760cf914a81b3000c5aa40d38fbe084a067c6f7128a2b52065c01d0065031601d90a0813f4a3c2ba83f6813307f40e9409384ba40d201ac47d0439001e09280dc8007001c04c8317006a2a8401a80070132034c00183cb01260b7c5ea4093806a05540034035806a10dc04c809f04d2024c0d08c6e813f22ac003409981a64884003c00701a640bc18b902901b22732049c099006a032c0a38093203d02661df803481271a0463e4007806a034c003805504fe2dc4118819906560b941318283055606a410a407180c600f201ac00301a6026402a80c5036e073c038803507b6024c18b80cf0f2a401c70b80f3013e402a079c0ed00420fec1a59000818b01c401a80d30132015400183db0126032c06782b305923e2c803900b0a0e0182038c0350132034c02a8071135100d604c80d300aa000c01a8159029500d6069809900aa000c0388035136e0534049800705660b248468507045a0b7c12e880520e6165c91c9091018a3baa01ac0d3013201545b88159006a0a8c1608152806b04e412680f301a6026402a80030372087c01a413982b204e40a680f301a6026402a8003019e001c0e682a3037206dc21c821f187e183c01981f90fca207c4f2415981320b940e680d3013201540a683cb012603cc136803303162fc447a4153800627ac0cc81b5051a071a09cc14d0006024c16f813924d2388c010905c8273034c04c805500060f6c049814d12f2027404f8139039e0fec0f182df118a41c48ff906c829b027c049831701963e4c82b825d0b2a165c827926920b503ce04983172076058c079409f81a6026404f805481e7034c1e5903e813f2b5c079409981320534815809f013305640a68093062e02644ee91368133033c0498317029a056485080cb1f6a026477f8153223e034c0018597063a16b431c90df16ce0b245c7863482b305340678ffb029a024c06980d987960564816409981260c5c0a69029029a033c04c902d02c6036401e41638126056600182de829f1ccc14a409381260534069902e8127024c0a740f381a6015400182c90295024e0698055000603cc04981cd05ca052a049c0d300aa000c07981b9043e024a079c0d300aa03cc15182c113d6073413688e1006503ce069805500062462038c0f305d201c20a7c0d32081053601b8886829316540d84125804a049209fc599098900be017818a81432be40508b9a826f130c0b68290824714147c74111831a18840bb40f7804206fa066c0250065032636381df0f6102c60ef9035000a13ec13540ab9d3a0adc6f74093844609348fd81fe80f3095c0f68649148e46ea027ce5d00c2398a01dcccb167200ec3ae8339258601540078b63056627cc02790df223e3bfc02dc1db0e79013e02d803b0eba0ce49618055179e40d403c902d009e003c5b19305056627cc2278f0301561e2c04991f0815719dc3c3878101921a6c1c28299049d024e464822c80b700ec3ae8339258601540078bcf206a27cc03c902d16c60acc33b80ab00aa437c88f8eff0e7a0894419882f0fee48648fd805b02c62b440588475012609340c18f64809f00ec3ae8339258601545e7800f16c60acc4f980790cee112459c902d206a02ac86f911f1dfe1cf4112804f106616143fb878900ba054409140ab80aa27cc03c902d16c60acc19c80cf009e16143c4878702461e2c0a880ab030a3c0c0559123044a31b40b740ab8a06192c8f8404f80aa084c43e9233009e02ac39e8f0302fa3bfa055c055030a05f486f404fa24605f488f403b8cee04445b1930505fa27cc03c8339009e015401d85130f020e1405580c906b6093c14c82d703ea070c00240c98d421a7426b89a481574c1433b833916c60bf402785130f020e14088805505da) (q (ReplayFast.packedGroup 6 0x640b7858505d616841878c5707be112405f80c7032502fe29d81b118ca0b6415980be81af016c77440bf80b6088c4408b0f0ba5015e0278057004a1f540268c5700a202fc1598ccf0622035c15a82e7044a3b0206bc7b1009902fe0278057036e0b84012810d0b76013462b9245017a014402d8ee70132088c0e78adb0cbe0724369824d05b6082c23e80819e5e1eac798407b9d8e3b3476882f51da5015e00c8b7100ad013e3ea8025017a014401b804d248a40e481680bf00320dcc0c682b31f1e13ec627804f00f6038c941404f804a02fc00c8373031a1b3427d8051006e0acc0839035009e00640c685150a220dcc160822f0102066c26c832d18ea16a40f3404f80a200dc0268021009d02fe0288037004a3b640288037248a40e41099010804b013405f802501b204a205fc04d015e1e4a05ec2930cf202bc02680450a4e047c53582090f2502be0269245004238bc97180ad0792014402680bd015e084c62b8779051a05a205ec223110201340108c4f25c60f247148e23160a023c2c28e17001e0942057c935009902b6026802100a200dc70d407b9e0e3c2430d8eee80af07845958a150d1614d2028c117009b017c0268037067640f2026c04d00be021c82e404d830e01343829245084e01443bc807d14da23f4080816880a3109c0c3804d189e1c14095805100ae01660808059064607dc03d825f0282029e17081f080f700e402f80a7015e02fc20c81ea80b3040401c8c4f0e0a017c667812501a207f41da80bd0f0a097c91584ab11ee0a7202bc051030e0134095803900a60b9402b81fd017a097c3074057830e0134095805100a60b8417283b505b2109c382924500be0f1c59e84fb007a0cec2708c4f0072003406c831105420cf41ac87470e121ccc02b81c9049a01ec02c853b07c61614132844d015a080c939884713c2339c675853f07a502b619d805f01fa45aa03dc33b00be465c8aa91952322166451f40598676017c13c829522d1015e01c89990cae162c30740538256491419d839f0362481c15f8141067a03940e34051830e013409580d9078e2cc4213870502d2061c02882e1036d014602881870e0a01341e3812b1662036410a82510b4216a40cd8a6b0b0a040408683b50392097c0a08c6506be198c02680d9189e0cec02f86eb0446062c351888113c21124587859122a901460c3812b00be1c140268c4f078e2cc406b80d90072073c3df8051028207140d84051842a09442d4842700be12ac0578879199e0acc04c404d830e1c1402c842700ae01346678311014200f402887d5189e491419d805f00a645ac8b48b9d22c9014e02f92450236014c8878a5b232d014e02f859900f6443456a901e80a3016421380570142333c922831100be1c1402880690b76035c05680f5049a07240e7805302373ca43158f2681eb048407a8fe704ee472207ac59901ea0bcc7f087ab1fc902b619d805f22d63c2c8b48fc3027e4592028c059084e015c050812b073e333c922833b05ca0cf41aa8359075a1f6c188870500be05a46278b3d0e8e1c2406b84fb0a2e02b40e4824d00a245ac7858fc305c64552028c05f00b2109c38292450406211c0908051023603d48cb41219e52166414240ad9332195c3518a73129602b2050cccf248a0cec1cf82e5067a0d54382877900fa2c340b4404d830e015c02c84270e0a0f1c026864301422dc43bc807d03c205a429a868b079902860268c4f030e015c02f8059084e4914095803d0f0a2d1460282e503320b0c06b815b01423b7c07a8f9481430cec090404d8566061c02b8059084e1c14922833b00be028416282c1058600f40b485bb01ae088c0fc822d013247ec41a88c9039e0724126816b22d63c2c8b191691f8645948b38599009a13120b5c73d07623ca2050c2b3030e1c1402f80a100fa03a462780d702d6073c04c416b8e0a01f40b540a186760284951816b06764a8c5b881e504850286382805700b2109c050877902d20f344f582e5180905a69228254814304ac92280a1036e2d140b582e502820b5c4ef819900961f54351829b015a05a44a5416b825607245a2814080af015c063c2e11809015e02c8427051a04ac0208705248a064c1d6890d18ca0b140d8816b06460d6c1af835d0566043446880d1028a16145638229018e09bc0e2809b00ae198c29a8a6b08c1015e02f80d7248a0cec0fc823d106a112435186eb02de056c08984fb03061cf402b91690f5645920c1c2591e49031e0c184df018d064e146812b00820404382819902820a5c667819303ef1b6c43c81f6852f0724922828d02560a5c38282a101a22b1c080833b00be4a8c4ef829b03060a743f984aa853b491402f816f099a044c57c86a2852f01043829207160e0a6c560818310f207aa146c28d02030cb4080428da48a03c412d877916e21c1412189eb03660f340508251042a168423986a3036e14e40e441b5848627ac0da405980be0a3402c905c851b0a349719002851b017c82e805f067640f4146829380be001a146c6790e0a011403585270b0a491402f906720d2270c83142859e523c9c2cf8f2285070004057412f8042376c0978e1c82df18942e0414184be09b40cc405180be3f4c0288fda823f16940a041178676224a06fc78b041e2b3c1114085803200547ec407f844a07fa039c05f05d6) (ReplayFast.packedGroup 6 0xfe006803f00a9002e02d800b00da01bc7428e6300ca00dc0238e7480df01140378073806e009c73c8e6900ca011a037ce571caa003472d818b113a14f41e884ea80db003402d800b008a01bc0398e5700da396a039c00d00b6002c037883f008a01b4710406f9d26009c731406d831622744f0887310f60ff429e844907de11d4499400b801a011402a816d002a076c0368e0d1d1639f400580f11d4d01b60068055002a06840348aab1cf21414125831504ad01a67168e1f032e37fa02dc05b00d203ec02f4069837605d4737404780ea011a02fc1752249016e01b800d02da016c00c80551cb9016e72e800d00aa00547078e8d1d5e3a8c0cb8e7e80b3280403684a921ce303c8774057802201360bb840a809700fc04a4023801a0322007cb411ddd000e02685e30096000c5e7904b009a000c00780230b26088c44082890f75012e02680230006012c7e08fcd1672280c7e8404ba076003c02b8f111672113c0254057801e0bdc2278eda809b40ec0068023000601347d9805500a21f3c02b8fd101823b140088247142a3f241698e0480af00340288fcd00aa2dc40ac8bd116c605940cc8fcf0566039c0308fc880a300340788054809b0034007874b00aa0bec77e404b8c520bdc8c44023801a45648b68003001a3f1c0078f0d089e07b415b916107fe39b2001c00d00060134011804b00a245648b68fc7224645ec1118b39110204ec55b8929011e1214786916103aa3db2028d03f00a201340118269152d014602680230b2a012c0019127223e3ecc582912105f63bf4027c1d50815012e025804d809a013c0288fc51f4a003402a805380320b7a028c00d00a20132027c00d00aa00641318b711f8e45f424182c722fe05745d18b0d030a45e40e78abf0e7603b2026c00d2082000c81f804f1f4a3f2c2ca8b050099013e006805501d20b1c0ae90472076140c70e82d32085000e0068003009e015400c903f00a63f1c16f8fa480a70034028c05500322dc41638ba3037206141b0827f13d5013e001804b8046012c81680651f89012e025817f009e09a4890404f80ca01361348fc2809700347e380652245008e038909e8007003401180030096448c816817f213d012e00680030046012c0a1804d009e3e940bf8fc6809f00341f380e909060b1c0ae80f6809b00348b68fc522ae03a42419173026a025a001c00d0046012c0a1804d205a457c7e28b7101d20054163809f0005013600680230096050c027804d215209a48aa404f801a45847e3912301d200541638b7104e501360268fc3224242ac074859504ce459a026c2691ff9012e00681a100aa00f4891902d0b2a1ecc0c582752241008e031803d0096009c0dd8b39004602ec8af80b922a9008e0c5889d044622040268023040e020a026c00d22b245b478689290279012e0068063007a2a5c02590410047008c1348f6a809700340ea8fc504d23f1a01fc04503b500e64b9841d03c206744b94035972e07fa012c03f081500360268051004a02b4382807d18ae00341098025015a0134382807d18ae0144025800d14b6021c92285c8801b0094056804d0e0a01f40068087007200f401a8051248a014c0278eec80a700340438ee0809f186c775404b815a1c14012807d010e00e401e8035001a01a4028804d248a012c78a8f1d0c363c6a025c0ad0e0a009403e8087007200f401a804d18ae01a40289245044a416c178904e807302b4012810100720ecc0534039810e0034056802503260b1403d4035809a313c051400d989e013404380a3009a00d40568705004a01f4922833b02160f1c01c800d189e01a4028805f00b2013c02b8b3d00a613ec16c82e500960ed414180a9049a097c0a0806f03fa1e9418886a304061b4c4208847119e2784827821d07a60e541f484591d3d00d60568705004a01f4922833b02160f1c01c800d189e0144026842700b2013c02b805305ca012c1da82830152093412f814100de07f43d2831104061a8c42086d3119e00d40514059815a1c14012810b189e0162012c0250e0a02b202bd24500e606aa012c0af004a1e4c026404f87460eac19e8124804b015c02785bb0faa009405e8051009a491405f84fb00b60a3405082b30f6201fc29980611fd63eac7fa861b1fe501fe922804d00a202f4012804f017e13ec02d828d01420acc3d8805700fe41cc8488eeb01c6403203fc0611dca421480380e320d9016e02785bb004a02f4028804d248a315c60282e100b6333c188807b007a088c1738acf044a3b847738eed05723baa03dcc650325016e02780bd004a1f542dd8057180a0b9417082d9009a0cec62b812b017e014492282b315f20b5c1d6835b010200f4025809b08920f740e9923300b61cf42c283e30a763b941538eea80b7315c380824d00fe016c097807a81371a8c528819117ba0f8400080a88103013c05e80250faa16ec02b8c0505c20b5c1d680bf248a2be41ad833f0d9a0a84159812b0116013462b85150a2213ec3e180af00a20f1c08e8bf7008203440a283dd11a21c040cd809b0d46161412684b70da6020406b805b00f6074c08188bb04421bf42ea8455111e223441287ef122e058405b879713061d6c4c5408180b6088c773888115b62c3c040820a80ff3ba4838843b00fd02fe02f804f0b76009405e8051009a49140c681131736)))) (q (q (ReplayFast.packedGroup 6 0xe60069041207600e4022804080970f049704041808229dc0034049829600fc09940458072011400c816d207e01240298044809301141e0801917ee3ff2022c00d0082001c013c02b004e050a020c02b2026018c813809d12f20fec0e781bf04c6411c07690488073410c01580410072447c03190e68073010401c8c4b157100e6015804900c6011401c4049801a00ac57b8142808b003401581f30285010681d800d1862015201cc05921e100d6116924b008a127454d83fb03da112431389b8805b09a4003402b801a068402a8887000900960938397041d00760c580b10c32001a00bc4fb0a060072009c17f000d001662288e7000a005c016802b205a00e408480410056004c01280d91d8600d417c8049207100d60d08f0503de092c0eb80db0131004e02080131bbd00b6009802b007240d4020825d1d85005e816802b002e00e41524005809640d4816802b000a40e4016802b205a001481c8041206a280c0268fb4805b164c15a850704721bcc01a8895100603840168e54809740b4015804b000a40e42c980352051012e816802b000a40e4320804b1f6a3eec0918136809700ac00280410d720b2c81c859300961c3c27d89e3009b013c77f404b8622037c81c404988220a045c240418082011e0ba9026808308940e982e724660c4439e82b302c500e681681a10b2a164c118803c800b0014015c00d205d0016814800505f2001a002c1a1001a109c01d803d0b2a077c81a802b028e1e6c002832f026213ec1328449152a0a640fa40358a0a13a4124886a80630084003401380260132015c2c502f900760029034800f3e9c006800700aa40aa003c01d1dbe003482f800720ba00ac01a844f00720bdc0184039808203c40158f95006a113c02082c701860bdc0ae91c48063068455580291d2100ae01a8049089e141406a8041000e0074028803100563882018c00d006a113c03c402b801a0f241b381bf16e2078429a8115023200c45968039037a26b40158adc8083003401a800700c640b489c82ff206a00a400a82cf1f6d00d6031902b009241340df8b71003a010400c8263006a078450a853517460a6412782e524d900d601a9069001a011c131862908924b045b585770846086428f4035809605640b289eb079a087c11191fb00690126003905c805f29b417281b6803b003482f8049002200740df80290e96016c7ef8fe51fc62d04032873505660a3c7e9401d805e00440148049037e016c5a08065056600747468e931d221414030402f802200a45a0806505660074282802e80cb0364044401d801a035402d804916e206fc3a68367231e464c8ca8e790a0e1cd400e896902f600ca02dc063034640aa025c00d0082001c8af91610096455400c8a6905be45ac01d90aa80970034020800722be458402591670a0608b492581c1215600ec1a4916a80970034020800722be458402584fb0a0a00147e1916b05aa22fc52481550b26087c7858151089e034a025c0410096458c1698e6880970034020916100c64484003915f03c211c4933808d22d603047854007800e03c4024c0632055001e006800720bd00fe172832d01e5001e0318007205606fc8334007800e01240ed803f00964134437829080970034003804903b6043a01fc007009200fc02581e1167e192411b8c3c8097001c0248063206a140c11b912a807f018c815871116e2078459f8535022a49b417280ff023200347ca8e2103c230c41b3904d00620fec0fd4007a002003482f800d000e018c0208263005227bc00a80f1224244ac7808fb70a0a0ee405980dc800f419401f8063008e012c72b81bf0016001a025c2670b0a062c44e8503163a007417b844900960374428840a809700cc4289068808f003482f403fa09a018c01f804b1cad00fe01f80068083007c710400b801a011c03580471c36388402080650016016c74f806d0032098c74e828b05b201dc0d48507058e382a036ce7b1516065c74e80e91c15016e71680650a7a05240328ba500b501060238041001a01ae02a8e1a80830194023800b00d6398c8168e5d1cae01b472a801904fa14f40ed80d9008238c4546825304e2397c23a844903b101b673182d1206a00a40cb815280d701940238175001606845b8806b1cd23a24746847118620f6c6b0817b1cf22aac0a08de503a2059474a406b80d601bc713808b08e230c43c281e124da05ec59f8baf05b241540368e1080df3abc8f98eb080d738b4035808b1d3211c4618878503c249b40bd8e7b167e0b640368e0a80d72f4c546805b9c2e00ec7174047804e3882005c05b0016011c0138e92808f00347548045078a011c7498167032a384a023c00d00aa398a005c05b0016011c710806500d6065c29e800d00aa025c81a823f09f6380c37882cb05b2053c386406b9c4214f4035816d02a6141404b84e7206a225c0d2856911da02c416c8a4480d714f402283c501161e14035926d02f6059c16c806d1c2249a44c78e1480db078429e83c90a0a139c44b887111da1c7c39989730dae00e41fd87cb0afe15dc38d89b315ce27c425f82870ab101960068e24808f016c01b80271cd2019493480750d0e011c74a8e8f0f56088c56d8acf00da11d406782050b2e09345ac8e3680db28a44ff85850892289c17b83110d723a42032c00d1d15016e0398e1f1c36) (q (ReplayFast.packedGroup 5 0x52a007cb71058204040da4009801a009c0318009001e171c5a089ef058e3ed400e90a100760e4400b401d801a018c00789ef16820b1c7da85c7205a44bc2ca8016801f003c00e4017801a024c897400f82f200340318311004a40d400b902d225e1d2c7da82390ed6003a00ec00d00c6005c816801d226e0e44111800d000644bc8fd8881159e0804101822b04220834107821f08921ab43c58a83226100760068063002e40b477f912f00761d2c07c90a11f6a165411d401780c639544738030801f031489b4009804e00240319039001e005c00e400f801e00b40068063205a0adc02b8f02805b00340318d0a801f00340319039001e322c003400f8d06102c55e844901d500260138009001d009616481628013009c0048139004a00540b6840a804b0094023402b87fe001a012c0270a0a018c7c74009801a018c004800f02e229d47618011069200a45b0400f801a018c8174009801a018c0078d4d1a96005406a822303161fd444089e100120534227828914ba095c11a85890b1a158c25d861f104a00940af8d9100b9009600180151b220b9a004c003001a088c567888123f6003c213875500c642944fe8801063a00241d8881f156e112410786ad043e1e2c5419146801f035403186290446062c2278815159e22740158025058e003a012c0030b260c744068024805700541f6800700ce102a013c00d00aa055a00fc17f0059006e01b8003803e000c0ba801b2561007e3e280028037000c00f800d003648840ba401b82ea258c0ba801b10b2312a00dc175189605d4455817500c60f2401381050036062c90c802b007a0cd435c8617015500ae0ba8b390b2a09841448def008637c2013c02703aa06bc0c740278436001a00fc01f0007000c44980068007000c013890f0065000e0018063204d009e015802702da40fa015c041004e05dc033802b04d23bc2015c2b70071000e0068027008200e41e4802b028628040b6806702ee43ac0388ef9089e1c2c0014027808200e4015804d008a3ebc2828051001a01140134053953a032a028c19f000d011e0cf826b000d01160228047009f07849368d6116e206fc07885350a720b0412281b2808f018c023404d80560132022c02b008a013600a9012808b010401c802b008a018c8778faf0a0a07ec0cf83fd000d01160068041007200ac0a18011008a3f247878505007201040008257049611242278585073245ba022c00d0056050c008804500720004020818b009a07ec0c08855000d013601c818b13c23814762840514be29742248fc50cf200842218007093a032a022c0410072017c7d98e530a0a0b4a020c00d2081) (ReplayFast.packedGroup 4 0x3412287a525c6129c0e18a590d46111c482400b800e0084005400180022dc417282c105dd0056148819f0055000600a802f002e0e0c0d981b9038a27ac000825b0312183c3128c26802f005401781b3037207140008ac0802b2dc40f440138a0614147ce4011834e0e841668015058e2d04024400f819a001a001c0090006003c3c98006801f387c029904e8007002401380130006003400790b90022109c01481bf002e007417291a5234e2edc8d4831d07b6468415d824109a228cc52591a28027009c00481bf0022003c00982cd034e0e841638b410265004e0098011005100765b8814b058206d200bcb7102b205940da4013801a003c2138013176e007c61b824a802719dc1138007004201a2008c00f002219dc00e8013002e38d2009c677044e004a00ec00d002239f433b8017844e00c2008c00d0006004400a800f084e2edc078804f002e46a485c8fd51e2e088c40a827a802f00345b881bf0e9a00541b38427016a2edc00e8017186e42ec8608aef217d0076042825d2359005e00180110002005c42383b1049a07240ee81cd05ca05fc003823318761f2c307401785ba0c24003400f801e00bc00b803f005e003c00b8b71048606cc12d89ea802f2dc400a8001035a0b040f2819918be0a8436c821702220242007c00f007e))) (q (ReplayFast.packedGroup 3 0x5c3294021803e002c00a84050002073413681cb149649b41c4802f002208b401a81fb24963b1c5e380a51da5007e006801500162dc400081cd028209b4525926d071200bc008801f05a6030c12181730892293a00fc1cd0282072c0e78a9d001a10140f182d3056e231427d8fe90ca603bc00bc73318110056006802f002a37a415b8a9d1d2d00560178011033e00d42828e0b056e3762005c00d000249b40058ea3002206bc707400b800249b401780110016005c000926d0016004415b80351116005200bc1af1d95002e006800124da41da003c003004e0024005800116e22dbc36c8007149649b401780110046) (q (ReplayFast.packedGroup 2 0x2e01880270002000c0318e1a80130034000802700c6000c817400780960002001c1b7001a015400c82e5003900060048001001e009c00480030002001c0968032800f00440788013033d000600480270006001c5b88001039a05040e581cf0022002c00a8405003e00840cf81e3006a0adc27d88c510c2) (ReplayFast.packedGroup 1 0x6c00180050001000e001800d00a9000e0d080018012009c0008003000e04e400c840b05be002c00080270032019c00180631ff5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36659 : (runProg 6 (evenMask 217) (s36659,get4 s36659 0) p36659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h57 h68 h75 h89 h114 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36659 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R (R Z7298 u11 11) u75 75),(R u65 Z20 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5059,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1827,Z5861,Z1827,Z1827⟩,⟨(R u112 Z2429 112),(R Z6749 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z295,Z3665,(R (R Z7384 u11 11) u75 75),Z295⟩,⟨(R u32 Z1210 32),Z5234,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1991,Z6092,Z1991,Z1991⟩,⟨(R u113 Z2720 113),(R Z6844 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,Z3866,Z7528,Z505⟩,⟨(R u96 Z1445 96),Z5459,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2142,(R (R Z6284 u11 11) u75 75),Z2142,Z2142⟩,⟨Z2985,Z6962,Z2985,Z2985⟩⟩,⟨⟨(R Z747 u11 11),Z4755,Z7672,(R Z747 u11 11)⟩,⟨(R u96 Z1603 96),Z5714,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z6556,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3153 u121 121),Z7156,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3455,(R (R Z7317 u11 11) u75 75),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1096,Z5091,Z1096,Z1096⟩,⟨(R Z1868 u68 68),Z5942,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u112 Z2472 112),(R (R (R Z6770 u11 11) u68 68) u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z341,Z3708,Z7413,Z341⟩,⟨(R u89 Z1281 89),Z5272,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2018,Z6140,Z2018,Z2018⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6862 u68 68),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z622,Z4012,Z7569,Z622⟩,⟨(R u89 Z1497 89),Z5541,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2176,Z6347,Z2176,Z2176⟩,⟨(R (R Z3025 u51 51) u57 57),Z7003,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z4848,Z7748,Z883⟩,⟨(R u96 Z1643 96),Z5747,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2328,Z6602,Z2328,Z2328⟩,⟨(R u118 Z3193 118),(R (R Z7187 u11 11) u75 75),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3519,(R (R Z7336 u11 11) u75 75),(R u65 Z231 65)⟩,⟨(R u118 Z1137 118),Z5140,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1919,(R Z5976 u68 68),Z1919,Z1919⟩,⟨(R u113 Z2516 113),(R Z6791 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z389,Z3769,Z7451,Z389⟩,⟨(R u89 Z1338 89),Z5332,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2041 48),Z6200,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2827,(R (R Z6901 u11 11) u75 75),Z2827,Z2827⟩⟩,⟨⟨Z663,Z4416,Z7608,Z663⟩,⟨(R u32 Z1521 32),Z5583,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2214 u11 11),Z6402,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3078,Z7050,Z3078,Z3078⟩⟩,⟨⟨(R u3 Z944 3),Z4903,Z7780,(R u3 Z944 3)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5782,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2346,Z6664,Z2346,Z2346⟩,⟨Z3254,Z7228,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z276,Z3618,(R (R Z7364 u11 11) u75 75),Z276⟩,⟨Z1181,Z5183,Z1181,Z1181⟩,⟨Z1957,(R Z6022 u68 68),Z1957,Z1957⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6815 u68 68),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3831,Z7494,(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1388 89),Z5393,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2083,(R (R Z6248 u11 11) u75 75),Z2083,Z2083⟩,⟨(R u118 Z2869 118),(R (R Z6924 u11 11) u75 75),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z695,Z4628,Z7653,Z695⟩,⟨(R u96 Z1559 96),Z5661,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),Z6460,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3115,Z7079,Z3115,Z3115⟩⟩,⟨⟨Z1019,Z5001,Z1019,Z1019⟩,⟨(R Z1761 u114 114),Z5830,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2378 112),(R Z6719 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,Z7261,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3420,(R (R Z7303 u11 11) u75 75),(R u65 Z30 65)⟩,⟨Z1076,Z5064,Z1076,Z1076⟩,⟨Z1843,Z5866,Z1843,Z1843⟩,⟨(R u112 Z2433 112),(R Z6755 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z299,Z3672,(R (R Z7393 u11 11) u75 75),Z299⟩,⟨(R u32 Z1219 32),Z5247,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1997,Z6102,Z1997,Z1997⟩,⟨(R u118 Z2763 118),(R Z6848 u68 68),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z509,Z3871,Z7533,Z509⟩,⟨(R u96 Z1452 96),Z5484,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2156,Z6296,Z2156,Z2156⟩,⟨(R (R Z2994 u114 114) u121 121),Z6969,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z773 u75 75),Z4763,Z7686,(R Z773 u75 75)⟩,⟨(R u96 Z1607 96),Z5724,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2303,Z6569,Z2303,Z2303⟩,⟨(R Z3157 u121 121),Z7172,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3464,(R (R Z7322 u11 11) u75 75),(R u3 Z146 3)⟩,⟨(R Z1119 u54 54),Z5101,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1873,(R Z5953 u68 68),Z1873,Z1873⟩,⟨(R u112 Z2476 112),(R (R (R Z6775 u11 11) u68 68) u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3716,Z7424,(R Z348 u67 67)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5291,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2022,Z6156,Z2022,Z2022⟩,⟨Z2796,(R Z6867 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4168,Z7577,(R (R Z644 u5 5) u9 9)⟩,⟨Z1502,Z5550,Z1502,Z1502⟩,⟨Z2180,Z6356,Z2180,Z2180⟩,⟨Z3044,Z7008,Z3044,Z3044⟩⟩,⟨⟨Z920,Z4863,Z7753,Z920⟩,⟨(R u96 Z1647 96),Z5751,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2334,Z6614,Z2334,Z2334⟩,⟨Z3211,Z7195,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3525,(R (R Z7341 u11 11) u75 75),(R u65 Z238 65)⟩,⟨(R u118 Z1141 118),Z5145,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1924,(R Z5992 u68 68),Z1924,Z1924⟩,⟨Z2646,(R Z6798 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z437 65),Z3793,Z7455,(R u65 Z437 65)⟩,⟨(R u89 Z1342 89),Z5362,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2048 48),Z6212,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2834 u115 115),Z6910,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z667,Z4536,Z7615,Z667⟩,⟨(R u32 Z1531 32),Z5603,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2226,Z6420,Z2226,Z2226⟩,⟨Z3093,(R (R Z7055 u11 11) u75 75),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4910,Z7795,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1712,Z5787,Z1712,Z1712⟩,⟨(R u48 Z2350 48),Z6696,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3261,Z7232,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z283,Z3635,(R (R Z7369 u11 11) u75 75),Z283⟩,⟨Z1188,Z5189,Z1188,Z1188⟩,⟨(R u118 Z1962 118),Z6036,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u49 Z2692 49),(R Z6820 u68 68),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z489,Z3848,Z7503,Z489⟩,⟨(R u89 Z1401 89),Z5410,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6258 u11 11) u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2882 118),(R (R Z6929 u11 11) u75 75),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z706,Z4664,Z7658,Z706⟩,⟨(R u32 Z1574 32),Z5681,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2259 48),Z6470,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3125,Z7103,Z3125,Z3125⟩⟩,⟨⟨Z1030,Z5020,Z1030,Z1030⟩,⟨Z1770,Z5834,Z1770,Z1770⟩,⟨(R u112 Z2388 112),(R Z6724 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,Z7265,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3439,(R (R Z7307 u11 11) u75 75),(R u65 Z67 65)⟩,⟨Z1083,Z5068,Z1083,Z1083⟩,⟨Z1847,Z5870,Z1847,Z1847⟩,⟨(R u112 Z2437 112),(R Z6760 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z309,Z3680,(R (R Z7397 u11 11) u75 75),Z309⟩,⟨(R u96 Z1235 96),Z5260,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2006,Z6112,Z2006,Z2006⟩,⟨(R u118 Z2770 118),(R Z6853 u68 68),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z590 u11 11),Z3875,Z7539,(R Z590 u11 11)⟩,⟨Z1466,Z5507,Z1466,Z1466⟩,⟨Z2164,Z6320,Z2164,Z2164⟩,⟨Z2999,Z6979,Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4792,Z7737,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z5733,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2311,Z6576,Z2311,Z2311⟩,⟨(R Z3179 u54 54),(R (R Z7176 u11 11) u75 75),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z158,Z3493,(R (R Z7326 u11 11) u75 75),Z158⟩,⟨Z1126,Z5116,Z1126,Z1126⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z5958 u68 68),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u112 Z2480 112),(R Z6780 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z353,Z3759,Z7430,Z353⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5304,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2027,Z6168,Z2027,Z2027⟩,⟨(R Z2810 u51 51),(R Z6879 u68 68),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z651,Z4232,Z7593,Z651⟩,⟨Z1507,Z5563,Z1507,Z1507⟩,⟨Z2184,Z6370,Z2184,Z2184⟩,⟨(R (R Z3051 u115 115) u121 121),Z7015,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z930 u81 81),Z4882,Z7769,(R Z930 u81 81)⟩,⟨(R u96 Z1651 96),Z5765,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2338,Z6624,Z2338,Z2338⟩,⟨Z3234,Z7211,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z261,Z3564,(R (R Z7355 u11 11) u75 75),Z261⟩,⟨Z1160,Z5156,Z1160,Z1160⟩,⟨(R Z1945 u54 54),(R Z5999 u68 68),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6805 u68 68),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u65 Z450 65),Z3821,Z7475,(R u65 Z450 65)⟩,⟨Z1350,Z5370,Z1350,Z1350⟩,⟨(R u112 Z2064 112),Z6230,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2839 u115 115),Z6915,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z671,Z4572,Z7629,Z671⟩,⟨(R u32 Z1535 32),Z5631,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2237 u75 75),Z6428,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3103,(R (R Z7060 u11 11) u75 75),Z3103,Z3103⟩⟩,⟨⟨Z992,Z4926,Z7802,Z992⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5810,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z6708,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7237,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z287,Z3644,(R (R Z7374 u11 11) u75 75),Z287⟩,⟨Z1195,Z5203,Z1195,Z1195⟩,⟨(R u118 Z1970 118),Z6054,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2699 49),(R Z6825 u68 68),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z496,Z3855,Z7508,Z496⟩,⟨(R u32 Z1420 32),Z5414,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2130 u121 121),(R (R Z6264 u11 11) u75 75),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2959,Z6934,Z2959,Z2959⟩⟩,⟨⟨Z718,Z4716,Z7663,Z718⟩,⟨(R u32 Z1579 32),Z5697,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2273 112),Z6484,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3131 u57 57),Z7116,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z1039 u68 68),Z5036,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1796,Z5844,Z1796,Z1796⟩,⟨(R u48 Z2403 48),(R Z6730 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3341,Z7271,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3447,(R (R Z7312 u11 11) u75 75),(R u65 Z71 65)⟩,⟨(R Z1091 u81 81),Z5072,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1858,Z5918,Z1858,Z1858⟩,⟨(R u48 Z2461 48),(R (R (R Z6765 u11 11) u68 68) u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z330,Z3701,Z7405,Z330⟩,⟨(R u96 Z1242 96),Z5264,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2014,Z6122,Z2014,Z2014⟩,⟨(R u118 Z2780 118),(R Z6857 u68 68),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z3879,Z7551,(R (R Z616 u68 68) u75 75)⟩,⟨Z1481,Z5529,Z1481,Z1481⟩,⟨Z2169,Z6336,Z2169,Z2169⟩,⟨Z3018,Z6997,Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4825,Z7741,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z5743,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2315,Z6588,Z2315,Z2315⟩,⟨(R Z3184 u54 54),(R (R Z7181 u11 11) u75 75),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3506,(R (R Z7331 u11 11) u75 75),(R u65 Z221 65)⟩,⟨(R u118 Z1130 118),Z5133,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1906,(R (R (R Z5966 u11 11) u68 68) u75 75),Z1906,Z1906⟩,⟨(R u112 Z2484 112),(R Z6786 u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z378,Z3763,Z7446,Z378⟩,⟨Z1333,Z5311,Z1333,Z1333⟩,⟨(R u48 Z2032 48),Z6186,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2817,Z6893,Z2817,Z2817⟩⟩,⟨⟨Z656,Z4344,Z7598,Z656⟩,⟨(R u89 Z1511 89),Z5576,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2188,Z6388,Z2188,Z2188⟩,⟨Z3056,Z7021,Z3056,Z3056⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4893,Z7775,(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5774,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2342,Z6644,Z2342,Z2342⟩,⟨Z3250,Z7220,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3613,(R (R Z7360 u11 11) u75 75),(R (R Z269 u2 2) u5 5)⟩,⟨Z1167,Z5167,Z1167,Z1167⟩,⟨(R u118 Z1953 118),(R Z6014 u68 68),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2673,(R Z6810 u68 68),Z2673,Z2673⟩⟩,⟨⟨Z472,Z3827,Z7487,Z472⟩,⟨Z1360,Z5375,Z1360,Z1360⟩,⟨(R u112 Z2071 112),(R (R Z6240 u11 11) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2864 u54 54),(R (R Z6919 u11 11) u75 75),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z679,Z4588,Z7645,Z679⟩,⟨(R u96 Z1549 96),Z5649,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2241 u75 75),Z6444,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3108,(R (R Z7065 u11 11) u75 75),Z3108,Z3108⟩⟩,⟨⟨Z1014,Z4945,Z7829,Z1014⟩,⟨Z1751,Z5823,Z1751,Z1751⟩,⟨(R u48 Z2364 48),(R Z6714 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7256,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z291,Z3658,(R (R Z7379 u11 11) u75 75),Z291⟩,⟨Z1199,Z5221,Z1199,Z1199⟩,⟨Z1980,Z6076,Z1980,Z1980⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6839 u68 68),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z501,Z3860,Z7523,Z501⟩,⟨(R u32 Z1431 32),Z5423,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2135 u121 121),(R (R Z6272 u11 11) u75 75),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6947,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z724,Z4741,Z7667,Z724⟩,⟨(R u96 Z1599 96),Z5706,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),Z6492,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3146,Z7150,Z3146,Z3146⟩⟩,⟨⟨Z1044,Z5055,Z1044,Z1044⟩,⟨(R (R Z1817 u67 67) u115 115),Z5852,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2407 48),(R Z6740 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,(R (R Z7293 u11 11) u75 75),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R (R Z7299 u11 11) u75 75),(R u65 Z21 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5060,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1828,Z5862,Z1828,Z1828⟩,⟨(R u112 Z2430 112),(R Z6751 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z296,Z3666,(R (R Z7386 u11 11) u75 75),Z296⟩,⟨(R u32 Z1215 32),Z5236,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1992,Z6096,Z1992,Z1992⟩,⟨(R u113 Z2724 113),(R Z6845 u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z506,Z3868,Z7529,Z506⟩,⟨(R u96 Z1446 96),Z5463,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2144,(R (R Z6288 u11 11) u75 75),Z2144,Z2144⟩,⟨Z2988,Z6964,Z2988,Z2988⟩⟩,⟨⟨Z748,Z4757,Z7677,Z748⟩,⟨(R u96 Z1604 96),Z5715,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2292,Z6560,Z2292,Z2292⟩,⟨(R Z3154 u121 121),Z7157,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3456,(R (R Z7318 u11 11) u75 75),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1100,Z5095,Z1100,Z1100⟩,⟨(R Z1869 u68 68),Z5943,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2473 112),(R (R (R Z6771 u11 11) u68 68) u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z342,Z3710,Z7415,Z342⟩,⟨(R u89 Z1283 89),Z5280,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2019,Z6146,Z2019,Z2019⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6863 u68 68),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z628,Z4100,Z7571,Z628⟩,⟨(R u89 Z1498 89),Z5543,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2177,Z6348,Z2177,Z2177⟩,⟨Z3031,Z7005,Z3031,Z3031⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4854,Z7750,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5748,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2331,Z6604,Z2331,Z2331⟩,⟨(R u118 Z3201 118),Z7188,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3521,(R (R Z7337 u11 11) u75 75),(R u65 Z232 65)⟩,⟨Z1138,Z5141,Z1138,Z1138⟩,⟨Z1920,(R Z5978 u68 68),Z1920,Z1920⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R Z6792 u68 68),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121)⟩⟩,⟨⟨Z403,Z3771,Z7452,Z403⟩,⟨(R u89 Z1339 89),Z5336,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u48 Z2044 48),Z6202,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2828,Z6904,Z2828,Z2828⟩⟩,⟨⟨Z664,Z4492,Z7610,Z664⟩,⟨(R u32 Z1522 32),Z5585,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,Z6404,Z2217,Z2217⟩,⟨Z3080,Z7052,Z3080,Z3080⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4904,Z7781,(R (R Z958 u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5784,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2347,Z6668,Z2347,Z2347⟩,⟨Z3258,Z7229,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z277,Z3619,(R (R Z7366 u11 11) u75 75),Z277⟩,⟨Z1185,Z5184,Z1185,Z1185⟩,⟨(R u118 Z1958 118),(R Z6026 u68 68),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6816 u68 68),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3832,Z7497,(R (R Z484 u2 2) u9 9)⟩,⟨Z1395,Z5394,Z1395,Z1395⟩,⟨Z2084,(R (R Z6254 u11 11) u75 75),Z2084,Z2084⟩,⟨(R u118 Z2870 118),(R (R Z6925 u11 11) u75 75),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z697,Z4632,Z7654,Z697⟩,⟨(R u96 Z1560 96),Z5662,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2253 48),Z6462,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3119,Z7088,Z3119,Z3119⟩⟩,⟨⟨Z1022,Z5002,Z1022,Z1022⟩,⟨(R Z1762 u114 114),Z5831,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2385 112),(R Z6721 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3324,Z7262,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3433,(R (R Z7304 u11 11) u75 75),(R u65 Z32 65)⟩,⟨Z1077,Z5065,Z1077,Z1077⟩,⟨Z1844,Z5867,Z1844,Z1844⟩,⟨(R u112 Z2434 112),(R Z6756 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z300,Z3675,(R (R Z7394 u11 11) u75 75),Z300⟩,⟨(R u32 Z1221 32),Z5253,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1999,Z6104,Z1999,Z1999⟩,⟨(R u118 Z2764 118),(R Z6849 u68 68),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z510,Z3872,Z7535,Z510⟩,⟨(R u96 Z1456 96),Z5487,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2158,Z6304,Z2158,Z2158⟩,⟨(R Z2995 u121 121),Z6973,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z774,Z4767,Z7733,Z774⟩,⟨(R u96 Z1608 96),Z5727,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2308,Z6570,Z2308,Z2308⟩,⟨Z3158,(R (R Z7173 u11 11) u75 75),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3465,(R (R Z7323 u11 11) u75 75),(R u3 Z147 3)⟩,⟨(R Z1121 u54 54),Z5104,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1892 u33 33),(R Z5954 u68 68),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u112 Z2477 112),(R (R (R Z6776 u11 11) u68 68) u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3733,Z7425,(R Z349 u67 67)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5293,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2024,Z6158,Z2024,Z2024⟩,⟨Z2797,(R Z6868 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z647,Z4172,Z7588,Z647⟩,⟨(R u89 Z1503 89),Z5558,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2181,Z6364,Z2181,Z2181⟩,⟨(R (R Z3046 u115 115) u121 121),Z7009,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z921,Z4867,Z7765,Z921⟩,⟨(R u96 Z1648 96),Z5752,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2335,Z6616,Z2335,Z2335⟩,⟨Z3222,Z7196,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3528,(R (R Z7342 u11 11) u75 75),(R u65 Z239 65)⟩,⟨Z1142,Z5146,Z1142,Z1142⟩,⟨Z1925,(R Z5994 u68 68),Z1925,Z1925⟩,⟨Z2647,(R Z6800 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z3794,Z7457,(R u89 (R u65 Z440 65) 89)⟩,⟨(R u89 Z1343 89),Z5363,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u48 Z2050 48),Z6220,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2835 u115 115),Z6911,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z668,Z4560,Z7617,Z668⟩,⟨(R u32 Z1532 32),Z5616,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2229,Z6421,Z2229,Z2229⟩,⟨Z3099,(R (R Z7056 u11 11) u75 75),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4911,Z7799,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1723,Z5788,Z1723,Z1723⟩,⟨(R u48 Z2351 48),Z6698,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3262,Z7234,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z284,Z3637,(R (R Z7370 u11 11) u75 75),Z284⟩,⟨Z1190,Z5191,Z1190,Z1190⟩,⟨(R u118 Z1966 118),(R (R Z6038 u11 11) u75 75),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u49 Z2693 49),(R Z6821 u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z491,Z3850,Z7504,Z491⟩,⟨Z1404,Z5411,Z1404,Z1404⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6259 u11 11) u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2891,(R (R Z6930 u11 11) u75 75),Z2891,Z2891⟩⟩,⟨⟨Z707,Z4676,Z7659,Z707⟩,⟨(R u32 Z1575 32),Z5684,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2260 48),Z6472,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3126 u57 57),Z7110,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z1036 u68 68),Z5022,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u3 Z1774 3),Z5836,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2389 112),(R Z6725 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,Z7266,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3441,(R (R Z7308 u11 11) u75 75),(R u65 Z68 65)⟩,⟨Z1084,Z5069,Z1084,Z1084⟩,⟨Z1850,Z5871,Z1850,Z1850⟩,⟨(R u48 Z2456 48),(R Z6762 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z310,Z3684,Z7401,Z310⟩,⟨(R u96 Z1236 96),Z5261,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2007,Z6114,Z2007,Z2007⟩,⟨(R u118 Z2774 118),(R Z6854 u68 68),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z591,Z3876,Z7542,Z591⟩,⟨Z1475,Z5508,Z1475,Z1475⟩,⟨Z2165,Z6324,Z2165,Z2165⟩,⟨Z3005,Z6992,Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4796,Z7738,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z5738,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2312,Z6578,Z2312,Z2312⟩,⟨(R Z3180 u54 54),(R (R Z7178 u11 11) u75 75),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z159,Z3495,(R (R Z7328 u11 11) u75 75),Z159⟩,⟨Z1127,Z5120,Z1127,Z1127⟩,⟨Z1899,(R Z5961 u68 68),Z1899,Z1899⟩,⟨(R u112 Z2481 112),(R Z6781 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z354,Z3760,Z7431,Z354⟩,⟨Z1307,Z5305,Z1307,Z1307⟩,⟨Z2028,(R (R Z6170 u11 11) u75 75),Z2028,Z2028⟩,⟨(R Z2813 u51 51),(R Z6880 u68 68),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z652,Z4236,Z7594,Z652⟩,⟨Z1508,Z5564,Z1508,Z1508⟩,⟨Z2185,Z6372,Z2185,Z2185⟩,⟨Z3052,Z7018,Z3052,Z3052⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4883,Z7772,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z5767,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2339,Z6628,Z2339,Z2339⟩,⟨Z3235,Z7215,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z262,Z3566,(R (R Z7356 u11 11) u75 75),Z262⟩,⟨Z1161,Z5158,Z1161,Z1161⟩,⟨(R Z1948 u54 54),(R Z6000 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6806 u68 68),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3822,Z7476,(R u89 (R u65 Z452 65) 89)⟩,⟨Z1351,Z5371,Z1351,Z1351⟩,⟨(R u112 Z2065 112),(R (R Z6234 u11 11) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,Z6916,Z2840,Z2840⟩⟩,⟨⟨Z676,Z4576,Z7630,Z676⟩,⟨(R u96 Z1546 96),Z5633,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2238 u75 75),Z6434,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3104,(R (R Z7061 u11 11) u75 75),Z3104,Z3104⟩⟩,⟨⟨Z993,Z4927,Z7804,Z993⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5813,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z6710,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7248,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z288,Z3649,(R (R Z7375 u11 11) u75 75),Z288⟩,⟨Z1196,Z5205,Z1196,Z1196⟩,⟨Z1972,Z6056,Z1972,Z1972⟩,⟨(R u49 Z2700 49),(R Z6826 u68 68),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z497,Z3856,Z7509,Z497⟩,⟨(R u32 Z1425 32),Z5415,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2131,(R (R Z6266 u11 11) u75 75),Z2131,Z2131⟩,⟨Z2962,Z6937,Z2962,Z2962⟩⟩,⟨⟨Z720,Z4720,Z7664,Z720⟩,⟨(R u32 Z1580 32),Z5700,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2274 112),Z6486,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3133,Z7117,Z3133,Z3133⟩⟩,⟨⟨(R Z1040 u68 68),Z5037,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1812 u115 115),Z5846,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2404 48),(R (R (R Z6732 u11 11) u68 68) u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,Z7279,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3449,(R (R Z7313 u11 11) u75 75),(R Z87 u68 68)⟩,⟨(R Z1093 u81 81),Z5077,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1865,Z5922,Z1865,Z1865⟩,⟨(R u48 Z2462 48),(R (R (R Z6766 u11 11) u68 68) u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z334,Z3703,Z7408,Z334⟩,⟨(R u96 Z1244 96),Z5265,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2015,Z6124,Z2015,Z2015⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6859 u68 68),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z617 u68 68),Z3880,Z7563,(R Z617 u68 68)⟩,⟨Z1482,Z5531,Z1482,Z1482⟩,⟨Z2170,Z6340,Z2170,Z2170⟩,⟨(R (R Z3020 u51 51) u57 57),Z6999,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4828,Z7744,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1638 32),Z5744,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2318,Z6592,Z2318,Z2318⟩,⟨(R u118 Z3189 118),(R (R Z7184 u11 11) u75 75),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3514,(R (R Z7333 u11 11) u75 75),(R u65 Z225 65)⟩,⟨(R u118 Z1131 118),Z5137,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1907,(R (R (R Z5968 u11 11) u68 68) u75 75),Z1907,Z1907⟩,⟨(R u112 Z2485 112),(R Z6787 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z379,Z3764,Z7447,Z379⟩,⟨(R u89 Z1335 89),Z5312,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2035 48),Z6188,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2821,Z6894,Z2821,Z2821⟩⟩,⟨⟨Z657,Z4384,Z7601,Z657⟩,⟨Z1512,Z5580,Z1512,Z1512⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,⟨Z3066,Z7032,Z3066,Z3066⟩⟩,⟨⟨Z936,Z4897,Z7776,Z936⟩,⟨(R u96 Z1656 96),Z5777,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2343,Z6648,Z2343,Z2343⟩,⟨Z3251,Z7223,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3615,(R (R Z7361 u11 11) u75 75),(R (R Z270 u2 2) u5 5)⟩,⟨Z1175,Z5173,Z1175,Z1175⟩,⟨Z1954,(R Z6016 u68 68),Z1954,Z1954⟩,⟨Z2674,(R Z6811 u68 68),Z2674,Z2674⟩⟩,⟨⟨Z475,Z3828,Z7488,Z475⟩,⟨Z1369,Z5381,Z1369,Z1369⟩,⟨(R u112 Z2073 112),(R (R Z6242 u11 11) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,(R (R Z6920 u11 11) u75 75),Z2865,Z2865⟩⟩,⟨⟨Z680,Z4600,Z7649,Z680⟩,⟨(R u96 Z1556 96),Z5651,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2243 48),Z6448,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,(R (R Z7066 u11 11) u75 75),Z3109,Z3109⟩⟩,⟨⟨Z1015,Z4969,Z7851,Z1015⟩,⟨Z1753,Z5825,Z1753,Z1753⟩,⟨(R u112 Z2375 112),(R (R (R Z6715 u11 11) u68 68) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7257,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z292,Z3660,(R (R Z7380 u11 11) u75 75),Z292⟩,⟨Z1200,Z5224,Z1200,Z1200⟩,⟨Z1988,Z6080,Z1988,Z1988⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6840 u68 68),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z502,Z3861,Z7524,Z502⟩,⟨(R u32 Z1432 32),Z5427,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2136,(R (R Z6278 u11 11) u75 75),Z2136,Z2136⟩,⟨(R (R Z2970 u50 50) u57 57),Z6952,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z738,Z4744,Z7669,Z738⟩,⟨(R u96 Z1600 96),Z5707,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),Z6536,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,Z7151,Z3147,Z3147⟩⟩,⟨⟨Z1046,Z5056,Z1046,Z1046⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R u48 Z2410 48),(R Z6741 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3394,(R (R Z7294 u11 11) u75 75),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R (R Z7300 u11 11) u75 75),(R u65 Z23 65)⟩,⟨Z1070,Z5062,Z1070,Z1070⟩,⟨Z1834,Z5864,Z1834,Z1834⟩,⟨(R u112 Z2431 112),(R Z6752 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z297,Z3668,(R (R Z7387 u11 11) u75 75),Z297⟩,⟨(R u32 Z1216 32),Z5242,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,Z6098,Z1993,Z1993⟩,⟨(R u113 Z2725 113),(R Z6846 u68 68),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z507,Z3869,Z7530,Z507⟩,⟨(R u96 Z1450 96),Z5472,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2145,(R (R Z6290 u11 11) u75 75),Z2145,Z2145⟩,⟨Z2991,Z6965,Z2991,Z2991⟩⟩,⟨⟨(R Z749 u11 11),Z4758,Z7683,(R Z749 u11 11)⟩,⟨(R u96 Z1605 96),Z5716,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,Z6564,Z2295,Z2295⟩,⟨Z3155,Z7159,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3458,(R (R Z7319 u11 11) u75 75),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1101,Z5097,Z1101,Z1101⟩,⟨(R Z1870 u68 68),Z5946,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2474 112),(R (R (R Z6772 u11 11) u68 68) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z346,Z3712,Z7416,Z346⟩,⟨(R u89 Z1286 89),Z5287,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2020,Z6148,Z2020,Z2020⟩,⟨Z2787,(R Z6865 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z634,Z4124,Z7572,Z634⟩,⟨(R u89 Z1499 89),Z5547,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2178,Z6350,Z2178,Z2178⟩,⟨Z3032,Z7006,Z3032,Z3032⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4860,Z7751,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5749,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2332,Z6606,Z2332,Z2332⟩,⟨(R u118 Z3202 118),Z7190,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3522,(R (R Z7339 u11 11) u75 75),(R u65 Z233 65)⟩,⟨(R u118 Z1139 118),Z5143,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1922,(R Z5982 u68 68),Z1922,Z1922⟩,⟨Z2628,(R Z6796 u68 68),Z2628,Z2628⟩⟩,⟨⟨(R Z404 u68 68),Z3773,Z7453,(R Z404 u68 68)⟩,⟨(R u89 Z1340 89),Z5337,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2045 48),Z6204,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2829,Z6905,Z2829,Z2829⟩⟩,⟨⟨Z665,Z4512,Z7611,Z665⟩,⟨(R u32 Z1523 32),Z5586,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2218,Z6412,Z2218,Z2218⟩,⟨Z3086,(R (R Z7053 u11 11) u75 75),Z3086,Z3086⟩⟩,⟨⟨Z967,Z4905,Z7784,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5785,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2348,Z6672,Z2348,Z2348⟩,⟨Z3259,Z7230,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z281,Z3620,(R (R Z7367 u11 11) u75 75),Z281⟩,⟨Z1186,Z5185,Z1186,Z1186⟩,⟨Z1959,(R Z6028 u68 68),Z1959,Z1959⟩,⟨(R Z2679 u115 115),(R Z6817 u68 68),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z486,Z3842,Z7499,Z486⟩,⟨(R u89 Z1397 89),Z5396,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6256 u11 11) u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u118 Z2878 118),(R (R Z6926 u11 11) u75 75),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z702,Z4644,Z7656,Z702⟩,⟨(R u96 Z1561 96),Z5671,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2254 48),Z6464,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3120,Z7097,Z3120,Z3120⟩⟩,⟨⟨Z1024,Z5007,Z1024,Z1024⟩,⟨(R Z1763 u114 114),Z5832,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2386 112),(R Z6722 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,Z7263,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3434,(R (R Z7305 u11 11) u75 75),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1078,Z5066,Z1078,Z1078⟩,⟨Z1845,Z5868,Z1845,Z1845⟩,⟨(R u112 Z2435 112),(R Z6757 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3677,(R (R Z7395 u11 11) u75 75),(R u3 Z305 3)⟩,⟨(R u96 Z1229 96),Z5258,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2002,(R (R Z6106 u11 11) u75 75),Z2002,Z2002⟩,⟨(R u118 Z2768 118),(R Z6850 u68 68),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z511,Z3873,Z7537,Z511⟩,⟨(R u96 Z1457 96),Z5502,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2159,Z6312,Z2159,Z2159⟩,⟨(R (R Z2996 u114 114) u121 121),Z6975,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z775 u75 75),Z4773,Z7734,(R Z775 u75 75)⟩,⟨(R u32 Z1627 32),Z5730,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2309,Z6571,Z2309,Z2309⟩,⟨Z3164,(R (R Z7174 u11 11) u75 75),Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z3488,(R (R Z7324 u11 11) u75 75),(R u3 Z149 3)⟩,⟨Z1122,Z5110,Z1122,Z1122⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z5955 u68 68),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u112 Z2478 112),(R (R (R Z6777 u11 11) u68 68) u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3756,Z7427,(R Z351 u67 67)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5298,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨Z2025,Z6160,Z2025,Z2025⟩,⟨Z2807,(R Z6870 u68 68),Z2807,Z2807⟩⟩,⟨⟨Z648,Z4212,Z7589,Z648⟩,⟨(R u89 Z1504 89),Z5561,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2182,Z6366,Z2182,Z2182⟩,⟨(R (R Z3047 u115 115) u121 121),Z7012,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z923,Z4869,Z7767,Z923⟩,⟨(R u96 Z1649 96),Z5760,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2336,Z6620,Z2336,Z2336⟩,⟨Z3228,Z7201,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z244,Z3531,(R (R Z7353 u11 11) u75 75),Z244⟩,⟨Z1148,Z5147,Z1148,Z1148⟩,⟨Z1929,(R Z5996 u68 68),Z1929,Z1929⟩,⟨Z2648,(R Z6802 u68 68),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z441 65),Z3799,Z7460,(R u65 Z441 65)⟩,⟨Z1347,Z5368,Z1347,Z1347⟩,⟨(R u112 Z2058 112),Z6224,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2836 u115 115),Z6913,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z669,Z4564,Z7619,Z669⟩,⟨(R u32 Z1533 32),Z5618,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2232,Z6423,Z2232,Z2232⟩,⟨Z3100,(R (R Z7058 u11 11) u75 75),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4916,Z7800,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5795,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2352 48),Z6700,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,Z7235,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z285,Z3639,(R (R Z7371 u11 11) u75 75),Z285⟩,⟨Z1191,Z5192,Z1191,Z1191⟩,⟨(R u118 Z1967 118),(R (R Z6040 u11 11) u75 75),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2694 49),(R Z6822 u68 68),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z492,Z3852,Z7505,Z492⟩,⟨(R Z1411 u75 75),Z5412,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2110,(R (R Z6260 u11 11) u75 75),Z2110,Z2110⟩,⟨Z2946,(R (R Z6931 u11 11) u75 75),Z2946,Z2946⟩⟩,⟨⟨Z714,Z4688,Z7660,Z714⟩,⟨(R u32 Z1576 32),Z5686,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2261 48),Z6478,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3127 u57 57),Z7111,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z1037,Z5028,Z1037,Z1037⟩,⟨(R u3 Z1783 3),Z5837,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2390 112),(R Z6727 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,Z7268,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3445,(R (R Z7310 u11 11) u75 75),(R u65 Z69 65)⟩,⟨(R Z1089 u81 81),Z5070,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1852,Z5872,Z1852,Z1852⟩,⟨(R u48 Z2457 48),(R Z6763 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u3 Z317 3),Z3697,Z7403,(R u3 Z317 3)⟩,⟨(R u96 Z1238 96),Z5262,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2009,Z6118,Z2009,Z2009⟩,⟨(R u118 Z2775 118),(R Z6855 u68 68),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z3877,Z7545,(R (R Z612 u68 68) u75 75)⟩,⟨Z1476,Z5520,Z1476,Z1476⟩,⟨Z2167,Z6328,Z2167,Z2167⟩,⟨Z3006,Z6993,Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4798,Z7739,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),Z5741,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2313,Z6580,Z2313,Z2313⟩,⟨Z3181,(R (R Z7179 u11 11) u75 75),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z160,Z3496,(R (R Z7329 u11 11) u75 75),Z160⟩,⟨(R u118 Z1128 118),Z5122,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1901,(R Z5963 u68 68),Z1901,Z1901⟩,⟨(R u112 Z2482 112),(R Z6783 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z366,Z3761,Z7433,Z366⟩,⟨Z1327,Z5306,Z1327,Z1327⟩,⟨Z2029,(R (R Z6171 u11 11) u75 75),Z2029,Z2029⟩,⟨Z2815,(R Z6882 u68 68),Z2815,Z2815⟩⟩,⟨⟨Z653,Z4292,Z7595,Z653⟩,⟨(R u89 Z1509 89),Z5565,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2186,Z6380,Z2186,Z2186⟩,⟨Z3054,Z7019,Z3054,Z3054⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4884,Z7773,(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5771,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2340,Z6632,Z2340,Z2340⟩,⟨Z3248,Z7217,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z263,Z3572,(R (R Z7358 u11 11) u75 75),Z263⟩,⟨Z1163,Z5160,Z1163,Z1163⟩,⟨(R Z1950 u54 54),(R Z6004 u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2671,(R Z6808 u68 68),Z2671,Z2671⟩⟩,⟨⟨Z459,Z3823,Z7478,Z459⟩,⟨Z1353,Z5372,Z1353,Z1353⟩,⟨(R u112 Z2067 112),(R (R Z6236 u11 11) u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2846,(R (R Z6917 u11 11) u75 75),Z2846,Z2846⟩⟩,⟨⟨Z677,Z4580,Z7643,Z677⟩,⟨(R u96 Z1547 96),Z5642,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2239 u75 75),Z6436,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3105,(R (R Z7062 u11 11) u75 75),Z3105,Z3105⟩⟩,⟨⟨Z999,Z4932,Z7813,Z999⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5815,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z6712,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7250,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z289,Z3654,(R (R Z7376 u11 11) u75 75),Z289⟩,⟨Z1197,Z5211,Z1197,Z1197⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6827 u68 68),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z498,Z3858,Z7511,Z498⟩,⟨(R u32 Z1426 32),Z5416,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2133 u121 121),(R (R Z6268 u11 11) u75 75),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z2965,Z6942,Z2965,Z2965⟩⟩,⟨⟨Z721,Z4728,Z7665,Z721⟩,⟨(R u32 Z1581 32),Z5701,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2275 112),Z6488,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3135,Z7130,Z3135,Z3135⟩⟩,⟨⟨(R Z1041 u68 68),Z5041,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5849,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),(R Z6733 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,Z7282,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3451,(R (R Z7314 u11 11) u75 75),(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1094 u81 81),Z5083,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1866 u68 68),Z5930,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u48 Z2465 48),(R (R (R Z6767 u11 11) u68 68) u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z335,Z3704,Z7410,Z335⟩,⟨(R u96 Z1245 96),Z5266,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,Z6134,Z2016,Z2016⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6860 u68 68),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z618,Z3881,Z7566,Z618⟩,⟨Z1486,Z5534,Z1486,Z1486⟩,⟨Z2171,Z6344,Z2171,Z2171⟩,⟨(R (R Z3021 u51 51) u57 57),Z7000,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4831,Z7746,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1639 32),Z5745,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2326,Z6596,Z2326,Z2326⟩,⟨Z3190,(R (R Z7185 u11 11) u75 75),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3515,(R (R Z7334 u11 11) u75 75),(R u65 Z226 65)⟩,⟨Z1133,Z5138,Z1133,Z1133⟩,⟨Z1911,(R Z5972 u68 68),Z1911,Z1911⟩,⟨(R u112 Z2487 112),(R Z6789 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z382,Z3765,Z7449,Z382⟩,⟨(R u89 Z1336 89),Z5328,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u48 Z2038 48),Z6193,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2822,Z6895,Z2822,Z2822⟩⟩,⟨⟨Z659,Z4396,Z7604,Z659⟩,⟨Z1516,Z5581,Z1516,Z1516⟩,⟨Z2203,Z6398,Z2203,Z2203⟩,⟨Z3067,Z7035,Z3067,Z3067⟩⟩,⟨⟨Z941,Z4900,Z7778,Z941⟩,⟨(R u96 Z1657 96),Z5778,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2344,Z6652,Z2344,Z2344⟩,⟨Z3252,Z7224,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3616,(R (R Z7362 u11 11) u75 75),(R (R Z272 u2 2) u5 5)⟩,⟨Z1177,Z5177,Z1177,Z1177⟩,⟨Z1955,(R Z6018 u68 68),Z1955,Z1955⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6812 u68 68),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z478,Z3829,Z7489,Z478⟩,⟨Z1378,Z5383,Z1378,Z1378⟩,⟨(R u112 Z2074 112),(R (R Z6244 u11 11) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2866 u54 54),(R (R Z6922 u11 11) u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z692,Z4620,Z7651,Z692⟩,⟨(R u96 Z1557 96),Z5652,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),Z6456,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3113,(R (R Z7067 u11 11) u75 75),Z3113,Z3113⟩⟩,⟨⟨Z1016,Z4981,Z1016,Z1016⟩,⟨Z1756,Z5826,Z1756,Z1756⟩,⟨(R u112 Z2376 112),(R Z6716 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7258,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z293,Z3661,(R (R Z7381 u11 11) u75 75),Z293⟩,⟨(R u32 Z1203 32),Z5227,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1989,Z6088,Z1989,Z1989⟩,⟨(R u113 Z2718 113),(R Z6841 u68 68),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z503,Z3862,Z7525,Z503⟩,⟨(R u96 Z1440 96),Z5430,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2139,(R (R Z6280 u11 11) u75 75),Z2139,Z2139⟩,⟨(R (R Z2971 u50 50) u57 57),Z6959,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z739,Z4750,Z7670,Z739⟩,⟨(R u96 Z1601 96),Z5712,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),Z6540,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3151,Z7152,Z3151,Z3151⟩⟩,⟨⟨(R Z1064 u17 17),Z5057,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1821,Z5856,Z1821,Z1821⟩,⟨(R u48 Z2411 48),(R Z6744 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3395,(R (R Z7295 u11 11) u75 75),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R (R Z7301 u11 11) u75 75),(R u65 Z28 65)⟩,⟨Z1071,Z5063,Z1071,Z1071⟩,⟨Z1839,Z5865,Z1839,Z1839⟩,⟨(R u112 Z2432 112),(R Z6754 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z298,Z3670,(R (R Z7392 u11 11) u75 75),Z298⟩,⟨(R u32 Z1218 32),Z5246,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1996,Z6100,Z1996,Z1996⟩,⟨(R u113 Z2726 113),(R Z6847 u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z508,Z3870,Z7531,Z508⟩,⟨(R u96 Z1451 96),Z5474,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2146,(R (R Z6292 u11 11) u75 75),Z2146,Z2146⟩,⟨(R (R Z2993 u114 114) u121 121),Z6967,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z765,Z4761,Z7684,Z765⟩,⟨(R u96 Z1606 96),Z5720,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2301,Z6568,Z2301,Z2301⟩,⟨(R Z3156 u121 121),Z7169,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3460,(R (R Z7320 u11 11) u75 75),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1117 u54 54),Z5100,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1871,Z5951,Z1871,Z1871⟩,⟨(R u112 Z2475 112),(R (R (R Z6773 u11 11) u68 68) u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3715,Z7422,(R Z347 u67 67)⟩,⟨(R u89 Z1292 89),Z5288,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2021,Z6154,Z2021,Z2021⟩,⟨Z2795,(R Z6866 u68 68),Z2795,Z2795⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4148,Z7574,(R (R Z643 u5 5) u9 9)⟩,⟨Z1501,Z5548,Z1501,Z1501⟩,⟨Z2179,Z6354,Z2179,Z2179⟩,⟨Z3035,Z7007,Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4861,Z7752,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5750,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2333,Z6608,Z2333,Z2333⟩,⟨Z3207,Z7192,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3524,(R (R Z7340 u11 11) u75 75),(R u65 Z237 65)⟩,⟨(R u118 Z1140 118),Z5144,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1923,(R Z5984 u68 68),Z1923,Z1923⟩,⟨Z2645,(R Z6797 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R Z405 u68 68),Z3774,Z7454,(R Z405 u68 68)⟩,⟨(R u89 Z1341 89),Z5339,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2047 48),Z6208,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2833,Z6909,Z2833,Z2833⟩⟩,⟨⟨Z666,Z4528,Z7614,Z666⟩,⟨(R u32 Z1530 32),Z5597,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2223,Z6416,Z2223,Z2223⟩,⟨Z3092,(R (R Z7054 u11 11) u75 75),Z3092,Z3092⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4908,Z7793,(R (R Z984 u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5786,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2349 48),Z6692,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,Z7231,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z282,Z3632,(R (R Z7368 u11 11) u75 75),Z282⟩,⟨Z1187,Z5186,Z1187,Z1187⟩,⟨(R u118 Z1960 118),Z6034,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2681,(R Z6819 u68 68),Z2681,Z2681⟩⟩,⟨⟨Z488,Z3847,Z7502,Z488⟩,⟨(R u89 Z1399 89),Z5397,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6257 u11 11) u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2879 118),(R (R Z6928 u11 11) u75 75),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z703,Z4652,Z7657,Z703⟩,⟨(R u32 Z1573 32),Z5679,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2255 48),Z6468,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,Z7098,Z3121,Z3121⟩⟩,⟨⟨Z1028,Z5014,Z1028,Z1028⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,⟨(R u112 Z2387 112),(R Z6723 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,Z7264,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3437,(R (R Z7306 u11 11) u75 75),(R u65 Z66 65)⟩,⟨Z1082,Z5067,Z1082,Z1082⟩,⟨Z1846,Z5869,Z1846,Z1846⟩,⟨(R u112 Z2436 112),(R Z6758 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z308,Z3679,(R (R Z7396 u11 11) u75 75),Z308⟩,⟨(R u96 Z1232 96),Z5259,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,(R (R Z6108 u11 11) u75 75),Z2004,Z2004⟩,⟨(R u118 Z2769 118),(R Z6852 u68 68),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z588 u11 11),Z3874,Z7538,(R Z588 u11 11)⟩,⟨(R u96 Z1458 96),Z5505,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2162,Z6316,Z2162,Z2162⟩,⟨(R (R Z2997 u114 114) u121 121),Z6976,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z777,Z4779,Z7735,Z777⟩,⟨(R u32 Z1628 32),Z5731,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2310,Z6572,Z2310,Z2310⟩,⟨Z3165,(R (R Z7175 u11 11) u75 75),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3491,(R (R Z7325 u11 11) u75 75),(R u3 Z150 3)⟩,⟨(R u118 Z1125 118),Z5114,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z5956 u68 68),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u112 Z2479 112),(R (R (R Z6778 u11 11) u68 68) u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3758,Z7428,(R Z352 u67 67)⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5303,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨Z2026,Z6162,Z2026,Z2026⟩,⟨(R Z2809 u51 51),(R Z6872 u68 68),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z650,Z4216,Z7590,Z650⟩,⟨(R u89 Z1505 89),Z5562,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2183,Z6368,Z2183,Z2183⟩,⟨(R (R Z3049 u115 115) u121 121),Z7014,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z926,Z4875,Z7768,Z926⟩,⟨(R u96 Z1650 96),Z5764,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2337,Z6622,Z2337,Z2337⟩,⟨Z3229,Z7203,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z247,Z3533,(R (R Z7354 u11 11) u75 75),Z247⟩,⟨Z1152,Z5152,Z1152,Z1152⟩,⟨Z1931,(R Z5998 u68 68),Z1931,Z1931⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6803 u68 68),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3820,Z7468,(R u89 (R u65 Z449 65) 89)⟩,⟨Z1348,Z5369,Z1348,Z1348⟩,⟨(R u112 Z2061 112),Z6228,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2838 u115 115),Z6914,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z670,Z4568,Z7621,Z670⟩,⟨(R u32 Z1534 32),Z5624,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,Z6424,Z2236,Z2236⟩,⟨Z3101,(R (R Z7059 u11 11) u75 75),Z3101,Z3101⟩⟩,⟨⟨Z989,Z4920,Z7801,Z989⟩,⟨(R (R Z1734 u2 2) u33 33),Z5801,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2359 48),Z6704,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7236,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z286,Z3641,(R (R Z7373 u11 11) u75 75),Z286⟩,⟨Z1193,Z5197,Z1193,Z1193⟩,⟨(R u118 Z1969 118),Z6044,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2698 49),(R Z6823 u68 68),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z495,Z3854,Z7506,Z495⟩,⟨(R u32 Z1419 32),Z5413,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2113,(R (R Z6262 u11 11) u75 75),Z2113,Z2113⟩,⟨Z2958,Z6933,Z2958,Z2958⟩⟩,⟨⟨Z716,Z4692,Z7661,Z716⟩,⟨(R u32 Z1578 32),Z5692,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2269 112),Z6480,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3130 u57 57),Z7114,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z1038 u68 68),Z5035,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5842,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2402 48),(R Z6728 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,Z7269,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3446,(R (R Z7311 u11 11) u75 75),(R u65 Z70 65)⟩,⟨(R Z1090 u81 81),Z5071,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1856,Z5879,Z1856,Z1856⟩,⟨(R u48 Z2458 48),(R (R (R Z6764 u11 11) u68 68) u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z320,Z3699,Z7404,Z320⟩,⟨(R u96 Z1241 96),Z5263,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2010,Z6120,Z2010,Z2010⟩,⟨(R u118 Z2776 118),(R Z6856 u68 68),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z614 u75 75),Z3878,Z7548,(R Z614 u75 75)⟩,⟨Z1480,Z5526,Z1480,Z1480⟩,⟨Z2168,Z6334,Z2168,Z2168⟩,⟨Z3009,Z6994,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4812,Z7740,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1634 32),Z5742,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2314,Z6586,Z2314,Z2314⟩,⟨(R Z3182 u54 54),(R (R Z7180 u11 11) u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z161,Z3500,(R (R Z7330 u11 11) u75 75),Z161⟩,⟨Z1129,Z5127,Z1129,Z1129⟩,⟨Z1905,(R Z5964 u68 68),Z1905,Z1905⟩,⟨(R u112 Z2483 112),(R Z6784 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z377,Z3762,Z7445,Z377⟩,⟨(R Z1330 u25 25),Z5309,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2030,(R (R Z6172 u11 11) u75 75),Z2030,Z2030⟩,⟨Z2816,(R (R Z6885 u11 11) u75 75),Z2816,Z2816⟩⟩,⟨⟨Z654,Z4308,Z7596,Z654⟩,⟨(R u89 Z1510 89),Z5574,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2187,Z6386,Z2187,Z2187⟩,⟨Z3055,Z7020,Z3055,Z3055⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4888,Z7774,(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z5773,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2341,Z6640,Z2341,Z2341⟩,⟨Z3249,Z7218,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z267,Z3595,(R (R Z7359 u11 11) u75 75),Z267⟩,⟨Z1164,Z5164,Z1164,Z1164⟩,⟨Z1951,(R Z6008 u68 68),Z1951,Z1951⟩,⟨Z2672,(R Z6809 u68 68),Z2672,Z2672⟩⟩,⟨⟨Z471,Z3824,Z7483,Z471⟩,⟨Z1359,Z5374,Z1359,Z1359⟩,⟨(R u112 Z2070 112),(R (R Z6238 u11 11) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2847,(R (R Z6918 u11 11) u75 75),Z2847,Z2847⟩⟩,⟨⟨Z678,Z4584,Z7644,Z678⟩,⟨(R u96 Z1548 96),Z5646,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2240 u75 75),Z6440,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3107,(R (R Z7064 u11 11) u75 75),Z3107,Z3107⟩⟩,⟨⟨Z1005,Z4942,Z7814,Z1005⟩,⟨Z1749,Z5816,Z1749,Z1749⟩,⟨(R u48 Z2363 48),(R Z6713 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7254,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z290,Z3656,(R (R Z7377 u11 11) u75 75),Z290⟩,⟨Z1198,Z5217,Z1198,Z1198⟩,⟨Z1978,Z6072,Z1978,Z1978⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6828 u68 68),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z499,Z3859,Z7522,Z499⟩,⟨(R u32 Z1430 32),Z5417,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2134 u121 121),(R (R Z6270 u11 11) u75 75),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6943,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z723,Z4732,Z7666,Z723⟩,⟨(R u32 Z1582 32),Z5704,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),Z6490,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,Z7148,Z3141,Z3141⟩⟩,⟨⟨Z1042,Z5053,Z1042,Z1042⟩,⟨(R (R Z1815 u67 67) u115 115),Z5851,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2406 48),(R Z6735 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3378,Z7291,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3452,(R (R Z7316 u11 11) u75 75),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1095,Z5087,Z1095,Z1095⟩,⟨(R Z1867 u68 68),Z5938,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u48 Z2471 48),(R (R (R Z6769 u11 11) u68 68) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z336,Z3706,Z7411,Z336⟩,⟨(R u96 Z1247 96),Z5267,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2017,Z6136,Z2017,Z2017⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6861 u68 68),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z621,Z3886,Z7568,Z621⟩,⟨(R Z1489 u25 25),Z5537,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2172,Z6345,Z2172,Z2172⟩,⟨(R (R Z3023 u51 51) u57 57),Z7002,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4837,Z7747,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z5746,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2327,Z6600,Z2327,Z2327⟩,⟨(R u118 Z3192 118),(R (R Z7186 u11 11) u75 75),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3517,(R (R Z7335 u11 11) u75 75),(R u65 Z227 65)⟩,⟨(R u118 Z1134 118),Z5139,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1918,(R Z5974 u68 68),Z1918,Z1918⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6790 u68 68),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z383,Z3767,Z7450,Z383⟩,⟨(R u89 Z1337 89),Z5330,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2039 48),Z6195,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2823,Z6900,Z2823,Z2823⟩⟩,⟨⟨Z660,Z4400,Z7605,Z660⟩,⟨Z1519,Z5582,Z1519,Z1519⟩,⟨(R Z2211 u11 11),Z6400,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3077,(R (R Z7037 u11 11) u75 75),Z3077,Z3077⟩⟩,⟨⟨(R u3 Z942 3),Z4902,Z7779,(R u3 Z942 3)⟩,⟨(R u96 Z1658 96),Z5780,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2345,Z6660,Z2345,Z2345⟩,⟨Z3253,Z7225,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z275,Z3617,(R (R Z7363 u11 11) u75 75),Z275⟩,⟨Z1180,Z5182,Z1180,Z1180⟩,⟨(R u118 Z1956 118),(R Z6020 u68 68),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6814 u68 68),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3830,Z7491,(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5389,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2076 112),(R (R Z6246 u11 11) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u118 Z2867 118),(R (R Z6923 u11 11) u75 75),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z694,Z4624,Z7652,Z694⟩,⟨(R u96 Z1558 96),Z5658,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2248 48),Z6458,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3114,Z7075,Z3114,Z3114⟩⟩,⟨⟨Z1017,Z4984,Z1017,Z1017⟩,⟨(R Z1759 u114 114),Z5827,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2377 112),(R Z6718 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3318,Z7259,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z294,Z3663,(R (R Z7382 u11 11) u75 75),Z294⟩,⟨(R u32 Z1209 32),Z5230,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z6090,Z1990,Z1990⟩,⟨(R u113 Z2719 113),(R Z6842 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z3864,Z7527,Z504⟩,⟨(R u96 Z1444 96),Z5453,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2141,(R (R Z6282 u11 11) u75 75),Z2141,Z2141⟩,⟨Z2984,Z6961,Z2984,Z2984⟩⟩,⟨⟨Z740,Z4751,Z7671,Z740⟩,⟨(R u96 Z1602 96),Z5713,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),Z6548,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3152 u121 121),Z7154,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5058,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1822,Z5859,Z1822,Z1822⟩,⟨(R u112 Z2428 112),(R (R (R Z6748 u11 11) u68 68) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3397,(R (R Z7297 u11 11) u75 75),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36659 ok36659)
