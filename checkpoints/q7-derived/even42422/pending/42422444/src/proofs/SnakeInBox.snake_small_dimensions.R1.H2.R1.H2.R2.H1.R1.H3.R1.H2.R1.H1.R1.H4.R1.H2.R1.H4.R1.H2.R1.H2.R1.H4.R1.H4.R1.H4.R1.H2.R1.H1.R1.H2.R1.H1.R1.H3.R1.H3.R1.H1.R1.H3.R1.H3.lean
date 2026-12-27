import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s44337 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211559) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 918829992434565166) (lf 26940786663461) (lf 26940786663461)) (node (lf 50033081294923) (lf 74775448043528) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 738672809643114518) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1171595) (lf 3424599) (lf 1171595) (lf 1171595)) (node (lf 3288670225) (lf 1117002669690388552) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728590) (lf 630578717172793352) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826572574799) (lf 882795691616272420) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844559497) (lf 756694357259911184) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639529) (lf 6641539514444890226704) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 1107960283043577864) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130777) (lf 137447141654566) (lf 16712130777) (lf 16712130777))) (node (node (lf 12550660243) (lf 878294296917508126) (lf 12550660243) (lf 12550660243)) (node (lf 17114325167) (lf 7379409283991684235292) (lf 17114325167) (lf 17114325167)) (node (lf 16846119115) (lf 9003074034455920082956) (lf 16846119115) (lf 16846119115)) (node (lf 1056895) (lf 1108015258624950342) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 13221601413) (lf 13221601413)) (node (lf 3959808045) (lf 918833290969448500) (lf 3959808045) (lf 3959808045)) (node (lf 59928551710789) (lf 78073983516686) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443613413) (lf 82470754467862) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3244397) (lf 95117487743115) (lf 95117487743115)) (node (lf 168229171789875) (lf 963883583041880142) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948559) (lf 9224011622776840503304) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 9076707901557701165092) (lf 16577896691) (lf 16577896691))) (node (node (lf 151738242203676) (lf 1144003925214478352) (lf 151738242203676) (lf 151738242203676)) (node (lf 4228341811) (lf 7379400274593406222360) (lf 4228341811) (lf 4228341811)) (node (lf 1108004270019068054) (lf 9076473701182937939980) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204713140459) (lf 134148203790386) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 990895282853224588) (lf 954852741804097566) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548465) (lf 7600815249972386922526) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 7453223274187839537166) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 9076861049233799479378) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577765) (lf 900819991971561526) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629963) (lf 1098968477689872420) (lf 130306960629963) (lf 130306960629963)) (node (lf 16174882985) (lf 7748542320551616135190) (lf 16174882985) (lf 16174882985))) (node (node (lf 43432789794827) (lf 3375481) (lf 43432789794827) (lf 43432789794827)) (node (lf 134153036562613) (lf 981902377450422358) (lf 134153036562613) (lf 134153036562613)) (node (lf 8929206034056162730178) (lf 74770146443272) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641074869) (lf 111055640870950) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118208171548823) (lf 918823944382414872) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107757) (lf 7895918115857467949080) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 1062926485121449996) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 1126035154961088562) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 918826693899681832) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 7822203200455068467230) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604047) (lf 909805195020877838) (lf 8523604047) (lf 8523604047)) (lf 3457297))) (node (node (node (lf 110512261243017) (lf 3375437) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468967) (lf 927848738104918074) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 107756837699617) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868428) (lf 90164651409444) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 6198790635077291409424) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330785989) (lf 8707745983091911983112) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 134148203790374) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007063) (lf 783715955829489692) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228341791) (lf 9297933715856727310360) (lf 4228341791) (lf 4228341791)) (node (lf 12765696389844770185290) (lf 882782500161093644) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 69827243729007) (lf 9003074065242245660740) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99517413531813) (lf 837764099630121004) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 7527109346167288709164) (lf 44535120453641) (lf 44535120453641)) (node (lf 778273) (lf 8707773007988211138574) (lf 778273) (lf 778273)) (lf 3375389)))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1335429) (lf 1335429)) (node (lf 89462576903014139050622984) (lf 954858789453594670) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1486230763086635018) (lf 882782497342234636) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1876131) (lf 882787994900414486) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559947) (lf 3440987) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879702697) (lf 927853686511222860) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 7453115184498247565320) (lf 5436465229) (lf 5436465229)) (node (lf 7449731119) (lf 882795694300626980) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674638256168252850312) (lf 819744752043212816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 7822131135164449013776) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 9224479997138087886856) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641107641) (lf 107756837699634) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373279) (lf 878297595452440606) (lf 14698373279) (lf 14698373279)) (node (lf 516145) (lf 7895918118056491204636) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 9076897039547911536652) (lf 6241869901) (lf 6241869901)) (node (lf 2105599) (lf 1108019656671526982) (lf 2105599) (lf 2105599)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 163831125229578) (lf 963869287243235380) (lf 163831125229578) (lf 163831125229578)) (node (lf 59929625468997) (lf 82468069974038) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443547813) (lf 7453367393773962166294) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639475) (lf 1135020366734786638) (lf 3825639475) (lf 3825639475)) (node (lf 14027432081) (lf 675614715594063880) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 9076743930354720194596) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238247673863) (lf 878288798956634136) (lf 30238247673863) (lf 30238247673863)) (node (lf 16845873339) (lf 8043483061248158040088) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 738667309400621068) (lf 5973401685) (lf 5973401685)) (node (lf 140204578791643) (lf 111058056986674) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10551960982613844549654) (lf 981874339568369694) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1663171) (lf 6862963501421172195358) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 78068681326606) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 9224480037820018114642) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098951421958) (lf 3293509) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 130303739076749) (lf 954863187500105782) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 4697931809) (lf 114912724033677) (lf 114912724033677)) (node (lf 131956697792680) (lf 945838392502534166) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 81605370723237347941498886) (lf 3473785) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772796967) (lf 1144031964036055126) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929206034056095482002) (lf 1062924286098194440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618382004) (lf 135247849472038) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 819742003801809042) (lf 954870333587488792) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685107357) (lf 9371657641756916432920) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 1125976880844161036) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245789) (lf 107759522070596) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270353) (lf 954870334661230632) (lf 270353) (lf 270353)) (node (lf 5302198343) (lf 7600869293167915466782) (lf 5302198343) (lf 5302198343)) (node (lf 14967070935) (lf 882783596988366862) (lf 14967070935) (lf 14967070935)) (lf 3227925))) (node (node (node (lf 900812294652502148) (lf 3490125) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11812593806) (lf 981886984287633466) (lf 11812593806) (lf 11812593806)) (node (lf 61028197556295) (lf 1126007667169984545) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639757) (lf 90167335764004) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 82209907429036952849072140) (lf 3359103) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135252279746710) (lf 6862873421732043227152) (lf 135252279746710) (lf 135252279746710)) (node (lf 134705007206597) (lf 1062924286098456584) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 1062960569982205990) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878685320454294) (lf 900809546141335580) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341879) (lf 7822203197156533583896) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139083) (lf 909804095509413900) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634616894) (lf 945866977925742662) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8412526037914533249156) (lf 954857689941966892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12101460469257547055112) (lf 9297996781644673400884) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 729121) (lf 9076743918260092289038) (lf 729121) (lf 729121)) (lf 3490077)))) (node (node (node (node (lf 1597579) (lf 3244331) (lf 1597579) (lf 1597579)) (node (lf 97318121808009) (lf 1080959579020197934) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478226456770) (lf 76973196189708) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990851) (lf 1098960780235423766) (lf 1990851) (lf 1990851))) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 981896879892283468) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 5534662808028219293704) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991998988336) (lf 1062939679261245476) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1728659) (lf 927831143100301328) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 9297870661063897497616) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 7453124193896525578252) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827377979483) (lf 107759522054194) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983952629898) (lf 837759151492251678) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 499745) (lf 9371657643955939688476) (lf 499745) (lf 499745)) (node (lf 8389369941) (lf 675618014128947214) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 9076743951245441122378) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 4094009381) (lf 1080962877555081268) (lf 4094009381) (lf 4094009381)) (node (lf 100344827939109294114947084) (lf 90162503909409) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909351) (lf 9076680872263355498518) (lf 909351) (lf 909351))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 981901277938794580) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855378520966094717072) (lf 9002686722688942260232) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727597867061) (lf 1098968476817408036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447049751) (lf 783715955561054232) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124085) (lf 6346391613663047041048) (lf 4094124085) (lf 4094124085)) (node (lf 5973385289) (lf 738667312084975628) (lf 5973385289) (lf 5973385289)) (node (lf 9298289549712696230074) (lf 1098993765584617522) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12819095703) (lf 1135014319085289502) (lf 12819095703) (lf 12819095703)) (node (lf 1459212463857270853) (lf 7822194193255813709854) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826911) (lf 945833992576614414) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 1126035154961088622) (lf 3293453) (lf 3293453)))) (node (node (node (lf 84122371432581) (lf 3424585) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062946280693858444) (lf 981884785264377910) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 129749620146209) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 9224434968838395494422) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 3219847) (lf 96217938927759) (lf 96217938927759)) (node (lf 30239992635415) (lf 1117024659922944112) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933445) (lf 1125974681820905480) (lf 5704933445) (lf 5704933445)) (node (lf 2023543) (lf 1062957271447273510) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1080953530968047640) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 7379472332187444281368) (lf 16980091061) (lf 16980091061)) (node (lf 9150562459341049888920) (lf 945832893065084940) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139104664527069) (lf 909834884250943556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319057) (lf 1116985077504344104) (lf 1319057) (lf 1319057)) (node (lf 5839118407) (lf 7822257243650597011486) (lf 5839118407) (lf 5839118407)) (node (lf 14967038159) (lf 9076680867865308987406) (lf 14967038159) (lf 14967038159)) (lf 3162391))) (node (node (node (lf 106507) (lf 3539279) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 1144016570873266234) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 10805428294) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127393965) (lf 90164651507748) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 97316511015053) (lf 3473791) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655861) (lf 8043465042451602014224) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070630109380) (lf 1125974681821167624) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1144050111280234678) (lf 115456103563302) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10671595659) (lf 954870333855924252) (lf 10671595659) (lf 10671595659)) (node (lf 12819325111) (lf 7896026202248525037592) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 1125976880844423180) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889919) (lf 1107996566926999622) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3154452519) (lf 1080958479508570156) (lf 3154452519) (lf 3154452519)) (node (lf 114912455598217) (lf 8855392017465150701620) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827033) (lf 1125977980356378638) (lf 1827033) (lf 1827033)) (lf 3473695)))) (node (node (node (node (lf 9463472261) (lf 3457325) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 819754099167117364) (lf 11342749833) (lf 11342749833)) (node (lf 8634058124478159274122) (lf 882783596853862414) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941733) (lf 82468070113302) (lf 1941733) (lf 1941733))) (node (node (lf 9887797112474236461066) (lf 3490145) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16174686353) (lf 1144026466477916236) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 639585918575034376) (lf 5436416017) (lf 5436416017)) (node (lf 16175177905) (lf 7748542328248197529636) (lf 16175177905) (lf 16175177905))) (node (node (lf 5704687645) (lf 963859940119330832) (lf 5704687645) (lf 5704687645)) (node (lf 9150418326558640242840) (lf 6346382606463792283672) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804116164759) (lf 7231799293808627335180) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702429936701104186) (lf 111055641034802) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 10478164998020239958028) (lf 918823944785068062) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564861) (lf 9298113862040845713436) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 738668406764765198) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1098989367538335818) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 1135014320561684532) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 945846087204503585) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712081637) (lf 82470754631702) (lf 16712081637) (lf 16712081637))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1117009268907638868) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505580115) (lf 738665110377365512) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675405039931916340) (lf 9224471005331995918372) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10256777044238889312262) (lf 819744752580083736) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094074925) (lf 7379409281792660979736) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 76969169698828) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084829) (lf 134148204118066) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14966841503) (lf 810740302842593320) (lf 14966841503) (lf 14966841503)) (node (lf 178126521466949) (lf 9297933719155262193694) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087583) (lf 1107963581577871374) (lf 6376087583) (lf 6376087583)) (lf 3260687))) (node (node (node (lf 110511187370117) (lf 3162443) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719399) (lf 1144014371850010678) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 7382384673) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 9076897045045469675542) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206245908618) (lf 3342715) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633159703) (lf 1144050655733727352) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852499029) (lf 74774173073416) (lf 7852499029) (lf 7852499029)) (node (lf 66528440148023) (lf 111055641034790) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5972893705) (lf 734173611149213724) (lf 5972893705) (lf 5972893705)) (node (lf 9298010295745849426076) (lf 7895981166252251250712) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 52232909905995) (lf 1107962482066341900) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445872513900345000124) (lf 945863681269973060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1315079681447624741) (lf 878297596391964716) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 6862999537914772619308) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 78072708120590) (lf 14966972575) (lf 14966972575)) (lf 3408153))) (node (node (node (lf 614411) (lf 3277139) (lf 614411) (lf 614411)) (node (lf 7583703087) (lf 927851487487967304) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 1098993765584617505) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298240007368015970476) (lf 90167335862308) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114910844559503) (lf 878285499884830736) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639465) (lf 7895909104260166680592) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587207) (lf 945830695921139720) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259286072) (lf 1099008059235991590) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14698127507) (lf 1116982328255512604) (lf 14698127507) (lf 14698127507)) (node (lf 12819292335) (lf 6198817663272125448220) (lf 12819292335) (lf 12819292335)) (node (lf 16846151899) (lf 8707809035685718540300) (lf 16846151899) (lf 16846151899)) (node (lf 1153061709118619838) (lf 1098993765584617542) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 3154436103) (lf 810743601377476654) (lf 3154436103) (lf 3154436103)) (node (lf 14027399305) (lf 8855355991966666555450) (lf 14027399305) (lf 14027399305)) (node (lf 1810649) (lf 738672806958759958) (lf 1810649) (lf 1810649)) (lf 3227941))))) (node (node (node (node (node (lf 17314168838) (lf 3309863) (lf 17314168838) (lf 17314168838)) (node (lf 31338833174565) (lf 918841538044854318) (lf 31338833174565) (lf 31338833174565)) (node (lf 43435877294091) (lf 639588115115261964) (lf 43435877294091) (lf 43435877294091)) (node (lf 1925349) (lf 9002749780780306956310) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3473751) (lf 13624270987) (lf 13624270987)) (node (lf 7583703081) (lf 1135017068199903304) (lf 7583703081) (lf 7583703081)) (node (lf 122059751022734) (lf 630578717978099720) (lf 122059751022734) (lf 122059751022734)) (node (lf 69826572574767) (lf 7453367401470543560740) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6493974569610265067656) (lf 774708755769425936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639513) (lf 6862900443329807499280) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 1125974681821495304) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130745) (lf 1108019656671526950) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698143891) (lf 774708756708950046) (lf 14698143891) (lf 14698143891)) (node (lf 17114325151) (lf 7526983236581629083676) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675210) (lf 9076861010750892507148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 134148204118086) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 13221798021) (lf 13221798021)) (node (lf 3959791627) (lf 927840490224205876) (lf 3959791627) (lf 3959791627)) (node (lf 42336231399437) (lf 1098956383061966862) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676933) (lf 1098960780235522070) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3309933) (lf 112709673787525) (lf 112709673787525)) (node (lf 168229171806259) (lf 981897979403911246) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448465) (lf 6051207670890045292552) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 8707809048879858073636) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 734172511369134104) (lf 1237015) (lf 1237015)) (node (lf 67624193450035) (lf 7526974227183351070744) (lf 67624193450035) (lf 67624193450035)) (node (lf 1108007568621101206) (lf 738667307253137420) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204713140443) (lf 135247849635890) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1302559) (lf 954870333990141982) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 7895963155152276619294) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 8707601871202370748430) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 1098993765584846930) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577741) (lf 918834390481076278) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 1107975676205760545) (lf 121509793849485) (lf 121509793849485)) (node (lf 16711753897) (lf 8707773012386257649686) (lf 16711753897) (lf 16711753897))) (node (node (lf 43433863536647) (lf 3408249) (lf 43433863536647) (lf 43433863536647)) (node (lf 134152768102564) (lf 1080981569252753494) (lf 134152768102564) (lf 134152768102564)) (node (lf 8043744303020015894674) (lf 882780298319020040) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664330421) (lf 129749620244518) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782161559) (lf 918841536568459288) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107741) (lf 8043492068447412797464) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 76973196230668) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 909834881834991684) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270367) (lf 927833893154439208) (lf 270367) (lf 270367)) (node (lf 8412670170696942895236) (lf 6715425577628246376478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6375989279) (lf 1062927584633176078) (lf 6375989279) (lf 6375989279)) (lf 3490065))) (node (node (node (lf 756688309946753156) (lf 3391821) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7449468943) (lf 954865386523361338) (lf 7449468943) (lf 7449468943)) (node (lf 44535523139655) (lf 945863679390810145) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639371844329504812) (lf 909817289648685092) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 9346855575561) (lf 3473789) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465954168982) (lf 6346364587667236257808) (lf 104465954168982) (lf 104465954168982)) (node (lf 134705007206611) (lf 882780301137838088) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672215) (lf 135247849635878) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119309428007049) (lf 810737553593761820) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341883) (lf 7379481339386699038744) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 9002893890470824935436) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243728991) (lf 9224434994127162933316) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 6641602578041397330052) (lf 900814494413422636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 9298113870836938735660) (lf 44535120437257) (lf 44535120437257)) (node (lf 761937) (lf 909805197436993550) (lf 761937) (lf 761937)) (lf 3391773)))) (node (node (node (node (lf 1597573) (lf 3506473) (lf 1597573) (lf 1597573)) (node (lf 10920688686960707141640) (lf 954870335063883822) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1486237360156401674) (lf 76970511835148) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1990891) (lf 82468070014998) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 3490139) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879702673) (lf 954875282128011340) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 8707493781512778776584) (lf 5436465225) (lf 5436465225)) (node (lf 69826438094895) (lf 9002893903664964468772) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252833928) (lf 837759150552727568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 7895918111459421437968) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151126) (lf 6051171644292049518604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16711884985) (lf 909834881834975282) (lf 16711884985) (lf 16711884985))) (node (node (lf 837756402579685514) (lf 810737553727979550) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 516129) (lf 8855148809891132719132) (lf 516129) (lf 516129)) (node (lf 8389369947) (lf 6051207674188580175886) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 1126034055449444422) (lf 2105597) (lf 2105597)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 963877534721294388) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 909809593067249686) (lf 59928551661581) (lf 59928551661581)) (node (lf 15369543845) (lf 7748515298953851863062) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 3408241) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538661834789) (lf 1144027565989544014) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948553) (lf 7453160220494521352200) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 1062939679395774500) (lf 16846315731) (lf 16846315731))) (node (node (lf 47830433718279) (lf 756694357796782104) (lf 47830433718279) (lf 47830433718279)) (node (lf 16845889723) (lf 8855139800492854706200) (lf 16845889723) (lf 16845889723)) (node (lf 5973401673) (lf 7453223273088327909388) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 1098989367538040882) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10551960982613844549646) (lf 1080953531370700830) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1728707) (lf 7379472335485979164702) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 882783596853903374) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 1099008059236008044) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205143287027277830) (lf 3342661) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304812884109) (lf 954870335600754742) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 10805100582) (lf 130306155323533) (lf 130306155323533)) (node (lf 136354744303784) (lf 9002956946363166375958) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 81605370723245044522893318) (lf 3506553) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 65424767508519) (lf 1117012565295038554) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 74774172975112) (lf 1744981) (lf 1744981)) (node (lf 9150688575524852891828) (lf 107756837699622) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 963857191877664914) (lf 963859940656201752) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091067) (lf 6420223625954293252120) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 882782497342373900) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245757) (lf 1098986069003124804) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319071) (lf 963862690173468712) (lf 1319071) (lf 1319071)) (node (lf 43435608825863) (lf 7896017198347805163550) (lf 43435608825863) (lf 43435608825863)) (node (lf 14967070927) (lf 7453367389375915655182) (lf 14967070927) (lf 14967070927)) (lf 3277077))) (node (node (node (lf 900812294652559497) (lf 3359055) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 104465417232526) (lf 1080966176089964602) (lf 104465417232526) (lf 104465417232526)) (node (lf 43435743043599) (lf 111055641034785) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091597) (lf 1098968476816818212) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287310998) (lf 7600743184681767469072) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9003002018649834406084) (lf 74774173237256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371822294) (lf 111058056986662) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 7969822190145161576584) (lf 918823944650850332) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 6715425574329711493144) (lf 4228243487) (lf 4228243487)) (node (lf 14832853195) (lf 1062926485121712140) (lf 14832853195) (lf 14832853195)) (node (lf 115457138711704186097745982) (lf 1062960569982206022) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8412526040113556504708) (lf 954870334929666092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039095304) (lf 7600959377255090946100) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 663585) (lf 1062927584767868942) (lf 663585) (lf 663585)) (lf 3359007)))) (node (node (node (node (lf 1335443) (lf 3260715) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 1116988376039227438) (lf 11879653541) (lf 11879653541)) (node (lf 8043708269824413548682) (lf 738668412871671822) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990819) (lf 1107967979624382486) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 3408225) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686381) (lf 1080976071694614604) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 6051171642093026263048) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323012656) (lf 90167336026148) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 3557007385) (lf 927848735286345744) (lf 3557007385) (lf 3557007385)) (node (lf 12416524441) (lf 6420223621556246741008) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415255) (lf 8707502790911056789516) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827377979451) (lf 1098986069003108402) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983818330250) (lf 878304192522305566) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 466977) (lf 9297969746852769595420) (lf 466977) (lf 466977)) (node (lf 6241820701) (lf 7453160223793056235534) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 1062960570116702282) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 2617434119) (lf 2617434119)) (node (lf 3020201997) (lf 1116991674574110772) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114897932) (lf 90163309215777) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974919) (lf 909809593067552790) (lf 974919) (lf 974919))) (node (node (lf 7526974222789667537028) (lf 3506545) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7852171315) (lf 1080980469741125716) (lf 7852171315) (lf 7852171315)) (node (lf 1728595) (lf 9076473698983914684424) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 1107975676206366756) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832446984199) (lf 878297595049787416) (lf 47832446984199) (lf 47832446984199)) (node (lf 4094124077) (lf 6420178589958019465240) (lf 4094124077) (lf 4094124077)) (node (lf 8120901717) (lf 9002749775282748817420) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 1108000964973576242) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14966579351) (lf 1144003926154002462) (lf 14966579351) (lf 14966579351)) (node (lf 1459212463857270853) (lf 7895981169550786134046) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087639) (lf 1062927584633077774) (lf 6376087639) (lf 6376087639)) (node (lf 3326221) (lf 9224480056511715786868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92918464454789) (lf 3457353) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877965025420) (lf 1080963977066709046) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629901) (lf 7382286369) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250187) (lf 1098960780236013590) (lf 16846250187) (lf 16846250187))) (node (node (lf 113810124972175) (lf 3244411) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424633258023) (lf 1135039058432458864) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852433491) (lf 74771488718856) (lf 7852433491) (lf 7852433491)) (node (lf 69827109511255) (lf 107759522054182) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1677910025) (lf 1116982327987077144) (lf 1677910025) (lf 1677910025)) (node (lf 12684992669) (lf 7527046284777389129752) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1062926485121548300) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 9002920942854914785348) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351843) (lf 1134999476013858856) (lf 1351843) (lf 1351843)) (node (lf 5302181895) (lf 9297996769550045495326) (lf 5302181895) (lf 5302181895)) (node (lf 17114587351) (lf 909805195021041678) (lf 17114587351) (lf 17114587351)) (lf 3211543))) (node (node (node (lf 5033271307) (lf 3162451) (lf 5033271307) (lf 5033271307)) (node (lf 3288719405) (lf 918844286085726280) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 17247879238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 909817289648783396) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114908697059469) (lf 3506559) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655849) (lf 9297843639466133225488) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269653364932) (lf 7748542312855034740744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 1098993765584617510) (lf 2039929) (lf 2039929))) (node (node (lf 12550660253) (lf 963859940924637212) (lf 12550660253) (lf 12550660253)) (node (lf 12819325103) (lf 7379535382582227583000) (lf 12819325103) (lf 12819325103)) (node (lf 14967070931) (lf 8707773006888699510796) (lf 14967070931) (lf 14967070931)) (node (lf 140204578693311) (lf 1126010965704917062) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 3691323431) (lf 1116987276527599660) (lf 3691323431) (lf 3691323431)) (node (lf 14564270277) (lf 9150539922645040398388) (lf 14564270277) (lf 14564270277)) (node (lf 1827025) (lf 738672804811276310) (lf 1827025) (lf 1827025)) (lf 3490079)))) (node (node (node (node (lf 11074084997) (lf 3162419) (lf 11074084997) (lf 11074084997)) (node (lf 11879653513) (lf 878301994975412276) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 78070023462926) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 909809593067388950) (lf 2007269) (lf 2007269))) (node (node (lf 9887797121270329483274) (lf 3514795) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8855234388183685070992) (lf 954876381639639118) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965201) (lf 7453124191697502322696) (lf 7583965201) (lf 7583965201)) (node (lf 132507057660081) (lf 8707773020082839044132) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 151736094523416) (lf 1080953530431176720) (lf 151736094523416) (lf 151736094523416)) (node (lf 1531963) (lf 6420169582758764707864) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 675616914617319436) (lf 135804653068439) (lf 135804653068439)) (node (lf 1702428837122097210) (lf 115454224416818) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12684861581) (lf 918841536971112478) (lf 12684861581) (lf 12684861581)) (node (lf 1564857) (lf 6420223629252828135454) (lf 1564857) (lf 1564857)) (node (lf 14832853205) (lf 738668407570071566) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 1107996566927294538) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 3506497) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403915789) (lf 1144013272338382900) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 1062939679260966945) (lf 121509793849541) (lf 121509793849541)) (node (lf 15369576617) (lf 1098960780235685910) (lf 15369576617) (lf 15369576617))) (node (node (lf 25840603766799) (lf 3309941) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460773) (lf 1135023665269669972) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823505596499) (lf 738665113061720072) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407238955171892) (lf 9224480012531250675748) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10256777044239291965446) (lf 837759151089598488) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074909) (lf 7526983234382605828120) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 882782497342275596) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 135247849963570) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105014031999119) (lf 819747502097350696) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747322053) (lf 6641611579735509680158) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 1125977980355788814) (lf 6376054863) (lf 6376054863)) (lf 3293455))) (node (node (node (lf 92919001391241) (lf 3244363) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719375) (lf 900822190994817082) (lf 3288719375) (lf 3288719375)) (node (lf 8707854109071898132620) (lf 8657944626) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 9224470997635414523926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927828394321764490) (lf 3375485) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93696104730989123407855638) (lf 1144052854756982908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433477) (lf 1098953083654127624) (lf 7852433477) (lf 7852433477)) (node (lf 8523800663) (lf 115454224416806) (lf 8523800663) (lf 8523800663))) (node (node (lf 84628054252200188107210760) (lf 878288799225069596) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 8043555118842196099096) (lf 1564735) (lf 1564735)) (node (lf 67626341195859) (lf 882782497476739084) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513899808129212) (lf 9002956971651933814852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 160531650773029) (lf 810742501865848876) (lf 160531650773029) (lf 160531650773029)) (node (lf 44535120453701) (lf 7822230229749414133804) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587295) (lf 1098956382189174798) (lf 17114587295) (lf 17114587295)) (lf 3424537))) (node (node (node (lf 9597722763) (lf 3293523) (lf 9597722763) (lf 9597722763)) (node (lf 3288703017) (lf 954873083104755784) (lf 3288703017) (lf 3288703017)) (node (lf 122059751022794) (lf 1126015363751493665) (lf 122059751022794) (lf 122059751022794)) (node (lf 9298226494919463764140) (lf 1098968476816916516) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 97316510998665) (lf 734172510832263184) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825639449) (lf 6198817656675055681552) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 9002956938666584981512) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872528070710125068344) (lf 1126029657402867750) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12550643851) (lf 1134996726765027356) (lf 12550643851) (lf 12550643851)) (node (lf 12819292319) (lf 6346391615862070296604) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 945832894944395276) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 1108000964973576262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3691307015) (lf 819750800632234030) (lf 3691307015) (lf 3691307015)) (node (lf 14564270217) (lf 9298077849736501100602) (lf 14564270217) (lf 14564270217)) (node (lf 1810641) (lf 7453223278585886048278) (lf 1810641) (lf 1810641)) (lf 3260709))))) (node (node (node (node (node (lf 1138821) (lf 3375401) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 927837191689322542) (lf 22542605918217) (lf 22542605918217)) (node (lf 50032947060747) (lf 675616918576742412) (lf 50032947060747) (lf 50032947060747)) (node (lf 1990885) (lf 9076536757075279380502) (lf 1990885) (lf 1990885))) (node (node (lf 1663115) (lf 3359067) (lf 1663115) (lf 1663115)) (node (lf 7583703057) (lf 1144024267454660680) (lf 7583703057) (lf 7583703057)) (node (lf 122059683872910) (lf 7231754255613330292744) (lf 122059683872910) (lf 122059683872910)) (node (lf 62129856700463) (lf 7748515306650433257508) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674566190327676371080) (lf 783715955024183312) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 7379409277394614468624) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 9076897037348888281096) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712114393) (lf 1126034055449444390) (lf 16712114393) (lf 16712114393))) (node (node (lf 12550660235) (lf 878296495940796446) (lf 12550660235) (lf 12550660235)) (node (lf 9371806279240076607646) (lf 7600770212876601507868) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810525) (lf 9224434963340837355532) (lf 1810525) (lf 1810525)) (node (lf 1056889) (lf 135247849963590) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1006706695) (lf 3326259) (lf 1006706695) (lf 1006706695)) (node (lf 163830319906826) (lf 954862087988478004) (lf 163830319906826) (lf 163830319906826)) (node (lf 59928551710733) (lf 738672804677034006) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676901) (lf 1107967979624480790) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 3342701) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 1080977171206242382) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 675614713446580232) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 945846089083928612) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650343447) (lf 878287699444989976) (lf 30238650343447) (lf 30238650343447)) (node (lf 8254873651) (lf 7600761203478323494936) (lf 8254873651) (lf 8254873651)) (node (lf 1108007568553951382) (lf 738667308058443788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204713140411) (lf 945866977925742642) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10551816850933027094542) (lf 963859941058854942) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 9445588753034933305504) (lf 8043537107742221467678) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353237) (lf 738668411596603406) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 1108000964973805650) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 927841589735833654) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871693) (lf 1125990074983677985) (lf 130305886871693) (lf 130305886871693)) (node (lf 136355549839560) (lf 909809595483504662) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 134153036538020) (lf 1117010366271782998) (lf 134153036538020) (lf 134153036538020)) (node (lf 8929188018558074372242) (lf 74771488620552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298276040563618513108) (lf 7382384678) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 100615985488019) (lf 927831143637172248) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107381) (lf 8855148807692109463576) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 1098955282677284876) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792886373586534460) (lf 945863679390826564) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270365) (lf 927848736896958504) (lf 270365) (lf 270365)) (node (lf 8412670172895966150788) (lf 6862999530218191224862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523603999) (lf 78072707956750) (lf 8523603999) (lf 8523603999)) (lf 3522833))) (node (node (node (lf 900803498022609028) (lf 3440973) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 104465417232526) (lf 954870335869190202) (lf 104465417232526) (lf 104465417232526)) (node (lf 61028331806795) (lf 1098986069003108385) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788193594314162220) (lf 945846087204519972) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 82208726765350394861289480) (lf 3506557) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135252682408119) (lf 6420151563962208682000) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704470319301) (lf 909801896486158344) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672183) (lf 137447141326886) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 828750302635278472) (lf 819744752848519196) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228309039) (lf 7527055291976643887128) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 9076680866765797359628) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634747998) (lf 1098986069003452484) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8412526040113757855906) (lf 918828892922937388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166948361) (lf 9372026949020989390894) (lf 48933166948361) (lf 48933166948361)) (node (lf 1056861) (lf 945833994456023054) (lf 1056861) (lf 1056861)) (lf 3440925)))) (node (node (node (node (lf 1204363) (lf 3522857) (lf 1204363) (lf 1204363)) (node (lf 10920724719606218145800) (lf 963865988708352046) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1486237360290619402) (lf 945832893064945676) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1925315) (lf 945838390623125526) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 3211615) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686383) (lf 954875284275494988) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 630578722004631560) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 909817289648947236) (lf 1974385) (lf 1974385))) (node (node (lf 1237139) (lf 900809545336029200) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 8043492064049366286352) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215052822) (lf 639588115450806284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812229816) (lf 945863679390810162) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981871590655541386) (lf 878300893987373086) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 499769) (lf 9150296715071022415900) (lf 499769) (lf 499769)) (node (lf 6241869853) (lf 675618011981463566) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 1126035154961088582) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 1543626759) (lf 1543626759)) (node (lf 3288703013) (lf 981883685752750132) (lf 3288703013) (lf 3288703013)) (node (lf 100344827939109294114947140) (lf 1107967979624341526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974959) (lf 8707745990788493377558) (lf 974959) (lf 974959))) (node (node (lf 112710479093893) (lf 3441009) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094074931) (lf 1144027568137027662) (lf 4094074931) (lf 4094074931)) (node (lf 14027399313) (lf 7748308125674411048968) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 9003074047650059616292) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 774708756306296856) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705696443) (lf 9371648634557661675544) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 7748371178268217606156) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501134042) (lf 1062964968028782642) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86441664369572614550765582) (lf 1116982328389730334) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1613893) (lf 7527046288075924013086) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 78070023503886) (lf 16980353181) (lf 16980353181)) (node (lf 3178765) (lf 9076897092324469669996) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152083120300038) (lf 3211591) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 846773498580074636) (lf 963870386754863158) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306960629957) (lf 8657616934) (lf 130306960629957) (lf 130306960629957)) (node (lf 136355549610152) (lf 9076743922658138800150) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 87420906365067) (lf 3539321) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638307680295) (lf 1135026963804553306) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241820755) (lf 1098953083654029320) (lf 6241820755) (lf 6241820755)) (node (lf 9298262528114529304756) (lf 909834881834975270) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 963870386017198226) (lf 963877532842246168) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058221) (lf 6420241640352802766872) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 76970511974412) (lf 14564270233) (lf 14564270233)) (node (lf 139105067180253) (lf 1107993268392083524) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319069) (lf 981877088682983464) (lf 1319069) (lf 1319069)) (node (lf 5839069255) (lf 7379535385880762466334) (lf 5839069255) (lf 5839069255)) (node (lf 17114587355) (lf 8707745986390446866446) (lf 17114587355) (lf 17114587355)) (lf 3293461))) (node (node (node (lf 1138699) (lf 3440975) (lf 1138699) (lf 1138699)) (node (lf 104465417232526) (lf 1116994973108994106) (lf 104465417232526) (lf 104465417232526)) (node (lf 61029271330891) (lf 111059332055110) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104396091565) (lf 1107975676205776932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82209907429036952849055752) (lf 3408255) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135252682399894) (lf 7822104113566684741648) (lf 135252682399894) (lf 135252682399894)) (node (lf 990910679573217476) (lf 1098953083654291464) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1144050661371822262) (lf 1107996566926999590) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 972878685320454280) (lf 927831143905607708) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341871) (lf 7896017195049270280216) (lf 8523341871) (lf 8523341871)) (node (lf 16846135515) (lf 76973196492812) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711701987074490430) (lf 111058056986694) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 30239724216359) (lf 963864889196724268) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039078920) (lf 7896134304032744914996) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 106390194915959185433296928) (lf 1098956382189502478) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408159)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 1135002774548742190) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634004080183119200394) (lf 78073982926862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1597603) (lf 1125982378402299926) (lf 1597603) (lf 1597603))) (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653521) (lf 1117004868713644108) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 639585916427550728) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188794928) (lf 1098968476817080356) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 5704491033) (lf 954852740864573456) (lf 5704491033) (lf 5704491033)) (node (lf 16711622825) (lf 5829873772398985314328) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068499) (lf 639588120282644492) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727731871803) (lf 1107993268392067122) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983952547978) (lf 900809546275553310) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 401441) (lf 7822338307344378200092) (lf 401441) (lf 401441)) (node (lf 8389369933) (lf 675618016813301774) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 9076861044835752968266) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 4764917767) (lf 4764917767)) (node (lf 7315234853) (lf 1116999922052169780) (lf 7315234853) (lf 7315234853)) (node (lf 114912724082885) (lf 882795691481792545) (lf 114912724082885) (lf 114912724082885)) (node (lf 974887) (lf 945838390623387670) (lf 974887) (lf 974887))) (node (node (lf 7527046280383705464964) (lf 3539313) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4094074917) (lf 1080980471888609364) (lf 4094074917) (lf 4094074917)) (node (lf 50033618231379) (lf 738665108229881864) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 1125990074984284196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256632915856673923078) (lf 810737553325326360) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094124061) (lf 6641539518842936737816) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 9076536751577721241612) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 1099008059235991602) (lf 2072701) (lf 2072701))) (node (node (lf 12819095695) (lf 774711505823563816) (lf 12819095695) (lf 12819095695)) (node (lf 178125984563269) (lf 8043555122140730982430) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087631) (lf 78072707858446) (lf 6376087631) (lf 6376087631)) (lf 3211535))) (node (node (node (lf 110510650499205) (lf 3490121) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877763625100) (lf 1116992774085738550) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132676) (lf 10805428262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 137454793089226) (lf 1107967979624972310) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 113811198713999) (lf 3277179) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633258007) (lf 1144046257687216240) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610181) (lf 909801896485994504) (lf 64327403610181) (lf 64327403610181)) (node (lf 69827109511223) (lf 1098986069003108390) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3825410071) (lf 1134996726496591896) (lf 3825410071) (lf 3825410071)) (node (lf 16980091053) (lf 7600833261072361553944) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 76973196328972) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131228) (lf 9076707919149887209540) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 1144006675268616232) (lf 1351717) (lf 1351717)) (node (lf 5839052807) (lf 7379481348182792060968) (lf 5839052807) (lf 5839052807)) (node (lf 14967038111) (lf 945833992576876558) (lf 14967038111) (lf 14967038111)) (lf 3277079))) (node (node (node (lf 122891) (lf 3195219) (lf 122891) (lf 122891)) (node (lf 3288719401) (lf 918844288233209928) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 945866977925742625) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167084) (lf 945846087204618276) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97316511015049) (lf 3539327) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655833) (lf 5829873768000938803216) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716100) (lf 8707773004689676255240) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13872528070710259515480) (lf 1108000964973576230) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698143901) (lf 981874339434151964) (lf 14698143901) (lf 14698143901)) (node (lf 12819325087) (lf 7527109335172172431384) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 909804097925365772) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204310257855) (lf 1062964968028782662) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2751782919) (lf 1135001675037114412) (lf 2751782919) (lf 2751782919)) (node (lf 119310502109321) (lf 9298113875234985246772) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105567) (lf 738672805616582678) (lf 2105567) (lf 2105567)) (lf 3522847)))) (node (node (node (node (lf 13221568645) (lf 3195187) (lf 13221568645) (lf 13221568645)) (node (lf 12416524425) (lf 837768497676632116) (lf 12416524425) (lf 12416524425)) (node (lf 44535388921925) (lf 1062927584633036814) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876165) (lf 945838390623223830) (lf 1876165) (lf 1876165))) (node (node (lf 9887797121271134789642) (lf 3539297) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 32439284441139) (lf 954876383787122766) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 639585921259388936) (lf 14027448525) (lf 14027448525)) (node (lf 16174948529) (lf 909817292064899108) (lf 16174948529) (lf 16174948529))) (node (node (lf 151738242007064) (lf 1116982327450206224) (lf 151738242007064) (lf 151738242007064)) (node (lf 4094124083) (lf 6641530511643681980440) (lf 4094124083) (lf 4094124083)) (node (lf 1108007568621101266) (lf 7748308127873434304524) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1702429936633724986) (lf 129749620408370) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14832345229) (lf 927831144039825438) (lf 14832345229) (lf 14832345229)) (node (lf 1564849) (lf 6862945487022662680606) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 7231862345302922264590) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 9076897073632771997770) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666164743) (lf 3522881) (lf 22541666164743) (lf 22541666164743)) (node (lf 90673421238059478307602444) (lf 1144021519816441908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 90167335747617) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712081609) (lf 1107967979624644630) (lf 16712081609) (lf 16712081609))) (node (node (lf 43432789811215) (lf 3342709) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366442524836) (lf 1135023667417153620) (lf 103366442524836) (lf 103366442524836)) (node (lf 120410953392339) (lf 9002749773083725561864) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 107756703334438) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 100615582834835) (lf 878304192119652376) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107765) (lf 7600770210677578252312) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 76970511876108) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419804) (lf 1108019656671526962) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606218043535) (lf 837761900606865448) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670172896167502018) (lf 7379481342685233922078) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604055) (lf 882783596854001678) (lf 8523604055) (lf 8523604055)) (lf 3375377))) (node (node (node (lf 110511187435657) (lf 3293515) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228243495) (lf 918836589504331834) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 134148203626529) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 9224480004834669281302) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927837190414786698) (lf 3391869) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 93696104730989123407757334) (lf 5756068777307456864272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 1107960283043086344) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 129749620408358) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462601) (lf 756694358065217564) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341815) (lf 8855211858086892765208) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694859) (lf 7748515293456293724172) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445872510601273245884) (lf 9224317900536851087428) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 160532187643941) (lf 819749701120606252) (lf 160532187643941) (lf 160532187643941)) (node (lf 48933166964805) (lf 7896017206044386557996) (lf 48933166964805) (lf 48933166964805)) (node (lf 9371950412022486253726) (lf 1107963581578133518) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490073))) (node (node (node (lf 1155211) (lf 3342675) (lf 1155211) (lf 1155211)) (node (lf 3288702993) (lf 963880282359513160) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728590) (lf 129749754937377) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9298240007367613317292) (lf 1107975676205875236) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114908697043081) (lf 734173610343907344) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639541) (lf 6346391609265000529936) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 1062924286232985608) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130805) (lf 134148204118054) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698127499) (lf 1144003926019784732) (lf 14698127499) (lf 14698127499)) (node (lf 17114325175) (lf 6420178592157042720796) (lf 17114325175) (lf 17114325175)) (node (lf 14698569931) (lf 9002956940865608237068) (lf 14698569931) (lf 14698569931)) (node (lf 1153061709118423230) (lf 129749754937414) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10846928735012546469894) (lf 837765199141748782) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 972891882211803272) (lf 9298113888429124780108) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1777873) (lf 7748371183765775745046) (lf 1777873) (lf 1777873)) (lf 3309861))))) (node (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 927848737299611694) (lf 26940786647049) (lf 26940786647049)) (node (lf 1486237360290627659) (lf 738667307118895116) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1876163) (lf 82466727837718) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 927853684363739212) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 630578719320277000) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 8707745998485074772004) (lf 8523735087) (lf 8523735087))) (node (node (lf 7674638256168252850316) (lf 810737552788455440) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 7526983229984559317008) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907527) (lf 9224470989938833129480) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712114361) (lf 1126035154961088550) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698143883) (lf 783715955963707422) (lf 14698143883) (lf 14698143883)) (node (lf 516157) (lf 7822131141761518780444) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 1107962482066833420) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 137447141654598) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 1543577607) (lf 1543577607)) (node (lf 163831125213194) (lf 954870335466537012) (lf 163831125213194) (lf 163831125213194)) (node (lf 59928820162629) (lf 882787994900373526) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547845) (lf 882787995034877974) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579237) (lf 1117005968225271886) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948557) (lf 675614714251886600) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 9002956954059747770404) (lf 16846348531) (lf 16846348531))) (node (node (lf 47830836387863) (lf 734173610880778264) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751533025091634) (lf 7895909108658213191704) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1777753) (lf 7231862344203410636812) (lf 1777753) (lf 1777753)) (node (lf 139105067032763) (lf 1062960569982206002) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10551960966121102950414) (lf 963877533244899358) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1614019) (lf 9297915704756752678942) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 9002749776382260445198) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 9076897078030818508882) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3260741) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884133) (lf 927848737836482614) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 107756703236129) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355549839528) (lf 8707809041183276679190) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1499191) (lf 1135024764781297750) (lf 1499191) (lf 1499191)) (node (lf 8929206032956583854226) (lf 945830694041731080) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513076) (lf 134148203626534) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118209782210711) (lf 954852741401444376) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107373) (lf 9297870665461944008728) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 1107962482066243596) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245805) (lf 1062957271447289924) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270361) (lf 954855490918711336) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 7379508364282998194206) (lf 47834058006599) (lf 47834058006599)) (node (lf 105785658223678075989245982) (lf 1098956382189010958) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3178773))) (node (node (node (lf 900812294115631236) (lf 3457357) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12752126127) (lf 963872585778118714) (lf 12752126127) (lf 12752126127)) (node (lf 52232104534087) (lf 1107993268392067105) (lf 52232104534087) (lf 52232104534087)) (node (lf 1639378441399271468) (lf 1062939679260983332) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107989974287310998) (lf 6641512492847125954576) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704738771141) (lf 945830694041993224) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775308983) (lf 945866977925742630) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972865490711134344) (lf 837759151358033948) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309023) (lf 7600842268271616311320) (lf 4228309023) (lf 4228309023)) (node (lf 14832853203) (lf 9224254819355742208012) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711704186634747966) (lf 1126007667170328644) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8412490009117514285188) (lf 927836092177694764) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135164195684672269221896) (lf 7896026217641687826484) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 761889) (lf 9002956941965119864846) (lf 761889) (lf 761889)) (lf 3473693)))) (node (node (node (node (lf 1335435) (lf 3162411) (lf 1335435) (lf 1335435)) (node (lf 10920724719606218129416) (lf 981880387217866798) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120410416455883) (lf 1062926485121409036) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925283) (lf 82470754369558) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686313) (lf 963882481382768716) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 9076428662987640897544) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323242032) (lf 945846087204782116) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 14161207443) (lf 918823943845543952) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 8855148803294062952464) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415315) (lf 639588117598289932) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 1062957271447273522) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952629906) (lf 819744752982736926) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 499761) (lf 9297870667660967264284) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 675618012786769934) (lf 6241820749) (lf 6241820749)) (node (lf 2105585) (lf 945866979804856394) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 2617368583) (lf 2617368583)) (node (lf 3288702989) (lf 981891933230809140) (lf 3288702989) (lf 3288702989)) (node (lf 100344237589254090412032012) (lf 1107967980363235350) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909383) (lf 9002893895968383074326) (lf 909383) (lf 909383))) (node (node (lf 112711552966797) (lf 3457393) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557187621) (lf 963886879429279828) (lf 3557187621) (lf 3557187621)) (node (lf 16174948497) (lf 675614718278418440) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 9224434976534976888868) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30238650327047) (lf 878296495538143256) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548349) (lf 6198817661073102192664) (lf 1548349) (lf 1548349)) (node (lf 5973401625) (lf 8707601870102859120652) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134010) (lf 115456103563314) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10671546511) (lf 1134996726899245086) (lf 10671546511) (lf 10671546511)) (node (lf 46734412161093) (lf 7600833264370896437278) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298154428528259072156) (lf 909805195020779534) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3244301) (lf 1126034055449444462) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152083657170950) (lf 3342663) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1062952877965025444) (lf 963877534855512118) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 121509793800333) (lf 17247551526) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 1062931982814380054) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431691) (lf 3187075) (lf 113809185431691) (lf 113809185431691)) (node (lf 65425170161715) (lf 1144034163059310682) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327135158341) (lf 1107960283042988040) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040562678857908) (lf 945863679390810150) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 963870386419851410) (lf 981874339165716504) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058205) (lf 6641602569237720039448) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 909804095509250060) (lf 16711884953) (lf 16711884953)) (node (lf 139105067180221) (lf 8707773037675025088580) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319065) (lf 1080956280485314600) (lf 1319065) (lf 1319065)) (node (lf 4899528711) (lf 7527109338470707314718) (lf 4899528711) (lf 4899528711)) (node (lf 14967070879) (lf 882783599672721422) (lf 14967070879) (lf 14967070879)) (lf 3326229))) (node (node (node (lf 1006739467) (lf 3457359) (lf 1006739467) (lf 1006739467)) (node (lf 12752117902) (lf 1135009371618508858) (lf 12752117902) (lf 12752117902)) (node (lf 61028197556239) (lf 129749620408353) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057627309) (lf 882795691481907236) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724190736521) (lf 3441023) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 7895891089861657165840) (lf 1515577) (lf 1515577)) (node (lf 1098999269854716114) (lf 1107960283043250184) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117028513516011702) (lf 1062964968028782630) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10671595667) (lf 954852741669879836) (lf 10671595667) (lf 10671595667)) (node (lf 8523341855) (lf 9297969744653746339864) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 1107962482066505740) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889951) (lf 1098989367538040902) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 25841275035655) (lf 981879287706239020) (lf 25841275035655) (lf 25841275035655)) (node (lf 14027399365) (lf 7896161325630509187124) (lf 14027399365) (lf 14027399365)) (node (lf 1827037) (lf 1107963581578461198) (lf 1827037) (lf 1827037)) (lf 3440927)))) (node (node (node (node (lf 873787397950750852) (lf 3326251) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12416524453) (lf 1144009973803499566) (lf 12416524453) (lf 12416524453)) (node (lf 8634058123378647646346) (lf 78073983025166) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1089999767986520226) (lf 882787994900512790) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 9887652997286160605194) (lf 3473761) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16174686377) (lf 1135019267223158860) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 639585917232857096) (lf 7583965257) (lf 7583965257)) (node (lf 16175177937) (lf 1107975676206039076) (lf 16175177937) (lf 16175177937))) (node (node (lf 5704687641) (lf 954870333050617872) (lf 5704687641) (lf 5704687641)) (node (lf 16711622809) (lf 6198808653873847435288) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 9076437672385918910476) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243499579) (lf 1126007667169984562) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 900827138461597726) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 9298077833243826683932) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241755165) (lf 9076473702282449567758) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 9224434997425697816650) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 1135006073083625524) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323595) (lf 90164651393057) (lf 130306155323595) (lf 130306155323595)) (node (lf 581671) (lf 1062931982679851030) (lf 581671) (lf 581671))) (node (node (lf 7527046286980775231620) (lf 3178869) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7852171301) (lf 1117009266760155220) (lf 7852171301) (lf 7852171301)) (node (lf 185823237144659) (lf 738665109035188232) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407239156768820) (lf 9076897052742051069988) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10256777031044749778950) (lf 878300893584719896) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8389107771) (lf 6862900447727854010392) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 9224110704167666089996) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 1126029657402867762) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14966579343) (lf 783718705078321192) (lf 14966579343) (lf 14966579343)) (node (lf 178126521434181) (lf 8855211861385427648542) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604059) (lf 1098956382188912654) (lf 8523604059) (lf 8523604059)) (lf 3244303))) (node (node (node (lf 92919001325701) (lf 3539273) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 1135007172595253302) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 17247879206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1125982378402889750) (lf 1941613) (lf 1941613))) (node (node (lf 113811198828687) (lf 3309947) (lf 113811198828687) (lf 113811198828687)) (node (lf 65425170161703) (lf 1135043456478969976) (lf 65425170161703) (lf 65425170161703)) (node (lf 7852466261) (lf 945830694041829384) (lf 7852466261) (lf 7852466261)) (node (lf 8121147447) (lf 1107993268392067110) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893719) (lf 1144003925751349272) (lf 5972893719) (lf 5972893719)) (node (lf 16980091037) (lf 7822194189957278826520) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978131) (lf 1098955282677383180) (lf 67626206978131) (lf 67626206978131)) (node (lf 9445872513900345131196) (lf 8707809066472044118084) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29140078370853) (lf 783720904101576748) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664488512367419398) (lf 9372062974519473537064) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17114587343) (lf 1062927584633339918) (lf 17114587343) (lf 17114587343)) (lf 3375385))) (node (node (node (lf 5033287691) (lf 3227987) (lf 5033287691) (lf 5033287691)) (node (lf 3288719377) (lf 927851485340483656) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 1062964968028782625) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855504637150434525356) (lf 1062939679261081636) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114908697059465) (lf 734170311808974864) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639543) (lf 7822122127965194256400) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 909801898902110216) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 129749754937382) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550643859) (lf 1080953531236483100) (lf 12550643859) (lf 12550643859)) (node (lf 17114325179) (lf 7822257240352062128152) (lf 17114325179) (lf 17114325179)) (node (lf 14967070923) (lf 9076707888363561631756) (lf 14967070923) (lf 14967070923)) (node (lf 1153061709118619870) (lf 115456103563334) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 3691372583) (lf 1144008874291871788) (lf 3691372583) (lf 3691372583)) (node (lf 13490495625) (lf 9298122882434240004148) (lf 13490495625) (lf 13490495625)) (node (lf 1826977) (lf 7231862349700968775702) (lf 1826977) (lf 1826977)) (lf 3178789)))) (node (node (node (node (lf 11074117765) (lf 3227955) (lf 11074117765) (lf 11074117765)) (node (lf 828759099802157192) (lf 900818892459933748) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 51132458688581) (lf 78072707817486) (lf 51132458688581) (lf 51132458688581)) (node (lf 1876133) (lf 1062931982679687190) (lf 1876133) (lf 1876133))) (node (node (lf 86321394720907) (lf 3178861) (lf 86321394720907) (lf 86321394720907)) (node (lf 168228903354419) (lf 963883580894396494) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448521) (lf 9002650693891923230728) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011597390000) (lf 9002920925262728740900) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 151738242203672) (lf 1134996725959720976) (lf 151738242203672) (lf 151738242203672)) (node (lf 67624059232307) (lf 6862891440528599253016) (lf 67624059232307) (lf 67624059232307)) (node (lf 999917878962176150) (lf 8707538819708075819020) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204713140467) (lf 7382548530) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 14832607389) (lf 927848736225869854) (lf 14832607389) (lf 14832607389)) (node (lf 1548473) (lf 7379454321087469649950) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 738668408912248846) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 9003074072938827055186) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318390243469) (lf 837769597188259894) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 1098968476816801825) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081577) (lf 1125982378402562070) (lf 16712081577) (lf 16712081577))) (node (node (lf 43433863553039) (lf 3252619) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 1144030864524427348) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410819158163) (lf 9076536749378697986056) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028021) (lf 4698030118) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615985504407) (lf 900809545872900120) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009373) (lf 7822131139562495524888) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 909804095509151756) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658419772) (lf 1126034055449444402) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843072142) (lf 900812295390167080) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7822338331541218279556) (lf 7527055295275178770462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054815) (lf 78070023602190) (lf 6376054815) (lf 6376054815)) (lf 3408145))) (node (node (node (lf 110512261177481) (lf 3342667) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154436111) (lf 927843788759089210) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898083468) (lf 135247849472033) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 90163309232164) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927837191354310794) (lf 3416479) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 135802102669463) (lf 5829855753602429288464) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704738771155) (lf 882780298453483528) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975031351) (lf 7382548518) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119307280507017) (lf 774708756574732316) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341807) (lf 9150359763266782461976) (lf 4228341807) (lf 4228341807)) (node (lf 12765696389844770185298) (lf 8707745985290935238668) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2089087) (lf 1062957271581818948) (lf 2089087) (lf 2089087))) (node (node (lf 160532187676709) (lf 878301994438541356) (lf 160532187676709) (lf 160532187676709)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 778333) (lf 1125977980356050958) (lf 778333) (lf 778333)) (lf 3522841))) (node (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 7583703085) (lf 1080973872671359048) (lf 7583703085) (lf 7583703085)) (node (lf 114363102478478) (lf 6051162634893771505672) (lf 114363102478478) (lf 114363102478478)) (node (lf 7584211023) (lf 1125990074983792676) (lf 7584211023) (lf 7584211023))) (node (node (lf 114910844559501) (lf 878288798419763216) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825541145) (lf 6420178585559972954128) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470487) (lf 1098953083654619144) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775554777) (lf 135247849963558) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698373277) (lf 756694358199435294) (lf 14698373277) (lf 14698373277)) (node (lf 12819226783) (lf 6862900449926877265948) (lf 12819226783) (lf 12819226783)) (node (lf 16846119123) (lf 1062926485256241164) (lf 16846119123) (lf 16846119123)) (node (lf 1153061708849987774) (lf 1099008059235991622) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1384489) (lf 900815593925050414) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 630578723279699976) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 8707601875600417259542) (lf 1777825) (lf 1777825)) (lf 3326245))))))
set_option maxRecDepth 524288 in
private def p44337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea420b475d8f161d723bfc7890efd1c363c6870c83cf074c0f341e983a607a20f1c1d303c507960e981e483d7074c0f5477d8f121df23bdc7890ef51de63c487788eef1e243bb475b8f161d6a3acc78b0eb11d5e3c587568eab1e2c3aa50f783a243da84cc3a7213143960e790e4906f08341cb8837100f231c40351078546204c1134fd98e6a1cc241ec3970bda3f6441e483390660e5a41fc397107e20f2410c2a30452204e4098820a20b06bc06d4fc980f603bc05a4485821a06bc83b447f81023f22137c4850be611fa134c269073a09ba62bc63718ad0b9e08782e68f2f1e5c001510381c60322880c019216543fe15881d88f77223c3dd488390de22c444150fd8afa106246ac8a711a93fde38e8ff70975432e08681af029d3f260d780de9f8701e47e147b78196000c7e487b68fbf432c3ef507f86a607322ffc78720fd06862ff85f9069e068287dc291020d43e62e9851ca1ef12bc14c81088fd70d5c3ad438f83561fac47587bd0fc203a41c78198a1eb12942ce86008d271e1c34950f3839e05040df50f1895a041a877c2790d2143b636185a50eb107360e681a0a1d70a4412950e986861d0a873d0a50fad426600e861d213143960a1830921a5438e31183c0a1c3188c1e250df8bde17cc22d50dd8a7e174424f8600a1b718f431f8066a1b30ebc24884328f8317b43e081ac87cf14c41d783e6a1af1e0c2c886b50e89435603f8412a1a7150c0b450d180b60362867c25d1ff50f0e1df83c30c46116a866c43f00fe02ca3e2c7c5219720fc42b50c991661f0e44d87c2a18f0a1424d80e8a003162480050c580fa4252861c6a12183186c30b50bf91ca1fa644d87e8a17b1a8430b47f58c4e185a3d3c7a70fe942ee31086749ff33fe434a50b9868616643a090870ded42de31583c2a12302048484809916220223edc8c70fb542d641b8396a16701f4848505fa0be0e5a415c8cd05ba1e9c415482791d6209a858c1c50b721f8e3f18198a15f232c3eec89b0fb942b613c8694a157020c00b50a982864032844c6b121111f0685288908f471e8c3e050a79152429647587eaa14712dc7ed829ea14318a436350798aba41e284fd081076d42760e9862903d1426e45783b4a1330fdc1e05097877222be84081dc8cfb1e8c45746798cfa180c33c50958222005a429c8c90d9f22c442946c98d9e1814364509390a2231c456480d8f4e2032848c10d002d423e03f8016a11b021400b508b850a126c34a5089867a1d12843c8c311bb237c46e5085a10a0ee21d8c3b1210b212c841c7ff03bd42063fe8849911e212283fc2830d2941f67fe88c2a0f701dc2045079864a3f7283bc081032941d61968194a0e712ec43cc00310f2229c3cb5071835e0632837c1530006013c3c887a9919e1ea2836c1110102005a835c2b703bd41a62ae84b8a0cf0c9415050658f12175c3005063851e078410f50618a5a1e1417b83650db2231282fc899106d05de0bd8177002d417603e80b48f4317b43d08894a0b31e042c387170bda41643b4505b8bda3ffc82cd027112141260e69048a0af0eac28f50498b424122462c397106e1e863d088c50df123a647488eb11b541560e6834906e20e92829c37905c541461d1904f87360992826c0bf017a2cca825c07d002d41262e5860083231514277418f832200340c75041874e127c2e59043208218042078545078917de16a82d91a7117d62fa85f70749411e1dd90458b46115a821c59b0b3a0f125b3cb3d01762d9a41ac835072d410624f847ca07f103c22d503d874e0f0a814d029072d40ee0e9821ea0730b545b8503780fa02c281ac6a70dd540ce19282a29fb31e9c44e4bd78f021e145eb47d39fb21f4a44cc7a111891f8e2f687e311be224a3d2c7a5113217b2818ce970a063aa2817c5f108f921a644d8868a05b0bc436f902b872e3ffc814c833204f23ac474502591a21f4a811c61d07854086327867aa03f193c33b501d851e0d340f0824ca0371a9c30b50198c9e186430b5017869a0a3c1d24165839e059280ac64f0c2d404e2d4875ca023098c7624813914e204a7e1c4091f86089a807c6230c2d05ae0e7854d02d540360e7816aa0170e9c00b500990b621da803c6311aa9401645f87b6905b23ac41650038f1e19bc25382930d3d4006200842e8edb1e042e0876c9fff1e043b64ffd91be1f8a7fdc7870d263fe61cb88af116220e27fbc87711a722fc4694ff58c52185a43fc8eb10fd3fce454886b91d621aa43dc4b90f3721ec35d879b1175227e467889e8fab229c3ea4ff19f9610323cac79500053fbe03c840d1f8608a27ebc07504be08a240bc07b1fad1e7e3cf88169fdb20543ccc0030f361e623dac8d10f69216e45f885a8fff1e7c3ff4feb8752008421f83c49fd31fdc4074fe7908221ca7dcc0031f72077a3e3c8cf0f8d3f9616985011fb93f8e1508fdb09713f86447887a9fbf229c43c4fdd89760a8c7edc87b111e208a7ecc8d110393f5e01080169fab0b4c1514fd390361fde46787f69fa30ac415047ad919e1eb27e7c8a710413f362058fcb8006216c7e4c8bf0f293f1e03d80dc9f8b01e42054fc3902a2176447885c9f832164420c8cf10813efe03d80ef01b93ef60ee8fbb80063ee63fb88cf0f213ede03d8016909b23444264811917e2042400c8d110013ed624b82830d25) (q (ReplayFast.packedGroup 6 0x6ac07587a30fe1484615b81dca41f12f42c1514d80f24532906c6210c2d482e35186c6a29b453420452099fda08a2903c1ff0456076a902ca170d022842901c8dd1075408e81190c9208523ae4758814a403106c8ffc4cb209947f62ae84baa3f701e420451f9881e160a87ec711118d31ce03790fc98af0ac484b4c4f989e315c63951f784661fdc0ed4c4f8c6218bc62751f58cfa23c2219c863086547ce3278ff4a3e3194403f8445039547be0388224a3db140c87151eb80e20c9488351e98ca2072a8f3c8b30d2947961458107220204228f1c023078147861a98252a3bf150432251dd851a1a7a8edc061062605b28ecc6ab0afe044426351d786f2475618482e4a3a70a2c08551d1805200cc65451cf88d210228e6c85b0811472e0f381e904560a9417651c98bae11ea8e3c0271fd9471621083b90816132c2a984c6a3873fb411351c1805233aa8dfc5ef0efd46f630f8616a37715fc08891629b1f0b646c750b1a162089a862c3ab218941b61d5906ca37302040c951b78afe1cca8dac4751fe61a4a8d9cfed044946c626786baa35f0b4c14f4d4b884a10846a551ad800621048c451ab83360b028d4c54902d1469e149869ea34b08640f451a391321bea8d0c0290f3940a6814876aa33f216c205519d853203728cdc6331dbd44ce89990faa333085c8cbc2b92139465625481d0a24f14148935193803e3eda8c8c4db2311463e11b809aa31b1274240518b88360f128a6d14d10bd449e16a9126a28f0fdc8a3518988420ee28c3c2a3230b3f3c3cb518386f209aa8c0c7330e5a0d2c3ae517f803201a28bec30b0e1945de8bb80b2a2f70b5415148138ff2204411342ed844e204c15042e985da0e6c17451798aa6106c7e2517786a6093a8bac4e5207945ce2a984c7099645c689983b8a2df189c27283c4a2db0b4c6535165a2ca131a2b8c5650ae218028b5c021078145a6398875d07321dfa8b3c6270781459600383c4a2c71aac26440f181e202c28b0d1330769457e0138796a2bb129c34f515b89421a7a8acc40d201212e28abc42121c5455626984b6a1831a8c8605153a01210323ddc7bb1029454616a9134a29f0fdc3c647b3876a026c3d9884aa28318d48a0514d8f3e08928a5c4a308f5452610281daa28f00743c65145805632928a0c6332281450e20486850cc545063168edea27f1fcc1cb513d913223ba165c2d7059620f289cce09006244e289dc5410e1944e62428daaa26f0e9c30e8616a26b0ac414f51339082000a898c2e5225f0c240a5512d846a077a895c25f044944a60778066a24f054c0138139224b1f543cb51238f324486411829ea23f1e7442f8408a23b06bc06c51138652444a88dc8910d9e0faa88cc2b3053d445e315902ca22b12a4084511386560e92888c5ad221f0d5c0e6510d918623743a0510b9126206a884c44f078943f6071809aa1f7108426883b8a1e707fc0ed50f1804e1e62877c3550eb943b615790d8a1d3134c15990a2a1c7134480b50e18562436614f8fd39fa6077a805c07d0042402a3fac3a70d461fd286bc2a1044e42e615290b1845607aa856c4cf096d42263d288f2a0b31cd43468660a0a718ac1e2504d8c56008c1e2502d804607aa80bc4b71fce0ee27fac1d30d463fd23e9c29f0fa604e25b3c425081123ae42e840c91bf0174084438f838a0e3a468c3692059233e1b1905887870e9c1e148c78f0642e245fc58d216122e61839052916f41345b348b1810a43f2453c78721dd0f9e24883e69143163c86c489d8f0643a244dc7852111223e3c390ac91170c3480b46fb8f0a1bea37cc7850df11bd63c286f4833307140cc47698f021da23b5c7810ed51d963c087648ecf1e043b340e583920392073c1c901cd1bde3c286f68e7f1e0c39f40ed839203b2074c1c901d11a3e3c3868e8d2b1e1c34a415b838e056a3a0c7830e811d163c187448e7b1e0c39e47438f061d0a348c7870d21215644d888a9063226c42a47f391361fca3cec8310f39209641888248f9f20c43e747b390621eca3e6c88f0f991ec644787b090df22c443748679162219a40cc8b110312206463888090a3231c4284829918e20a2443c8df110d218e46f8862905f237c417488591d6221244bc8a711711f2e45387ca912b22fc45047af917e1eba2e3c8d10b8d1eae46887aa9127233c45b45ed913a17b2448c8970bd9223644a85ec9077224c2f64839912217b22e3c88d0b8d0e5e41d83968f2320e41cb40038f22000a3cec79d00051e4e3c98002902f0e9c40b41a78386069a0d4c1c3035106ae0e181aa834b070c0d240eb839203aa0d6c1c3035917fe24b85fea0ff175487940ab815641fa3c5c78b21d91fae3c587ea83a3074487d50d583a243c2866c0212199434e0e790d2a16f008c85b50c7874e438a845c3a921a9418e19e90d6a08f0e9c87050438392431a811c7872115404e1d390429f6b0c34831478f894a411a3c6c3a7204510563c5901282170744085410583a20412081c1d1020504260e8810887830e9c1e0410783a2041a0e5c3a9082906fe0e581be8d3f1e3c34f43bf874e0efa1e2c3a7078913161d584c489870eac26144c1875613023c4c7871f690ef61d383bc898f0eac26344c987561322208c3a9082110661d4841882db073c0b64167839e059a0b4c1cf02d1104e1d48412882f) (ReplayFast.packedGroup 6 0x7729c7c5fb0bfa127c1e083bf0c4e13ba866c07d087e43340bc8416a71b0e741d182e2a717163c2185389893603a48649360a70f0a1c1325385861e0b029c1c01f0492079a9c0c2790d254dfe19882f10f214df63428692a6f70a248c1537987460e8415e537786da14bc09686df03da056c16e88270fad4dd639593738b9a1df29b8c3030df14dbe05c8482a6db23849b5c7db02b54da635686faa6cf1aac30b51e781da1f0c8f34ff9850a126c7fc473d8b161cf29b2c7911012083a3cdc2b10f3612da9b1c07f082d1c7e38f9136a6c30a14348535fa17e06629aec65100fe111420b534fa69e08929adcfed23dd4d662c587150ac14d5e10c81e6a6ab186c37e8644a6a7186c37e8646a6a311bc131914c918b0c0c29d88c4a69f095c06c523b8b8a48ea9a6d10d0df54d2e371877ea69322349a3c8810a151e863c283030a761e829a2c7a30f2144fe09282f5227e06b29a1c11907714d0631b8d98a67f134c2688e8aa67b08cc0ed512b80ea44aa5c0c1c50392070c57a805d17014cee2e4851ea673071c0e18503026d025e0e281c900e2025a99bc54902d9443e2d2910e9887317c1588c42a66b041c8bf8108a66702bc95353318522042a997c4e709d20e92996c43d082d4cae11a92faa6533fa40ef5327869a0af2906c6a124194c961aa828704994c8e353864f0e65032e0658228a643105c24e8418a35b01e48d6531f8c9e1a8c3a38730a63b00741df531b84a22792838c007000a41c201dc03b02394c662689317876e211c7ef9308a62b176c3bd531387520444458857d2623182c264510980424422987c43f08251016984840507714c363299180a5030dc40f59281213949b624e86ab22261aac8b1926d098d4c2e26e878ca613134425c50b7874e42da983c7cb0ff53ede00c8fb6a60b47a4981c5cb082d4c0613380d8a5ff0c6c15052fd89a249da7eec50305a243a2638c50305a23f7262ac73709b60adc35d4c4b989618dc3178c54989731c43188c4aa5f73f4c15052f98dfa1b1a3f0d0a50fc14bde0cc91a30fc94bd60ff864aa5e71f6c85a52f18b8a0dbc0d552ef86861d02918c199246203a2976c61b0dfa192a95cc4a3257100fe3e688490f32047c01f83b6a5d7007c12481eaa5d302040d78485021a4b9e0c582558b420732128c25107420952941c03108d64a0c3ca47b388461eca972c3a3073e0c140f481e30c4a094a971c06900c614fc25683a4a5c30a1424d8692a5bf128423d52dd8c22181c36286cb06a20c3416245258bb61dfa290c5250be2148296dc3ab0752174423e85fd0a394b6605d836b03594b5e24a858f11194b5618186f6a5a7176c0df4245805e00946624241848e0904162423f847e091416252d1896e3f9e7f383b6a59f0df42e992cd8dd21dfa3c5c3510f154b2e329901aa593140c25b52c789b60edc08f92c58f9e212a961c4ad0c914b0631581e8a57f1d5c3ae85ef0b3e1dfc3994dc19b824afc23784711e314afe794846b1e3d4af62cf875aa5771ac47114dc19b8a36fc2348dc0a5730a2c06a8106a56f133c93b52b5851a19d2959c5cd0e561dea949c38125254ac61be877aa55f086466052ad8b920e9429f853d216d414e011862b20a6105c8f185450b96166c24f83a4a513172494452ab88460ed2954c7370d7545662ae9158a54f16ac0e652a58b4e0732951c1eb061a079a950c01b042a079a94fc01b042a07a294ec5a307494a6e0f3834d03d111761a281ea88b311742fd8458a533352c6a752978bae1df294ac3df07694a4e2eb877ea523054c02752878aba4a1a947c5cb0ba21322946c5cd0ef54a2e2bd9162a51314fc82a5287881a402425d528588ae19da941c85b20f54a06183927aa4ff0dec0a385d5037d49f623080e101b949ee1478347058949e626d83b6a4ef49c41dc527588360ee2939c0750f3949c67f384b8a4df106c059526d8a7a49ae2e883a4a4d315ec20b5267884247ea8bec6e722f9499608785190d521312931c35d05e220d2930c599012a197c92fc199217e1d0a92ec13f02d1496e17e86b10ded49662e9837d0dd21dea8f4c43d23d100ee000803b0131495e1aa86710eb549562a7831702d9494e14c810aa4a314fc2a6814ca49f153c0b4524d80320732925c16902da426427884f5021e1464354859b099149261f9864aa48f182432352458af61aac20b800d098d45ae228916aa22716742d184c6a1eb02dc05982910211313e70e84cf1c2d15c66278570a1bb313c8895055989e43d2824cc4f21b9410662790409727313c824488b989e222a300cc4f20a90e966278600858b313c1d242c3858a0e7c1614b6f97ea2dbc08a8b92a4873f8445d5241a3ea1a4a457c8af076d48fe21f9098a47b08dc8f7523b86de1daa91cd15f0faa04d291bc4cf202d2fee813876a97f32fec5fc52358c1e184c919c72d03121cba913c0ef00c92fc69138bf0a087066482192318f461f9a917c3030a761be4464c6930cfa2322916c02303cd41be013906ea4570b4414f522981024412913c65b17b53f2600c8fc8a44b21743fe47c58f8a0faa911c899111948867e7829ea43f225433147bb810a15f420b40cb8f76032a90ec07f087e072a5fdc65d0cb62fea31dc0630c76019290dc1cd031548660e2833f012a1f8a90bc1a90f4e17b2909c2772425485600e83c0a427))) (q (ReplayFast.packedGroup 6 0x44b29eac33f03314f3630d8f64a79703bc031531981de02c2421c61f108547b62679170908747b44214f5f8c5e3d7a8f6c0311ecf134493993c499fb054408f48438c363d9c25f8183284e1184222841b0c6e18bc67e83b510961ffc4128ec5108647b47d5802b05623f449de916090870ed442588250ffe210c4269319005645841eb85032796043472953cb85623f449dec22303bd4c6667f9317856244b267ec62f07be0f3467f8cfd212e33627b3c61b1ecd4b1e0868df49ecf060c3178eb119764f347afc10d1c0112fe30d84be9eb300d470644bf97de060c25f90cd0c5e003430c861d1eca3d647888f5f24d20ac49d68f6699f300d465344bf8c5e180c9b18619097e33e43178637258e383c0878ef0a58f18bc31b93171dfa0ac496353179e720adc963c153258d33e60888cf8897f00347528eb11cf23aac93484bf05863ad49ea82b309b6513a5f7c61b17dd4c1e31b862f1da52fbe0c18bef219a2fbc317861d0c0650bc7b250cd8c5e18747444bef8c064d8c2a98bef0c5e43328f6c61919f9433630193630aa643341ef9318a19b50bc67f5097899e4f2a5f7c62f1d6232ec26783df262d18eea058662839f1ff40ef4183800e00343018111021a4ef407790cd28a2106c31d8151039e060c20c8479274e0fec2a1806703fe2fbc84b8e8f1ef24b147a250979bee47b47a58f211f47134415790969bef3a4c3188e6097df13c45f7942b1bee18bc7d14df7a58a48447868ecf1c561fec7e784f297df0b0c6fb91ed17de1344a164befa60e38bc7898503055e2fba983d0e3212e140c1578e22a3db0adc26993069bef4cfc1618df71c0647b47454df7a8aa39bc6fb82b30a062fbaa2ad0e30772140c4258df50f9e514e159811e83070034207818301b55146003800d26c605e405948d9904a2362a27c73717e9513611a90ec8c77001c31d5431883650c2983c11f260e4842a25c3df24f14f361ef84cf279951261ef84d1279b4f341db544581de001ca22544789b63e7a963c3df258d51169139397a72e019aa21c49d28831154a1fc5ef0bf611ea962c2b709b6047c96283b8a87b508c031543b8c323dd290fd21f108950e631786371de150de14582c4a86700cca19543584c20892a19c261236550c611580e1016950be26993630aa612e443987c70fee4e76003800d056e4e7283ed07d26e150b63178f64a85718bc75254298e6a1cb2a13c4d1001a180c9d05425806a21e4964519fa33e2112a11c16502d2153403354218a7a13b2a0fc5ef0bf2147aa0ec4530749506e1498299016944560589115016d50663be86eca82b0d3412751cd80f247329fac34f069a4fd4a0a5417898e504c264541587420d3c1a681090161504e29e84f4a82300d43cc540f868a0afaa06c42123d93f9e96483df1fcd199e0ef8667281722543fc4fdb9fb612da457c3df115d50260bc80b6a80f112ca02c0fd016946168c282a0a38f471c113540387be4582a00c85f079210229ffcdeb275a37c29fec3f900cd4fee2fe8522a7f308d486c53f788aa02da9fac0b7095202c29f9c37105894e9e21c93a69bcf13446f353f1a52e1bb2935c419264249aa9f6c29f025a047a5f3c5ef0be213d25e1c5fb0bfa13d25b5cbe71786049c5b54b6da7da2f2c0928b6ca7df0c240b453ed826204b459a53eb81660d4c05a53e1898a4f8426453e988d237829f3c37f037d4f966e282b11bd94f8e15b82af1b8d4f862cd84f4a7bf0a2c13553dd846a0ec29edc19b058948860ee92210ff54f661c0877ca7af1e9c46653d58b3e1d52125c24b04860b129e9c5d109054f4642587ff279f08d483551cd884246248d6884507a64732885d10b0d754f364238fdf25914f2e15884b70f3621cc3fb884103be197c1dc53c390923f849e153c9884244cc1ea90e2a78f4e7c1dc53c590fa212c9e1c4b7079a0eda9e0d3bf1b694ee69dc8d98a77f18dc6ec53bda76e18dc9ddc6311bb14ee63188da4a76f36d43178daca76b166c2d18416a76715ec934926d08314ec63fb881b1fa148ae0f9829e89e70ac491544f189e617e427853af912e1fea9d6c32526554eae8c28fd0a7531c0437552759046154c4249275082d4e9e22183a4a74b490c35c4de789b6379a9d1c28d04c94e860e584190836154c93b539f8aa6106c20b539d824241ac0cb822b016d4e6e43c84b8a27f071c89f48d18f0223427fcc1c91ff123160e388c48f6701cc3d9528380ee4a0a065c0750195492e2a4924aa433165c90c48cf8b6e233a9bfc35d26fd4dde17993768f43071c3d052d783924b5a940c6292501498e1989262a55b0e9c9565053a0a6072a8c7c071231d4e3e24e938ea7130a149c4537d84f24df299cc03526714b9618392e4a60b10f4982531b83a64c6a930c34124c1492630e9248a44f00649135001891240029b8c53b26e14d8624d9360a5df1664977532d8ca24cb2122c03104894c2e1f9930aa73314ec96a530f80fe4c3a92ec30924b949a63299268a48b194c92248b1875622c244ec59911394e0e3129382a6eb0ddc9ba533386a64cca975c62525d54c561c19314a5a70e0c969517d8a8245f2929c4af24a545ae311916aa49f0c5c92752b386ee4aca92bc5a924ad476e2a691daa3c718ac8f140ab8b4e02aa3f5c5ad0fd54e5e1898168a72b128c083539386aa16943ad5391855e) (q (ReplayFast.packedGroup 6 0x1864793463989a612e211cc23907624b1c11c83b10c72044473a473b89b645c231cc18304720ec473985030c3a455c73742398c3a0ec411c8639021a385a31cc6391bf6136c9e891888c730ec430d8f5e84730ec40c182390c723c2c01a82b70e7518e677382399c5237ec2108e990cae1ab401a83b10306001c00682b709b64b14161918922e2054442580730f9e1ffc6a8812120d64e740cb822b047202c425484550b0a168c2d4819916de1f945f888990c7218cc9b88bf29d33140c91b4e299c523a62773c3b128b538a66fd83b1281a0444a324dfb8c5e0ec40c18f2887970acc8c243b19bf618ac1e583b1219937ee1e583b10c5e187c74443cb8c3a0f2c6fd83b10c32043471643cb8c3a0f2c1588dfb0762060c714810d1dce3822714c10d1c513b9e01b873a9d3318bc9e64dfb8c3a0ec46fd8e990c3204447ab4ea380f2504274cc2af1bf60ec474c84d328d921961f6885110c93a6630e94269bf70f2c1588dfb006a1cea6fdc61d0762060c3178f508e7708d403c8fb887970ec4317945487630ec41e58183280201e4333873b09b64f7430f86191d451cee1d883cb0306500403c803528de1864a3046678c3250aa1d8c3b10796060c33384db239a043430f8dfa8ccf0ec41e581831afa01e4088810d2792199a1d8c73b006a0f2c0c183b109b646b430f8e98876304441d84e9982223a6239dc0350796060c28184d121c64b248d6842b085221cc6be86330f8e224c1598121023e46c435c873b1eb135f630f8ee68797060c8b08d7d07961864a3143cba25a1ff43fb884910ba42bc03c842124ce0f2c00150af82220434720507da6e242bc0ad4fd98c3251726bec035055e35f403c8fb9046a000c3e3941110461ff48b0936d09b613cc83e94511fb14db6088936c9afb45840888d7c87970f2c1da516189a24f0c8b0947180f24f72a37c4d1278d4586157946d030604348b053c389a244b49e187fca8db5094964887310fa1fdc412946783be088c15054638222518a751cea3021e37faa30c61f02223a8aa15c61f2855517630d8ef8a857186c75654018c32187c74d536d8c3251728b0c6191c8541f68b0879d28013d6683e81989dcf186c74f4d7d830618dc7734d1d899e0f520c1c11103052f7611b82268307187c0c18bdd2855199e6fe86291c950ec630d861f1d4d060e0888bdd0cce519c0888d7d05622f740c1946128d204347ac41839afa0ac43338bdd03063474119946921b2077c01587fd0ff61f344248fcf112e3f4419284db0762048408f83b70d760bd41ee936d113934760868d1ca8cb186c7984d7d8cce2f740888d7ca8c704347234d7d821a5192333cd7d0cce00d45ee81831aa24d0e15b94689afb199c5ee94630cce00d49a18071046651a46be946b8c32186c79a4d7d8f2a1ebc3ce884b085635f29a1c6670306186c6ab4d7da6860272333c0350cce0ac46be9469022251865ee818328c135f633382b1006a51a40888d7ca8d301c41198fb89afb199c1d682b10d5a07545ee8183058613c426d86191af2094411a8bda8ccf04440ea8bdd1afa01c4a0887fd0c32186c3334d7d97ba060c6be43b1847610ac1e783b0a8cf043470e54658c36392aa31c61d02223c32a30c61d1ab9517e1ec8068a8bb186c7cf408d856e136c090808d077135460888d509afb186c6be545b8c363c4aa2ac61d27992f7630e945509662f743178f10a8b30adc79a5455a8aa01c4a2bc4d127b951560c184b317ba18bc6aa53dd87aa4f1e3ce93c4a657133c9645295821a387a7afc10d1c453996732874287ab0f541e792d09eb70a549ca4d6380c64354034485590aa23925eec62f17ba187c30e8e8917ba18bc0c1861b1ebe358c2158f5a9ebf186430f8eaa9eb7187c30e933f202e140c7af4d638c3e34c268cc23325f52f7631b81831fb204347f0884903aa060c301800d0c32186c30e82510586346411980710f3250441ea83cf0976154c20b93210836117c1da941f1c5e0ac45ee4d199fc2358c7ad93171a31358e94a8d62a62f134c964529589a24f0a7ecc7fd0c3618647ec823328ad3f663fe8fd90562077c11a8d409fb344b46c04f5d901a22d27adc4cf2785399646d88850ac133ee4258cd7a78e4c22421c4d12789060e30e818283b31fdc0ec46679d4e44b47cf41838222060a25fc6191e1d060e42181831e1a044466b81830c36210c30286031eb6187c30c84bf1d0a3d5c20d82b126564eb411a831b1eba199c2c08fd899af210c30d8183006201d43cc87fd02223d6c30f86191d0a4c5c7ab41838222187c7328cfb0c36210c0c184bf1e6239d466b841b088a0adc26d83df27ba3cb2732c61f1086186c67d8f31006201d43cc87fd1cea186483582351e5933ee30f81110c36399425f84450836060c4218cfb28560ac4a2a884b0ffe20940ef8fd1198e088c3ce4cfb9d4e33ec7cf929510961ffc8964e658222210c30d945900620acc31b8e6500ea18647dc82351ddd51660188ea7055e01d47dc82350c323e7aa2bc2af03bd515626d83b8a8a3106c9ce544f8b021062a17c6371cd1331e01b802b198d3d6601b8f5899f300ac67c542d855e3ee29b7c2351f7144ae40a912a97df00c401b8daa9087187c2598603000e210c90e843f271e4d8c5f785cb26dd210e4219306a84f186c30c8f60a8170abc9d6512d855e) (ReplayFast.packedGroup 6 0x1a46004157811a0f24367881d064a195c2688fdb039e12cc1d68c49189a3b8c45f8cd705423f8c21384291046156c3e68849023e0edc0ab8153223522fe30582a505665374770481d839e001c730881d1db201e4858481d8ca23b72367c03305a213441928e8f054601c440e8823103e40943e688491fc2234c1dc83b7261212dc38c852b0922155c2ad91a511221b3c1f58153023e047409a82ad117d46960e181c7026942f62ae92708e7318c47be43c989a20abc66b832505423f8c411881b103e156c3e688490fee234c08f8121076e077c38c94e0811b13441e4808d217a4b2443e80350f3a01c431b88731126073c00394491cbe469476187390e6e1aec15292af03d1469666094c31a7142f61e48bf2811b0f2426883db17e6140c01a92c921c621cc43e841b0f8e1fdc420879d011a1ce639c86330f4318bc79d408d83aa1ab4046939c8e73005400990c31d8d0f6e31b8d50879313440e780150026001c85e9449259221f4412863307920c941508637054a0abc30b83db0d42171e73691a5199d0f6e66691a51cd50f2626892c910e621041db83db10fa209444987c710ea140c15984ff0d761ae4150811f0e2a1c4c39c87a1024a0f242e350bd89a20c9485e94c71fb63b8a85ed39f064a073c00a8013293642f4770549b89a20034159943b1fc6106c2a9855d082e3b629cfc6d1064a13440e7801500260034a4d82d109fe0a8c411861710923f8435083b926124e7c7b754e182ae124490c44ff89a20acc874943b223213fc411881b0f9a21244498121023e0edc35c859709221e82a6fc4a729b11c663c087830e31537637e945b28f215142fe935529b7192ca6cc2970d3d49c69389188a9af18bc78054d58c623e1aa69c63729a318bc76254cf91ba1d12a66c65121852dbe0de80da8dc31b8436d871d0545235635086fd0d891c6e7e788d505422dbc38d54cba282531c77154c99e3e18b479154c78c6218d47c254c59f06430c7c254c384324e0aa60cf6d0c623b62a5fcee30c5e3bfaa5ec6331c1552ee3a38672a73b3b1c72f939d1a7150269ae844504925022a5cc295021123662e987768e3b236438e54b7805a52d603b8798a9671d1ca43522ba4564e42a58c30705c952be1c1877ea95b18c475954878d9a1b1c9da9486a1470b5428290a2a957098c03a9208a9531a8c80c540d8e8e503498f54a78e8e1b32a52c02f24e5528e3298ff4a943009c0a98138a93f0434709549d8d4251e2a4dc079064a3a3aa4cc2b31d5942c6268855d064a4c247f18877054a20448584d1180e23442a4bc0791f253a3e0198e8ea7eb4a8c9fa82c0a92b0c4c80654938ad6105aa48c079230f0c948c3548f8d161c72a46c55d064a3fbaa45c87f0a19405600a80130d4e40529e4c02f064a01d49e4548980f21032a43c54709d9521614894148c7718ec0ed54838ba61df2a40c6310c6a3e6aa3fc6311f4951f63188f8ea8f70b4416a8ef4a8f31bf4a2d86c70b4a13b2a3bc10d1c1d42be03a90aea8eb0a740ef5473854a516a11cc2390dd551be37e93550c960a5c8ad546d8d8a0d4415e546b8b02141420b841b21c53f6e2828fdb22f550ee268943aa8cb054c66054638d42516aa30cfff035a51763d388f4a8b71bf43654e45821a3912a2ac6a128a31bf4375543b8566335aa15c6fd03d64e4e36593930d8d509e36586c70e9213b2954c2b3255150761be82e2a8234a5c375540d8e5a50061bb877ea523009c94853ed857607aa9b3c46f20f52dbe39a8b6e9c6f194c9b34b6f854a1b320e7c10d0306073c71b810d0306073c9f684d10c06386430f8df9225a1ff44248b6f21f638ca9f6c10d022238d271bc6191c6d4f763188f76a7a30acc74a53cf8c6238e2857c02f215d4f361c09296a7933fb47eb53c38efa1bc29b6c2d1224543861a282c09d1f0b448c341cf8222073a429c6f910a60faa0e7c1cf0306438430f8e8ea657112ca0e529582a64a548af5267846a08928d9d2671f824622870d0e1039e060c0888f1aa1c343840e78111030650ea870d0e123654b1e0a9811ea58b21443f250e1a58a0b4411a90e0a58b073c0c181111db54a563e5811ea46f0e7c0b44f2d8c323cb2797c6311e5d487e3fe9390a39b16049ae51b3839e186c0c181111ef1467e16390ec880b21247f08404a2c30e741275157a33e0ee2094c11f02520a7a895c581082d073e0e7861903063df43188edc9e5b186c7bf44bf8c323a420e7c61f039e43ec42587ff097e060c30d8f21279e39c20e7c4bf039e3cb2866c0711a9d3cb60c18f18839f187c25f8f2d09a2060c3018e71056e08d45b781ce9e5b12fc79650af8f3244aa7afc6311ad93d6690f83b89e5b060c30d8f209dcf08d47144e9981de02ca714c02d1c2f098c8d94dfb9d8235f63188f289aa318c478f4bf39e3e18c475f44bf97e610842688cd7055e0acc30f84be99af438c1dc884b0f9e20949f64bf38c3e2fcc0c18df7099e335a5f9c61f17e635f42688cd7855e08d489690ed0ffa1f347f0811f025a12da5f9cbf3097f060c25f4bf389a2180c5b787fd22592fc63188e9296df00344248fe119ad12fe30d8e94876300b493942398dde0df494b41838c3e08e40c1861907624a520c1c18304720ec430c81111e59060e11c8183006a0ec4a35861d097e4cac43e80790f39060e0c183b10472)))) (q (q (ReplayFast.packedGroup 6 0x4fca5b6c54321512dae5b68b6aa9ff18741f78648a9fb166c2e683a4a9f7040410d83f900d553e68188e04a583008c96054e9a76a53a2779cef31d9e134c76a4ef389b6134477954f5866253d2a7bc6d91c0953d617c8832a9e70a6408354f18d4a131aa77c379051a0b12a76c6770ce60d542d28758a9d71a9427284c4a9d314f493554e78b3612f4a1054e58b3614f42e483a4a9c740743245407a80e40f2a70c4a70c895376304849f2993128432254c5952e4c6c32d8a92a96713444f4549f80e6108c205549b86ea0cb2a4bc64b28ef191414b903a8e131c242a7814d029651ce1bd82e4a8d74c848328418a8b71b1c377834f289f0c1415e543b865a0dd40c6541d868a0af2a04c5d30e65501e1e29289098d4b4626792d0a77b134c51253b3860e087a9cfc609061a0c44325537d943e288c1e38a28a53b40f41e0853d25391ade9d786b6a60b074c16152cb8316173c0c95271887e0f02903c25f04c63bc2881ca1113ae196c50a5005a00a440a8f7c233215d22fe1928fe289ff133c67d44f38c4222fa000c63705a218d427f863109e61944329860b0c0600040e982d1011a12cc1d4920700e201d46b68dd91f0e532c7c1801f1f6e0c94a158ceb05460a948f752078c6218d41d6911b1d1e0a941928faf29ba3ec28f7c82309a246b60a987cd023d13ce16884f30c6a13fa279c00103a646b2000c63717e2000431884f30ca619447be940b1f0d13ce00484f3235b0ea431a863129890f261688033079144fe87381aa800318dc000512986ce44fa468c5bd11a13fe63c38ff89c6f0ea471b50d787524b2a84bc6532765420e00c940682ab186c0aa4e458c6e531a46ac61b11a932e6246937c989b194498247e3810a1f8a330c0850cc12e4e00c9128800337dc1688001100308143cdc2af24410f2603a87932236200412f81fd03ae42ba09dc63119d5025e18782be800302146fb80010752023404b8016826718c468a40978c1e31346d6802d24e604ea000c3a9011a005c0008df70a0a13dc30786130246313477181330996133c04b8ee08267141477184f719f61ffc41290b1058e04cc377879d0dfa3b8415893bd1c8904ee2688cfa812f184c30483c880031e6c000808d0752005c04b90831cc232e469482d124e203bc43a887d204a209409d81390546068c0a8831b01b6062c913819508ee0fec5c950838c1e18242598c4d1a7a3314a0491ad1dc2133c1588e4519f6088c8414c4d8c1e0b4426890d719f51e6e04683a9002e025c6fb83a9011a005c3078609096620dc69e8cc5281203bc8d68ee1099e425c3cd9017189a3b7439a841b21b619ca8d6c6fd09a2313667d92d1202e1ffc1ec841b0c96481c7e44837855e446a04bc071012d1fe62bb8418812f1fe428291ad0f3a183c67d84cb099e025c30986091cc23a5c74a94732235025e00187f70f2a20443d7823328d24cf404b91ef044e0a9c155827503e20d7c6268836a35b00cc09991ad1cc11fe63fc80330f3a21f493847f9810e183c3098609024612cc730823328120eb49cf84cb099e1fe47705409824614841748ee305aa29323fcc4b311aa516c37e82a503be43643fe87f9058e3f8440886ef0976089ca0f8553064a4c8420b8ee50e8e117a9cfccfb202e1e7c20d82270fc64e761928ee4a6db097c4105339851e0d5412952f98e8e1cb2957c01b198949d625591a6a4e3134425b51ad846643b27ddcfbb229113ce15884cf09e6446c412806d19f544ae0e99018a23700cc9b650e38432006c0f450d7904a42c6157829ea15718c47b650218c6234c280ac5d10de139161588fe324ea3f4267dc87d19f511b61d490aa87931bf4a2d86ef0dd60c14a0e41558d424be2046c46d011a055442184d107aa18bc3ce80791c890556236815508da0f227edc747204102367ed808d08da073c31b90149fb7023423681cf1fb6055a80ac015002618cc965949e9fb7005400986352596043471e4cd7800e0034a044c01805e364245fc6530d4652ca27dc553261111b627d846d0a06023400686330c6e1344871942508361f8c03c8eec8fc7194c89546618ca6513a27dc08d039e0054009846d0a0618dc31792cb202a13448719425292e1084775446d917e532460088bf1e32134404681cf002a004c78f901b0c9e3c7487d8421236646b493888451096438c33f868908ca11b40958555102222543e784fb0cc23d6491e811d084e1e0c1a087e2917f532c04681cf09a2300480a90b1039e023480a80130d4e005430b84d109660eb47ed88bf19ad42c60198631298246b47be4fdba982108476e4c0198023f6c04681cf002a004c9654fdb811a194c006946b1e4530060468653001a160420b841b039e00540098617259650ec87186a30a0a3e2240ec62f1dd51b3e10e83188b8f3b7c2adc62d1dc502362ad8637011a535a2adc08d29aa3b92214c8111f9e435a213c1c5038e0472046c427011a18dc3179476884f02340ab863102a90f263188157821a382a0aac10d1c71023604694d317e60236046860b09a2073c00384b3075a055c964887d104a18dc0aa83251fb60a8c15082c7054a0acca2485c70c5e3bf4a2d94790dfa0c8e29e86ee82ab134431b92c910ea409499c887d104a21cc42087f70f8e001c157939128920edc15081df023e07fc13d83d9063e0c8c0a88155106e) (q (ReplayFast.packedGroup 6 0x2cdc5a38b3504422ccc2798b2f03ae30ec0bc805918663114159931f187d13ce9bd909111710efe02881c3038e0b9c0be8b3100ae24a4493817700a2070c0e382e702fa2cc402b952d03922b7c494892703822cdc1108b3302f60c141838b35165e075c61d945f167243540bc906d20ee30e404681cd254e2f3c2d3904682fb0d4c12640578386071c0e48adf00a62cbc02a8b39003a001c00281c1007254b45e783bf033e0d241a78b37032a2cd411081d7166605f495c8b45167a12bc02b8b3f29ca2d041e38c3680af07240e181c715be0ebc2688b3b187215f402b43bf838e070c0e48adf00aa2ce492692a7077d0b9e0e481c3038e014456f83a105220a2c5988b3304422cdc173801d00aa49345e792a716720efe2d38b3b075e2cfa173c1c3038e0144494892702ed0686147824c82fb0e541c985ff1eba083a0bdc379286d015e254845680a30efc888805700ba016c02883bf02f605f417381a12a1a078c0f4862523c10b9e8728309038615242d38169039a04f41d083532a522ecc5dc8bab0102041ca79939509522edc33c8baf175a19641e38c6e834305f40bd805700ba01441df914f21ca0c240e18855039a0e641a98349130626145d98bb917622ea40bc82e7176a068463284b50e2a12a422b845f18f602142794855a1ca0c242fc85ab0b42067c0b4813d09860684416c291049906860e18bb317562eb45da9095176105f60bd805700ba016c02883bf21ca0c241a7950b03424a9c12a85fb0b4e05a498e813d098605f415e41ef8cb230720bec1c102fa43aca93824106e24ba20bec1c31762079c3148c6482f7015c02e805b00a20efc8728309038608ac0bd834f2a16068495382550bf6169c0b4931d027a130c15e81d303ce181c314909102ee31948f28bc082f708ac02b805d00b601441df90e50612070c01c81e302f60d240f78bc717962f141108bbb257205f45e4417b80ae016c028822b03c601741df83090386073495385f90bf6169c0b4931d027a2f3c4cb800f002205ec04091e5177a2efc1d78bc083df08ac0f1952d03860d240f789af13622e9c5e9817903ae30ec61982b3064a30fc98f8c4483df0d2411581e32a5a179c1ca83930722070c163882d1322264c5ce817903ae30ec6038c33056601c461f8745263e2384622880720660824410882303de1e62416c349073208ac0f1952d0bce0e441c5822100b21d0c46d882d064e21540eb8c3b188a0acc3278c3f05ca188435186c70dca1cba42ac1c3173e2e6c5d192b9174205f61e38c0b046630da02cc22b03c6070c19287151866075c4bf898102f22e9202bc3bf21ca0c240e481c31616016457f89890742067c1a9834906ae0d3c57e8b03160205f42a4816910aa007400d805709da2bec8dd81d7188a0c946194855838607241bc88ff11fa4244132417d838607245808b1111fe23f42f3839116121ad45838179161a1c5458288550e8105e60be8179002d2c1e0e181c916022c4458486b5003a006c02b952d179e2bec0eb8c3b187e13443108c390d4a1b32582c5e70bc21c544cdc4b50abd26261bc81c303922c2c0e081cd254e0954a7782c50b4e16b45838b0d161e0a1c58482e7162219646284059877e439418481c903862f340e685f902d204f44cd8b0500b201844c4499b839a169c95383d9263a266a5e6c35306922bf41108b029337070c0e48b0b039a09542d38b09098654524c4c1c30392439458588ff11fa0c242f383910bc205dca118b03027a08844cd8afd010a05f41a99333161a073458385a70b5a2c242618b11096a1c546068c750abe109444288db0e850efe18490e5179a2f4400c81c903860efc47e88ff216605dca118b031172088457f43bf861243945e68bd1033607040e180ef00ba03ec0538601058a0de41df8993044226221dfc1c3177a2efc03e801906120b1c1df8bc10a9205a409e910118ee30261108986877f070c26583af077e3064613898721663022613c25f188d30266138c1900ea54625e8c07d003207240e18afd130626145d9805d014e4404862801717562eb40bc91a9176a2ec41df9094979b01f400c90e5061207240e180af014a2c1c47e88ff161644040b4854d0a922c141df8c7916120ebc6138c630a0631824cdc1c9038623f447f8016932f08ac0e1805100b601740f183bf179e265c4d183af1332266c00b49a39346268400b4997932a265c00b4bbd979a08845de4bcf981208cc61a4bc197a208845e04bbf977e08845e7552d846a08dc603552b8c56079aa94c983130a005a63bc9911326005a173c4c309821aa41734c518cf212d463b4c1d98a2097c60e5527814a0742a91c1c70386548ca92c2211665548e0e481c3038e2b7c1459182aa43018c18391a4aa3f1b242618c6515d9421e84386faaa3b12a405385ab08b5546e2d681ccaa3300b489255178efa1baaa79c4af29e554560e481c30b5616845838b0d212b0ebc25a8c6298f30eac84a4c6598ca318c26d8c7898cb13442698c64aa270d3c15e47c98f5e1f228d2c353058a0a3c8d25511851e4782a87c65119f55436148829503c546961488062a24b44948d250e38c3e438aa85c34f039954261a792a4aa0f138ca785505838e07140e481c3162a014457a4b6d86122db2854c3092151229e33e8261114d540e1b581aaaa0301c43c953f3860a) (ReplayFast.packedGroup 6 0x5c436882e882e322640e281c30bd20e4c0a2c6f9249e2e3209ac3eb019b0c241e38b890286434a02bc1c503862df40e48af50bd617a41ca839300ae07c4106405792b2256c4058807106222b41f58cb90f122e1434180cf1722005c1be85d70efa47240c190d70efd015602980510bd60e540e281c9038600e402a805715ea2e0402d94f316f22e2c0668b85272a4ae41488b7d16f604d440388ad0f121a541318237180504d61ca8393041a083c12f8233180503360e481c3038a2bd42f585e9019a2e441be813519724f7c5be413586fa0c24459883107d60f1c5c481430dd20baa066c5eb072a0e4c1c585e10d021a4c45488b5204e20347ff8635041902862f5839507161784340809f8d2647d43b5405580a6027c02a837b027e17640df4055838a01440e1805303922bd402d8b7901f62e0402a8039019a07140e18b790bd617a41ca8393041a202c41883cd07d5015604f805300a207140e481c3014203f402a93d3171103368c181f116f9027e04f81c503860144029805521ca2e22055c25f18a5028657a927f15f1027e0298051038a070c02b8b81170a0f1c60d8051038607144ac895b013e00b48808c28813f072402881c3038a027c03a895912b60b1c06387b90faa44040e381c3026a30a204fc25f1891015e029805586f604fc04f81be80a701440e381c50392070c58a8add06f6015c93f8b2700a601540df92d30be6173c2ec8b29164a02840558b1901522c8c8458401185631ac0e381c51246140c8628c748157071c02881c503862c5402b837b00aa49fc593805325a606fc2f985d9014201f40e48add01f602ac1358b1a8157014c0e381c51246070c58a8925044202ac58f40a1838a071c5928b2d03922b74a79810703a22cac14a8b190d0230441198237187a31f431281e680ab014402b81c5038e070c58a927f164e014c49181c915ba24940a2801700aa2c6414880a1020e4e5486a84a9164a2c8459183c7010a061c6358401165101560e381c500a2248c49281c3162a051402b927f164e014c00b81c915ba03342568171020e0a2c02a4171838a071c0288923124a4402066c1c7038a0144491892503862c540a2805724fe2c9c029801700d24dec02acb1b0442061458f4053838a071c0e48add0bd617a401c801b0032014c02a94f3162e2c840668b1909e6186432440cda9e62cac1488251272a195c59285ff078e22cc41883ea80af07140e3805103862c540d781c5038e01440e18b1506f6015c17140ab8302005a02bc1c5038e01440e48add03862c540688b1b00ae2c641108b1f019a03bc1bd8923124a0e7c1858305060e2c7458b81d7065a060400b801b2a5a13cc61982b3187e199c3a3920a80af07140e381c900a22b740778057073e23e202bc1c5038e01440e18b1506f60b8a028c05102de01441bd8057069e070418282c502f205c40bd829102e60efc0e380ab03c505e60bc83bf00a20d3c0e381c902e60dec0e08305058a24a48d288fe82f30d3c18280ab80360af202bc0570d92014402cc37b035e0b8a02bc0ab077e016402881c7039249fc0bc83a106920d5c8c188ff02e205d402b801b03c5015ea79810721aa4e5425484130cf213cc02b417980a249fc36480ab077e01641bd81c7038205d40b982c502e205e400e801b249a4a9c2d385ad098624bc0bd82990cf213cc5a68b5316c207bc5ae492f838e07245788ae315d22bbc5768af309e612d46328715263e31ea0bcc17702f20a2c494c28900c51b2605583bf00b201440e381c9058e0e8c1cf830b060e05d4364927f1ac6007492685fb0b4e16b4083951e8d9305cc0d781751252034406980cd038e1b240f1c17702f305e40f180168d93071c00e801b249a015495385a70b5a104c3648933179e24bc5b98b75075e2dda499cb5b169e2d545af8b5116a62d5c20086b3075e3d4a497c1c7179e08845b28b63075e2da2494c1c703922b9c5708ae315d2018c0eb8223003630c46128033224923fe5728ae304422ba2055c3bf00b201441bd81c106a623e48d281c100a20dec02c83bf06a623e40ba81c703920b141488af10bce0e4400d80ab249a094457685ad0cae05cc57982e315d21c543a1814711b62bbc4428b0491f30e8c126801b25c90efe028837b077d2156106880d119913cea968c3b0466303a02cc05106f601641dfc30905cf04fc171409f827e17c49f74059803201440e381c900b203bc03d88f911ee05bc00b405980a20dec0e0805901f64f6c028805901f605cc04f80a500320dec0e3816f02ee0b9c00b826502f10b9e82881e3925a08844984179925e08844994177927624f400b4059803201441bd81c703820724a90806315c64dec572822102e62ba202bc1c716b62d545ac8b5316a210041e38c6a80a3071c02881c303922b7c02b80a5166203bc00c8929124e05dca918b3680af07240e181c700a22b7c49489270382015c00d92e500b22cc41a990eb05220b14312860106fa2cdc5a481e303d2517c59c90d502f241b45a18717039a4a9c16085a7209a4c7c59f8c6909a231ea0f1c21900ad016602b801b0386071c0288929124e01640bb8b3709e6549202cc22b00ae006c97281c90386071c0288adf1252249c0e081e3069e05ec599822102ee2cda02bc1c3038e0144494892705ce05f4598952d00ae0efc1a48357069e))) (q (ReplayFast.packedGroup 6 0x9340598b8312ea25ec491897905ae14ec843873c97071ab42fd85ef0b0a004c00781c5170e2e1454b8acd15ae1e1429d8b75065a06343878b829713003c0c94b858d5a16145c24b8792aa2e161a1935f0e892de62d385a303a6195c5bc8b7b96f609425c1cb7d16fe2aa25c0c20513792dfe069848096fb16d402bc48900ad0b5e3878715065a259a167c5a70b46074c5bd825105ae0b3c4af4b7b8012003c0e980b3290a02da16bc59b0b4e1694307800f276a16140e98251059e27d41a182d691c317ec2f781d3164a0b0a3fdc2cf0b4e257c2d189e50122240c5bc859b13de183c30485a50cf6002400780b700261fec21184011da2279c95c89d704be3734069818c8ff7074c307800f276a18242d285a30cf62de416789e516ce132c1528f4f03be1ff43fd87cd10923f3c1db82c30c1e18242d285a30cf6003c9da8b791e4e3ba42d382cf12be27d41a184cb054a161435686c10e8a27cc470811f0a6e46bc44c92d496f30b3c2d289f50b46279430786090cf617ec32c89f116ca1a7a5bbc31b0e612dce3188d60859f074c16782c296d3074c1198b679d0e108c74d42d7854a004c0078d731a82354c0cc807922361fa468f88e5031a06c40c9889d068a1c3c19642cf801e169c2cd801316d22dcc36086ad0c1e18242d285a30cf6169c2c281d3057a0bbc186830f060a2d9c4bd897912ba248c4b2878306821d1413d81c711c2239c41f889927320b5c1678ec296cf074c15e8305061a2dcc36086ad0c1e18242d285a30cf6002400785a7016e166c2c2833f16ee1d1447287e9033202545488b6715292dde54b89d314ae02540f98d4096e71b0435685a50b46169c2c281d316c60cfc5b98a9715ae02545bb8345057a0bbc18789550a764bda5bbc59b0b4e2dd6007801303252dce2d185a50b4e2d8c19f86c10d5a003c2cd85850026197c5488a9516ce2da61a2819296cf074c15e839b05de0c3c4a0853b269a1c3c38a832d14b92d960e9937896c725ec32f896a96c30a140754b5f87420e8c1604afb8296053c2a48afa96bb06bc0a54b5b831a0d241964b5980f201c469f4b5796aa32dc1598cbc96ab0abc15b8cda96a712745a8c3ef07812d3e2e883c1093a2cf25a6c6a51697139459f4ae387562b8a5a4c53d0a39032e017825f01952d1e5fc8be0968b01dc2359286967f2cfc2624b43801a037253aca7314ea185a5a0c34505892cfe625940682f7312c0bd4b3d98964a720e8cc4b03a12cee62594ee9673312ca744b37989651aa59acc4b24d52cce62594fc9663312ca724b2f98964fca596cc4b23492cae625932a9653312c84b4b2798964e9a125cc4b04952c96625932e847f312c11f4b2398964b72120cc4b04812c8662592e2963f312c9444b1d98964a0258dcc4b24d92c66625927a962f312c9564b159896414a2b8cc4b0ae12c4e62590dc9623312c82a4b0f98964122586cc4b20812c2e62590649117312c44543a598960e92162cc4b05892c260549330960f008ca95861f23c62c1633786489607020c6264b018032412a57fc1af21962bf60a58afb861205b257cc79d109e0f5a57ac11129d52bce38988c695e318ac9164aef88d641ea576c2a5222d2ba648481ed12092b9e0a9915f0f96046a571c6ab20312b862ae92fc90630eac4184add8c423f6a0f7c01b03dd204e038823310264cf24d8d0050f29265e12f89d6932708cc112498980621e624c2c64f074e403a4c0c3d9216d069687381a492b71a9c377493d8f32487a42ac07316cd013642a804c926713448b8492f97aa2c4c0218b4a925310f48634925840a3ef2457c4cf115d23e6327920c91d708cc15789da91d3108c39d486d8d4e44aa42bc40120e521563d5879290631aac895482b91d608923eac21f0c911f16004800b0c2d1ee60148fba8eaf00aca0146c980f2447a349c26108d24532333c82b0df117fe18990d28bd715240b345e98b4613ba2f3c61d0c9513ce2119156877f1f1c963439585d605a21c9c54709890e2e3ab92bd2a0e1d6a175c5430a921312173c295021509ae6d78db508d236b20f7c61f26ad074629e85a5074907062e08781050a1a0481541878dde1dea0c2c30f02d10606392931482f316f4389876911d21d020b8c4ed22ce13ba0a2c537008a1f14075413d8752423202bc4010b12014e41d88870ac10146029830900a20dec173405590aa1be2028c05500a207140e481c315ea03d40668056819f0f1c1f540cd86f2099a02bc1c500a2070c02981c915ea016c5bc805501de25645c0895b2a0a17ac2f483950726178401c8b7d02e221b402b86d1028a03345c280cf002e04f4174414592b2256c05c830907d6215c406820d041e09840ea8475170a033c00b813d05d60e641b8882d16fe08845bd4135878e11d202bc17111c2070c0e280510072014c02a95051702072457a80ef01ee016c5bc8057171625644ad83090bd617a42f38393072204d45c280cf002e04f48d48b87028a0fb41d683af1706493c9f78b8d0bf2117c32b866b171e1abc3a24145827a20c44658144826b05c44368051038a070c5be805303922bd402d8b7900aa2e0405c85eb0bd20e541c985e1007204d442b880d041a0984066847482e3070c0e280510072014c02a9505170217ac2f4885102e204d45c24171838a070c4ac895b03922bd40678017027a) (q (ReplayFast.packedGroup 6 0xb3c009800f01ca167c101896312ba21fc0eb895f06aa2e825eac35503a619b45e9c293049d2e0e24986948407169416780130c26167c26385f9001e2e245128a2d04060e841d18bd30e9a2e0c392818d1476045449a816924ba050450c8a290de21b7c25a8fa097a7167c5e6c013001e2e865e881929713167c43f8b8306962f425c1c0130b3e2e2243fc7490e9a20d615794588407004c007859f03260b3c2d28a250012004c309859f098e16a400781d306962f443a4874d049e02dc4ed82331b02134c6bc40e5859e161400980090c12003c3078ba110fe4ed42d1859b179a0c6c41a8a3712c626e45108a2d068607141008203040a2e0c5e98bd1031a0d1c0d1867b016e276c1198d73033210043f380cb14461e8c0728d1301a6241a5e9c2cf146e1e0c2c286130c1e1c3c396874306ee239c41f825d176f099c4fc4b83859e258c1d08bb717a120d65e6887f0b36168c3078ba10b0a18245c182010406075c41a867b13ea257c4f28783067a07145ea8bd307422f44387874311ca239c3f4883f0332097404889d70516240a5eac9ef13ea184c30789f70e5a1c441578f3697a70cf42fd83770d3e099c4f889d70926098486748358c260024007860f068e0b5c5e8808701661c3c396829106ee0abc2c28bd312f61e0c19e874311ba099c4b0826104ba316441a4bd3838a0cec0cc87e91ffa239444e8267142a098412e8c5b10692e0e4e9895d067a0abc5c18bcf068e2f44387925e97a3004c007943a979f0024304800f0c1e19ec05b8d529707021c1198b8313692f3643f8bcb801e2f260098bc18b36064a5ddc0090c1211341e2487f90fe0b3c30986090d9a2e842fc82b7146e258c4dc8a250d5e045426984db146624d492a924f062e451c38692651e1a3d5c5dd81f321d92eee2fc85ef0c12183c11582330cf62cac6ae487f97420b3c43f89b91776257243fc2cf0402080c5e0887f178f28dc08c8aba90ff071416785f90b0a1e0c1a1874511b6239c43f883f06b609745e28bc7055e0b345128a19022a24d4872830924ba4fbc31b8a2905ca262c09185bf0a521b442864bc78c261824366860f1e6a099c5df92b4978b27e408c8a089783080c10082cf0c261824366896312f625bc0eb833d055e1e0c831895f18ba239c41f835b04ba25845dfc28704cd2eee08c89c697430b3c5d082b7146e258c5dd86ad059e17e451286af022a28cc49a924f24aa0c5c386914724ca3bca5ddc2cf0026003c2d1859b1776064c2cd85a3059e258c5dec013001e0d1c0c68bb729352eee0048609001e183c05b867b13b62ee61198d40976f0b3c5108a3706861614387832924c222744ed88e505ae1fa45d9c08703312e86167861300261824007860f1766168c2cd8bb7055e3b1c76186c70326063433d8673068e0dd41498ba0976f0b3c2c28013001e28dc4b183430e8a23943f48199010e08cc4ed82d7176b0d1c0c94bb3859e184c00986090d9a3be476382af144a2ec4889844d1de52ec616786130c121b3400483c50b5e159c7794ba18e0e0b125c1c34705ad15a612f8205136d0b3e5d08013001e15a42ce860f260a2ec45c186130e5a063416785ef11aa52ba5d8c00f00262e842b4859d17231fec0c94b8f8012003c98c48e1a17e4bba3fdc013001e0d14a1d456997422e0c47082cf0bf60024304860f078a16bc33d87fb0ad227944fa895f13c22e440488903171e196438e89f0971f15b45c78423176215ac7934bb1864a15ac7cb4baf9e1e108c7934b9191c22e0c2b489f51742257c1a187fb13c20b3c4f2860f0c1219ec004800f016e16bc1e293050d5a16145c8870f175b4d7c9774b91868616145c6856b03321fa44728741064a4a622b4c7fb0c1e18244708b830cf600240078ba1016e0b3c2d783c50ad225ec54b8a6f012a2e442b58bab83a608d45cdcd27084234aa5c8c56d171915a63fd860f0c1223845c1867b0012003c5d080b703a615a452e8bab17222e345d38325046639da5c8cbab0ff615a45d08009001e238405b823714ba074c5cd8b9097572e841678b830ada16ba38ec2990d3d15a6307860911c22e0c33d8009001e2e8405b82cf0b5e0f1432f871d0ad22da45d1471d8b0a4c14356865f054a0b3c5c18ba10012003c47080b70c1e182433d85af0aa61fec5d6875f078a2eac5d78967012a354c38e82a0975f2e342b58b68975b0d04309860f0e5e2ea432f874511ca1fa45d58bad12fa29c404a8b8c975b0d043898967012a06625d5cba71b0a02544b34ba994ba2a643898ba7046e2e425d3c1d3171a08cc7574ba58026003c0c547fb868a2e0c16781d30c2618243fd93049747350431b8d6a9743184c5c182cf0c124c143628311173f074ca894b9d8d5e4d325cdc235064a34925c8c1d3046a34da5c7cf63064a3c3a5c6cd85064a354a5c5ca6f14da1abc5314b8383a60b0c2cf85ad06a2074c3a48b8305792e1e030903a9707003c009839b065a064a5bdc9e9012a2a2a5bcc08f01222792470c1d3260a23842d485ad0ea22dea470c34d059e184c30481d30ff71b1418882bc8e7b182432442d78c12183c0e982d704a10b3e304860f03a6168c2d288e1059e021c3fd8251069a0b5e339829304990b3e5bc859b0b4e16942d1860f001e4ed4004860903a60b3c982867b0ce61ab43609327069a0a4c1cd82ef061e) (ReplayFast.packedGroup 6 0x74c072865709c608d44ed8251056a166c2d185a717690ad60e980e50cae138c1678bc1046a276c1288087146e161430980130c121b345129109056a28842ce91130b5602a47798963120e0d0c5ba8347049e0a1c14989f91462097c82142b583a6039432b84e3059e2f0411a89db04a228940438a37056a161420d865914620a4c127832f06a60d1c4b18a1d064a06643f287e910a2239497786af146618fc31e89b9143e0ebc298849107da08145d84bc189c6039432b82cf00121824007860f03a616a42cf85a51156288420b83c504a2276c11d8baa89c70abc15ac0e50cae074c15a8bc109c616a42d285ad1156094411a8b8897830ad40728657059e184c30481d3178216a42d186cd144a08d44ed82510886113c78584db1e552f060728657059e074c5e088ab04a208d44ed4bc1859e288407286570012182400781d3146e196432f8a3113b60a4c128824f073e0d4c1a3896301662dd42cd9013144a074c0728657059e276c12885f9022a24d40b680ef00ba287c1d78ebd215e36f215ac2b501ca195c1678613002618240e98079046a276c1288bc10836167488985a90b56168c054844f16ea1b34512831b068e3bcc1138fc3049e20544078461050e217444f8fc713f2450c12f8dc49783074c32b8251059e184c0048609144222ac2108a370cb228c4149824f06a60d1c5ba859b20261b345128f1309a61cdc78685651e2d0ad607286570012182415a8bc1179e08d498d8d4b078a13a415b8d56979f195c11d842526352f0615a80e50cae004c004800f03a622ac5e0859b0b4e02dc5dac0b305222ed412748ab8012003c0e985ad016e02cc1aa88aa97830ad43048009078a0394167861300261b3415b8f1308422a2c26881191e6225ac2d084c6856b039432b82cf0b0a184c009860903a6106c88985a90b56168c36682b5056e3cc47638235215e2e2412880870152113c78984d11eb22454821896e971327a408c895e89c70adc0728657059e17e42f78613002618240e984e30b46444c3668f311e5608d421d8b271e260944a5944e3856e039432b82cf0c26004c0048609001e074c2718b89016602dc148824f068e2f3c5e086cc979f0adc007860f29263caa5c4c2cf0c26182430785a70b421b349b18f2a89c70adc0728657059e17ec2f786130c12003c3078b890d9a2c9427194871e16353c11a842b26352e26072865700121824007860f1e56355c11a93b526360f142158f12970b02cc455c291049d21fe3188f1081cb182430781d301ca16ac2d6887f0ce619ec149819d02f921fe07286130b4e182416785ad0d9a20d407285ab0b42184c2d38013098e182400483c5059e16b43668a250407080c268944684073d5c2698f6081cb0b3c0e980e510fe22ac5c48b85144a080c1478251049e0d1c5ba859d1805080e16788ab170a289400986130c1221fc10186cd171228dc07289db04662f2c8898bcf1f3e360426891091ec12f3e51280090c121abc5198643207a136c2698f5697970024304800f078a02dc6af84db1b012e165c4887f04060b3c4558a3701ca07fc004800f0b46166c5ba831b177a276c05b8233170a2f3c6c093b124212e26455887f040618243078b890b46166c33d8bbd17962e2643f8203059e22ac51b80e50c26182430781d30d9a2eec5128b89051e301c126891d0732302c3398a210c7e19045198a1f04ce1abc1d789f91daa09847b24c0b8b3a2dd2603c2cf144a17e42f78b2b18072ebc5fc4b89859e22ac512887f17122fe608a8934923b074c147891c97130b3c45580e523b6287c2fc831302da016c483849900722894304887f040628dc1a185850c1e19d44ed863f046608b451980ed0d5e533c3df4a7383a624761a3824c915721fc10180e50bf217bc0098609001e183c0e9891d11560024167887f040603942fd85ef0c261824007860f171220d49da85a30d8e2c9418a8a73016e02cc115828f207603bc1578ec3215e370a539c2af14e52ebe1898009001e02dc059828f00b640ea539cd5304662ebc98d491d90fe080c07282cf0c260024304800f052e247453983132076016c31f891f0d8e0abc15b81191576168c54b80b30122355a539c87f040624740898954923b039414b887f04060b3c30986090c7e19043638a7317f2239448e8a950b46046455b491d8fd20cec2fd85850332021c048891d05ce016c089895297f30cec2c280090c12003c3079063113a1d1455b870f05624ed42d1859b07822a54565871514da2f441a3867b175e2f3a5f0c09126bd29ce2c28009001e1ac45d085370a7614cc49f8a7b0626168c81d8a7300b602cc4868091114f0abc6ab487f81ca0b3c2c28963114e21fc4bd863f0c8225e44b4853717430bf444d86b1210d229e07285f90bde004c304800f0c1e074c43f88a7115719cc33a859d16560a3c5da824c914f0b3c4b1887f12f60cf44bb80e50b0a003c3078b89276a168c2cd896b114e25d4249839907420e7c81d9099174222ac46e87430e8a1c541588967175e0d1c5e74ba1911e099c4b04b898c2618243668834914f25dc4b58493059e258c43f897b067a03942c2861300121824007860f106a1ab436686c70e8a166c18a88e317121cc4396837716320b1405b895f051208cc4b088a71a812e262cd8bd1179521fe1678b8912c51d4e3a98ba081cb))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc307823d0b4a18242d182cf05ae19ec18d80e503a63a3c6ff813f059a290a271c2cf05ae183c007823d276a168c07281d3046e279421584251d05114e11e85a3059e0b5c004800f0b4e02dc07281d32042348a226c009001e08f42d185a7059e0b5c05b80e503a613a45da444394e21a2c4fe42d78c1e003c11e93b50b4e16942d1859b089e17ec2f785850026002415a834717a2195c16b870f010e02cc0c6844316fe11344b6897b12d610042da833d1cc91136221823d0b4a168c2278585067606643f387e910ce239444e8a97155210042448430888708f42d385a50b36113c2c28acd12ea0cf492f42cf801e08f42d38bc8847b03943098013001218240e9823d0b52167c2d683c5098e0b3c5c2844313d20d545e6874d11560942221c23d0b52074c072860900120f1400985ad0c26167c26382cf170a2a2c4b7800f0456025405b8bb4859f004c11e859f001e16b4271423d889e039416786130c12074c3668753088608f45c48b7b170a44245dd8250847b110c11e82cf0026184c30486cd01ca183c0e9822b089a3ab433d8bbb22262e12226c44f03a60b3c00987530c26182436680e5047a110c08c823716c634cc88991091709110e22780e503a6184c16786090d9a08f473d80130ea60ab42c28abb12de15ac2268ead046e197c6998a8b0b3a444c2218ab11d4e3a7c2ae8bac889b15ac115844d03a60b3c00987530c26182436680e5047a25bc73d8e6b0bf6003c307867b0b3a114c6998b7500e2023c18d89151d1e063414c8107035e380a2b5c44d089e074c16787530c26182436680e5047a2aec73d82ad0b0a27a440c8ead0e8a2eec33788e51d1616bc54587e9176234cc211856b1d3d2ec65d9896e903327a4226868d089e074c16780090ea6184c30486cd01ca08f44b78113128e39ac2fc800f0cae09445e990af22120e7c6d38e8b02da3d64077926e889b113c0e982cf0ea6184c30486cd01ca08f44b78abb1cf60ab47358585156611344f488190cae196412890af1516021c0549043122920660728613059e1824366823d15762acc22689e903a639ec3a9844f05520ab46208c3f1cd616143078ead0e8a19cc22088e70b3a114c74f807916ea0c6c539910704e20b3441f444d8c12183c0e9822b0cb619d4756423d859e1d4c30986090d9a113c072858503a62dec226808722122e1455d896f067a2ef45ba81990fce20645d88bd1068e27a45e08ab30cb609fc11e4bc18bf2184c16786090d9a074c0728b7b0ea611348848b85089e2aec3588ab7177a2dd45d88bd1073e0d1c4f4833d0b0a25bc04381990fca201c31f863d138e29ec17c827b041e00e4023816d128d2ec622781d301ca2dec16780090ea6184c30486cd089a44245c28abb067a16144b7808703321fa44728bbd0b5e2dd42298bb1001e1c3c194874317822acc5e980b1053245725e9c1d317a52f0604381d30cb627a4054824f122a0a1c821825f14112ef60e980e516f60b3c30986090d9a11348848b850b3a2a2c227856b177a0acc0e98e731cee10847374bbd889e074c0728b7b059e1d4c30986090d9a11348848b8515760cf42c2896f010e06643f488e50ad62ef4531859d0aa62ec43588ab70c1e195c339889d0c7e0c944e38e751ce612e403c887d03ea1e725dec009001e2dec22687530b3a02dc1678bb103a6039430986090d9a44245c2844f15761ac455b896f038a0cf43c180870b0a183c1a382b50ce618fc4e382f90ada066419687e906b60dcc1cb825914112ec622780e503a60acc72f4b7b8c26004c2b384c6889b0b3c00487531762184c30486cd089e039430781d3089a16748098b85157625bc5458b7b17821e0c19e86b1038a024416b8673156e24541cc83470c7e494c53189c700720be45df8a0906be09d49b2444d8ea62ec403885af08362ef45e0844d089e03940e982b31cbe39bc8b880371ce12f065d8844f01ca074c12889e9046e0acc73b4bbd889e1ad408c897a8ea7184c16786090d9a113c072800903a616ac1e287531cde0acc74547538c26004c2d084c70c1200242d583c5059e1b3407281d30ea62e145458423033a2ed66998bb1889e03940e982b31a491d4e307800f0b4216ac20b8613059e1824366844f01ca074c2b2ce7305663a7a227c44f01ca0b3c30980130012182400781d30b52167c2d285ad078a131c5128b8509c71d243a9444f81ca0b3c3098013001218240e984e30d9a289422785ab0b420f142638b84889f0b3c2718a250c26182436680e50012074c5da8bb1089e404c2b28b84889f138c5da8bb10e1e0b3c004801312c6289430986090d9a28dc072800f03a628b426385af170a1134227903d04a2276c08a8935031a039416785f903a649745de8a1905de0c5c51986af0a66231c73582d31cf52ef607282cf0bf2074c0b4816d028201745148907096a023c6964bb1859e004c51286130c121b3407281d31762131c5e88b85073e0b3c4b18a2517f217e48a3816c97630394004860903a62ec25dac2cf0012138c51286130c121b3407281d316ea2ec68098567170b4cfc74284db1d4d138e2cd85a716ea0b3c2d389630b46166c51b86090c1e138c32b8bbd0cf5138e16785a712c6168c51080e50012003c0e982b513b602dc32f80951a5d0ad6004800f03a609441a38b8481cb0b3c0098009001e) (q (ReplayFast.packedGroup 6 0x1f5c072831106160c5c1d189350e9a011c4838a1f0212152c1d28dff0c7a28c26ffca23126a286400983a3073630dc0a68a29025a099c4fc81ed0d0a383a62cd0a7035930de00783a3073630da01ec7d706220c5c62c803d126a1d340238907095a287a62cc3150c12399462c84af0c91316618b8311062a360462c830b14321f5c1d1839b1bfd399618b8311062a360462c830b14321f5c1d1839b095a37fe1338dc3920e288c00789f901ba07b405f8c949b03002403184ad00d1358e4988041120900f618b83150fae0e8c1cd8267061636046b185f30e0e003c30781d30e061dfc6e183d9095a129406e81cb1bfe23dc6348921120a00f46e0826b0d160a7403a8efd275639a26ffc041128a36f44984dc38c12003c3078649095e129c62980dd0396251449888f71b7b02fc1354d819272311c02084ad1211358e61281ed008e01044ff84ad1209355e13089fa9a97294c8118908994f329c6604cd1835e0522653cccd056232d262cc70703a62d5a3ebc70701ca00240e9831506220c2c18b83a3073626e462c870319a2270c3eb85f31a962c84133877f136e27543458c419976355c66c47d7862a33443818707194e316418b892b062226e418589bb01ca004c0e982ef074a16c46b1863d1b0205344e58c410a5e32f40ad86df0fae275485285db12fe0d9c0d44d81939e270c49589bb0026074c2e985d513aa05244bf8681024a388470782d31979358e00481d300d22d5a668cca706220c544dc87070c120c2c18b8d5f19a1329e62c8311062a26e4383800906160c5c2a0854b00d2329a6afc49f1abb12843244d57856233fa658c9010012018c4e1892b1376004c007814912fe036c09280bd1921329e495801303a605346208ca39946329c1588cb098b31c0c62c4d27939e24044e1800f03a627543408267136e037405f93e51b49316618a83171256349c63e89c30be60c2c4dd860907460e6c133877f136e27543458d570c9226fc2578c589aaf26dc4e1800f0c1e12b4252890101ba072c05f8dc11b6a0b4c6f74d4b8be624ac4dd801303a60e6c0a689cb188232f436f877f13a9349e3858311062a26e418b892b061626ec38380e50c26004c0e983a50e06349c0a689cb188232f436f89d50b9a13246138d3f85a634de70c85011c39349e38587070e060c5418b830b062226e466889c301ca0e9449589bb00260e8c1cd85d50ba605244bf89d5024a349c4df863d139e1a0472a8e211a5b0b4c7074d278072182400783d9008619244808c3321ed334607283a50c262c2c80a892b1376039400981d3074a2c2c2ec85d113aa052461e89cb197f1b7c65ece251c0a0ac472c4c7d8946127c63dc90118f3010c4df4c759382273c48080090c12003c30780b5136a19dc049865d191531be16a82d1199d31a653b84ad1221318e022893e98c3106c0048609001e183c0e9822b03ae024c32f80b50cf634ba5d4c9e517522a5a534ca51145a0a745344c5d88024d6262dc1d318b60b4c1578cbe98b7074c1578cb498b3010c4804c538082011c4864c518ba61cb229ac5350a7229ea5fcc96317f22892626c32519a1312e004860922e931264db81d713ad311e4dd8047148131162ea851c988326ec09689ca987f279c1e389ec987b30f452681251349250600981490c1200241e08939127e25044a3894b128a249c1d783c70262389a61ec127025a263a61dc96912e60f1c4b64c39822e044c4b74c378baa30ce13380de986303548284c2b874630a61cd8266984f382c70985011c19309649581ed126130764ee80a512c9306e4eb80a512c130662ea8c1182921482190c3210b8a0c94607c1a928ba1da2606c787050620ca605c5bf0b8a2b22603c6b305fa1bda601c1d305792f361b891d49793140c7d24bc18c6e3c8a5dec013001e0dcc5ad4bbb85a227ea5dac6371bba097c1348a0508de3e125d9c37304cd2ec6a2e8ffe96eb184c0098b74975b0c241be82e4973714f48ec4b89949a0f1c5204b7b851209925bac5450a7e13125b3c45107892d8e009814b23ae053a4bac613002613142e484c69157384c40cc6311ca91d4e119935a8e9b010c0208a1f0c8626e23a2c4950b2a03a43a188dd0f7d17ee84f81de8b5f127405a45ad8232045c491459b894602ca2c2cb8913b515ae56b8abb0d6628da271c6130c12074c161830f28d9114e30484a529c1113e304854d062651da226c013029a074c55b8aaf128e292409694f685af0a3c81d42cf954e0f1c54042a98026003c0db818d01be062c2bc8373047b0d2c19640e580121824007860f03a6039411e85a30b4a169c9da82cf05ae02dc33d844f05522a5c4fa80951a5e11345cd444f8c1e08f42d286090b460b3c16b867b0012003c2d380b7276a113c07281d312d6257c5b18e771a5e2d9c274949885530aa4229860f047a169430485a3059e0b5c33d844f01ca074c2718565a93239da271c2cf05ae183c007823d276a168c22780e503a608dc4f284250ac90aa6229860f047a169430485a3059e0b5c33d80e503a613a415484e31ced0aa611e81d308a613a4356844f067a183c2d286090b460b3c16b867b0012003c2d380b7276a03942c2807109c62d9c3a2931b11ce08bc0e9860f047a169430485a3059e0b5c33d80e51cce0714227833d0f06169c2cd8013001e0aa40898941031a) (ReplayFast.packedGroup 6 0x2ca2191c547064542de32987f4a14f114484c502d87320e841324981804618ac81681e7054a07fc96392910996260284fc57d087e10d421d808509ba0e9484b909b8baa17649895097832a06341a492a6888b4d748f885cb088a00844948623271e411c2a2901307494256158823321b1413e144904f043d423618282e507320afa843c069235242da081c295020541ee01e82df0ddd41961fc8064a0c706347328192a0ab132c8ec505387420e8c15f4b3987be081484d46058c0a15f459c84c8a0973dc428c8e3296731814301857d010a2ce4263504981ee036a820c57b098d3a462de8e90994f16f4653503fa14a06a2815c13f037d408614b8307058940560df810d0279178e129912b0499177e05d836b0bbe178c90942dd85e607b416e500f89323a1a802c05d02d504d624581349fe7034c9694fdb8b8a031434594609f870c4c10f4c59997203141b58c589f7712348da4475891a1a1465c8ff308e93e962db83690daa3e863b4913d0df13e7e2cc834303313e5e31386a522c93d5e1c0877a9ea713847ab83c522ca00143058f529ec719cc99286769ec34bc485392e09ebb00a47acc2d322453d5e27086030c0a131c0068f53882e50fa7a7c605098d3cde20884130c0600141e24f358a7e0e92795c37116313c9e1a582c49e2f134c5134f1187560ea4787c5cd0b053c3697090c916c13ba600891049dab0c541624a35946a289c3588ab8946b1ad43578a3489271e04341849320b53b460e28599240622723c6c3f30f193b0e38083a48b3f167c391877b26aa1d5275ec3a107321df43a7869e9d5f1c141d24ead89da0eec84c4e9f86c206aa74dc66b0d3d3a4636987689d171af43864e87817609dc0754c07824a0bd40ad45338a66301a741c1c3091e02f47414e85896a16cc9a44e838b861f0273bc3170a9e40321f3d2d710a20f9a732c375037d36c6838909087130e241c392309abf12941d24b0989522c22694c3c100ce49c48b5951c997f153c18b870c994f1b7c3b4469189261a4209ac5bb0269328e371913a99271e1c1b186810e2617048144b6189362d8261bcc371d2208dc6944c37846a08cc6b54c318a860e9260dc49d207d2dae093815a91a71aa428a84c88faf481c6d8470b868a0dcc1624707a3d2188c9968b0d12510c2e26e83a485cf128c17342298aba0c948ac84b910ee2044469948f045100f618a831106160c5c00986130e0e1f5c01e870b0b9617642eb85d116de13245b58c311272311c31e8c1a9863184c3788c31187a249c098894a9863074c6188c37008224d44ab8cbf129530de0e98921123232fc4834c3183a630c461b820503da381450b8c638dbe283261bc1d3184e37cc7038e11183b0ac45144c1b8c261bc40e9893914b229345298c3d0082242461889fb0d06309c1028e0096d71c2c2f88707061600f42eb86130ba21bc400985cb09920c5c5b785d90fae0394004831506222dac031806907ee30c431e84eb183624e45288a59149a27ec5298a49187a1a0c25a8e489837184c37881d3192607b461289f9142e283461e8cbe96d7074c60d88ad194e2dac6524c1b83a624e450c8c3d194530662a58ae9893e0e923a6cd5d07491c2e01e80e50c120c543858d5f0749083e6298c6311ed06f677e82b11d8900f63a6803d0e0e039400481d3062a0c4418583170e161c0c1d28b6f037a083c31e8069115a268e5ab8a18915b30dc8b68cb2841f2ba418b830b06220c5438387d70e9a06f4177839f07460e6c1074807850609ec4f8420f81ca074c1338c251866268c0f68a110506123460c820f100e22b434a86570eba093c8814c1983da27e40e98c4903ae09340898c1a9347074c50c8a5313f60a0c65c88b5101a083c0eb89dd049a044c60e41bd8e9a1f5c383800903a60c54188830b062e0bbc1d1839b037a28645228ca700d218f45298283041a201c4568cb904ce27ea0decae9007a039438583a50e061d343eb87070026002418a830b062e0e8c1cd81bd00d20fdc4d18c1909ea25d26e1ca05154a1a0c5554aa39b820a742214a698c1e003c20c8aa314d237024d1c26701ca0e946e186130026268c2e693e11925078e0098009001e078a649c0e51925268e00780df01ca184c00980090c1e106426484eb1de62a6c50489a3018a09aa6e1c0e50c26004c2ea85db0b9e13241338c9389d63bcc4a38abf14124ddc5574b6f802605242ea814c837b004c0848cc118de32940de814895d300f4072870b074a1c0c3a687d70e0e002400781d3062a0c44185831700c62ba46608ca71432370c637905116de3292574ce6515d130de63782d919b92ba63eb830b20a22ba418587d720a230cc18b83150012018c3a6870703a60c4461b8a1913f602fc64f8c930562325a61bc1d316ae370a619ca4503da2812612cc2512711d3601e87d701ca0c5418583170e160e94619874d1272251447b8045127e18f44a88e6520a2309461b4e65801e0e8c1cd8dff84ce037261bd0511ac61a1405f8db48e9b00f4072870b074a30cc3a687d70e0e004c18583170082314c48489110e0618f448d8dff0ba6175461b8921029223f48288681024a358c0f68e0e9bff010448486130026003c0e9814d123204b465e86df124217342ed84c901b6309c82881ed1ac530ce1d1803d00720424007839b036e30ca3a6c039007a))) (q (ReplayFast.packedGroup 6 0x9c49bb8fdb14be53d44e1537793fa53d44db536594e228ec4be89d506c20cc41ab82f926be2f5459d935aa6bf2aac0e18ad5181a42940d680b9018a09a450b4c09814215e481a803d0e1e3024538897d06ae0b14147828926b727dc9acc221142d302660586130de200f417181230da203941b7921f11e223cc33e87f3035a02e49bd8b4106ae0b148108271052a370c37e875d0cae1a3c48d80bd154902860e990350af21afc01e86d100260024007870f18ee26944d98959133a262c1b185bd06ae1da41629027014225fc14782891812260a050c2710f020d8ca7a81c9014223f414c89aaa6af15e43938013001e4cfe0cb818aa663143444087eea65f26944ce8995107314ac1e3848b291620e2995c9991532303e605836f181d4c96589872ea63b197432f8ad28acb074c41a8564a6272afc4be8119147531866308a00a40b128c0334dc39b864814345868515a931864db89f913ae24146308a14a60737ac68a842b1b9d4bfe07084a3095a31a44ca8a851fb627fa97ec1d3281d15e681a860f0c261cbc3788371007a0b8c39680130296153c97e83290a9e00f40728609058a15e497f83a50c920fe492a52ff8436495297ec0e516261a742bc83a49a67074c4ea8abf13ee34cc51d52f98a6214ac55752f78b2a165c4bd4ad18f0e1e1456851f5801e183c241930304dd47ce1c083730e5d2f962e18c58904f0d941b48be48c43174ca00400b8e8e188435186c5104e47d48f9800aa5cb07b43428db4a5c71cc42e6872ea3e70d3418891f2a5c30f1c23a52dd86e20b9296ac38301bd46fe64a8ccb08e233128cec1a309ee30f40988938968325f44b08fdb12d92bae2fc85fd08ad20ee0e4852b1075209e1d383a923ea002c1a686a30c421d1c36283110c9e2bac3398b41233a4b7496a882711aa092c8df8456a5bb0d3444581e1104d4b5600a801104824e0c95383770706062a413c01500220e741bb8383049a02bc0c542dd904e0d9416e519d874e0ea432787470d461cbc8f4832b0b3a092c22b4b418e8e193c31086a30d8a47d4188800b069a2bac33984a50896538a575c64f0e8e1a8c1498b13058a1cc439787730ada1a5c7574ae5851a467256fc59d0b920e92385c01101be036c145870a80172b7432786210e8e19d425386a30d8a002c46a8705281a16741d2400ba5aa002c32786210e8e19d435186c523ea0c4431f869903ce2b7c2e6941d0e5d2b7e8f4931f0ee62d0245bc8b715d62b7c0628ae4a5ab193c31087470cea1a8c36291f506224b748f4931f06ee0d1496a52dd8c421a8c327861701ca1d1c36291f506224b8496e4f919dea2ed47c852e18d46193c3108add0e8e19d425386c50b9a3aba96ec72f068a47ce8f982bca5ab1a6416252bd84fe125c34a510b846e31ca82cc8d520b24d527e9d10b0541213e7e98fd0905f1e74427885f105e4f1295ac6530af61042685cd0b046e368a958c2b122163f42956c43d0c4624a42a283c4a53b0acc45347218dca4ac238fc7210e3d4a6635484c8a51342648a383f703de438c10c80a9250f01ac908c30f2351335e03f801f03a6335c00b50bb9c1618bc7075081a896420490840cd851203324adc6fd28a2256c3b882e29d4f15dc9874b0784320fdc58347498e8e1d2422d4e4b80ea499a717c74721752d363138b4c9c073a9c1598e7497eb2fd471784d11c952fd626984db1c552fa670182b31be92f8e086814c885b163c2164bdf81a606fa5eccbd917be0ccc5f44bd986820cf419b8bd897b72f6c5f1833917e92f6e1a0833d17b547e62f885f923f120ee24c883a97fb0f1c05e8ddc973311aca464af78392071457b442d892210b25cbc5bd24bd2e565cc8b950b22164c5cb4b9597322e542cc8bfc9733163c2ca8597173110b61d7842ca5030ca4397527b87522dfa937c1c90f4949b635e85a509d549762d4925ca4d70abc15b8e22a4c7441c5ab525f8f02416a35fc3510d7d49763358454a49b28ec511898b24633f6c4fc50299892075c4c189f713ce3f6e1b58fda9ae70024304903d03a6011c8838a7a9963044c08a8a2498f7054463d8cb099ff29ec50f8117127d24be3c0902890cf163c298889110ce228247fc92f008e011447f4ce399c6136c67f4d3383ae2e12453c8a71a6534ae6b982351a552fee3c0836317f653d2334c5a90cd21d6a916c72725791afe18886bf057d487e1b7876891c323847cf5213839615d460c520d8be617f428f520b894e0e92901c435074947d63518621294d180e37e860326aa192c14b821ea3d31a8c32792f8a3cb1394a784b039606020c592847723d1478637786ed06ee520a8edc0831651475e27083a4a37b4de459751b588362b728d7c121032e4bfc0c951a5893e12b406d5183a07a4d542538b24a2eb11dc0e5516d87be00ac1eb840d09ee154c1db84cb0985459e7f5843f00fe180c0e551659b6212141a481cca2af04448a7c57311a545362a483a4a287074c8de48bf8aba22fa89ec37106f6062a895c32505d9449687b8109223f12a433b40f180f603c2847c3a9211d444e10981e6a05f17f4817482f87ae12d4206432786620a74931882f064d441e779820517090e5e13d8339072d0f0e2a685490bfa17e41e18456a20b0dcc58c4b2f868a2cba873c5cb093a0e9286ec5d11679433e37e86a128c6169436350bf80fe) (q (ReplayFast.packedGroup 6 0x1bdc62182b1107e096473640ab9366269405086130026183c26584c50abe02ac39989a9096a1da41748889a25e4b723b4c9a50026053c4c786df1e663bd41688e4c8abf26cc4d280a10c26004c307872f135e157c01e92dd029e263c36f87690d5a1ad497e898a8ed3132c309860903a61da4a0e86cc8abf26bc26589a50c26004c30486c5135a1abc369855f0ed22f340a747699e7a3c0c1748e5905a2263a2afc0130296249c1748c3d1cb102ae0098613099613144d289b301420024007870f0e4e31dc1b180ab135a1b4c74888ef113214cc4c5855f0296249c1748c3d2732134c726455f8996138a055c9b30026003c004872718ee269405081d3007a157c36f80ab131d157e0e986bf1316004c00780090e4e31dc30984cb098a2694050855f029e263c14e8e250af33ccc2818f228abf004c00780090e4e31dc0e9803d014202ae17482e516c6052c1cc839d130e32fc3a3824f0442260a050c61300260024007870f0da21bc481a803d0af2028405589a5136616f43c088ed134214a42af872718ee0d8c3b488f30e02172c07290e7074a266424384a30b1e49bc47e455f8a5226cc2de86130c1e1c3c39989a906e2161c25a82e30abe048c9a3888891db02842bc903501ca004c35e854711da4a6427748ed8a8e1af407280090c12172c8738c19074a0f045e140ab814215e481a803d0c261bc436880e500261c3c055837905c6048c0a5854f159e23b459d90e71682303c55f4b418026052c01e86bd24952cee36886130de240d401e8579014202ac009837905c6052c2a78acf11da048c072870f2532303c5a04acf86f20b8c09180e50c26183c3878487074a172c399834b02f62cec6078ad509362482476c6130de240d401e80ab06f20b8c09181c30af21b44307870f11da1ccc1a58b3b181e2b245678ad50a52161c3c38e8491db004c30990350de200f4055837905c6052c2a781231816070c05085790da2039438787270b96439c1d284a1181e4cac5648a7115aa163c29483610f0e485a249c47704d102ae05081d3206a15e435f803d0c261bc436880e500260024007860f0e1e02ac1cc835706960b8c39981230296172c2a78c19074a439c25180d904de4a2c0b88c0f262502ae60580a10af240d401e86130de21b44009800f0e1e02ac249872706e20b8c162818d024609c46078acf142e27541b59021052a06a456a80d912421fb43f8826f0176126c44387a307fe03a42b080870b0e443c55f4493815640d42bc80a11816070c01e86d101ca184c00980090c12003c30781d30e1e1ccc2e58c190e020e9487384870942128c1e080d904de0ffc945926d09261bf43ae86570cee0a3c12682d7010e00e4604921f11da23c443187a30cfa30549c58a091d0e245260aca93111e2802604cad5150a2a6455f878710cd2fee29492f914f9124e60581c3137a27544e589b7137e271c4e789c106c214ac2c784928157028481a803d0c261bc4072860f0156048c17183710e66172c5fd84a11d852fee050903501ca183c30986f1007a02ac09182e306e21ccc2e58c19072f07fc39e40ab8c265144050800f206a15e405580d9017207fc0e986bf007a184c37886d101ca1824387875d17f60e5c99185cb183219221cbcc0b03860dc41628291181e069c51d8a1715aa27dc3f982f906d61e1c1cb4bfb89460a6438082c5074a0dc42e5932296832afc35e84ee815740d42bc80a1015607fc0728609001e183c1378b41082e484c3244b419816070c05081d3206a15e435f86d10026003c387840f031a303c51d8a1715aa0be41b5878703521fcc1cb89f70f1319c405782508157039425086fd0eba19ac8fa40a183a640d42bc86bf007a184c37886d101ca004c007860f0e1e028439985dd08320d2c1b882e30246052c2a783a50f12037c055924d0386302c6078aab142e37041b580c5035242943f98b4113aa0be45fd8bd513ee40a4609839697f70be45558a17018a0dac0e98dc326be0aac6d24b4186e20b1413881d31e5640844fb8dc3067230847ed8da48157003c06f860f06e20b8c09182c50832074c4d489a5136626744c585b3130e02ac6e0836d0d1625fc7959021052a260c4d588fd0672072405f81c1054e36923c4c00f02f6036c13440ab933a26cc2438271001e074c06f898706da1a2c3b488f10f4619f405588fd017e03ac6d28497840a36d2055c29925fe1e244d540a183a640d42bc86bf0c261bc436880130012003c387872701420d6c1ce837901be125c63b89a5136626744c589870b7a1da434588f10cfa2d044bf827517f602ac60f4b418c7e32e44d54497807a302c5a0903b0072190c31f8dc3182a487c47788f111e6214433e87f31812281453b8aa5092e4e02604cc09141a27fc295848b019d30266048cb914d530566058ac91556285c5428ad5018a4b825a0cc0b0386074c35f8b4114e22aac51d89d5142e09d40628c1529ea429474f4c15982a18c46104b418386074c3c0921f11e6409c3f98b41050603143458c091b4a36d46e28a1d137a0aac1008fdb854e20ca141c9f9136e4ddc141827b14222f544eb4c09818a3a7a5a0ca5f1446270c502827529e902862bc872703a640d435f803d0c261bc4368870f05c6048c9ab80a10386302c60493650f020dbc90f88f3204e1fcc0d680b904d22d049268357058a) (ReplayFast.packedGroup 6 0x239c852883f035a09c412c80b9034f0b148168a0c8237184c70986ef007a1bf40e98df31c224bf460e40ab85a652f2050c0a10236069c0558ac905d21b7452640ab8156069c564836f1816028430980130c1e1c3c0918b63029e052c506830925ba1cbc5338221035227b43f98bd511e62b0c341876a8507285c3698a12834f069c08d80a1050612ec36d82e911021da401e86130026296416982d515b628ec97e86c1098a309a56dc1d311db0abc6f944bb8236028414182e911021da40d386130c1e074c39786bf09762964538829d147512ee36d811a88870ba45248a19022e24e2141c11b0156302c05086130026183c0e9870f02462d8c0a7814b06124b74172872f06b60e641ce88ed0e8e093c25d8ad908861afc1418a1c88872b640e182a5050627f44f082730672110c91d892f11e60be43f989bd25b240ec02d890a888727f4221868314be456c53542838f02070c0d487f1214a1fcc3d1867d11e61dac56d828313ae40ec5c3805b0c7e00e44ff890514224af413e8499046e03b256dc2210d161a0c4f3915b13e12b669ad8a70897712ec56c86d326b229c256cca6d0442284a476c0a10026053c0a5830905ca0e741ad92dd16c6048c08d80ab1816070c0e98cbf211a23bc476821f15b21e043698a6d14262b6c4e84ad9838629c450b8ad913aa1e1456dc275207e53d2476c11b0142004c0a58cbf029e074c84688ef06120b941cc80e50c1e184c96e872f0eba1ccc0d388ed11ea1404567c2af27a123b6009814b02be23b42b848f583a60abc70148ef94761b4c51948ed8c26004c0a582eb098a002430493e115f60fc4285c4470781069e08d8633034d12ee4fb86d313e5069e0d3811b0156028428584ba91031b4c36c8a588ed32b6436f8a5489770ba470c84bb233a2964369924f14a9142e0d3811b0142184c009860f03a62d8c0a7814b06124b74172872f07320e747388769142e1b4c5098cbf0e8e3c74127823513ad069e08d80a1034e142c5b18a0d0ed33afc1308f1e8a170ba452684bb9c320b6475f422d8c26004c004860903a6052c2a4854d02be153c2718aaf207a113c51486cb24c6272a100cd8f1b51069e319811b8142046c097c7a11e45046e05580a10026080408d812f11120c6c0098613098a302c38782e9045a2964526921f11e61fcc97881a70a061f6c77141a78fb63bd2097c0ab18161c3c050811b0636004c163814f115604c4564921f11e61fcc0e982d11cda04bc1b381c325e201d43cb92091f9e098c12d855f0541046e0508013040202ac08d82c7029e069c53381311155069e14e88ab024a04c44a58a29249e138a08dc60f0c261cbc39a82010142002430481d30a161da408d8ea1034e0a7c40d889309763e543a38f9d212a46c46bb8b671ea912ee0e993f91d41069e28580a10236074c1578ea08237028410087690156074c08d94ad1816183c30987330aa601e40d388232161069e7f08799097612e4019802f006e14a499881a68237028405580130c26080430787330ed2154c00781d31cda062c0cb82af053e208c3e68fe1023612ec0a881270296384a3b4c0130c261314a3f8ef48a17183c30985810e6508060558c0b0c26004c307870f04021da4397850b029e2964526921f11e623d481387f3147e0c848ce921114320cc41b7878103864bc405c91a905de0c4c828883f04b60a0a285c60f0c261da439985530e5e080426580ab0142004c38782e902462d8c0a583090a920b94745835b1816070c0e98c0f03522b2450b8a7115b21fbc85287850a5a2264440850b097221f4412829f06620bf441986f704b20ac473647698142004c3b488899112053a3b4c31b040202ac60581c301421c3c1748a59149a1e041b7921f11e623d43f9822d233a484450c92f10ed21f6e03a936c8ed302e40e98e6d054e0aac195883f04e2096c13289fa8abf0a9c155892e845b0ba46078a58840302ac0508013058e0d9c0a78201159204c470982c90abe0c6c56484cb181606a48dd87ed0fde393446e88990ed21ab43ed86bd045a2b623edc6130c1e1c3c3968adb02fe4bbc4be476983a63814309860f1cb232f47f192b10aa650a22afc6130c1e074c3978a71053a23b451d42018e1e0804607422d8a5a1bda100c1d3024a04c4168894b1cda48441578a28815702840e9870f134a26cc2af82e9131e0da436f8ca711de1f6c56787690156249c61e852f05ea056c7098e05040a0abc4bf898b061a5072055c0a1136602ac4d0855f159e1da44d2870f05d2263c1b48ca711ea1b7c3c0921113162d04174898f05e2074c6168e131c0a0aac41f8259045a08044c3898312fe0c4c8824b41934a0ba44c786df03a60b4459dc2af1cd91da64d282e9131e1b7c7128f230a0646ec3b44acf934a1c3c4d980a10abe0ba44c78369194e23d436f80ab13421e0430980130012003c30781d30e5e31dc5678c3d124e48444c5833105e20a7462f8ec91cfa20fc138822d0402260c4bf8bd51f86016c4d5828511f92b3e009800f001231dc174898f03a6389414e898b11db1b0c161455f815626844d98781134a16f4050861300260024007860f0e1e048c5b1814f0296261c16383090a920db496e872f0e6631dc7458553135a1b4c2968e9111de23d444c88810a16157c76482611e75157e0e984b910fa209414f82fd0662)))) (q (q (ReplayFast.packedGroup 6 0x113449c8a551492295c51f8303066e16445ce444d8c2618243628c2711ce22b446d8adb156e113455d86d9040a1ac471e88af1c612b6e4738c4f099e0b4c71848db9c460b4c72c444380aa08b41c680a11052004c0a786db184e16e40728009001e183c0e988db166e106420b85450f1a0fec949841b0886239c4568b39096a2b2c50786d903da389456d8e0496732adc22686d9040a389456dcfa31c61110e61381d314a2292422184b5054a37f471a8e2b167232b246dcc27115634dc1698a512392236a473ce4d05a6387246dcc2701ca00240e98a45119a0e942a2878d07f6292422184b5054a37f47208e351c5632b42008b38919b29144c7800f0ee6221c4fd80df018a23161308d94910f003c44345b9814208b44148055071a004c0a780e50c2616e41d285cd09923914613488784ce09a414580da8b73184c009800903a6151c3c68705098a0b0c2dc482981ca184c3b78ec30ddd1b6e009916316ea15c21c6d19d187a249a116c05501420394009860906fa08b41d1803d060e0c14184814b05d21dbc1d28267071a2dd4325438d8c2618240e992490c9615141fd86cb071a16e65fa8a25089f49ac5f4438d83a60c041c68b851de60984671820512fe049c495438d9342049c4a34301930e049c498422d81420df407280130c120b8c172814b0ede1b941d281a78a9a03360af80ab889e192a02ac0a101ca184c00980ab029e052c1be830905ca1dbc02a83a505d608b202ac0a1002602ac0a7837d02960c2417286e5158a1b440d38055028a033481d41458c12192c2559246819b0e8450689a500121824007860f20420a541478ac3123203644f6845301762a3c33b80b50cba024c6894055890e003c13480cd04ce0a2c05c91a5139609c448c8a7d0602051429b80450c6e01520d3c0a1002602ac0a7837d05e628340d382fd063b0c7436d8da8863b097c80842fd801e23120d3c9a50142004c055814f06fa052c18482e505e628341b586e5158a074c387831d14ce1c9439591bd158e2b04514858b067a1ac42dc82fd034d0c7601c8487158a1e144d281c303a60c6c1b0831d044227b49938a2905fa0e34162827102021e4448c87a31d0d0e36009800f06a6062a179c38d04cd0b6e05c826304b709a450640ab934a028407286130156299c16d825b0ede1dc41718a4d0dde0bcc092894b0a9e39dc1d28829053a06145144829801e20a4762888704ce28341318da9118b03dc06c48879d8a003c080838d01b228341318da890532694092894b001e20a41338a0d03da097c13089cb21a23712414c00f02020e3450680d904be1b6e1308dc4871b0404004800f04d20a248d2806685e70b6c050825b0ee20b8c52689a50156299c1b081d3071a37d47038e2104c228341338bbf05120a2c14689ed13962464561823504620bcc7fc438d8156299c12d82db01421dc417188291499096e16d80ab14ce004c00781d305d2293412d829d1452544c0c5425b84b62b141c68e250c6a381a1c6c2e90719096e16d80ab0142004c00786db04b620fe391819484b71bcc1748a4d14ce184c3048ac7107e28a4363829d0d62096a41fc013001e207a36dc2db01560284009800f02361c8c41f881f158e1bcc30986090db628a241fc2e9149a299c414c013001e0a74514881f973e062a16dc9a50156299c1b081c30c120e6c1d182ef007a2b1416d894b103e28a418689cb107e20a4199833713da2b1c5ea8646907f09d41338a0c905314ec3c281d3107e23349b482c2903f0b6c4a5803d158a1e141d1839b134a02ac53383610662207c17483070da2272c1338a0d04ea231240fc2a505b6252c01e8ac50156299c05086130c12293461e829d02361c8c56386db8d8e4aea16dc03d158a02ac53380a10c261824184830f149a1bbc514829d02361c8c56386c70d62388c12dcec705b23cf208dc013001e0652055c0a10e4a2b1c055825b05b630f44a586db007a0c3c08d46db815602843928ac704b60b6c61e894b0d5a4bf451486b50da746a4557425b934a02841bb872b158216e43928ac70b161c3c12d8ac5007a0b8c5268367097628a419e82f1034d12ee1a28c0284b702ac4d280a106ee1cac56085b90e4a2b1c2c5870f0976293461e836705ee252c36981a7065e0cf46018a28834f1e0c0e1874111b6239c852883f035609c405c825b034d1b4e3c181c3061e0c4c51489cb067a1d0446d88e7214a20fc0d5827504f602e4506938713d912ee3928ac70f060ddc0e182e9271a0b8c18386d1165e099c1778309139628a4506894b067a0dac13a905f27310e3661e924f12950b6e174938d0dca2cbc08dcac50d6228a2055c9a501421cac5608725158e046c25d8a4d0d5a02ac1b385b90b161c3c0d487ed0fde23744148741071a450416d44bb8142269408d8a4d0156074c25d82c3145112ee0e9926b1be9046e3958ac10e4a2b1c2c583770386184c304870f05d24e3417186e5165e099c1778ac514521b1c50686b1067a0dac3698e1081570d9c163872b15821c94563858b06ee070c0e9870f0156046c16484bb260a28a419e86d3056218c470046d38f061d0472988e704c220fc506827104cd12ee2dc8ac70b160c6c35684bb03520a843f6881f11ba221c40887410ac20d0403c822689771ab456387830386184c30482a5067a1b1c3a0803d11b6) (q (ReplayFast.packedGroup 6 0x9ba3efc88706c21f7c4ce8a05154a1e1c13c88b7122202ec462c8c51b1922de5228a0506ca070c0e980e1052a31a410f82c50a5600e402d832f128a301c17a92f28fbf221c1b0848703a622dc44684ad052a087c162803900b60cbc46680c513f627fc498852b019e1f7c60348cd931e261c4d5892706ca09e434281c705ea3fea446c88d130e02fc47e48b7801e183c6c88d8d1b2a0f1c23482611b2627fc435c4a50395207e116811b067a02843b886e505e61d0c004881f10d64ff2446c0c5017a2412435c11b067a08b405086e505e61dc43a186092585207e3048e772586003c307873d234a127c2528269039621ac44688b7103e01046b189110d0a246a40fcca51952207c65548b7984a22dc6c6488d83a6383c7008205195d21ae134897f1202273c4e189b70d0a02f46ca4743801e183c25084a7095e12ac44381cb070e39dc31f8743041e32946548cab195e207e2348c328e8731ec4954387895e0bf600490da85e7028419e86e50ee2046c1168055071a39dc01c82f305fa0e1c030805b0c7e1a4640f8987132a23f44d58691133a1a141e380bf1bb11a4613b848700260024007860f0e1e1274137899926421c8c39589af18ee165432c83370e86238c3d1867d01d6098c348481f890e003c30781c30b7e04c44fd8a53148224243c3852b0176403c3de87a310d6224440f8a45093a09bc52193210b2a1c8c52b481f8d0a04d21c3c2fd0072121c00485ed06d60e1c09889fb14a6207c0338a41094614ac52280cf212632e240fc4ad093e242452280bb0a5b1a147864387801e183c4c7898703da1cf4256849f094a23f44ce81cb1b790dae00484af0956019a19ec11b045a0284309833d06d614b408d82cf045a17f402a82e9071a0514189900d0072018402d838702622904484874109422ff452247418c1219121c3c3870c12263c4d6899505ee191424384a1133a0f1c429436b823608b42f9836b014117b64dd813112fd0dae1b0838106d514b608d82cf1156046c11680a10c260cf63b8833c8977384c12f8d9686d7184c3bf8267271a1bba1b0c00f01b2128c06f433d8dde0b8c183814482370b3c11685fd090e015405080e50c26004c304860f0e1e048c0a7814b06fa0c2417286e506c2132408d873106d612ec3c186c7067a26a45658a2d038616fc296925b11961e942c884ef15610cf62fe84870b160cf43a0852d0a5217b23a0c1c30b1616cc3c180e5111a3a1444c85ed24b613bc51245ed81ca13bc55b433d935a262c296833d24b61ac4886411b8e4a046a2c6c58d0b1225aa2dcc685017e378a1c3c52d0a562a021b5c5fd090e184c304860f0e622b3456b84bb0b661e1429686c706d6127425388870e810dae4d781c301ca2a5c2c48e8509de2aea1b0c0a10026053c1be814b06120b943728123059e08b402a800f0e1e1c8c39591bb0b720dac99f836086d717b42fe85f3090e2c4424e84a70952221c1c38ad10e820dac4d088fd0b220724997436b83860dac40f8ab3119a2a921b5ca7b13fe29dc486859106d63a0a40fc1c3103e282450288cd8b2220e240fc1c306d6316454d89110b2202ec3e04741935e2aa45698c5914290d862f68013029e052c184848706c226bc55d897b15ae2a5c0e185bf0b1e2e7c3c2888d146e226429943618bda004c0a7814b06121dcc1b085bf070e26b44ac899909422e7c4d5898b0cb22e821b0c013029e052c1848123090e0d821c8c49f0c890d86009800f103e1dcc1b081c3072226b44d0898b24b61abc88645ed8a5a14a455b43878b7e16ec4ce43618f061dcc2f6888d0f4a1e9c44c88e506c226b492d898a86c306a41c3836117161d023b9c5910b2a2a2a2dcc5fd01ca184c0098609001e074c0c5945b09dd0b3e05080130da20b3c0a78bad02950b3e8dd82ce889b1824307849d094219ca167c6d10ee60152116c0550c26004c116814f059e16e4226854f05d61bbc28486350edd22be309801305d61dce31a85088edf184c2a786ef00260bac28488ab001218242a4903d0c26004c17580330c6e3dec7a68f2300020b447b88a41149201e41d784b51f991b6e27186ca8a13309c2848ee30a063bd2226c013045a053c02a80a101ca184c007860f074a2c2c3b785cd0ee6132459b888701be1b6c613844d0a1314142848eda889b11347c846db81ca02841d2876f1c890b6616982d91a6d16e61678013045a053c02a80a101ca003c307854d0db60e94585876f0b9a1dcc59b888701be16e44c78a4513f60314722826a8b73110c098899d1b820b4416a947b089b140c7714443984e34fc45542cf814208b44148055071a004c0a7844d115e11342dc8443014208b44148055071a004c0a78adb119a309c1678e0a95b716e422180a1045a20a402a838d0026053c7128e191a6e0b3e167928b239123361698e3d059e4a4c50982611ca922be36c88aa889b0154116838d0026053c30981d3089a458c262857109be0b0c2278a18889b08b449c85b914aa0c0c02a852f131e16fc2218a410c12192c322829703fe0284414838d0026053c0e98c27089a17c44578a45252627ec3bf848306d60e6c05c821f035a00e49b587ee915f074c1e38e190f3637e2226c0e5074a2c2c46644438b720284116882900aa0e34009814f01ca002438786db08861c8c39585cd074a149c2a2878d07f6) (ReplayFast.packedGroup 6 0x7241938b7d080216e450685291411259e484829d1215256e514890714422894294878983922df22f0c1d30f110d664ca80cf0c261bbc1ab80e50bc2195c1ac45e18e1e0e1c067872503a6184c4ca86ef0d7e00f402a838306ae0b14138860f001e1c8c990891f04de004c264826914d2256c14a87e70c86224424385e0867b24440e4833c912309bc5528a5314d628c414e8dc08bc31e1c34a88a90cfa22142f08967144917862c38bfb112207242f0899b1231224619e85b51121259e48a8a63149207249bf495b807a0e0c1ab82c50c124b0c14d491f8c262654377803d00aa0e0c0678357058a039407c81af039a247c4ad875c92b3273c4dd89bd13721e1c9bf491f8012112c125905c8fcf17f407280090c121af4936875d16a60fbc22384b086b31bf43ae40cf80aa033c1a0c6130c1e05d44b340cf870e0024304800f03a6033c0ff83590fce0d0412892c301650d061c380cf03fe18241a0849f0c911fa641c890e8fcb4c744ac465f83a63504697820519150d06004870f070e033c3f3800f016e0d6430781d303961fa42568bad0cbe23ec4af896d12f630dc04983411a5611ac3f2465f8c1e003c0e58bad001202dc0e98839178a183c00781cb175a20e400480b703a6247c61b865f0c5e35fa48fc60f001e072c5d68009016e1c3c569890291cb10044f7483996f2025448147e9870e0e5c06747e783fe1824081435983fe182430786730207129432440cf8c262654377803d070e01541c186090c1e033c08186730cea129458c873c8207183c00780cf0e564c8430989950dde00f41c386d100aa0e0c004870f0206127425284a9170a03749698b13024609c41ac80b10e870a3c39e4359890e074c1288b8b119207143a187830b320d644f689e713c616ec41c435983a630dc04783591a551d0e0e9825116722aa21acc08f1f3e1f9c3f487a311ca03a444e846b0cb62a92081c0130c26132401e84870012003c0e982b5016e040c1ac890f15262a3c54b896b15224c6c3c3865b16f216cc61b8d7909f23b421acc03d0012003c05b81030c1e4c843a1835904de02e406b891f12be25ec13e931d01260d043a2491f96f2247c4f889f5050a19641a18744923f09f498e833f1afe35043a2826114290d6601e8009001e02dc081860f2642074c2588643138625744da89cd08022de46954103895a128c1ac8acd25a62f8c02d81028e87247c47d92611205033e30989950dde0e1c02a838301ca0024304800f0c1e1c3c39880cf095a127c25292130ce602cc5d68ad3120223f43a14ad38c1e182433981d304a22b4c4af896d186e4c740498b9c95a7183c304867303a609445bc8ad3178b27d45548c37263a2e72569c60f0c1219cc0e9825115a602e4134926113ce02fc4eb4bad8c1e182433981d30012003c0598251121e2a4c5438a9712d64c6c32d8b79186e2e7669584691afd2b4e0e9825116f24bdc1a18b9d0fcb09f498e87448e87074c12889051216088448140cf80aa033c4ca86130c1e1cc43f280d7089a074c004800f0946127405982510dde0e1c38781af15a61cf43a1924f00c92e764f8895f16832de482147438e1e074c004800f016609443a186130dde00f473b821f12b6414c348856516ae440c447c2211077240c021892c8fcb160413740cf8c262654377803d070e1b4402a86090c1e033c254867306b24b4c5f181230a5a273c4e589c1138626fc4ae87870b764bdc0e288388a5b074c14a805b043d0d660e980f901ee03cc81d82511599033e02a8383132a0e1c5c291bb0c261bbc01e85fd090e03940e9870f168200e45ce82c50dfa0b0c27783590a5a20ec32b8251010e223c3f287e710a21e8c47189191222243429580ce91c703b414282771421223e7cf8bc68a5b23ec4b6897712c202fc296483b978e1e0c44e859911c6237433e8bc5111e2b0c48d8aa5107629fa5cec0090436019a41dc5bb10752e2e0e9895f187630da5c2c0090c12183c1338269177e0a24078867515992d0630989950dde00f402a85fd001e0374969816d17c52ce60e98ac713ea21bc5414acb807a18241d0903b0c910e1e4ca8055070617f4309800f094212bc53d80dd25a61a7456d8acb0dde2f8c1c3816c96231a5c1284acb801e12bc250838314f603742f986e520562b2a56dc61320f52b4e30986090c1e278c53a896924c22a0a566c1d3139626d44e1886f137d2b2e25780090956019481d814494f70a3413349a981ba4b4a4cac0550be652ba4b3c1730e6125664f8865913e923365d58d12859f0b3c4f189e713ae30fc05f91411bb90b3e00486090782183c00781cb0c26074c61b82cf14ea0f1c54342cf81262eac16748c983a624644818911121a21be1e38c36888704b4221481f91921bea193ca43152629741938a208303004c00781810e46064a3a1ca6f14ba259c93089e08d2328dc51089db24c2258a19eca45154a297c51183278f0e0bce1ae8326859f360c2808d78845b1e8c437867d01d211cc212936082370b349a240a1840a3c3202ac6090142015411682cf02360cf401e82f305d222ac1c68e7700720e1c1fc864900b61a441c092930e851a461b086908fbf27ec09889868e87003c0e98289043e412413242f3867a00f408d822d00aa02843b886e505e61d0c40f87df119a23f61448266919b12741b088b78fc6))) (q (ReplayFast.packedGroup 6 0x184c37787691b862d4a0c0c00900260c34183814d0c2600f437781ff03a60e7c1d1824f00b2015400780b1059e17641c3852903021da46ac8d351a8e3484168879a870f00f41cd80e50c26182460d845f08b61dfc9868b250d950b3e007800903a60e7c1d1824f0162016407282cf0cc2116a167c00f0012074c1cf83a3049e02c4309803d0dde015429481810ed2351c31b8d6e8303184c30481d30e1e060434886c7019f4a7445382b71a49016602a80e50c26002430485fd019e016425384ab07820e1c167839f007a48d43ae8145061a46eca1342cf80b212bc00484ab059e019434e8387094e18241e0860f001e12840e580cf00aa074c81d883917aa02d443785b9159a314c294865f191232146438c8118fe323411a84210d250b3e02c869d070e0024253860909560f0425784a1019e17f42f9805501ca184c0078bfd10d620e45ea875d016a0e641ab88c90a52099c06e902b0de246ec38684eb059e1da453e8a8f155e0ebc6b2486b819e015491a8bfd00b21a741c380cf00aa1d2c2dc84a7095e2f4c2948009001e02d42508613058a0dec1bf86f1181218fc3b4886b0c62351a604c5fd06d605b25fec03d17170c4c0a243878d2e016204bc1d3012d016606785fd00aa185430980090c12183c0e98387007a016425684a909460f0441c86bf0c9214b414a821f01fa46ec2dc926d137a19dc3a785e2937b4ce45c58cb110df21bc4a24839819e48d402a48278fce16123b2c3a104cd016602a80cf070e00f42fe84870c261824007860f03a61c3c02c849d094a209c22589bd17fa19d435f87470e9e1c3436886f10c920dec171813f0fd20b14a7d8dc301ba09c441c8c091242246c3b289109813303c61d8c09011e3552607cceb1ada038c6ec4c0983a64df461d808f253920e641c890297fb184c30786712465209e02c84a5019e0e1c01e80090c12003c41389bd01622f1c5f1c649179b184c3078b19051e1cbc1aa82c4978f074c1cc9160937b033c2dc8054904f016425280550c12209c3f48648904f01540678059093a129441381d304a2232441c808f0b722e2a41ccdc313ee27b44f889e713c6275c2de8285187e02fc7dd482783a6094439e87e91b8635b44de87e783a62f1a02cc055019e0e1c01e85fd0c26074c38780590de21c3457b87e704a216e42948839104e2f1e69882351afd209e0e982510a5220e461b86130de2121c5bc8dc3093e2e745e28ad51586246c53f8a9314a6209c4bb87810b7a07242958ca70b2e42225e2c65d15321a0c5004b9d9b0635046a982d31aad2de6007860f03a609a45ce80b9039634ac2348911154a2a1c32e90229073184c37889f713da27c44ee86df1b0e2e143408b9d13cd14a6294883913c91f9e004800f0b7202ca02cc387007a0154004860906f60b8c09f80590fce127c0328b3985ae192257bc6090c1e52ea3f3c055019e0e1c1bd8059177e08ac01e82e50da2121c0048609001e183c0e9870f0962072c6e180dd07b246ec2dc80b304a219cc3a3874f0d7e1f9c16283c504e202460488de3215e3baa048c009001e02cc0e98af716722de421180911d123d9415b890696f32a6454987658b821d92048c1d3084602447448f65056e258a59cc96d122202445434af79a2a35ec6b08d431ada01d4017846b105d16e6309860f02ea05cc3994059870e00f402a837b05c606bc02c84b107f201541bd91bb019e0e1c1348dc3007a0b8c09f82e50da217f424380e50c26183c0e9870f0c860a6c1628b13065e1cbc35f83570e9613bca7f8d330b72201c59c8b5705f2358c883836d15ee245455981c115352ce65148a310b7a1d922dccd271371016645b8055070e00f402c4391893e00242518067167224aa1c3c0cf00aa184c375838711021da42dc8391178a2de46e14bc5893e1d025cec0d704d12e164fb89f10d06275a1c8c60916f20e444354b798fd2491a435c00f01ba21aa440c37b23a921ae007860f1bde3e1477f825f141a28141e3846b13fe21ac7cd476991021da45624b5383a63cec7598f85132b0abc9be43878c120d6430980cf0dd601540098009248e23f40a690650be6074c3f48387037e0e6c1ce821e9103220456486d5149923f61bd94b08fd30dfc47e4765a4821d921c3c609001e0e4406e40cf932a033c372838700aa0e0c3f481af05c60c1c9234b39893a31f463a486f83a6252c49f886f12591fa63f4805506820d5c1c38995019e1b941c192d315b60b1459c828f248d1e264e88901125627044e6853b0f112ce63f4805506820d5c1c1899525a62b6c16291bb019e1b942fe85f30c26002430481d3167203fc82e8b2b0892105415e942696731fa402a8ad386820d5c48fc0e503991fa64ca80cf0dca0e1c304800f0c1e1fa448f8453028a19141fc8307093e0b5c0e5867713362eb43f288391745266e009800f133526f661f89e293371c8c392819292d7257c4ed8113125920e6294883912bd256e6f08dcd0846344a48fc7e9132a033c3728009001e114c05947e9932a033c37283870b7318241acc4ad0c89033e009800f019e1c8c3928359032514a6294808f0fd114a647d809312d50d66307800f019e1c8c99080130c2613240e989950dde1afc392803d070e01541c1870f06ae0b14138891f04d209bc53488910f0e0d6414887e7067a37042f0895b12ce) (q (ReplayFast.packedGroup 6 0x1b9407283a50c12303a18cc2cf00ae01541c1801325a6053417286e50cc2016407282db074a184c0048609001e0c643658c59164a1b1c3a5854508aa266c88882c52836191218cc2cf00ae01541c1801325a6053417282690dca1b4409186612376016407282db074a149c2c9854506320fcc3618a9b14122acc6e08685056631d2361c6c3022e2512361c1d31b8223d4567859909a631d22ccc1d308e211a49f18da087e72b445148935144a288c51881c7091a04544b18175145a161c742431987f619042a2826903a643dc1f983188b27004c02a82cf25a6053402b838305ca1b9430486452376004c02a82cf25a6053402b838305ca1b9402c80e505b60e942a884f10012074c2c98297043e1a7c853810700c9164e304801300aa0b3c969814d00ae0e0c17286e50c950b3e02c80e505b60e94167870120690b3e2cc80550b7219848dd805901ca0b6c1d280570c26183c0e994730bea06fc732835b07320e741bf872f0b26220416786c3057d0b3e02c80e505b60e942a285472376002430482cf0d3e316433583c109e1220607283a50c2618240e982bd1102152c464c6cb184d220600480e5074a1824007903d0aa22d4c67f8dc317aa18fc757925d266a01a40c080b70a52323c13088fe8b27149c2a685490ede29f4557897315922a7c50681c50b26122c2e0868b24bd17d60098609029a49442a780cc8b3301542dc91bb00b2039416d83a500ae184c30786d10b320624397947301ca0e942fa86d10026074c0a687690d7e151c435c8c90d2517d6368854f11021da22ccc6d10026003c0c9906325ba05342a7876885b7015c02c80550c26003c30785d90b9e176c5e984190e5a0dd41a581730bea06dc0d982e30de2450416d82691b861f6216dc0e50012003c14c8bd501620b6c294866b08b50b6e6a38bb51aed015e02c805501ca184c0048609001e183c1cd83a3007a015c184830f0dde46ec2cc854d074a17642ed81b70366198491a85b90ed209944558f910fb2370c34f8bd50cd631644359115224a14a46b78d170a060b6a435c009001e017405885291ab235bc6c48fdd1a8d1f6677f8bb51f35166602b831317f90e1e107890118f224aa18cc97b187e271c5ab41819de6298c4f482211411015e0c0805900aa039462f80570e8e002c91a85450bb60e9202bc1d30586317c61c803d07460e6c02c805501ca0c6443583a50a8a1f6402b89db17f205cc50e8221176d015e0c08c7b239a016461c8c5f01ca015401e831910d60e943ec83870012151429391bb001e1c3c2cc817506822f6c05a8b7f00ae251c55b8a8b15362ac40e38c0880af149c6328b9513a2272c4e689c100ae270a5edc66b248d271e4a389c7008224522cccc7b00b2060461c8c5f01ca015401e831910d60e943ec83870012151429391bb001e1c3c0588c7d035e0ba481a899b187e2f6c2cc4c7d8746182430783fb224931ee02c8c3918be039402a803d063221ac1d28545073e25be0e688c791922fe23eccc5f00b2039402a803d18720c6443583a50a8a06041cf83a30c2a184c00486090bc62d9c1d18c5f00b2039402a803d18720c6443583a50a8a149c8dd82ef07361c3c3ec82e90da2099c4bd8c3f156e31ec1a08abb12de1ac44634c7b97aa491a63ac1d31e72313e1578eb0987f2e5408b892a972b074c88383fb16ad25ee2a281d3137227e451291071de609841fd8ce28fb300f461c924700aa06bc09186130c2a0e7c1d185e318be0164072803d18720c6443583a50a8a149c0c086570012003c5ea866f06822e5487a80390fb2313a44dcaaf023328a408c89728fb300f4177815b0fb2237461f811312f2226c4bd40578b761e1402b4c5f807a182461c864a98b3184c30487470d8d30e68dd8181007a015407280090c120c1c1868c39246a16e43b48747184e064427883c118a719ac3224c278026053430986ef0b5a309c627c8c91269309e6138c4383a604b465e8c3f9962258a2d6caaf0b5a28a261cc3070c2600f4377839b0a4b149402a4c2d8886309e50c8c21822e292246dc013029a184c377894b12a624d44a389390a121acc36c8f891f4e140c46d4c1d9c7a32f49be41818746016434f818096fb29545288a430f0a2df45224c158a12074c16c812d1c7a38144ca8e2498131e145be418183020e7c02a80e518121d741a04c098302015460485b90c12184c01e830d0d96016402a80e50bb60e94607c5450c89302601e92468cb72544496865b12a92ff601e8bdf8c12192a5e9c6130c1e173c2ed87328b3300f4177896f15762adc2cc86b1269923262d68c39128d229e00780090162276c4b189b9146228dc483808f0cb6197a435c6130bb606cc41cc6eb05d1060602c8181007a0e8c34f924689d715143254387807a49220c0c39b00aa004c183814d03020e1c2ec8bde870f00240e9839f0746093c007805500b20c340c08387016e0c1c01e839b01ca184c304860f09d6173c2ed8419246a115420a81b70d9609941dd869f059d13ae00481d3073e0e8c127800f00b2004c1868181070e02dc20d8307029a184c01e86ef03fe039430483a52376198422a878d07e6132c59286450d1a450427546939452286431dc2d90a1113ae0e984eb1d2e3a847548e0500f25092275c4eb0aca08d431d44eb93b64df411a8f80870f0e8c10e810a859f) (ReplayFast.packedGroup 6 0xe9425281cb0956121c2928613001218240e9870f05862d943568af704ca505405a950b0a5221ac91a86c50b261e243bf83030a761b4428c86f728422eb446183ad0fca4bdc219486b8c26266c3768dc32282361a37ac1d30dea0e841d182bd001201542ea80e50a7e0e9425286f5161e0e740df82910c1212ac30786770742184c435934b246a1d7435e91d9078a51e4290486b801e01542ea80e50a7e0e9437a8b0f073a06fc06e87e9028920a60498bab0cbd1e264aa88e112451cfe02a85d50c26183c9698e65236d1bd602a85d501ca14fc1d28b0f0c26003c30785e101ba4b4c73287330afe48322f0c37f04cd149602a85d501ca003c0a3927f06f64e342928b0f0a7e0e942568dfe8a4b01540a382e906f60b8c183850b8dce2f7a18cc9c317ae1e2216dc0e5001218245e1850b0eb90b3e5678f21056e39c20d3c1d30586252c4a98935127e25544a286b1078e2b3c79040958c1251da02cc039008e010c4dc8907052a40ea02bca4513f61a2c52c405580b20b6c02a8095059e015c1a085e10fc611ea02bc05700b20b6c18c405780b2039416d83a50a4a151430486130a96015c16781d3034e4c9c3658055036a06bc171873f1052309a292c09500b20b6c02a85250bef06bc241452580ae016402a8613115e06d417185f7059e015c0d38009012a015445780d300ca0b5c0da82db0c1219243bf8880834f016407282db074a15342a786f50c12153c0d342cf85b6015416781af00b20c662418094859f0b3c02c80e505b60e9402b86130c12074c292854d0a96151418c82c3057a1d2c362431980ae015445781b505c646ec30986090d960c62414c77f0ed1149602b8055059e22bc0da82e300b2184c29285f790521bc2292c86f001e0024167809500aa22bc06980b12376016407282db074a015c009860903a651cc44d8547207a14940c98329057a17dc29488f508be23ac005886b188625cc4f6808f123117de0048065001e02c443588da8a4b0024304805901ca0b6c1d2809500aa0b3c45780d31136151c81e805728e621bc032800f016246ec2c084570a52149446d88dd0bee23ae4b28115149123763198d1a915f025416d80590026003c23e858120c5226e02a889b246a015ca39876910de016407282db074a154416780952376002400781d30162019445782bd11b623d446e8e0511d6389246ec15311b923d6491892d011e23da46ecccf0c6e33ba46dc5251a42054c64748af81ca004c0048609001e0ca446d874f032613c460d83c091370b6ca57805490df0b3c02c80e505b60e942a786f58e7e1bd23a4c54f0c1202aa39fc0570c2640d43b882e30ddd1bd602c80e505b60e942a4854f09c6015c02a9473113622bc3b74525929624e4221c6f50a110f0e0e48442859f01542dc8095059e06bc02a838300ae0b8c02c82db0785110e0e388f6859f0b6c02c8482812b016416d805700aa0b3c0da81af05c602541e1c8290efd03c61ab8340812b0024304805901ca0b6c1d280950a96151c81e854f00aa0b3c0da86612376003c0e985b9246a1afc07883550e961d3c22a80b7137a002400780b710de074c0348acd1ae62d5c5fc40f18012182402c80e505b60e942a58547207a015c30782c5052203c457583c30d3219da1e1c0e50e0a1d72148c00f05220a1c06e409580aa0b3c0da8057035e0b8c33091bb00b2039416d83a50a4e002438783c3088614942dc88db058a03c491a87470e920254562897315922a7c4f6873f151d236e309860f0e964a02221c61300aa0b3c0da8057035e0b8c37782db0efe015416781b500ae18245e688810c8d0f0e3098055059e06d402b81af05c61bbc8dd805901ca0b6c1d285270e1e14943b483c3088622045df8dc31f0a2f2472a48818c26183c5ea82932649110e3b484428787015416781b500ae06bc17185250ed2016407282db074a149c38783c308872b145268ac9153e0bdc1b485c11f410f0e2928055059e06d402b8609001e183c221888107862b9433b43c3859e002402a85250b72015c0da8443110203c40e99053035e0b8c3b486130cc2016407282db074a182430783c3184e151446d818918a61cb246dc6130c12183c629872e9103184c3078b13058a1d3c397444380aa14942dc82cf036a015c0d782e30cc246ec02c80e505b60e94004870f012a115422d80f1171e40ec92440958c261bbc28487690a4e002400780b7110216b429480d1088627cc4bc80951529110e004800f016e14242d685270f0a0bdc22189e712be275c4f289f70b8207141b2868b0912165c82d444383a630dc46d8c3b0a9a110c49148db838a0cfc04a8a8714022a642e083650d1609cc497488194aa291452c896513ba290c39fc7850b82122490c45258c26015416781b500ae06bc17186ef0a491bd616c85ad9a420b446ac43f385a215e218cc6130dde236c61685ac859f016407282db074a015416792d3063204fc2fa431980aa0b3c96983830cc2016407282db074a149c02b801303a61c3c0a682e50da21b94134831907e64c143568b65057a46f4993869f065e3af41a7865700162b745928aeb010e164c37a88c311ba1cfc4fa8a15044229ba2c9cad711c225e21f9c31903a60b0c0098055059e4b4c0a6805707060b94372831900b20b6c309860903a60fcc362899b06ae0af21f9c38305ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c0e9853d0c261b141618341118d1cfe02a80f90a7a184c2a086090f121b142a181d30e7d20ee10e8b20904f10c446347d583a60d5441647bf9272071c5be4789867a2b4c4cd433d80aa03e429f86090a82191402c833d01ea03bc02a80f90a8617f429e81d30d3e002c39fc2c315a6231a19ec05900aa03e429f80090bfa150400787410532494c91a85b917aa3a6c05b40f980b201542ea80e5074a12b425780f901ee0cf2078d34b0c890246009800f058a2c4c078819280b31e2402a85d501ca01642a183a502820244304800f0c8a051425087e90a3e037439f478980aa01640a0924e81cf039c81187bf14fe2acc549886311411dfe48390231461046e371852280b3016408d80910012019402c874f8c124e7ca4b47438a261dfa37ac009001e2f5433580b480b3016404880550baa039430986090dea0d5c2dc874315a60704365875d239a1d3c1d285d5295e0e0c2fe8bdf0a261fa40df91c91f8d1d0e02c85b90dea0d5c04880550baa03940e887430eba1d3c01e8ca28e9f182434b86448e87015402c85d50dea07441ab809101ca1af40e68009001e1d0c22980b48e8718245ea86448deb0d0402cc0910012019402a85d501ca182400781d300b202cc058833f052619bc253824f074a0e7c2a082d70c950cfe3a1833e8d2300f459c4433851e1922218c6130c12074c36282c28687128425381ca867f0024032833d8c12074c3a0803d0fa90c9e25082f3874a150432542db8d7a231a148c609292d083e02a80e50c12183c3a3800b15ba19d429e920a80b3024400480650a4a01542ea80e503a60a4401e8541074a046c02c893911ee248c49a82f106760bcc115808f064e083c495863f043e0a244a883a112620d947fc88c70cb61af416d42f380b20244148811b03a624b41798251246a1d1c19f405981220a4408d80550a4a01641799235067a1bf419fc03d00120194304833f17aa2ce219fc00900ca074c4f189db10762d5a19ec0550a8200f40e9870d1d161d1c128895f022a27a2179c05503831754437411b80aa00f42ea81d30d7e0af491a8399269501662ea80e50a820e94243803d001201941e181c1143e28644b1890700b20bd40478bff02350706004806505e607044b4808f121907062ea80e50a820e941158529093a129c19c82fb078610cc19e8043011e0d0c2188c5b12da25dc16682d30dc607044be42f380120194179832700860cf608988fa864f074c1a182af18fd0bce08989688523024400480650a4a1c3c1488327067a025418682f3127e25a40898a1e85e71494048870f05220c9c19e800900ca025418682f312a625e40898a3285e71494048800900ca1c3c1488327067a0254177830d0c26185414b839f0bc625ac21983c30f0a14dc19f869111ee23d449a827d05e624ec0c4894f1f4a255c4cd87890d622552348c04311f6044c4834433927225940898a18867f10c41a185370f0a0f0c19f88f71246126408d443183a632d41198c808687074c65b823319050cfe16882d320f90cf600480650786074c4e889bb137e24ac480895d0f0a0c0c0218499023626d419e825082370cfc13e808f01da320408d8c82867b195c5ea866f13a627042ca834317c22272193c0910c124bd2148c741012301542ea80e500261824007860f0a7e0e9425584a501220a44193833d032610c433b891d028910c637a81af036210cc02a8141067a0a44048860f001e039458785d50a7e0e9425281cb0956184c30481d30e1e094429484310dee370c4cd877f0d8e1a4428c86c3253a13bc6e08a9a88631bd40d78268867b0a445694327812210cc02a86f50282184c30483270e461b1c0ba80e5118e12f40c843278522024421980550baa039429f83a5094a12ac29286130c12183c37692350e4e0c9c33b886b073a0e8495f86cb097a3112193c0e500aa175429f83a5246a0a4404886150c260d542f1828f02890a4602a800f01ca175429f83a5094a002405985b90012003c02a85d501ca14fc1d284a5016a0a44255860f0c1219cc32b808708661bd42438b0f0a4a1c3c3928723070605041e1860f001e072c0d7938714d222442b08327067a1004218456184f20a144824431864e0cf42c485b50ac210c2148c009001e01542ea80e50a7e0e9425280b501660d4c043809108661bd40a083c309562c3c29286130c12074c3878bc7049e09c414885b902ea05cc1a0877f064e0cf48778519284e29a41d685b50802162480085618ac2221443040918dea003c07280550baa14fc1d284a50012024405980b50e9e2f1c9a585b88e9f00f40d8824a812300f421980550dea183c00780e5161e175429f83a5094a072c255848707b21854309860903a61c3c413867315ee19dc7b1874f2276328c11585e301ba370c368851907de09c42dc8090904f10cc02a80e5161e175429f83a5094a12ac0e9825111020e8444d92350eba16e435e8529104e370c4578b79186d22be4f389f10d0227da413c1d304a2209a44dc881073a01542ea934a910301542ea886b10df0e0c9a5486b83a6094402a85d501ca14fc1d284a509562c3c00785e101ba370c37b85b90a511bde0e982511a2a1f9c4cb8d428867015430785d50c26074c219803d0d7e0af41cc834526961cba2c9c6311a8110ce37a81af036201540a0860f001e039458785d50a7e) (q (ReplayFast.packedGroup 6 0x19140e983550c920a3c127874722fa00f465182d70072195c2e883a5093a121c35f846101a2021c309860f0ece441413484930e6602e42a9877f1a960aac31b8e630d6e397a155c1d31d1a1adc73842a78d2201541a08bd50c1203940508b0f0c8a074c1aa8649051e093c3a3917d007a328c068824b06b60b5c01c86570ba20e9424e84870d7e1bcc0ff8735010e08ac02c87230cde1d0c3b3910504d202e43bf8d4b054e0a7415589671ff229aa3b3ca11120a28042b08b832192238a3a1c00f04ae098c06c872784c236da391c6130c1e1c8c195873287cf14c41f3472381ca01542e883a508c201642a98727070a095c24987230c6e3c6439fc07910551c8e76081db00f24894206469180aa0d045ea860901ca0284587864503a60d54324828f049e1d1c8be803d1946195c06885d1074a092c35f8461010e0164309860f0d2202e41b084770efe352c12b91050e66154c39181bd0e7e18dc78f473f85620a747f78f988e47074c74e8e790d6f0a747f7469180b209a419583848cdf0ac435b90fe81430d041aa8bd500b2039400781d301b609a4116866f1b8636946da8dc50d222f1c12790ef07460a3c9a982e51bde0b4c4848a53014226ea348c059001e036c134822d06822f543378dc31b8a074c6d280d1010e195c3a38ded05620b0c3bf466f86822f5402a80e50c12174c1d2866f096219143388bc7269519be00780e50c1e01541a08723166a174c1d2872500b2036c134822d06aa2f54068808707f21294348839b259a19ba348c0550ba60b5c9238ca326962bdc5e3466f87f20f640e983a3007a093c0a286571f6a22448118615920e31a44b38dc08bc748ec3b389ad0daa263a1a0c0d101ca002400781d301e20e941a084a7283602cc1a985258d2e093a1a0c0e501e20e9406880550c1214945e385e30682114c01e934b17c5178e06880f10a4a2f1c02a8009001e074c0598353049e0a3c2dc934b248d16e6309860f0e5a05fc39745258c12183c59586728683015429f834081f3127424140f180aa184c30785c918a1034607c80d103a60944338834101e2182458240f183a6094406886710cde015430986090c1e247414792e30e5e09341cc80f0892f1a443a0434180aa0394309860f094a2c7c62883a481f3074c12880d10cde03e402a40d183a603441498a7302fa01645d2433d8d2e0e92068c1d304a2016402a84f70c2a184c00980090c12003c307867315ee3d8c1aa87d50bc6036414780d10ba217242e98dc30e7a0f640c6910f12ea0f1407f822d911a267448880bb140903fe6f68dcf25a23792068c05501ca03441d280f98a8214fc3a040d1890e074c1288af70c26185430786090ce60d542f19053051e09c402c8f630faa08ac02a80e50e1e1f8c068873d161e370c07f83f901ca2c3c1ec800f01b2074c1f7814501f245f40e0888d144630cc0de41c1892e327207fcdc312fe24044e189b713aa27044e785c52476031411688f081f332ec74e8e891a62369407187b281a30164009800f0e4a20fa048c2510faa19ca02cc0590012039402a85d501a203fc07c84ad29e618240e0805901a2015404880ff001203942ea80f90bfa12b42bf851f0a3a05040ba84a90c120f04292861303a648d437686bf24da231a07fc09100b201542ea80e50012003c19e83a5095203fc0ba80b681ff016402a85d501ca0cf41d280ff01221494309857f0a3e14740d883410e460d54376803d05890d0602a833d0baa016407283a5095a12bc304923503830704322433d8122034429280550baa03943098009001e17f429e85410a8615fc0ba85b903620d0419e45b98a424b4c3764341812205d402a85430a7a074c00486090a7e40f41a0866101ca17f422a800b082b0b0c463434181a2016402a85d50946120a048c0d100b201542ea80e50c1202442518b0f074a150420a834121ee191220ac00901ca01542ea805901a2024425180f9074a183c0539363205d0d0600480e500aa175402c80d10122128c07c80fb06820e942a18b210a8214f430980130c12003c307819306962c4c23e830d082e4d7436584148683039402a85d500b2024425183a5246a0e0c3a18ff281f30e942a185b88123016402a85d501ca18240489235070603e41d284ad095e03c207cc0d1012248d41c180550026003c2ea83410e86418a048c0d101f201641c1805520fe175407280090e7e43dc14c8b21043a024239fc0f901a24b4c02c838300aa17540728609295e4d2c2898359074903e630780550baa0394309873301f21cfc1d247bf807a1d0239fc059095e12b4304873f16261e2601e86448e7f182425784ad052a192207cc05901a2183c309873306ea015483f85d501ca00242fe80f90b73041c0828295164103e62dc800901a2015430786130e660dd483f853d0a7e175430485fd167a003c20c80e501f20cf687a80b71642222c46340f980aa14fc2a085fd0c12497432240d180b20cf439f878901a2029c4cd40d180aa149402c80d301a203e419e873f0a8614fc91387890e4a1c8c2ea8b9b001218242fe8b3d0a8214f429386130e1e19143a78bd50d9606040d787bf10c2078c30486130d96183c0078419038e21bc4358a8a90df2fd40a9811719b233546698469144521ae54d8ab118122ada430c2d117ea289414e8a628f13015407c86090a82) (ReplayFast.packedGroup 6 0x2f2c5108bab0b09033e0e980ce882b0b9c0728055011e03e42e880a100b2074c43583a50a7a150c20a486b8c12183c0e984a309420d8429486770dee162c4eb8a11140219742b2886a8b17098c1308d0c864f182419380e5161e1cf2173c0f901ca01540478b0f01420164304800f0c1e21bc2c582e71136036445b80952076328c31f83a10b7219dc3ae48b780aa17440728b0f0c1200f432287e30942120244dc1d3051230a410f458b90de03e404780a100aa039430980090c12183c44d84a10cee086c45b858b04cd22de02a886f00120394047860f0c12028407c889b0946016400780d9116d236e12f8e68919b260c05d8902915f024c466489d93ae24140498a009137174458783a50a82150c03282950c8a1a7c888867a911b019c59084a3186121be02a808f0ba20394587860910de15043a6486f81ca015404787db961e2f7a2c5c3990eba47ca207c5d108f503e602a808f01ca2c3c02c801300121824007849d21ba03e422b840f212d03e62c58055011e1744072849d074a150c2a08b0f001218240538065292e0164007839b07464c0407c458b80aa023c2e880e5093a0e942a1853d03a6105207cc0550ba203e2047c0a100b20154072861300261824007860f011e09a444380db07320dcc1c091f310561ccc3ae8359074a15fc3d94359895e447a047c0a100b2003c0e980df06b2162c3ed89d7130e28144fd890503860d9c2e1848f04fa06ac3f890a50f4603a40478961111a21bc4fc833905e220cc6118c170562304a446c01302921cae119872a8fb7162c1ac800f00b2037c05082ab0e4a223419487db012e288c4c589db120e170c139848f2a061fc43d1823301d11f6e00780df05561c94009800902921f6c5228a1925fa0c343448063038226ea446c00f01be0aac39280130316178c440886f02921f6a440ca1d0442276a437c34f012d162e1ac8661001e016406f80a100aa004c2c5818b10561adc43780e5107e074c4fd89fd053a27e41a7939f057d21be2f181f7276d1c9e1308dce8bc727741108a3e8b17003c02c80df06b2004c194858b05de00f439385e3012e0c340a4886f0fb626ec522868903e236d23edc00f01be0c7446287db05a21a246da486f801e016406f801302921cac05089d7130e28144fd886f142624c42e18785046244a2395c1d31b32366c1558bbb1b151c9e007805901be0d640e993b90b1600f41ac800f00b2037c050872513ae261c50289fb10de284c62483390b861e14189912912611c9618e82b10e49178e007805901be02844fc8a23131628644ed8a330556070c1b385c304e61e14a8190a5046220ca2c5c359001e016406f80a125fa2c4c14a82990b16178c39282ab056228c45118a1925ca26e2155c1d305563692392c7271bd9178e4eb8987140a27ec4fc89b71422070c1b385c305e20ce460690a50355162e0e98d9b063a31244fc43598cc2003c02c80df0d6e016439181d306b20a742f1435980b21c8c116800f01be02841ac8987140a27f41b3872b10de1c942c582ef05e24bf43c4486f8142275c138827b04fe2c4c4db8a11043a43da395ca050cc211c423794c08e4b275c0e983390bc70b0c3c4458b80b2261c2e181c300aa0394387892f142e174c31087250e561b8c41f8a15141e284c4ff87830b16122c29b883c86b3016439186610142098c1b2886f06b226744c182730bc625fc0f68eeb08d63b7a2f1c0a100b2260c11680550e1e0a5458982ef007a0c4c18689ad124e1e243c281c70a760ce441990b5204e22642f189b30c421c94368925b135d0d6613180590e4608b400780df0142182406289e711022234589803d248e08741ac8108911b098c11681d3052a414c4e1878903da075c734488180b2004c30490f705322c4c01e821d0c96270c02e81ed029225140928e0e90df26440628a5e90d70b0c4fc483f8a7e12b41d2482b80aa184c30785c928111f6e00780df140a26744a2812511891f561a28349118d1ece2a085430dda30423c4c9f9144603144c54691a2821f62068c2d10fb5028602c805501ca004c00780d101420294348853f095a0e943b3c5c903191d0e16982d51c1d1c8e4c78a45018a27ea348c0d101421a4407e8009015218241e080a500aa0394309860f03a61c8c324864500b615041d285c90ba603c439986bf056a1d1c27a88c68e470344050869101fa029402a80e517aa03c41d2853d0a82150c41346b79b820c7450246918d221adc16b866f073629ea35bc0d101421a4413480f300aa039430486490c962f542a080f107491a46050869101a20284052805900aa0394304800f06c2037c2e883a50a82192c2a1853d1f6a231a348c60921ee125a337c6090f120b5a153c341054e16541ef82611b5516561308dac854f29fc3428a768143034402c80550c26004c0048609001e074c05085fd0be214f42a085430a7e2cf403282a704ae036432586450e9e07fc14782d70d3e1b2c1838149239a4764240822d118a165464e8da51b9e37b48408dd88b2b0d0413087d71de636ac7f38dac8683098464a42a780aa028429f85430bfa1504293800900ca18245ef828f05ae3ed4322839b17aa400c34f8a7b142a195c50089f9142616545d040a180b2003c0e98691054e028412b826301b20aae1308d9881430a9c02a834117aa182407280a1161e))) (q (ReplayFast.packedGroup 6 0xe942d885c90ba603c441580f9166a47a40ec80ff1b86378c6f5823513ce23944f240ff80aa174c04785c923d203e40788009001e1a7ca0d951b01fd076618d808f23d2003c02c825701be028407286130c12074c38784550d860eec0ec8dc322ba0e8c31e872f857a1b2a0eccdb503e20762361c0090c1240f4346c6bd0c951a16007805904ae197406f827f013e023c05086090be6083c34284a702051a160048609001e183c0e58685016a03f425684af07820a9c9e04685801218245a883428cbb027c02a80e50b27182458785d10e9909fe131808f01420154072800f0c1e09fc2e885c90ba62cd48f4855e84ff097c2c28263011e028402c80e5074a083c77b82351306233406284a313cd027e04780a100b20154072800f0c1e1c3c0ff809f04ae09fc2f985b10ba217242e9882b01be2cd48f4831b29b2370c0ec855f8b0a097c77b8eeb1dbe08d423589e683b30c741558de31bd636d460f8079046a097412c822713ee203c2af81d884ff0154072800f0c1e09fc2c08b348b0b098c0e988da84ff016404f825701ca0e941b0808f0142083c02a80090c12003c0e9827f161e128c24e80b507820d0c46682630fce08cc11b8eaa8687095c15585850b1608cc4f2895b084a10ac6e5427f84fe016404f825701ca0e941b0808f0142083c02a8009001e0d0c1ec883f094a08b405a82ab0b0a162c34289e718d2024c54345859bd6378c5e786f6868709fc02c809f04ae03941d28361011e028410785850b261ccc32e834304ae08b406284a91331164e02c80a1011e027c07283a5041e09fc2c282570b2608b413184a9150e197412f8ef68b270164050808f013e03941d2820f04fe161412b83610b2612a4543865d1b6609846f5459380b2027c12b80e5074a0d841558055011e0284107827f0b0a164c13c868d090e12c44888459010e03a43e188b314ee08d495e45938d1a0024304903d18964d545a4458584ae0d844c189e7018a1a149df826a8aeb0f7c786427f80b2027c12b80e5074a0d8404780a1041e01540048609001e09fc2ba85850c82128425783c1045a02d4155859313ca279c981826104d5164e3978a87115e24422c2c25706c203940048609001e26ac4f88a930b0a2c3c25183c1016a246c2c980930fcd161655280c5068515d612b8361231a129c2548aa513e208b41a1c72f055509fe04780a1041e03941d2809f00b20154009800f16520d0c253827e8687095c1b080e500121824007860f03962c3c25184a1078202d44d589f112362a4c05d80930b164c0a04fc08f014201540728013001e183c2c2809f16522cd42ba83a5041e1b0c1a18a108d8703941d2800f0c1e2cd44eb80090d86281487384a31402241405a865d01262e8a361c68d01ca0e94007860f08c2072c13fc4a526aa147204fc0590b0a261c05089d7011e015438786c30be616c42e885c90ba628148f48a1706de53645088dc304fe123404f46c3814216144eb808f00b203941d2820f06c21b0c25484af09461d765008a11140a1974399c7330eba3df42378f6a8ebb11c42358f928e67074c3978da28d870d844eb81d30d864634502822d0e5e36946d084691b3d1cbe39782351bad1cbe11a93e91bd51b0e48289d70012182400780b51402024c3f38b510b27024c5d585928b0b023c050805901ca184c0048609001e183c0e982690512226c133839907360e041b991f310561ccc3a383a5234a03dc06d915b28de439c32280b51d161afc0e685290b0a18dc8a08d468b0b074c61b85848d37276c496811713d11a1e0e181c7124d0ce619c856b0d5e28ca2dcc37316f512062638520881f1f942b243398d6a15aa18cc9d7067227e20e0c9dd03ae286207fc05900aa004c007876681f303c41a5882a819f12843a0408f80aa0394304808f22fa03e4183840f019e03c41d2853f0c95033e20780f907460e6c133808f06120c1c1cf8055259e033c8be80a100b213dc0728609001e183c3ae81c10632192c1ec8b0f107e037c0e5912521322f9c4ba8d3301fe1e243618a091342031454d40ff8d6e074c07f844b27c64d04567444b94461a2c4fc431984ce016402a8013001e0c6406f8107266a029c58f818c863303943ed41c181f20e7c072875d011e0c1c02a917d17b6016407c83a30736099c00780d9011e0c1c184800900c6103c02a92cf019e45f407286090e1e192c587853f045a0e942e483190896358c155872503821a1c51d444b993a18c464a440f81f2023c183805522fa05120a1c44b016903e602a808f259e033c8be80a101ca03e41ce83a1271a0b9428d81430a2614641d2840f0eba16e427788c6881f1824307869b08a619da07cc0f901ca183c309808f058a0dc4397875d0e6620ac1bc80cf00aa45f40508059001218240e990e5174a07342c0857f081e19dc82e84af107e0744325903b01de120435b86e90d862b3c54d85990566313a374c88113f1103e3048b1f18a503e602c8013001e03e41a58357031503e6309860f2501033e02a86130c1e074c8298305211a2cbc15f86e906a21cba047c08f0012028400780f9019e02d402a84a30fc6103a20ac0130292262c50c8a25126a04945fa42e781aa09a2067c0550142023c07c82e7082a4ae4294800901ca2c3c30483c10ba2183c0e982c32826231c2a183a5019e12842498a250cee) (q (ReplayFast.packedGroup 6 0x43824f9c43f010a044484b49e9852619324f2c60b098d274e29e91d6939b3e1c7be87371f05271e58783d69383007c84749bd89c23d3c4dcc4e1221126be8c0862122d126861f883a4933b001c0c1903c9333266427092b515d20f024cdc0552181266621d920288831944220843715be2cd24cbc05515c510462e485d10821264e04191749323111c1f8801d218d15c635583a50ae2145c264487b89a60acc43d483fa5a603a22b7c56f107d034619280d092f70adc7014979a2260b12407d1f7101d25de15794688137205440787b1113e026c78686628dc30aec16246dd810610f4956932d078a404c58184ee808b01e41198423008a19e20edc55d064a1b84192855d20f21b747fb4045902a203c3d888490fee026c1da804503b525b668e93c6903f14dc40f496b8e1a32fc2a0814c8e971a8c3a586c68bd340f42f483c092d30a3c76a49638036079a4afc4d10bf5257626793a52159255601780371a1d254635488290991253e0428111165124fe3ff882528ce1e72497c2b1275924ae35c866786ba135617b866687bb13541ee83b6924f20bc1d793c49247006484748ff9e5a18dc7ec48fb8f2a1e7442d884b238923d61b98f2691e30c4c02d900c8b87016c0a441ab8b8606aa475c0a92329239604080de91c714fc28f44bf8c3e12fa470c46f04c63fba46ed315031606542d08f0e91b711e41d248cd89be143c26041838c3a060a45bc7ab252122568d687fc910322540198880912b22546c6802919212256017802d112922be2a19226912b00946524881805a009c64a4875840e019a438c43f0fc521be8a98638839f134c94a418390e221bc0e781831e1121c60e78183021a389a07cc2d101f121be43782d1039e060c765486f90de073c0c18619289a3d1a437c1cf0c3e060c740486b8c96537c322472790d61c9c6d5486b84be098c769483f8ac60e92415c42123120ed426583d920b120a637e94550dde0df49b94807801a05323f8c54516651d1613e80930e891f8625e81708edb1a043b647db864a1cdc7e947a7803a421a2cfc5cd0b3d08a603c82288ea701c43a94337866e324a3d1c0211a5105e619b81788ecf186ca4e475d80ea38a2081c61d02051c9639282aa8d6f09bc35b439189420e423a6c5b518b91cce0868afe8673132c19c471d80f2499a346c111213d19e603989928ccb14bc5b541398c5604e232ec4cb17f518161d48cd68bcb47e41b745938bb249ea2acc4e51f2d15561bd902a891f186c86744738d564102231c10d16b9101e1b48ca6880701e411243d7804249c21c7c61b28c50e261a5922c86df1674873433b82221812173c389071d0a0637e86a10c361b141a8946284f71bbc2e986ec829704340a5420f80f23fc209cd16b08a209249c192eb0c82407c09c420784a20a3c8bb405f895a017ca5c413995e2008c82391e30f16190433c41378782460c9aa86fd0be653642f340f985aa3b5a074c6f10dda507c90685d5018315041d24049805621d428190250092068c0a9813681130abc6d2404980920234983404b8c663b5a024c02b10fa1e7443a884d0a0621cc3e387ab0306001c02583d707b218bc31b903d0782132c20d80c102a604749638049000e3bac9388d4280930a94044804903fe4b0473482af1d89030643e879d10ee216c0398077080e15542ac88730f8e21d48128153023a4b1c09c813706760d9c0d587e10331012e015887d0f3a140c43a90250f56060c230862f018201cc201807708c6119c31b8153027204dc1b381ab0fda1fc48528ffd0f4603e41ec929100960a0407440f982a621cc3e38007001a40f41e084cb023a4b1c21382f106763e7c0cc85e5106603e406d8db481f309c40a988730f8e21dc44a88750f5600e407084a916120124085898104f6081c606916b0cca399a060c62f005621f43ce850310ea40943d5802b02a604e409b85c3018203e423983e1091e012a07cc36710e21e9c0d540a38952116c22a80a320790286004808f85ce019202cc2f50606295202ac0550142016404785f1041e1504304853f0bfa027ea6d864480b301641b780b90cba03e404f84af04d208b2246ca87133202f448740f19306279c05e8902813f023c050809f15ba03e432e836f0172016407283a5105609fc38e822c813f03e432e836f0172027c047805900aa0394304800f0c1e129c56f83a5166a03c4415925d020643dc13f822c8207451c1fb868c81f319741b780b901f2027c050805900aa03943878103074a174c13489b7130e28145088dc3142e201c24692412475040e32e85f302050dbe04f805501ca164c1b746858c1235721b7c0f9011e028402c8055001e0dbc08185c90ba620ac8f4868501be1b0e1b988868d0b074c13489d71b86369411a8dea820703e404f808f014201640728609074a083c0818609001e1a148d286488d0b183c00781cb04d21d744eb436f81f2027c04780a100b203940048609001e183c1b783a5041e12bc1b584ab094e036c1e081cb04d203fa1b7c0f9011e028402c8055001e074c2f985b10b92174c8f491dd0d3e275c4c380df140a285c138829906de241424781ab0fe21e8c074808703b109fe1b993a283b3342c11982351a2503fe004800f016a26dc4eb8a011052241207cc00f00b2095c32e80df04fe027c04780a100aa039430782ab0d0a) (ReplayFast.packedGroup 6 0x103c4838bd9146e1f9450e8a3b13b61c4c3a2429186ce0a422c6c3670c1217440728833074a15042c694968fab311c49c4523915a148c66046b383360b122c6c5d110660d9c2c6839901ca0e942a1922703a60af407283a50a7a150c4b7458d81ca174441983a50a8600240348367043614f416287d501ca174441983a50a860024519801320ee14842be847a86cf174407280130012003c1cd839f007a218c1b3858d10660e942a183e99466489c90d43678fda00f41f4836712a624e4431893b0736174402a80e50c2618243bd883312ae0e9436a853d128e2f7c18689350d960a743598f3c86cf00f430483670c9520ce2e893fa8fdb00f41cd858d80aa184c9f84523915a31bc652436790c600f41cf839b008a095c2e8805501ca184c304830d0c8a070c94b83a50dda149c29e86cb0eb20d9c2c688ad0a46054c1308e208b1b03941cf80550c1200f430986cb0eb2218c1778a55147e286452c8a4914ae0cc435987130b224d32291c05516d6148c50c8a3b146e0b4416987131cb9148e14e8c2086cf2dac193c32700aa313419281531c290c9ea328e06808b0154309852313fe01141b383e9126216344fd83270fda0e6c01e830d10c6284c4fc89fd252e0a7450b86ed16a50c9e2e880e5064d1fb602a81d3043e0e741d08295065a24144fe8043189a33022c6c1d305d24e3437393b317bd14d6431837105c50d9e29189ff0172002401c858d146601a449889870a7206944fd853506e20c1c17141a586ce04940d28c068b1b174407280090a860e942518832808b18dc0224523808a18dc06a804511060fa40478387085f18bc665408f83a60a24047803d043d0fa65b68522808b0fa4441804507d203542178523198a226c1c343e9808a27fc1f4842f13f6148c4988e0b198a0494021898701a62412291c5d100aa184c2a18e77201a148c1cd941887d3011402a83e90b1a27f49ce8ebe87d3011402a800903a628cc9138931130e3afc7058ee51cc234f4092823323d501163f68039008a02e42e880550012220c4fe89ff0b1a24c45198539174a261c2a0853d142628241818af7142e4bc43f7889910a21bec26d83e890c70154431458d8172174402a80e50012150c1d28ba50942127425181b5031205cc5088067120a0cb450789610b1a0c4c58c832f1681220e00480d500ca20ce2ff80668fdb01142e880550c2610bc3f685fd0942128c2918883279a226c3768e77170e0e1c419488380aa184c4fe89ff13f624148f088331cee010c498486387360e7c19647ed81ca17441d2853d0a861504309860903a6220a217c05505d21b9ca6e842f06e20cb437cc39f05c5011618d804505d21b9ca6e842f8a6a4e3417486e70f0e015492c85d101ca0e94293853d0a1e10bc04782e90da227fc5098931120a0c0c24c804310a510be05c805501ca004c00780d501a6042c4ff8a17130e282483b818b010e029c978858314022ce43f683ff0922163c431842e8a6b0ba437387870da2015492c80b900260024519806900ca41dc45c84a31662284c4988a17130e14d418192f127ae1be23c3c5d101ca18242a183e7a9920e92022c31b0ba201540728613002601142a183a50a3e148c250849d0946273c4fd8a4114a6290c48493cd01ae1e1c3768a5920ee263c73b85c5097a00e41f38a48939f2b4c1688d50808b2b4c2e880e5001218240e989cf074a236c250849d09460f040328b8705a220cc7388f091e320e1c022866f20ba35325c3c00900ca18245d689fa939f2b4c2a0853d139e023c4fd49cf939e03540698931024a261a569c0551c320c9471f49cf8c26002430481d300ca220e3a7808f13f21b2c167483399a60b44654468186262e1a286c9cf13aa1a044e14161802623f40a681610a590d461a884308897112c51d41c3801e128456941358b760f1c09a88830a1906b62df81c3035a42941568832978f391477f4bbb80aa003c3be93d925a92ede009913105d12ed62a7864a9607003c58180de975b226c3244ba581ca003c06f83610ba20e925cdc2611f352d2e3098013001218245a54a638a8e1bfc5fa8a62972b184c38086ee95c730f41c6894a82ef05dc52d804312152a965718aa4971f184c009928e96bb074c816905105791a2e5ae868b16552e265728de2970749640a44b7f80aa0c9472b4301860228325bec0551bb237c46f28d951b6a0c946384b7b9b8608b464e4b799712291234dc69b04ae08840f18b6b94c6045c50e49938c1e264c18e439387260e925aecac9078e2a125a9c6d51d91023e00486090c96023c44d4b498c121914335886a9673280450483af13fd2cae5028a0d078e27fa58fca5f15561c4c5544b0981ca0024304903d078a14fc6af4b05859e2872581c379110d2be603b846b15f12bfe20d84cb081640248344afd83660e92273c62709ce3faa4f2c9e50f752bde1bb877c95e3044498887ba95d3008405b48db88ee236a572c26304c236ba571c2610fad2b4e25780dc95a3008403f8706959b17bc2f884ee95630acc3ed45638ac63d4c79b456f8fb63e1a208c4e10ade0e9420b8411001a1322552d2071bc92a7e57e814e9537093c9f58250952b043c57d430b8b460c2a545c01d20d92a1e92b875b06a2445a537cb5f04a70d341294a6b8992130c3528be69467034c0324a3182a633ba50ad1172546)))) (q (q (ReplayFast.packedGroup 6 0x297454c84990dbe0724467876f15220e942c188db0926280425d82d1132505f602183e1062603540be91a9157d05f6216804307c20c4c0be827da35229220bec119008a10b402183e106261b7c3b78168825f1b7c097411981aa184c022842d0de2010c1f083130a5a29345648a670da6246453e8499151e182400483c103a619742c783af04fa27b4147901d02fa046213ec78103920154049827d0666359469d8d670ec60b2a216c04301aa0114309840f85d2493c37543e9885a0ebc43243e197be493c02143938c122ed206ac043008a175c17a837d01aa153c2eb80550c2606b206ac0430bae035417a839b01ca00241d2920520190bd602a877c84b30c2417140d58bae010c022805501ca184c18980d51616153c12c82e3030d09662eb80550c260df40d6c6ef0eed03560218313011f17f40b44043808a010c04784a305ea03542eb837704b1035617a81d301aa010c0478295043e0394009800f035a172c2ec818d06920e4c91381cc872706b42ec85cb001e004c0c6808f094603547ad80a723e906b604784a301ca0e9424182f50a6a184c02286f10636010c06a81d3011e0a5410f81ad0012489c5198ae306621da471e8e131c0a348401b82fb80e208cc8e142f5808603540e9808f052a087c25181ad008a0154072801300121824007860f05e60e9417a839305d20bec16283e1146606540c585e5165a0d5c198867b013d0cc61c982e915c6002430481d30a8e1c1481e82c306610f861798295037e3d6c132840e8727184c9d442fb85ea023c25182f3008603540e98295043e0ba405082fa866310545fa8cbd155e292436f8abe85f70e140da848285eb039404784a305e60e94021804500aa09641be8b950eed096602a861305c6061c283877a811f010c06a804500aa184c004806520760e741d0938d065a0bcc9e1804301aa0024032903b073a01541d0832d05e64e3414b827105ae023c022877b02ee2d9412e417780120194009800f04b2148c1b381770012019429183c30662223c5428a7d14fe1a0c4684259878627ec5208939147e29644848a5309320bec1af83310d063fea021c0d5008a01543098009073600f41838863061a1bbc179877b0ed21efc53d825900ca0974021852319ba34241928a3e80870d9c17a8a411272010c48442f587860bd44a588f712a624ec13b839285eb184c37782f5008609dc53e8a8114b60e4e198906085eb24644b3812d1c49097600480651432287c49a89070086148a12cc0d504b2011401e830700aa0e6c43182f30c261bbc3bd8769061a0e8c0e9821d0212034c5718e251cba3814157825c84b300f406741ad8c120964a6482590c26011406a82f5060e1bbc18681ad002613242be84c5171e03940e9847d074a137c1c9852313450e4e431839f01ca004c004800f07d10bd612c8013008a184c264857d171e035400480952296019212cc1ad01aa011402a80e500121824007860f007a18fc1c9849d0946019481d82d7074219dc05a875b0b1a332431b8ce8835b01143098b8f01aa015401c808f035a00f431f839320760b5c24e84a3073a0e849c693c301ca015430786090cee1d6c004800f016a16340e68529173a35fa0d6c013008a184c264857d171e182496f864481ab06b406a866f008a096417a803d07260b8c1bc836085eb011430980d505d2015411c425981aa19bc304825884bb0c9450e41ad81aa14d433780130c1206b483b8259836a0b8c01e864a835b011433780d505d214d4179805501ca184c2c188db0e0208e206ac0450cde1a140698ae30d0e035425180b9001201a402a860903a6192c283825d0faa0e4c0238509184a239c16c82f50a5e30bc71e8e251cba381427e82cd064a08144df89b712fe0f8412c87c1035a155c2668fe2808f272c4a5804714f90e4e072861300262e3c1c9425d95c632a4652825d1849141e07286130de21c04585425d994a148c65989bb13f629344c7850705fe097489f86648d0b19bc0048069008a01543098609001e0e1c32586490d0a036457193cd0de232bc3168cb28d0b128402a80e50c26074c0da81b7252e1aca337c00900d21a141c380450c121cf4250866f0c961d145718ca90c6e32923a2c0e50c26074c2ec92d30d670e9437887050a460b0c4d1466f8e7a128429a866e8d37184c37892d315c51a1602a84a302120e741d0832d0cdf120c179c013001e172c2ec8194808b039430485d1008a0bcc34280458bfe01122c6c60f0c1219dc3f294c4857f01546c28d531a2635040688d1e808b011430480090ba201540728013001e074c15f83a50942127425180650cde191405a803d043e0e741d081bf065a4b9c0ca450b8d36078c504811713f1103e009800f03160e14359436793fe24c40218904857f17f402293d2852318dc16740458026002400781d3008a0ba49c686e70a6a1e1c1488307043e0b8c519922706cd0a46022850b05d101162e880e500120a4444682910b1a011412b85d100aa039430980130012003c15f81c30c7e0e943768543252e28cc91391e106cf0e649739076857f17440728609057e477c1d242bf85220d9c00485fd094605a403242918b1a0d9c02282570172182400485d100aa0394007860f03a60a442a086e3074a2e94250849d094606d439e821f05ae1bf41d08677016a0afc3ac832d1752) (q (ReplayFast.packedGroup 6 0x184c0098b0f093e06b458583a50dd606cc44482f2835b010c0728b0f0a9a052c0d8801324a2015430981ad060a08e4172427780aa0d1419641ad81ca2c3c009804324a21534231814b036209dc02a8613035a218ca0892dc84ef015430993cd20a21bac17241ad8c12151430986cb00860394587854d029606c40099251058e118c02a92970dd651cc1cf875901ab011406a817d867215ac3588ab681ab184c37586090d9605e403080d5050628320bccb6b1275035611080d51d8e097c6e340d580aa074c19290ed1d71018602a8f3d064a3eca022ca29143a28944fc88ef147628dc19c835f0b2205e2021c05501ca184c0218b0f008a0ba429a82f3183208e2022c0e500862c3c30980450de21bbc2eb8c18808b010c0728b0f00aa035402285f10a961ddc3b4404581aa0114021849f01ca2c3c02a800f16160e943b485cb0bb22e3c179803d177a0184282838d0fbe05ac02e80d9154901860728043093e2c2c58780d50ed218f41d282f30bb201542e58bbd171e0184022817d14a629644fd86831c92140471c417d85e6176402a85cb177a2e3c36f8a1703da142206ac0450086039458780d518321764455924f071903560308045008603540be8b7502620fec0d6417d81aa0184021849f01ca2c3c1d285d902fa2b8c0f98e1282fb0394021849f074a0bcc431816881ab0114021849f00aa039400780d504ee0e942e585d9171e0bcc0be8a51177a263c431805d13f60364484827d017612d46f4427787f6010a06ac061008a010c24f80e5161e015406a893902fa0e942a28b75149206b41c6931514b2096c51f827714a205d408a896484ef1c5c25a8fa884b701543098609031205cc3fd88c8835b074c7098e05040a32ca0bec0e500862c3c2ec812f95c622aa06ac043093e03942a6816b074a218c17940618086127c0728b0f025e26ec321817d0ed222ac06a83a50bb20bcc571886300c205aa06ac0e500862c3c09789bb0c8605f43b488ab14b2011452a85f10a9a035449c838d037e034c06b890913f609dc3208a530d06126c917417d893e015407285d7161603543bd412f808a010c24f80e5161e015409785d9262a0e940be88ab16ea04c61f98508825f01140728043161e0154009800f025e172c2eb82f3031a0d24196839d026222ac0bec7690dbe190c4ea413195c61a042f6412f808a010c24f80e5161e015460c83a50a9a0e3445587690db21dec4e880d583a60e6c1ce80d4808b010c0728b0f00aa184c0228ac90bae30640d640d587f6087a022c0e500862c3c52680550ebe011406a89cb025e1da460c863d0bb20bcc5618bbd141a07b43418e0f05aa3b12097c0e500862c3c06a89cb008a184c3af86f1149a127c02a800f025e04642a683a505e617644318bbd134a4014506891901b207b405d8db8825f2b0402a8013001e074c0c987fb17a228a41a3834b13da2b1c0eb87111d75035602280e500862c3c3af80d50c861da408c854d00c2525208ccac10c261d7c3788a4d00aa046453387171e823c1c1688e5c82332b042db86130ebe1bc4526836900aa05cc5718bbd134a384c0d48a0d04c22ec206ac49f00aa0394009800f03a6064c5e8818d10c60e842ec821f07f60e92022c0e500862c3c3af849f0b9630641d287690a9a15144a58aaf008a04544b940458c261d7c378817f02ea299c57189a506423892021c0090c12011402180d507c20c4c296842d023204bc48e817d078204c453e891915922a3c4f6849501260b2c0c4817f134a25cc605859705ce02e405d825a85970c4c2968919151e024c3c084950392003c307841715822eac2db88670da504c648e86130de20c4c29680130596296454c8a85124227dc248852b012604c42648442826306240bf89b312fa16fc0988c0524310b2e48e86130de20c4c29683330dbe0b2c0bf85290b5a351a165c6130026132416543338b7a1e0430480090782003c3078a411212290c4ee852b09220724049921912ca09f40bf8867082e2eaa0bec3e100860c4c0be42cb8a121b7c1f98818825f010c1f08313025e05f60b4842d00860f84189852d01aa011402a86130026149c2a782eb0a921da42f284e30ede29f448c8ac9158a2abc5148ac1093207243c085330b0e16dc911412f8232010c1f083130a5a0024007860f175e41740b9817f220a036420b902f02d10466216804307c20c4c29680d5008a015407286130012182400781d3025e04649f5905d1806081c0b491a9249e1b2c32b85270ed21d643b78ac7158a28a43b98ba0825f0bcc216804307c20c4c29680d5008a0154072861300260024304849d074a149c2a782eb0a921da42f2903d09c61dbc56086cb14fa24645648a67155e319424c88ce823303543098045085a1bc402183e1062614b400980090c120f0408c817d0996197426285090596163c1f6812f121a242424883af0dbe0da4633833287db142452c8a8505b20ebc78a82d11c6104be30986f10026132c26285090cba04bc51f8a5b06d20fb2097c1c90cba12542c787810b7a1e9447986130de2004c26584c50a120d8c1f68a41080e0c9409743ed8b7a1e0496b8851092a07242c783af07da1da419943ed9cee00e41f643338c622e5a165c0d50c26011421686f10026132c26285090cba0bcc02183e1062614b402a80e50c12183c53a8a43121e) (ReplayFast.packedGroup 6 0x97402886bd12ea0024304903d00860154050875b0cae074c35f803d02ee0a44033864905322f5433582c5050a0ad4a79951b05510ad612e85b10086021c5c982690d6e0ad434842db80861e24157805503a63a742c28e931d6a2e6475242b58012182481e804303a6112c15a8263142e27fc59c8a01141231245028781186a122443342b58012182481e81d3055e0aac59c8d9c850b0154009800f05090a46072854f074a09744ba8657007a010c02a8013001e074c02d863f0436039c16281b904d208b435b827d010e1dfc0448dc3050b0ddc46e427d81ca182430781d3049a4a1212ec043001e183c3fc4177a4aa032e02180e500aa02843ad80510d7a074c35f803d00260024304860f0196546c0d68705074a25d40bb80a7014a034c31f829900d20b1489281b9160605242908ae3128208740238c150fa90876021852316f232a20bbc0e500aa1d6c004860903a6019437a80e70c92413c81d82d7073a09c419682e50ef22dbc290817704b906b637e805081cf010c00781b701b5034e304860f014e029433b40cb83a61afc16d8050814301440728013001e0d5c1a5818b0326173c757405183a61afc02a80e50026003c3ac83570696062c0c985cf074a153c2a388c68087039402180a101a60144073821d04fa06b4069805101ce02840e980cb0d7e015407286090c1e128424e867705b61d520d6c0d300a2002407380cb043a0154072860917aa0d543ac81ad074a128c0328496835b028402180130a821bfc38440cb81ce087406980510142010c07280cb035a113413e41ad81ce087406980510142010c07281d304a206b413ec3a50a820cca0d6c0e70012003c24e859a819706b422680ca835b039c10e80d300a2028401e804301ca004c1d28541029603b60a6870128e5032e07380d300a2028401e804308c20154009800909421274251905d00ca14a42c68397171a35041c880cb2076052c0a4839d0dce52c2073c0e701d906866458ce1084633d2073c0d300a2002407280e70ba202842a083a5094601942508aca81db034c028800901ca039c2e880a10a820e942518065093a1284304800f039a125c05a40e781a60144050803d00860394009800f0c1e052c0a681b302ea51cc07393211d85039e06980510086118c13740d38142039458780d318310146050854f00860154072801300121824007860f00a217440a083a50942127425180e70166062c076844d0cee0d2c13e40ed801e010c02881410026039c0c6818b01ca02842a785d1074a127425182b5071214a4004800f01ca17441d2849d094602cc250829081cf0394050854f00a217441d284a3093a128402181410c26004c0048609001e183c0d0819501ce066c1a98357069e16343f086770d9a0ce42b2834481cf0394050854f00a217441d284a3093a00f4004800f03a6039c48f80b510ea05b2073c0a101ca153c02885d1074a127425086090c1e074c33b80e708660932073c60f0c120394050854f00a217441d284a1093a19dc11581ad0cae004c0218141001e06840ca85530946121c01e8461010e05b401c80e7121a245448d890f0a6203b41f482570e7d039e02a81c901ce4f34173828523cd0b9e5598ad514fe26ac54987810b8a219a073c0e701da26ac05d8a1083430394050854f00a217441d2804302820154007860f02fe2cd45de836104dd0146050854f01ca01441d280d385e6034c1a4821c80a3010c17380a10a9e00f402a80e50c26004c0048609001e074c250849d09460f0403381a100a21fac103905d2a1607342c6839906920ce41a285650d9a055427682e5099205d40a74345920e276c0498a20867301540e98d2f1aa62e341578a1c80a3068400482e70946019c304849d078212842438043007202842a7812300aa039430980130c1e074c32b844d0cee06b41ab91110d7e13143ac8969010e1d9c1ad81b116c6053c1be805101da2b0c56a8a7f1356284448d852b0f0216f405d85df0f8103b62b0869511661f0c43480ed121a2454450890e8343002417384a300ce12742508609001e183c0e980b30672113433b835503410ce60218009001e127425180b30942028402a80e50026074c128852905221d6c3aa839906961af40c58193050206bc09f859f205a1bdc5ce858b170a2f14508429183a6094414842e7a4aa0282148c58d174508760218013001e06cc2e5818c8197068c0d780cb1a2506b624e84a101420154304860f089a1af4a7640d38086015400981b305e6053c067c371065903363178ef6814303340d6800901a601a410e80cf008617c42fe85f7014108e619c817d1449028611c8043001206b4069806903a6028406780e50c26004c304800f029605245a7853d0a261444a5892dd0732062c60186cb039a02940c082910dd1034e11c82e7035a010c00990f701a605245ef8095860e025211cc0cf0be217f40d68043002600241a2854300ca0d7c11c809486bf06b45ef4345819e17c42fe8043019a0cce2318482819b033c0d680430c120332173c1ad0e810b2e5ad819484730c1c2fb8148819f010c30481ad01ca033c0d983e6819f06b4072823910c60bcc06783a4847306b4072860904720bcc1f34239835a039430482390ba20f9a141c39d07420cb213eca73073a0cb211cc04300aa184c009814f04724b720d6c04301ca))) (q (ReplayFast.packedGroup 6 0x29545248a4100ae122c02c8115075e259452183570fd619c4335875913ba294c3568273103d0be630986ed00261484263817503a6231c1a882bd061a2f7a14cc1a90c26014406286ed0196042c00984c50ed20a6417c411982322b2214cc0c5017a03940d985f5074906a606280bd01ca004c0d48299036645340a64299818a014405e81a90ed2184c37688ab018a014405e81a90ed2010c02a878b0c261bb4065810b01ca074c19983a5053215140d2823d26fa0ce47648e6d05623c0a19cc1d305a23cf415b8e7c8667184c00985cf09920be672282f780aa14247648f07064a299a14cc04301ca004c1d2854509be15240a681a5047a4df43d081d3053a0abca7c8a66847b38f477182d11e45069602181d314322de479182af1d2d031605e80cb00a2039430981a5060e03140d486eb05d206cc1d2854517bd06a62ea81d0834b184c17282e3028e1baa062c05501ca184c304839f060a1b2c3ac40bd8196042c028805501ca184c0098609001e062c1ab8759047a0e940d481d10d9602f418282e50a260b8a05ec60901ca015400780130216062c1ab87590c261b2c0d485430a7e149c35680430c1e1ecc4588299017a0bcc17b80c5154e1b5455540c5834a02e4062826904f90bde4d686d5136506961ae81ab27ae0692179ca6d0daa29c20d2c2f312a6069401c874e85e70bdc37d40bd81ca015400780130216062c1ab87590d5a010c522893914aa28fc52c898f0b82016405e8e9f23461fba05ec98f0086291405c80bd0e464f7c48442998026052430986ed01ca0154007810b03160d5c3ac868700861ab43f580eb0aa60bcc14c8a451272295451f8a59149229042e0878527320d8c24588c111961e94813858f0eda290c3358a5285e7015430986091c263b247838eed1dc60c9403c803505cf1c6c3cb429997820b4440c41a98d5a010c02a86130026002400786eb176e053c3b480d315c639747128e13064a29b449d8a67147e31dc52f93990b760b349eb81a8847b039402a800f0026032c085818b06ae1d643f580eb00a2184c30485f10b9215cc37581ad176e053c3b481850d9617ac88791a909da45ac02e80e720a2078a085c055047903ae02a8013001e06340ca83570659032e02880e5019603ac08583a505520a6215ac27d04020b5446241ad8c26052c37582e903590aa6009800f0b9a0ddc0ca4299873a0e6c1cc86130026003c14c8371032a17240a588388533010c3098013001e074c5b7827b035a17240ca88f5057a037c0f1827d063a0a4416982d51be6383c157844a8523010c00780df03a6286402b8723011109f650b8a130daa27ea138c2d5041b0abc50c41e384ba010c0e987d90896391459d8ec8835b184c13d8b6f15c61da4455410b81d6032c072805507321d643ad839d0736014402186130026003c0e985f10216151429e878b09be052c0d691f10b06065447a837106ee037c35b832315c61da470289951c7906b606580eb021614f40a580e507320e741cd80510086184c009800f039a062c47a837106ee037c1918ae30ed2041c1168d968217039402a83990eb20e6c02886130c12074c39740eb81ca01541cc875907360144309860903a606e41d280eb06f601441c181ad0ed2010c08580e500aa0e643ad837f03720e9430986ed03620dd40da80cb0eb20e740048609001e1544032878b09be041c3228b4923e22f542c180b714d2010c0f18ad9023230542848a4513f6290c2008b9a835b03940dc805507321d641cd80510c2618240e981d10e5d042e0728055073206e41d280510eb20e741cd810a82ef14fc5ef410b83a6087c309860917be03ae2a2872e8197039402a83990eb2014406581b901a60e92065c0e500aa0e643ac875b00a2004c00780cb01a60e94075810b03160654a8d8573214e13b2085c39b01d646a4072805507321d64069875b0026003c1b8814f0a2e1724276818d214e546a081cdc3278103ae072805507321d6430986090db5034e30986090a921b6a065c39d073603940e9821f01960e942a6839281970e6c2f8816c814306cc02a8013001e0a42028c0eb01ca032c2a583a500aa02843ad80510d7a004c0048609001e034c2e781b9065a0ff40c983c508a2546a069c0a101ca01543ad80cb0c8618f401e80430026003c081832d058a062ca8d88870496034c14d4103819606b4072854b074a097402886bd12ea18f4021839d050a040c0738269045a370c6da86350fb1040e07580e50196152c1d2863d00aa02843ad80430212042c06982a881d7032c01e81ad03a61afc02886bd0142039402a875b0c86152c1d2825d0c7a002408180eb00c608340bb839d04fa034c463417780aa004c007832d058a05dc0c5420d80aa004c00785cf03720cb4162819302ef03eca8d40eb807a00e432180e50a960e9412e89750cae010c02a805d01ce05dc2ea85db28e606cc0dc832d058a09a444882710d6e370c34787d9116622d433e86930f8620344b381c9093603ac4ac82f9041a0b4c61980bf13f505de073825d007a010c02a80e50c12183c0e9817708ae09f47b1839d0d6e08b419682e50ef222446e18f0d12ce241a0bbc0e704ba25d401e80550026003c043924f02ee0a4619682e5032a17240a741778cae010c0e9828504d2370c35b822d01121dfa065c0510dfa0394065854f074a) (q (ReplayFast.packedGroup 6 0x10c5118a2d0b6a183c00784190da2071c514812d269239042328e488233010c00486090a96150481e937d1e8902563568045007a03948be8095029651cc0d98ec2818b286452b86b51491016601e80e50026151c02c83a509de234c386409583a61ab41618045007a010c07286130026003c8be853505d20b8c372839906f60de40c5819501be073402c8179098a025435b831d22ce0c045fa8a08812b010c0e986ad05860acc4c58a29089624d40938b7e80b303942a383a50ae613ba022c05101ca182404a8045058e0dec02c853505c60e7c1838305023206dc1d280c509d608e2062c6090c261b1c27580e50c26004c463817902ea0734263817f02ee03120bfc009279503160a380c500aa05fc40083251a0d05fe7118f211e62336c28181531295051e02a81d31cf60c9475c411985d2184c075d27f01ab4b4c37540c580aa0a6202cc055012a01141bd81b30c26051ca8b80e5012a06cc1d28045028e06bc163805100aa182498a88fd28e609a4431830509d60352022c09500a2010c02a80e50c26004c304800f0c1e074c02281b3035e05341d2853d0a261b1498a82c304d208e4413817502e6106435b817900c209f41928f0504c23eba022c09501ca184c02281750b9e0e9402c818700b2039404a80450b9e0e940ba818900a2015498a80c51662231a062c6090c261b1c0218769184e15140d38115034a04b45338ac5158e02be51486b100c101660728095008a173c1d2852702ea0624028804300aa184c007860f03a60b0c21886ad164a137c2658b310646160c98a876905ee016405788e7274238c2057c2f700aa04c41688a67158e2b243898f4080b324e452a8a5714b228fc4b2805915e5011604a805100aa039430980130c12003c0e9804505861b1405783a50a8a2e449cf8b9e815f184c0dc85db04f609dc0624045812a014407286130026182436380450be2176c2ea827b09921da406284ef04b5011604a804506fe0144309805501ca004c0e983a502fe4c5407580af09921da408c88ab026215e4106903082ff015430986ed29061bba022c0510c260254072804502fe0e9405781878646231a057c5270c12184c363804300aa0394009931501d613243b48c270322069c0578059158a2b1c564897314522b0435890fc82ff184c2ed85d5036e09ec3b481e2808b02543098173008a176c13d80c4808b02540b980510c12184c363804301ca003c1d280450dda0c8c96980dd035204be0e98353014a20b2022c17300aa184c00981d3262a03ac2648769023202bc45585450af240c41578044815f010c30486130d8e069c60a81a4812b0144021805501ca184c0098609001e02540c68195177a218c1a480df173e0cb4363837706e21bb40a480af03c60e94075812e815f010c00780df04fa0c7414882b505a61e242c2826303790256028804300aa03943098609001e183c0e980af0b922cc408583a50d8a0b0c0c388c702fe025428985110b06072c99981a906f252c45ef41a983a60b0c285409583a618243098051015e2cc436282c30012039408585c9074a061c463804300aa003c30782e9271a2f7c28788b9012a160c06f80650396029c083418780a202bc59880e50b920e940c380130292182430986c503a60b0c11c804300aa003c30788c702fe05e40d4850f0b06072c99993d90a1506a60e982c300c206a431a8270830f074c30486130d8a0b0c11c80550dda061c0bc81ad05333c14138c3251d8d06b631a8060835301540e98f3f1cb609c475c418783a60b0c065c17f118d02be028861303a6052c05781ad03522b8c37781870ed2032c71e8d211c263894702831b00e200dc139c2af2309061e30986ef00aa004c00792b30b9a062c0c38399254906a63098013001e14d4174818b0dd606a495241ad80a202bc0a586130026182400781ad0a6a0ba49c6818b0dd6066c1be87f1058a0c1c32541ad80a202bc0a5804301ca184c009800f03a62b8c37782730316218c95981ad0ed20e9471e8e251c0a1514157941d26f909ce3098ae300a202bc0a580550c12074c0bf819b019617343f8818707360af4363817d15a62c120bec04303a6113c9be41158086074c60e40cb8c261bbc571814b0086014402a80e5035a1da41d28e3d1cba38942a28325163e296c1e38a66815f052c30980130c12074c36284c50586032c0578ae30dde04540be87691c9a32f49de8e5882fb05fc0e982c300860154009800f0c1e173446e8f570396459c06f80a7082a08b49f18be8815f074c30486130d8a0b0c00984c500860154072800f0c1e14d4174938d03161bac0cd85cd06fa160c16281cb015e029c06d9051045a1ba40be93e31b4d032e0a586130026003c065853505d2062c375825503530df437c40cb829601543098ae30dde045412a817f07320d4c06541158c261bbc0e982c30026003c0c58c2725661da2065c0cb251a1da2085c5c91e690416021810523a62392075c613002614f424040cb80aa074c72e8e251c0a3484192823313c103161748013001e06542ea8769066502f6009800f2595014602a805101961df42ed85cd01d50146065810b00a2039430980bd018a1bb40d482990baa2c241d2853f0a860be40d78269022a3914a5f411580aa09f418e8727022a0bcc16983251e02098c6dd4115808601540728a451272) (ReplayFast.packedGroup 6 0x5c463a80c480b3011c022864300b2010c02280470c7e03b42dc809501ca0ddc1ba837102c2370c0a58ae3074a1c14729405981da032c00481d3008a00f4023821f00ca041c021863f0c1e16e4028805501ca1824007832d04ee2c641a48675016e033c0c4841908aa028c02c8b250dfa176c8a081e2819f010c3098013001e052c0c6853526ea2b8c3788dc322823952065c0550505011e07680450086039400780cf074a151c07a80cb01be1c0402340cb81ea01541b98bbd04ee032a07ac05502e606243fd88c6808f004c02280e5019e0e942a080ed007a4b740a6854702ee002407a806900863994571821d070e011c3ea81090a120a2c6128b651829033e00480f500d2010c0768045007a182406792dd16de192407c827f21ee0e1c2918a45121227ec05f8341193903e60768045007a033c96e8b6f001203d4034804300aa03940db88e5177a03042b98ae3043a22ac023863b0fa9033e0768179008a00f4067800901ea01a40768095008603e413f90f7070e08b437e8c9e81f31cf407ac0ed012a011401e804300aa03942a583a501ea18f40bc80f90dfa033c134817d06920cb41ce83770212370c1168dec82fb011401e80ed25fa01644634179808606dc36188e481f30394022854b074a03b401e92dd16de03d41fe870d1696148431e825d00a2010c02a861300121824007860f03a60584196827701f240b41a483470d9a02c433a878f0d6e1de44538c611b86157c044416181da010c1bb837506e6370c0b085dc81eb002407a806281f301543098609001e0cb413b83a106920d1c36690d507762ba207ac0e5008a152c1d280ed00860fdc07c81b711ca03d45d940f9808a18f4072854b074a09740768095007a010c02a81d301f20cb41bb837506e20dcc6e18b6f0d6e0af414887430fb21bf408c805918ea10520b0c25d0d6e2dbc022804301ca184c2a980c10ae62df43788ae30e4634b43ec40f980a203940048609001e183c1d08349068e435433a93f681db011401e8051008603940098009001e183c0bc8419032a03b40b0817d074a06e40db85db019e0b8c0bf80690c7a03e20bfc04502f203b40be803d0026003c0ca80e5074a06dc0dc81930012190c10d8065058a066c083417d8026003c0ca81930012152c2a3806500d204bc38287e9035105860768013001e05e40ca804501ca00240d983a50a96150403280690e020582076c013001e05e40ca8043008a00f407280ed0c7e40ec16b8289052a03740be81b3074a151c38281a882fb010c307800f08321adc1ce8013032a4e3496981bf1b86033c3ec8743034d03b6009800f02f2065430780430832011401e805100aa039407683a5036606e40db85db0baa033c17180f90c7a43dc1c3852314b2294451f8b790e2e33c207cc04304d21adc6e187d90e86291449c8a5714b228fc4dd8a5313f6071c17f8279066d03b6009800f02f2064c04a804500a2184c2a084c901da00f40e995130012152c3048547207a010c2a0861303a61b3438082e919fe05fc1678b5716f205f41ef80f91e2505fe17480090c1240f40218a25126a1a4c9be8a3117e903b60098541001e065401e80ec82f30114072817902ea173c1d2854703a6231c38282c282f3039402280c1029605e402a8187074a1df40bf4187801e05e407280450182052c01e82e315c6004c0c580510c2618240e985f104ba17342b986f10e1a22ac0c395130d99069e2f189fa830f052c022803d05c6184c3788043110e003c06f86b715c61b0434981d305220b4c476417981ca0114060814b001e004c0c58043007a014430986090c1e0e641ce817901b62394097837907021bc457181870be209742b9870d1156069c2658255014e03bc33d869f0356196c3f28b47151e290c16c8326835701547288e4f1c86387c1148e46834f011401e80510c2618240e982bd0d99061e07280450182052c1d2817f8a96151c0bb833082f3039402280c10296025402a81790b9a0df41d28ae30a8e05dc3bb80090a9618242a3903d00aa1bfc5318e5b064a388a0bcc26902f103062e480c082f30e741cc800f0026062c04a8045007a014402186130c12183c0e9838502f208b4a938107014e0af433d87890d3e370c63a86cd1662052c37e82e882f3025402280e502f2371c35b85771d5d05e602280e502f215f42bb83a50a9615040a5833082f30e14021839d06b6154c022805100aa004c004800f02f236d46f88dd91bc60c9458f846718ee29c40d587f311e63ffc3688fe505d237940a584bd02ed05e6021804500a201540048dc30c7e18f40349335070e328464c8c9b08d22c7a096c04303a636941558da11b3e11a450240cf8232184c06741198026453a067c1b3037206dc171883e818b074c161805502e60d240678414812b1ab4022805100860154007860f03a60b0c02c88c7012a03140bb81191576289415982b71cbe39fc73a87370aca04b473793a11ce601e4834887d03f61e72096c0090c12183c81e83c5266618f433a4119808a1ab402c817700a2074c1618095018a136426d84d309ae25ec0228177007a0464096870c82ef03943098013098e15cc06084c4825b014451b8783126a0114072861302320e945b7812d0b921734378412d8da2010c511803d00aa004c007812d0baa328c0ca898b14762ef40929230825b))))) (q (q (q (ReplayFast.packedGroup 6 0x57c57e40518142010c0518095008a0154072861300260024304800f0c1e074c92786ef017a030496980af074a1dec17585490a9a034c028839906ee0a14271903d0d26062c0e582cf039a4ccc0538b79030208b41698200815f17c491b80ae818302f405186130142011492786ef012a03943b48051074a05a418781e280a3028c30980a1008a493c37780510a92153406984e3047204540d28f0305a23cf205ec0a30c260284022924f0dde0254028805500260024304905116ba05a48d483950d8e17c42a682391eae0e4c81e87690b720bdc0d288611e7902be02a8013001e0aa42e690748143028c02286130142103c02180a1012a09a4022830900c2028c02880e50c26004c304800f03a6057c09f83a50bba09742b986b7015e0e641ce837105c20af40c581cd017a370c225869f214e13b43668cbf159e08e42cc8a5f055e051a05ec045027e02bc184806103a60e6415e8043012a028413480a301ca057c1d2825d0d6e17742b982db01cd02be0218095014209a405180e500c201140af83a504ba1adc09f85dd0ae60c2402886130026182400781d305ca1bac067818b01be02bc5cf86cd017a1ba406280c081cf025413480e500c201140af83a504ba1adc16381d3011236d46ec8de3006e01e489140af81be003c0098045027e033c0c580a30c26028418482e50dd6010c04a826901ca01840af83a504ba1adc307805100aa18240e99333264e549c366822d05fa04b46e18673015d037e022813f0146184c050830905ca1bac02180e500c2057c1d285dd0ae6037a067c0a30c260284022830905ca1bac02180e500c2057c1d2813f0bba15cc02a80cb165e0cb41a380cf01bf1bf456640cf8146184c05086eb0086025413480e500c201140af83a504ba1adc09f85dd0ae6014430481d30d9a02f40608789018b0b6c5678263165503060728061008a057c1d2825d0086028404a8269014604b49f1937d0896376205ec043012a028413480e500c201140af83a504ba1adc09f860f00a2015430481d30c7a01746e18675045a3694057cdf11bda24bc6f540a1808a0c2403080e50026003c1be82e302be04fc1d285cd032a0634065860080c3028c022861300c2028473b86eb0dde0df412c40a180c2028c0228adb014205b2055c1d90686275a050c0450c12153c2a680aa80c3028c02280e5002601842a483a5017a17aa030c04501420184806816b0e910186304861300a201140508e770d8a0ba405181d30736218c1878313015e08e43b48d051d6e01845c08f028143028c009804501ca02842a683a5017b06cc54f40a1808a039430480bd073a0e841d180a1074a153c05540bd808a074c7e1925517bd028e022805101ca184c0098609001e074c2a183a50baa17240ca818d10c6032c1a486011806028c06286cd017a3f0c806851b12d6192a05ec0090146031405e80e5008a150c1d280670182146c2ff40c5812a010c05180e5008a150c1d285d30b92175402a8013001e06545de825d017a08b409686b7031a0d24065886303a6434c0e68517284245ac34f8dc301124ffa060c095008603940228543074a17242ea80550026003c0ca8bbd04ba02f411680c1025902f607280450a860e9412e80950b92175402a8013001e06545de80430c1e174c05186b710c606341a48c030196014430481d30212041c097852d0f46029c0b4867b0a36145c34f94211b860b6c0608da4814703940228543074a17242ea80550026003c0ca8bbd0196025402180a311be08b2051c0e5008a150c1d285c90baa004c007819510c605b404a80e5008a150c1d280bd0b92175402a8013001e06545de825d025a145c0518ead0183004c07280450a860e942ea800f0b920654431818d0692300c02185d300aa2ef404a80510c2618243668cbf27c608e42258dec817b011400980e50a860e942ea800f0b92065443190d28147004c07280450a860e942ea800f0b920654431851b21a50256022804300aa0394009800f012a150c1d285d50b9223945de8194812b01140728013012a15341d281b701ce017454f8166812b011402180e50026003c04a80a30a9e0e940db819511ca173405e8b63249d02f6021861316061bc2051c095008a010c07286130026003c05186ef0dd60c241be82e3090a06bc23f92290b9a062c0bd83a50336057c08240a38086003c05e80a3036a037a051c0bd06f20e0405140bd812a011405780a3061251cc5db40a38ed2028a057c0550026003c98a877b0b9a0652051c0512196028c04a80450c26182405e8a67158a02bc90886c5155e1abc03040af958a184c30486c7015d02f68658095008a0394009800f03a61dbc1d280bd036e039c455812f030a065447885730bda04c40e090308147010c5548ac71506295c0518ad6812b016404a40a3878e1b6411e409590c6011402180e5001e037c06e81b70a5a0e4c1d240598196010c1b985e1110d011e2958134808b014407280090c12183c0e98045007a025407680470c7e032c10f864300b2489c0bc8a73074a19d42a085470e0a1e34380846302ee4bf422f92dd0b1a15943498fac80b3074c022803d008e03b4065821f0012190c03280430c7e02540728013001e183c2dc80590a82030408383a5083217542e986b7031a370c1a480a70c020af484c8b6f05221d0c3ec81190dfa) (q (ReplayFast.packedGroup 6 0x1df408d86fd0732025c392937c80af010c12b8045063a01042f98055278208b4732805b00ae0c94780405b8086297c05f890a80af097c9e040518082015464e8ccb1a0603446574041801e010c30780450146129c0e584af2452014400484ab00ca18241e081d304d2010402b838700b61a5c34e8a9b01fd016e131834080af01040218045014612bc914800f0c1e129c0e584ab04d21adc02d80510012019414b903b060e0c34431805708960a745518a5e8083010c02280a3095e48a4007860f094e072c25582690d6e016c028800900ca18241e0805501ca184c0e980c520ba010431f829720760c1c1868697073e218c37b875b17520d14363930312ce038c62040418086011405184af245209a4007860f094e072c0288009095601941c38c9d19d633dc020846b1221031602280a3095e003c253800903a603149f58b10818b0114051829303a61492057c0411201028e02d80a30157010c3078045095212b430481d30c92191414a803d043e03dc07e82691b8602441ac809580aa0394055858d0eaa1bf48a0809481573bdc31b8f7c8123011425486090c1e074c04840a380b60144022848700860154007860f078648a41348dc301560cfc25283f903961adc05193c1045a01040d889111202241449088f7123632e413a85c106da0bfc4548ffb204e0cbc3b5832d063e242a020c043008228144db8d6319d611ac67b4041808602fc4a289c30082097c66540a3808648a4022805104d2016c6e180ab067e003c30784a503961adc1fc83d90c2600240e982d70182222c14782070c860e7c43183070cae093444886ed0c2a021c5e39389014609f416980bf148902ae021922904d2016c6e18051015602bc1348055001218240e980c500ca191464e8ccb19b2340c01e825f064a087c06589fc818b01141fc8ceb0c6e332a060c04500120e6c1ce90652075016e02285f300aa1df41c1805a815f074c05581ff008648a413480551b8602bc6f88da51b8a0c9406088131a2903066e280551be2074c6d280450012003c0a1940b1bd502be021922904d2370c0e980ab007201440228009001e02bc0608453007a087c1d080c5028610e42af40c5815e161402a80e50c12183c0e980c50cea1afc3ac86bd12dd031613486f70466038c48140c180861824007860f039619dc2af40af84d2011400486090c1e0d9c48284a501c6417433b86f68157010c914826900a201142f980550012182430781d301560e1c05084a520ba19dc0ec822d03621df46e187e70466038c2c28904815701440228d81008648a413480ab0362016c5bd40ab84d201142f9804300aa074c3be8dc3193a332c65d8cd91a060c9412f89fd189209dc4fc40a1925a240c02089b480b7014402a80131706052a028c043001e0144022805b0952036c2fe84a7024617cc0e98269045a0284593843704a207644f3898313ae2f944f840a1808a016c25480510086003c06d8269045a129c057810280b7014405080ab008a0fe402d40af80a201142f9805501ca004c00787770efa2bdc1708195029e14642c1405b80860114258805b0e7902ae00780430c1e072c02280090c12074c255836b095e0f0406d869704d2081c116905d0155028602880450bfa17cc021805501ca004c007860f015e028425381cb018214642c180ce8183003c021860f008a129c0e580c5095e12ac2fe90a9001e010c06d805504d2236411693c1001e010c30781cb04d21adc30480090782015c05e8a05167209ac1698dd0817b010c5c480bd0682030439340c5808a17cc02a80e5241e01142fe8013001e033a050c051008a004c00780d3018a10d422480a1212d0316062826900a2010c02280d3095208b42fe84a5015e17cc009800f03a6037c0ca80a1164e110412881d913ae278c48189f1054e02f42ba872681bf18240e980cb1f861922069c051008a17f40218013001e183c0e580a1019f0654431816c814303141348045015e01442f9804300aa03942c1851911b2370c050822d278102860228609095a1d0401e80a0818b0144022804308fe48a4443805901e60e6497440c188d20f7c53b40bd8b2a3762057c01300a201142fe8a9e814314b43244051808a010c02a81af027e06c40a08051015e1a7405e931504d2370c05091411dfe37bc7c2825f165502861348bc70ed2190c050919a817b01142f980550c264f0a057c141036204fc02285f300aa184c9e181b1035e099402881d31f86010c0a0813f008a015498a80a1015e36e46da8dbb1b5a1d846e18aab09561a2a057c1af027e050402881d31f8606c41328055262a028405780a28143028405780bd04be285c63189fa817b074c68085691d6502be0218045001e183c6e1805704c612ac2538a17140a283459581cb08de1b7c7b840a180860114007860f0142370c02b84ab094e072c35b82d31bba098459540a183a632746f78da51b8a081416989ba80a305040d8813f035e184c0ae80510de2018413282c522820282051c05503a63b146da8edf1cd23c0403a8031055e0c948c240a180860114004800f012a370c25584af094e4fac84c86970142098c3188b2b1dc502860e98251001e010c30781cb1bba0d0c595409580aa3bfc7d88def27923cea030c0450202002410d93fc80a301142f982f4808b03940098045014601840508051029e) (ReplayFast.packedGroup 6 0x4cc0ec82330c620224100c4d12109076603a81d883c71344157908483b300bc12f87b6838f071c8f7900683a7046c759403d81de00f20e6c22b21e62e4a0e5c2610ea5004e35584350b4610f42bd81cb001a004a0e5c57b23ca4a2c4e981c98ba64c320e3c6311b89069e25993e31bce069c0ee41c38c62373a0e0c25f1c9506fe1588176837300a464c41b78c623d220d5cf7f046a06aa0d6c021087e48749b1861d161a0f020d4cf1d046a06a20d5d0af1bb506a68578dbe834f1ffc67d40cf8466033c0ef41a5821e15c20d0c01d002d06263538102830f157431c418590be527a0c0c84b114a20aa0bfc6a7021105f6192871a82f3451c57f909882ef00a4492417584661ee20b9cfdf22bd025e1fb809682e3132c932416b80f221e4834416785a220020b0c4cf12d9002600489c0829700245454147801242da0a2c00922c9050e0049014828300246d8413f80122c0209ec009027904d6004919282630024236412f8012406a096c0091c6d046e00490d6823300247db411580124402084c0092031041e00490c4820b00248364103801244da080c009201503fe004909081f300243fa40f78012430a07ac009216503ce0048816802f002400b40f18012185a076c1f503f64882073cfbd03e6448a072c0292265037e11a825f1c963fa48a440dd8a32043c03084c881a700c457c40cf9fd250d2065c0091309031633185b508e9030601794b4817b108c8b840af80f223ea055c32500ea4eaa051c3bf10e5028600494a8812f0074034815f0bd1025600483a70d421bf486186030bce0e6c183830d04f61bb40aa871f0ef9024611a90ae80af1bf402b945480d7438c8a39211043242641fb8b072512437c18584a900d5018600483ab12a2430c394945480b70f7c1db4059840a0b4491040578dde0df48cc82e280ab00241d494cc80a30024491404587ea2682021c00911f101069cb8064807b15242a2806480271aac22f845b09ca13743298b372619003e38083fb0c89002601e8045001e129400484a900ca01042fe9396801f014400780430c1e072c009803d00ae0104022860907f2426425880fd01ee02441ac82bf04d2275c5d58a0080a3003c021860f0396004c01e805700820114004860903a612ac257836b0d2e025c1e082070386280405a89d717560afa009c057008a074c0438051002612bc34b809704a22272028c03d008a0184021800f0952014406e85e101b50146134803d008a0fe400484a900ca114c2538061010e015c02085fd0be6010c02a81d3142201441ad8399049a275c0c289f9063201646e1805b0e4208b4395405980ae24140e48561007a00e402285f3090e010c7868ffb045a0bc42aa89fa80a3010c02284a70952015c4828a11007a00e402085f300aa06fc3be822d1b863c32009c051010e00f402b80450c12183c0e9801314023d8c02c80f704d10166043931b03a609440218055001e14a43f58a9700b2036c0b9817514ba2a4438a8ba680b34c6c02b8a01008201142f9804303a64f9c24681d880a3021c02b8041008a17cc02180550c12003c30781d30836072c028809104a219cc7b1835501ba1adc126839d01964e340df877d13fa27ec1168dc316fe0b446da40518836004c00780430c1e072c043803d0072011402a86090cee0144258852907e21fac5b489f513ce240c4f880590172036c5b0817302ea1ef44f089ef110a1d3202cc05713ae003c021860f0836072c02080450be6256c9f380f080a3183c304841b0cee004c0078043039600f402b8045001212b407b83c116d209a44eb4013810e00f402080450be601540728013001e074c32b82510b1a1d6c3f5834b073214a40c580f7037d00f602285f30086015407280090c12003c3078095014600f432494ff095a12940e5805104d201649ec80db036a17845df83a120ba19dc3ad858d175206840508b691afe197c2864051801e010c30780450c12028c01e8649094a072c2568145012a015c02085fd0be601544db80dd1ac61adc0288dc300b61ddc08d8721045a1a6c648403d81460254022889b015612b401e40ab80ae284402080450be6010c02a800f0182241406e81bf0efa261c1168dc31ec2285a051c09500ae0114021800f0c1e12ac25784a7012e072c50280dd06ce1adc0288631237d025e02284af0086003c1348a7b036a036a02dc0410086003c4d48dc280af015c022800f04ae010c06e85f31776070c055405784ae010402285f30086015418e8057012a025c02880a30b0a02f425680af045a08147328f01064a016a05ec095008201142f98043017a00f411680c1037d00f60228609095e0a54322803d207502f602286090c9212bc1c340af808201142f98043001e183c25684a5045a072c0df80c1015d028e9e0809780ae02540218257008a01042f9805504c6231404b8dc325a61ddc3be839b073a0df481d8ae30dc6051204bc26300ae010c02280090c12003c30784ab094e072c1e080bc812b010402285fd201a39dc5c5405780860114004800f0c1e074c04a84af094e0dac34b81cb2132081c82e805704c60d0a04ac04507f201042fe85f300aa182430786490c8a025c25488f1015603f43bb811b0e42024434d8359118a098c04a40978c1201141fc86450086095c02085fd0be60154004806500ae370c13185950eee))) (q (ReplayFast.packedGroup 6 0x90e31186dc81bb1aa406e423b8b522a1a11cc57d13e508c62be8af0844710ec2b142058d5223320efc64f1c5d074e25185928003075400041cd8c3e50aa09bc61b026d072e03a8ee6837f04442b395068353044408041a780fa04442f7819d0ace418a01ec007007906262658cfc82ef15fc02991d8828b0eac05040c181020682000c637000100f601e94448003000408683db039a01e441b93ce80874bb493a93528003010c8ec84cb0afe0eac0608081028a06848f28177031218dc000824d00f20b3c09d9295037e38ea0c4c001049a18dc03c91d909960b3c66992951c3105de0798052828b18dc1ed80010182010c0a2807923b2132c8dd81770312069c1578e27252a337a0d3c1230472337c1578f5c8313476426582af02ea03b40c44177a3b2132c2bf83ab0232014c0bb8d5b1c4e00cc4bb4177855e05d468d8033031105d61198423210905160a28d7d0c6e0abc8dd817500b233920bac635209505168ec857f075612cc08c8053028a18dc6b48e3300e20abc019823a828b386c6a78071046650cc794414180e60942029c1410b4e0512021c0430182014c000863702ea01e40d382af02ed069e04081a1027505d60d381750c6204046ba41a781020684672419989ee2bea021c053039a18dc03c80c1010206841d38cd302ee1ee431a82cf046a3c8c0218f1c82eb01c40ba405380a6069c0d480010332072ca3e4199833233ca0d4cf2f034f014c0d381d30c6e06a466f81cb855e072a0e9c1a710fd072e03c8176835300040d441a78c6e014c0d3826500f2134466980290f7205dc899917104560b3c8da8f1c834f014c000870f03a633946368c6b040a134412d9390819f01c406740538c6e014a084c5a309d9014e02981091e36066615780ed012104260298199034e09f41328079055e446c06080810f321e747ac87fd102a208c42f912d05420c6c6ad80ef1c4e04240d7822b269d069e78480c1010213440d380331a9a04fc0778e19035e3ba406c8461043a106c12b91b31f923c7411582430e7e154c133832b0909069e268807901821e643ce91710ffa212c20d83b707b2069c6a6419980e609dc067c7990ffa09e2029c0c1000218dc38780cf1e320abc7b48f4300a6072c0cc827d1e31014e2688c6d1c663c6463582d100a644820e5c4d1010206bc0e5823103bd072e1118c6d1e3231ac1508053104506662688fb922e208ac20d8fc91ad1033e03880cf1e160abc12c40cf80e2066479282af019e3e3a0ccc1cb033200cc13e8e1a833306bc12f86310331097e119808103be1344118c7fd0f9a3f84090819709f606320e5d469039606661578f28831301e43ce87971f7245c442587cb0462107c20e83b7023e048429c8199258a062212cc0cf1ea1095639686210e6109463ce885f084645cca4f423b9f7208ec128423d856203b20e6c637000242aa0e1c2b1109d070630d83f7003a04da0d3c1cd1f91030631b93bb0c6e03041ed800104be01d401783c923de1e6440188150c6a07040d384031fae08f412c8631074e070c35380cb1ef9070e71e8d6f022a33ba0d3c61d074e3dc412a8f6a818318dc06081c3000203040d3827f050600cc0148dd5193236441d5811504ee2552141c00107b603040d3809180f2024213fc00107b603040d3826584ca09f60fd81f50f3509e63a981f1267909de0fc81f5101e19e2132c4d1055e024420287fd104648aa12ec42103c5096e02987fc81830004060824c84b301d40bb410989663d347a386a7043e04247a582c309e23c5a12ac64f025d09467b489971ed5093631886371ed9014e4248fe1261212dc1dc83b70b661624295849100a503061ed825f00ea00bc06090af2412200c073823d83ae0a740fe42399c4e14647a6422d8c6218dc7a442298aa63fc210fd31f22f22b720e3c3a7038d08768fd8fc1077106861d381a0841b4c7c31091e8840f18d45e042018c9e1a8c3a391f283b31c7411a932883a700046be41ab8a8e1baa0d4c6311ea1069e3188de281f3193c07c41858f3a06120c4c92507d5024615780e680271aac2bd8653001a001c0c192690832004c21d84c1161e40f2000c5810cc21f8c0488001026718dc9ee40898112476a06fc089217d02460888b1a8113060c09640018c6e024404487e3087e16041d480df015a3a0473880011bf1037e04480910fc610fc7408091011201fc32986350c6236940e994a50c3613fc74a40918c6e02243f1843f012206dc1d487e30b0202b46a88001279d02b607f80ad0281024604487e3087e473404880df10fe070c85783c9046a38b206fc7e3087e106c8e6807f0ca60ea404680511336037c10281a700ea529431887b909fe08d47d540df910212cc5aa80df000224fc5fa8cfa81bf325c66d80750e75024604483a9022a1f8c21f841b239a02446e48cdf01be3d1a048c6530752266c0488205035206ac2678c56812332640488ce8811318dc5f880890ca6062472240898c6e3d7c04485810fc6020c0998f49046601c4a198e27021a06bc84b41338fc6106c1198133059e0802099c6530752266a044c63701121f8c21e8133186e42bc68741338fc610f404283a9186e04cc0e3807123de3644a198dd8838f04340d0413380e247bc3dc8c98811302245b991ef0385022604281c70cc21f8c2c084610836023484b81a303b2) (q (ReplayFast.packedGroup 6 0xc6c21a81f701310bc631886370821026e126863708b6090c1b582f107da01e431b8631046e0314857809b247a07e40fb91230566103c67642f18c6e18d478e8f23018a112c669424388b618dc31883ed018a094c67540c580f218dc01491a110be229403c80030f5a109411b824305e2442c0628fc488b718dc7af436b884a0daa20ec2b309b61f6a208cf1f0783105c7c343038ca60ea47fa42ad803e104214cc4210531096690688e3167908960249316806f00dc8e84191878206441e24187810a0ab2023c01f29aa134403c81d50aba061c8ac8ae102d642f41c3863510ee21cc20e8631005e00cc0fc84bf10221f1c420822524f208ac02381eb054a257408f830304b1028e26980a3262d09e6011862b04f20d3c95292a70789115e0388d6888a7189416282410421113e1b9844c8357539c0d584f4889b0b1411f8210889707bc871844314dd02f631880bc84a72c1c10c81ef21c60fdc8a38a6f04a61b044f44439960e10e2221c219008607ba220c21903de438c1fb9099228e23ac94341ed9392292c0f68a0a8873006c10c81ef07ee4a6c8758066886f2c1c0e04435874e18c4209443382122b7205ec0bd1ed9109e8c290b923850726403819280271aac12d8013039211ca1f2c4e1167d0f8e086813c815b11bc05643b380f24332151c6a10f32208c8c282a3054a0b1c1c783230ecd0016002923d084a215412b927d231d0b3617086ec85931a8c32787c4855b194421e8b1484c3008c5a6422f800a001c59441e588462b8208bc57b05e50426575810881271e64411832524123f541308f84809f1e64411832520663a3c15091c324120b1c152822b04c207ac0f28e39000e1464932814d06264cda026c02900e21e7443e930909a212dc2d980030f8e109c425879911ae208c1929033009a155c15091c30e320b3416483e307ca0ab4117883c809b01c4192918500e21e6441195010f560c948199209238607b4027804d022e024c1d942b5856a12a4914442d8ca210b2218c07f087250120a1c0850afa0b2c84d8142850b0eac142442d9c8a0eac3549142870b11ac2378f48864f0e140ca818b0eea0c9a214c7970f2a0c94214441f8eb219d220cc55d07a1105e03c8325052a0c9403c949103ee482220ac653261a174c4d744139bb203fc71c4411847e079a207c2a521c5101e32392750c95025e04b83ea880b09044bc43fd806e00cc60041b9805e06e2067c631019e35b21fac2b107210fce6eb81191ad50fc632a810287db18dc39c43eb84320fdc3d343e990ba3f847e2920120d106e601b81b8812f18ac10c809687cf18d431b8f8c87c318d47c6419f873e067a04fc5fd013d0f4603984f284cb008c13243c78d4220a21b3c10d06cd0bd62fe82f4878701ec74c438980ea0e22029c10d00a50efe15f8e928447138411143bb9f964d9a1c3d1a1070d05e62ae817887631574437428f91a6418a12fc46b00ee00c43ce892725050726270857b051e072412f4397822204f21cac02b07be20bc3ab83d110ad0e2e157895e81c71bf435286c505020e2a063c3d120e502662a9802500061eb43c987b501c602b40638401034602640cb818e8727065c0c64391864a346219dc43f0afa0cec0888231137a271c987438d89b63f4a1c4c0791a210e1e43e8638852f01d414b43758042188c5b3436d80422d321b5c4231e8d0da621e87e281e30eac352861b01e10d9e0d7818a86c70c947e843618cd245ba0cfc56d1626067a0e7c079039d0d7e0ff83488553060c00382a11fc6208c265885d05510d6e192835086b30c9416d432fa87e0cba1abc59d01650d4e013815324710d461578d18868701c41a1434b855e419a1a4c0ef003250f21a2c0ef0032018a113c071044d0d0e11991c685170a2c835409f8c36027a1a0c1950c02063219fc85b1f890ce601294aa85e7043c179433789a6514a199c01d16990cc626592c6815b0094056432f8b96160a193c5a10b050c7e15f8df6856b0ad423f431d8afa4d7217ec3ab021e0bf218cc11107560464180c51924ca06bc54a42ff88922d4211cc1110afa22c43dd93210906426c2e8823914d50956a4186ec815b01bc4d8405387560bf40568052841b193c3559163098e083412a85a528250bf6041801682ef0eac0bb405381060eac2be81af212e014c4f240ad875615f4056907085f3234c59340ad815a0674118908b0a22236a17bc3a90fc6160405642f589520dbc91442f38a324a620b9c173262d0bc621286c884b710f431186510d5649a4922825b000a17cc12f42e580e22f7204fc705013d0b6e03882372385090e038824285b304442be91e485af154c99642d389a64aa215fc62f285d070630e801d07ee42640e0886b0e0217a215bc6fd23c1090e7f6923c801b001c00682430e0d0ad68e9922885571a3446d84128553462c20542a789a200fa14cc02f0e75089e1198226852f00b41d894b70006217c40a87ad017d0a560fd81f91041067e0cf819284ff0abc13f42118422258a149c1b503290a46a848278851f004c945428ba75e3152142c6a901e10a0e19294aa84ff0acc735427983d254440f540bf90aa109491e80bf231d09de4118815064a089c150822b15d902ae01280aa84cb18ac50a425f89ba266212dc4dd0821096629b8852839b1a840e6425180e623a2030c0612531) (ReplayFast.packedGroup 6 0x1e44a78ed8834f013c3178ef71da6332c03d940b07be0abc78090550bf5013e0278edd1d96382c76d8cc5055e44b42688894809f18bc7788e0f1da65124665400f801e013c00c861d038248fc98582ff13721aa40d283f0809f003c0d3804f276d069e14a81c0809f04c4027807b00ea50b2027c62f0395003e0ea800f009e4edc0d381cb9dbe3b74131912d1fd2392a0d3c01907c6041c3178ef11dd6097c769404f83aa003c9db813103961aa4088804f028618bc76e8ecb015e3b620a1cef71dd602bc769404f80fe0064027857d034e04444a78205051e234c0a183a503360e741278430839704c415b82ab1dbe3b740e58e0a856f383477881cb1ddd0aae3178f671da504c6018802d1c1501ee11a8ef6801f01ec077800f026244740b7c13101de01ec0b782ab035e48a47e48b93234a5102098c0ef00f600640988fbf01b2176423d85fd093e0102098c29902610aae144813082df0a1c098c0ef00f6099c1cc837f049e036ca218fc8801f0ea408a80190262060c077807b05563efc06c847908ee05bc04d83c3234e003a155c0190262060c077807b0532099c1cc839b036a093c1a480db1f9210c4a6c8479001f003c593429987460a241a4429580320412149cec50c5e3afa145c4cb099e090a126c077005a0eea121cee100163b9211cc2111dbe18cc77f42179a7a01bc6d642118c5e532a0f0c63100023e0c1458f8683030c6c1b340f787e633a2071c07900ea374a05ec07908ad027e11180830afa131c26e82aa812b0004049c047063d017e8f294eb0c4e13940718047012a23541f78751021500163cc879d0f2a205442f87af0009011e722805f075a011c0498181073a02f403f8605003e0ea407b84430086194c0e681e1042244543f588d50b4e0e5c2768545013d084602f80bd008e024c00f860503020ea407b8653073a073409682110c6e18c404980bd07523ddc0468134842301fc2be81110525017e7228047012602f4302801f075218a407b80430ca607340f0822d03f601fc21f83d700be02d20fdcfeb09ce0bfc27488db1d4e2c920fac01f030e18a411f93ed0899071e0df857d038e081446d908a838f15f4088820505f1024e05e81c70752011c0fa86350c6e01540508d6f1f1a01c41928295012507d60fa81c683f347a41bb931e83ef006c0c38629042d07d605e804700aa081a0e3c0bd0752011ca5183db0c6e18c47be8d6d1f0e08dc038832523d607ec8e141b78656114a096c6a1165e0ada05ec0bd0499010e314804303cd02f602380bd03020bc4314812d0272193c3a3800b049219ec2d18831284218dca63877128a904b602381f7025a18dc02380bd03020bc40db8e4500f2011c35186fd0ee21bb417080370f321e744518631109620ac7be412d8c6e01e417880bd1c8a011c0c0839d003e18a417f869f025a1a8c37e81370ee24d4c1ec86ed03fe0b8401b86310f2633ac45b8e388303007c8cc8629047e0ab40f582130dc104ee11f821104cd04b60f7821921c6451c1fb91a7038d042603c912a818b07d41ed40bd849a18dc09680470c520bc4062813b0016132c0848add059218c4123919901423d246b68405084601c405e8201030104ee09680c50c6e011c22d836b045a04ec0fbc4431c8906060fc8a02827701cc318863503ee06047ba40c585e2265c31b86311c8a0fb46b680c5089604ea0c0cce71ef646840c0421784824fb4229412d849a04b41d380470c6e0fb41ed80a103eb18c41e041c78d8219320c3c215232d04b612686570485025e10c90e307ee025c18885e681cb006c1f14099822215f434684c2809b0acc04684db07724adc42585530f9e20948d740478c6e18c402380990c0a18941d480e507b639140998f831ada046c1598071030e3e1c88d822d27920134209801b19d50396023842d0133187c04c863707b618c40238e451efa3ddc7c1811b09a60acc2b7409987b6011c04c861f025a18dc3188f871f06273419282b30719026631b8631008e026419d8f488133011c30f812d07b618dc3188d6d1e923e1c7be8071046e47ac01181fb0851013e03f81110afa0f8c0828239034e182ca0b4047849a071c0fa8099009e011c00f861f01ca08640f790e327064a6c1608311080d039630f801f01ca4bac9c182490c9e2d7c10b912505820d3c81b4047808e013e03c86370c620f6c02788311bb20fb411682991f05013e03c8637009e103c0f7822b05da0c948578dde809f187c03c86370c6206e4129804f1f0d071e0fa80990c6e18c403e8387038e11021c3c62b1bb2007c857822b27ea07aa129c41707cd07d6126825301320e1c03c807b0c6e18c400f81f525d64e0c124830d05820d3c04d80b7083608b409981f783ee33aa023c6370c6208b409980471f0507d607281f5003e0864871929b270a0d12072c63700f218c47a481331efa03946754387803e0412129c24d01320f6c1d386370c62007c7c182b301fe01e488d8e3883eb181c0c18134813701ec98c4099849a01e404d82f10c6218dc78f80990c4a18c431b8d6d04a608b4211883109e2193c10c8e451f0604bc26d873b03ea272204cc83100f2116c04c86370c6208b4211838723821cea1c3cf7919da07de0148932813301e422d86370c6218d431283a70046032c4368ceb0d563e240148f7b0566109c1c3911b2246)))) (q (q (ReplayFast.packedGroup 6 0x3ae1d48ec11d7e11ac7628263140d035e1be80b9029e057c87c40b987060df40a440b18756005430880110682053c37890bb02d214240d340a780220ea41bf81d301ae17649c385af08f9019e1d480eb04de010406b83a7075605bc61580ef287e019c18f80150022006405c80b12106066c23d82bd0be2172c276819506be2c4c14a8289014d02e61d480eb04de0e9c1d5804102de195c06b8c2b01de02e403380150022021c1258373032a172c197847b052a080425084f1122e408c55a4041875209bc0778011003203642ec847b0bfa127c88e804081d7019c1d480db01d64eda06dc01101de3efc06d837f04ce48a414c40eb84d202d406882f9140e035606a825f01d3098c76f40d595ca3baa068c0d106263b62068c47108d63baa05ac269075209bc9db83a71d9a1c9c1c28a06814f289c4e481d713d5019e03380a7055603bc1d5801107524474914832f06be1212059c3ab002a004406d814f0ba21472033c0670166081c04a825281670ea4a40406780ce0e641cd82bd016a09a405940b5814e019c1708095045602d418f83a901aa0f6a05ac6110c0e1bf40aa93930cda0742033c067012a029c00a861101a202d41a682c505be05743818255029902d6068822b07b6019c18f80a7075202d4162835502aa035613e863701c60b3c7dc40b585be057405a40d181a202ca05ac7030d9d02ce1ed831f075209f431b80b301c624f2059c3db075218dc0f981f101c627640eb912280cf086c07d801900ce0fe41d080950032034407d8067014e018c0af80b5065a0e9c1d1824b002a00441d480d5016611542ce819281ab08ac18f80a7033a0f6c00a83a50366146c8cf814e816b0e9c00883a9053602d405884ab0b561a6422a40d1812a0e9c30380110c1a0ea400c826d074203ec1438289051a019c05a80b10b5612949a9841f08a9029e3088019014e0e6c06880e9012a1c0c06a8127060a0c2418380eb00c603f40b186eb03c23c442fc83ab074e3c44599819d091e2fd44b88a27022625220f0c095002a00441654163814e0064068812706120c1c034806301fa1c0c1828095073e14fc31b81ec824f1c0c1d586110dde09eca0f905702c620ea06ac63701a903ae30880ea81ab006405380d10e0603a404a839f0c2207841828309060e018c03480fd07f607b406a801901d20784184830700c603f403483050e060e7c1d583a703da1d9c1678a2b131a049c49b41ed87564964a0f810b07560e9ca1087670eb20b3c51c8a2f147a28d43888f8a83c31c0c1d58611107e0e8c1cd83ab0c221bbc13d941f0a3e150c29e8b2116460c341678a1b131a049449b40e987561844074836b0dde09ec28f88e3115d03a618a83170689034631a881907560ba429080a70c6e3c8c74b82d10002293c0688367055e286a053c0a7055618d440c8033075218dc7918f8d1ee20b44a4840d187562064a3f85031f1a03446ee40a7863e07f41d586110022000405380ef1f7e03640da82e3252e03a2053c001075600541d386110c0e004430683a9003207b4171913d06fa0e641b8837b033a06542c182bd0be617c42e484ed02d21bac1b680a72a4e080c31f86fd03c1080e1d583a709da0004303860d00d21bf431e81e18eb219dc1c38203046a18dc0f0822c83db00041d580150c22004400c883f03da0ddc16280fb05960044193819d06ad0c9e1d5861107520c9a1bbc3ab002a184400883a90336062c0c68347016e1674193c5831e22172437841ed8756184441f800103fa00541d38607002218341d4801907320c9c1bb86ed0de21504906941f2676063492784ed06da029ca93838b00d207b437e863d17ea19dc1ed820305a208d44ef438b857a00041d583a70c0e183431f86fd0cee1d641c3820317ea08d41ed82d113bd0e1e5138a8d157a2ad432c883486db0104321943c83fb09a41d5801500220ea407781fd06be0db40da80db065e41da1b6c29904cd0d7e1b98765065907f600082bf04ae0ea47388e8d1bf201e416880330f32200c1af81fc86d70c24183834486cf0c3c186834481370d3c04d434980220de41bd80d88633207476c431388de3b7a185d3511dbd0be61d583a904de1f5c503402d805a00cc9db42f18a0a0bc217bc1f903ed0bc616a87d2830b01cc0c242b7882e0f6a0f7d0e303de0a94115810884470eac08a4117821e1aac2bd81172516088c20a422f8a3246ea0d6c0790ead004e30e8653045e06b400942ab80020c7a14ac4cb00163bca012c02b004908362bf820c83d30c3c18981e8851f043466841d18d421bf41c7815526aa09ec37783f903a109764c8801d167e0c2c863424f806a04c46d642058d56072c5e184c683971aac263916317ce07420d3ca4f129a04944d340f582220db203dc07904ee15741f44025804a36b2027c03124e5003e007804f00f600841d380f480f701ec76f8edd046a072c6d681a706323b6a0d3cedf046a072c6d68ecb034e097476c41cb848a050a0d3c2f728163b920a1c0751c2d01ee03d86a9021e0bcc217802b0afa18bc0a1407b885e033411a862f1de23b4c1ef838a809f003c027807b1dba382c6628235055e502c0138fb9034e3b9203dc04f0c5e3bdc707807b006a0abca058fb91e0201e44388eea834f01e44388ed8809f003c02781a71dba382c662823528160abc0138fb91dca) (q (ReplayFast.packedGroup 6 0xb406a8ecb0966075435682b1099e0b0c2788a27022b3b7c0bf821081ab0e9c0bf80da815b02b476580d508361f8c18c80f51a7a01f400f938304924bac18691ab016d02b61b48023063201e41d380b11d7e0acc26980ad01fe382c94a8114815b3b7c09c8d3d06324edc0568115960e3312089c31b04ca08ac176410f87523b943f1865308363fd406a40f5884600ea06ac0b100760c6404280f48077134401d80b10772211442d80d5276e020407ac04d1d7d03569b38ede80773afc01d93b709a20ffc068821c807700ec35680d5003e02341ff84d1202e49dc27b855300f208748b8846101ea04d470581af2196118c2428b1d061e1c2a06ace61005a035a01dcd3d0076398411981e2807734f4039808107fe02341d684b3021e331401d8e0b01ea449c0c28ee30aa60354151403b9a7a043c662803b1dba1ab40d784d1011a106480b8199048500ee039808109a2023487d913307a2211442580270aa61ebc3e78e0b007606bc1c9410f80e61ab404083ff09a2023400d810f002e061c76e90fb22660f4480b884501ea154c27b885b2176432c20481af090a2c74230870a81eb0c64040812309a202341d68027198a019469e842301ea398400d80171d7e0134058810f030e11645469017235204ac4a1410f816202340328d3d084602045708ee5048607dc1cc81b506564a940c540f58846134480b83b90256212c3e780fb023d032e12d811680d7017c05881230d560ffc03c8ea30ffa3b1415991d90196132c77b9295225a332c035831e81df01ac66540a58d56043c1f281a480bf044c02f82d91bf6017c077841b05b22bd4272811101ea0ccc8f283b30aa6102c42c885b0f5a0454932851115be111c17a831f023234e466093b7014a31ca08cc05f040d045608a879480bf13948a3805f02270444130405f835203bc16c8af500be1a9431384e5064a044c087851123ca0dbc2a982b507120b9c0dc8245276d044e16c805f064a046401b831f04e618dc5ac4037806e044a08cc0bd023239847478df8823304641a88c8682330abc1398d19004e346a077caf509ca189c1de8559037e03ba08ac03719f23afa089c035228903f60528fb880bf017c07e810ba9ae3b9207ec4e523b103ee1578ebe81df0fbc085405f812a18dc272914707c2189c27288d500be0a14140800706c103ae8e78ef081d318bc77840db9c8a08e206cc3472935030e150892b053d00fe41187cd023e054440d87f7109207741db803f03fe0f648bf8cc4805b01e4157802d1c16055c0618d19054234f44118041020233141538eca818701e40168e0b055e02c418d83251dca090c98f84cb0aa64e6c25c887710e621f4408885b0f8e209410f9489023e42c41158151058e100c14780c3276d00b615780b1005a0c6c1928ee504864c7c2658553273612e4439887d0f8e2094094402d855e346413982ed1a7a009c016822b198a01947e4808d08a23b2a06bcedd1cc24504157912d1dc607643fe885d1dbe003c34488551a79035618d8193032a065c0d18ae7053a0d4a04cc099046102ee3178d428167065c99991ff023902c60588efc815b098c05640b18c5e3b82054c94f01520cec6a240a9814e3be478280a900e208dc13891c281533b84018802b006a4edc6668e11003a0bf2053c651087a1eea052c2351771026e89a8fd106ba1b5c26a404180820452047c4db0562512c42588470f9e209444b92c7023e019e150829f0d720564333406580820462031c5212071017600c80170083006401c8607074e0eac03381d5008e01041cd82ef042a07a49508187253e0d14031822b014a13c4779830506224e1c9db89711416292c4a489c9157201d40e2836504ea1e1429d8209101620243ee879102b60cd401691c28083019c02383ab0752017404d85210a1201049db826f07520344550404180ca0054008804106fe0dcc06d808f0b960652047c05d0756019c023809b0a12148485d80ef00ca0d24527804106fe269c092894d01b60ea4047847a808301047df409b80ca004404d80ef014e06d406c40a7813603bc032834900ce18441d4838101b61bc410c943f161e2e4a04dc26900ce011c04d93b7075209bc1d480d1140d026e1d48067008e4edc05a80d101aa0be2032c60700ce011c1d583a703ea08fc2268113013640b42788ef31416299411089ea80bb181c033805d04320ab202ec1b1014e0eac00a80d70162019403380470756029c05993b70c0e00541d386110752006405d814f0b8605243d981e700ba147405485ef09da02d40688a7915120ebc54e40bb87524edc1cc812302f60dc406880eb140e267c5568a6101d218cc19040b180ca03f405380b3073a019c02383a9205e4b6c23e85cb0bae02c2032c067008e029c05993b7002a0ea4032814f06f209bc1d480ba80cb029c00c80fb02be14fc03240fba5b6019c02383ab276e005400883a90a3a17240ca80fb0177034450389130176267a059c01501de06ec1a4814f0166150c0a4409b80ce181c00c823f089a026c0f540a7824e036c02083a9024e036ca1f80ef00ce005400c80a702760d240a78b0f04322e4a09dc6070276019a093c3a904de181c0338269008e4edc0688a070da2048c0ea803904320ab44e282e104ea082c52382dd1009044e0338607003208fc22e844c81f7181c033902d089d) (ReplayFast.packedGroup 6 0x1a401c80b1019202b41128069007202c407c808d01d6032425980ad02a6134c19b87cd0f8e22ec43982d320d23b7400683188073001c046806901d6032425980ad0246043401c810f233202d4088815300ae0ba428480631dc5015e0568153019212cc091808d000e46640c18057017e13dc12c941f241a2c5c2ea82c705c652841b887d1031e1ea43e380b31301044606484b3015a0234086810f000e03e403481830a06012496491fd09960c641e2800d0476235406d410f80960c7a086c04b063e001c0468069015a048c8cc83eb020f10bc66240f980d2042a025c06901d603e40258ee528163b72025c069020e0c64025810f1a9201c4086410f80d2041c18c804b015a00d407c80eb064a0beca058d408097023403480c9009602b2083c0c901d601e408681db020d0436056803501d60abc07c806926de3bea07cc08d00d20324259800d063203e431786331e02041e05680c90a0601e4046806901d612cc2ae832502f247f483c82a900920b1c1588ccd017e333a07cc069019212cc046800d063201e407580ad1dca010419281791a7a0d0c662408d81920234983806901920234765406980d20324046822c80d3011c18f80eb015a18dc16890b1055e01a2045c08b27a903d607582af063d03ae1ed829281d305fc22140e1a51210e2064c111287204cc76d40578d4202b4091800700ad01a641187cd0c6201643cd81ff00d233aa05fc0ad0246060c00386a10dfa09ec12c86ee80d3001c1fb9147031201a205ad33702da15344ce40ad821a01ba04fc0ed2309025615d874a80ef18dc18c406fa17618dc9e7404b83063fac2658503096e18bc024923f1995011603c826308de050c1269431019100b630c865100590046772801100e6108c76e804b0812102c2308553046e011445188a50f621e7c8c780bf013a0b9491e80e11b5a065c18d8257168646e2022c23700e6108c20480450cc5012e42c80db084621041dc84cb25560f6444f8edd20b2136c05840458cfe3b7a020c04b1dca01bc0208edb088a0c640228375099600841d380ff1c16009c0b5406f9dbe188c31680371dc5012e1d38114808b2b446d680d11b5a2b4418c807706ea132c0228ee101f2456477240459b5a2b4418c807700220ec47724041a14e331201fc03f1cc2181476e80751b5a253c19d8ee51d960104058841d1d7d010676f81c70ab500fe2be894f26ba3b9476e940b1d7d00de02f80b102221aa401b8b3f24ca008400e80231c1634f46628e61004e4d0a01bc1110d52132c26e81a91a7a00dc662803f1c16010410b8073013e3b62020c05f01624a541598ebe807f14643998217007d00de088814b006e36b201fc2f30afa0c642a98519198a1ccc0128dad01a23fc201bd14f09ba138426586a9008a485412e868d1dba010401b803f1a79010602f80b105e63afc2bf8ab11dc900fe037831902621e7442f80d110a900de02283a508924852016c28501b5002e04a802d0016193c30c83a9025e036a016c02d012a5342016c095002300b475f400b86320044025802d006e002c2659471015a00dc98f831b028a00b4020807923861e54115885b15ba106c075403780f2035401680ad016a193c07491d9237600fc08b941304fe0c6c2d3918502220eac0188107027e4edc8388036808300d466380411c1902d6058807902c102b601680d50aa615fc14a80e907aa01e49cd404b863200b406a80790096154c2bf829501e9012e18c80d500f200b4327804b263e045c8ec82951d9e509489c811880970c6406a801100f200b418d804b1c1200d408c80d50632004418d804b1c1201e4016800b09960514a128ece8097035403c802d0082330c015879d0232470c904885f0456095c56e841b0d922bbc230847f276d004601680d5002218945ac810f009602b408c803500562fbc7048cc3090a006c18d80b5042a472a08cc0d501620acc016864f0f3a1e5c8c2912310fa1f2c18d82c7022e476414a8ecf28a6048425b8151032e13dc08c94251c11046608681c8822f13c45e186ab0222072c39840ad80164c7c17b831b198600ac8e1822b03be2b7425390448097043c06a804b00222d64312802d1062045c0b080b10d461d1c05681f9048e090415c90a112d20b2484e411796b20c6414a8117016202b498f82f704560c6c66391c2822f108c12883d30439043e06a804b16b20c642a9857f052a0f4406a857f052a154c01680f59d9e4e6c25c887710b60f4c20640b5865206da025c0bb0059004601680bb0632035401680f5002202c4983831900e6058431789971de1004630c810f022e002c265874700e600b406a8ecf284a3824025817f02aa00441529509016a060468c404b81aa012c016411781aa193c08882850419043e00584cb08460ee41e888450aa6204498f831b044d03d615f802c815b10cc005402d81aa3b2c0168e61022e3b6c07a8d3d0c0a092418c80ad15ba106c01d40f5822e00b47308edb01aa3b2c38780f5021e0c6207ac0d51d9603d476d4117805a20c4730403fa3b246ec29e81110c4a035403e801f04924bac0a292a316be13d40cf82c0805b0354765864f005a3b6c3558111129e47642bf8319099601e407d81751a7a00fc0a280b1040a2ddc7e8402d81aa3b2c387802d063247343f18d3d083608cc14583a9210a0ac405080b0805b))) (q (q (ReplayFast.packedGroup 6 0x1603780050022005c0498033019e021c2be935d055e018c16883ab00b2436411a80f6802f18dc008c005005a005c0378011000a006405d8071064a00d48e18237019900664a7810a802f005c0288004802f00140048011057e005c0028011001e0cec002400f8c664c1c06d808f012e003a00bc00501be042c0048cb528160c746644011800a01bc008807f002e009c02e8cc4802f001400880df02160c9401f801704e6398200bc0050022037c085803f003e187c2144011800a01bc69e80111a7a005c19280191cc201c43cc91c3104608dc8bd8edd1dc61944312828480330bec1928017929e3b92008c00507fe01bc1d5802f004e020c0448cc5002e0c9400d8e6101f63462002c06f00c201ac18c80111cc20064002802f004e4abc08240059a7a01e43cc8823000a042c192827722f63b2c08b8ee2800b01e469e8799102a002c8ec857f1dba0a5c17293b70636187c0408005052202b200cc06100d600447308019003e0c6403c803702160c9421483cb0c5202c201bc06b00c20c6403c80111cc200640228edd0d5602bc765862b006e036a022c01f0c4a10a40058ee480330eac068802e802301ac18c807900c201bc00c8d3d04663b7c3ae93b70022331401390f100ee0bec3fe9474802334f4119814b01f63b2c0848010803301ac18c806100de023466280650032015c9db8edf00f21e4c3da807d00890236035831900f2018403790f1104601dc16a8ee3011a0d2c085408d80d6003c1d5817e80ef01e401380030f8e1e74425885f21e2208ca4891351dca02c4355805f1d9602fc76e824301f60cc2035c06100de0b44019806b012601dc032808d2922059c672408d800202447b9407780de00cc16880e3230e0382035c06f00660b4403080bd0f3218c44119033008e3e1c00083be80c318dc037831900c201dc046862f016201e401a8799104601ac15f83630215023631780b1063201e401a930701b60afc35482b1230a02bc192810c80ef0c6403b808d00e718bc98380db199601cc0f7810a811b18bc03b80ee80c301dc03780350d4a017c18c862f260e036c0468ccb00c2350c27b850f0a2a01949db80690d4a02bc069820f1dee0f642a9935501d20cf203bc06f006a01dc08786ad00be1a9403c863700061e4c3ca87970c5e2104426885b1da603d405f83df01e20ed41db88ff1dee193c20084cb02fa042a087c06f00ee043c02380b1006a01e43cc80030c5e21040888114822f1aa40464115a8964c1a088c079008e01bc13b806b0215043e15f8637016200d41588079275618bc7dc8325046a0436085800b1ded022618c8089021504061e88f6f07ea3dca017c02f07fa4eda070c0011bbe00040318e3e81931b1411d904c818f038406440b98aba031c7f8403b884200ea003c00701710176003805c81ef001c07b40af800e02ba060c007018103e600381a080c3001c03040f5800e45b2079c007027d03a6003950681c3001c17540d5800e04f2068c0070269032600393e080cb001c03240bf800e471205ac00720ed005e00380168167001c0c640ad800e064a04bc0550161025669e842b1db90236003814080e701cc3178095084206b4665407380360234082862f011a025c005800700ca18bc2218ef11a8602c403984cf07aa47b204bc00700ca108c6a1408d8c5e023421184211dee530c6a1409590623bda046d3b70c5e2bbc42c8841011a20c41d580e90162464477b408d8c5e3bc412f93b68013001c0044051800e0142002c073000901a6068826a80c70f241ed405787fa093a025d3c907b501263148094804b00a4012402f805e04c2010c02105fd00f602383188073001c0794015800e0402006c4d31561001e00a806901d6032425980ad024600f4058800d0a12001c15990e9014631ba006c069007a02c406480ad001a140c01c9154801b01a4006818302360c6401e80b1002a03ac06480ad198a0acc0e7403d801a002c00a806901d6060c01e8cc5000e046c02b80d70631001e0568069002a001c6628153004e032407584b30246060c17485091dc6148416a82f116e203d40f48164807b036c034862f002a332c06480ad096600e496484cb011a02fc140838f00ae513a01cc0ad019200540348049085d00560068007011a0fdc00a80d5026e036a00ac0690162032405680eb011a451c265803d259221f4412800d002a00e48a8804b0c5e05fc77f403980720c7a025c08d07ee451c06480ad01d6132c01e92c910e6224c84c818305621ae4379886a807b00e4046914709960fdc006806901d6032425980ad002a398401e80b10562428c771817f038100f60068007011a01a406a81370b8d00e604680ad0246060c070400d811a01a406484b3009600e4031800d1cc2025c662400d80d200e405880f90096023407580c9096602b40c180070a0600f418c800d016642641fb9147012e10ec2f48e6704fe0b0c3aa853d0e6e2fda059c0c909660234034803d063200340318039016203e407580ad19924c5c92182d2807b02b4064850300c601a401c80b101f203ac5a291fd276e21cc44980b3007a0b4c664403d807203e4025808d00d2032425980ad02460fdc8a3809702f200f405a40b3807203e4025808d00d2032425980b3012e05e485380b580e6348a059c06301f2012c0468069019203ac03d8cb480c7) (ReplayFast.packedGroup 6 0x2143f18cfb08361ffc026912d01620c0c7304009800a000c76d80071d9613440858009117e004418c40098006042c0068e61054a0acc00480b08023001400180850216003473083251db6001c76584d105423f8c41188250aa61f344248cfb02420ee432881970836025405680b3003e036405b400d800a000c1928edb000e3b2c26882af25f608d468c8fe3117e3b7469e855326ba0c62004c0050006042c1928edb000e3b2c26880091a7a01c40f28319010a035400d800d05b61e74a878edc801b00140018cc5004e382c06d8767071e1a8428980188013001476d92eb1dba00ec0048318800f00140098553000e0c640018edb002202c426982b3010a4cb476e800d021621c43f18d3d083601c411b82ed063602b40cb809d0f920482009c005000e0c640018edb002202c426982b30c7221ec7f1887310fa1cd418d83251126209408586b92232194c2c086d70e621a9c7714007800a000c76d80110162134c15988bf0216002c06b862b0046001c2a990130c72064443b841b067d001e0028011000601e405882b31db6134c45f810b0016035c0898edd0026001c69e8279084a02b4040830b276d001e00280230c5601f4056819d033606449998007222d004e011862b000608ac11b9117254634f4160807d069e02b2008c0050022042c0a3831900f20e9c05086a30006036c06b86fd0382008c0249199198a010c09b81ff04260f64162906f0ee20b34705401180060044730940b06b63b740208d3c8023001406d86a10dfa000c76f8edb064a1c3c313802300f6466421b8319198a01540e680c900860ce415282bb0996084c9db8fe3058a04b42a981b50169000e00286370c5e3bc431b80030162005c18c807929a6004401586330f321e7441188bb10fa0acc269817322aa13e406140038042004431b8017063201e400e83a70c5e004c08580a1000600546a14021800a50e200ec0050c6e005c18c80790c5e3bc40088637002e0c6431783951da5005e00294d3002200ac31b862f0c663bfc77880170162186c02a811b1dee042ca05832506b20c7c6a1801f084e073403a82a5276e0a840fd882510864c1a00bc0050c5e18dca698ef10c663bfc15984d3002e3b4c30e80850236042c19287db1fc60b5c77b40178022534c15980a309a618cc31b884328961f3c4128847066e225c0334013802200ac05c40118c6e041c002862f0c6e3bc400894570026036c3178637000a3b4c84c83f7003a070420d8929002d004e00280110c5e18dc778945701823b4a008c62f0c6e01c403a93b700ca350a007c6370c6200047c380db046a0adc7be80552981000e18c862f00563bdc16d80030f3a08dc212831b0f5a217c00b809d1f8a02040cb85530159001e95182c0800b003c06d8bf3000a146406e8013000e1aa400881030132195200cc5f10a8e0c8c37582e10ef9004e5f9822f0009004606d800f0026011c76f8bf3000a499426582f30aa6265c772832500223b2c1d5801907a2238469e80d1276d004e0078bf3000a265c30c80130042036c17992650a320a142a984cb078e194418f81011a7a35c415b8d688043003c008822d1d95004e0078bf3000a265c01083ff00f200a406d82f30aa6088c00980251fe203140344029801e2fcc00280650602036a010c0db0033186400782850ca25302009ccc5056e33c2007c00f29a5004600c80110025006631b801380be004c0ea801917e600841678997075600a4192814b01e635c48f78dde8053008407c806d013d008602f899700590066009805f132e00640758021005200b6058810b00820fd469e4029932e18c47c3804b1bb1008607580190c6e029c9db831900ea0914235802c80330064a69800f0033004c0ea805f132e2fcc00280390602014c05e82cf00be006408583911a79006600c8635230a0c947c640198052331411e8cec8027004c00c8093160e398200cc013160e0afa009c623132e029c0098bf301260c64730810b198a01e40118325084e041401240138c6e004614983ad0021003e31b8005001e0afc00980190c5e039466540198026003c15f8011075a01cc18c401380220f7c0158005001e0afc00c879d1096036c0b883b6801f004c010862f001d00860158011000a1e7442580db02e2016a007c01300220eb403880791a86003c18c40138c5e004c9db803100ea013c42588bd00221e6441180050246036c93280dd099602c40de86b907ba026a009c011085e18bc00280651a8608cc06d926501ba132c0de85fb079e51a2008c011057e00840098637085e00bc058805f260d00be01582b128d218bc98380391a85004e31b802100220afc9db8031005e00cc02f8013014e02a4085892f01563322019d3b71da61c9c3a982831a76037c085402fa76e00c418c807500d200b600280db04520bca010c011057e00140108637276e00c4983805f07ee02c415882c3005a09bc0348beb01b60f3428c8bec805b017c05882b101f201b402880a701f9001e354926505e614648ab8567018e06ac003877c804318dc0a5806500220afc0028d3b055e346419281770215004602380050022006603a8079276e014c01e40118c3e011c002930700be008c98580110196029401083ef23c6106c0bb801786324edc03480310d910046023810b04ee00444c493b68023008c00283ab01fd)) (q (ReplayFast.packedGroup 2 0x3600580070ffe0042004c00b000e1ff44118008800b001400582af001a001c31a84d30c720cdc09086b90d76155c9b887151186070c7fe808a800b0014099800680232094004c00927210036005800701da039a005c093000d00260f990b0800f001400380031db63b2c268800900163b7401d83190ca6) (ReplayFast.packedGroup 1 0x18bf3000e002c00080030c620abc00487cd1fc2003445e8f87000a3e0c192800f25f5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44337 : (runProg 6 (evenMask 217) (s44337,get4 s44337 0) p44337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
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
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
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
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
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
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h21 h50 h51 h57 h67 h74 h77 h83 h85 h89 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s44337 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,Z4386,Z990,Z990⟩,⟨Z1873,(R Z5979 u83 83),Z1873,Z1873⟩,⟨(R u112 Z2487 112),(R Z7316 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z3719,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1218 32),Z4578,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2027 u119 119),(R Z6718 u83 83),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2795,(R Z7522 u99 99),Z2795,Z2795⟩⟩,⟨⟨Z398,Z3986,Z398,Z398⟩,⟨(R u32 Z1431 32),Z4771,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,(R Z6879 u119 119),Z2203,Z2203⟩,⟨(R u116 Z3086 116),(R (R Z7629 u83 83) u119 119),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u77 Z656 77),Z4192,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1607 96),Z5063,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2341 77),Z7028,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7789 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1044 21),Z4434,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1930,(R Z6155 u119 119),Z1930,Z1930⟩,⟨(R u113 Z2553 113),(R (R Z7349 u89 89) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3813,Z276,Z276⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4628,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6747,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2921 113),Z7544,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4046,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u21 Z1477 21),Z4911,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2239 u99 99),Z6930,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3133,(R (R Z7702 u89 89) u99 99),Z3133,Z3133⟩⟩,⟨⟨(R Z723 u74 74),Z4226,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1649 96),Z5200,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),Z7087,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3333,Z7825,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z158,Z3632,Z158,Z158⟩,⟨Z1134,Z4474,Z1134,Z1134⟩,⟨Z1958,Z6391,Z1958,Z1958⟩,⟨(R u116 Z2673 116),Z7370,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z315,Z3858,Z315,Z315⟩,⟨(R (R Z1356 u74 74) u89 89),Z4674,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2130,(R (R Z6807 u83 83) u89 89),Z2130,Z2130⟩,⟨Z2988,(R (R Z7580 u83 83) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,⟨(R u32 Z1534 32),Z4931,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),(R Z6966 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,(R Z7732 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z777,Z4278,Z777,Z777⟩,⟨Z1761,Z5228,Z1761,Z1761⟩,⟨(R u48 Z2409 48),(R Z7120 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3395⟩⟩,⟨⟨⟨Z187,Z3671,Z187,Z187⟩,⟨(R u21 Z1161 21),Z4524,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1977,(R Z6533 u99 99),Z1977,Z1977⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z7492 u83 83) u99 99),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z353,Z3876,Z353,Z353⟩,⟨Z1405,Z4735,Z1405,Z1405⟩,⟨Z2167,Z6843,Z2167,Z2167⟩,⟨(R u51 Z3019 51),(R (R Z7602 u83 83) u99 99),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z601,Z4134,Z601,Z601⟩,⟨(R u32 Z1575 32),Z4964,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2319 u13 13),(R Z6997 u119 119),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3222,Z7760,Z3222,Z3222⟩⟩,⟨⟨Z920,Z4326,Z920,Z920⟩,⟨Z1825,Z5455,Z1825,Z1825⟩,⟨(R u48 Z2460 48),Z7147,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1010,Z4394,Z1010,Z1010⟩,⟨(R (R Z1894 u33 33) u53 53),Z6061,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2510 113),(R Z7322 u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z249,Z3737,Z249,Z249⟩,⟨(R u96 Z1232 96),Z4592,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z6723,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z2806 51),(R Z7527 u119 119),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z404,Z4002,Z404,Z404⟩,⟨(R u96 Z1445 96),Z4777,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,Z6883,Z2209,Z2209⟩,⟨Z3094,(R (R Z7688 u89 89) u99 99),Z3094,Z3094⟩⟩,⟨⟨(R u77 Z660 77),Z4200,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1629 32),Z5067,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),Z7034,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7794 u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4446,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1941,(R Z6257 u99 99),Z1941,Z1941⟩,⟨(R u113 Z2557 113),Z7354,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z3826,Z289,Z289⟩,⟨(R u10 Z1310 10),Z4642,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u112 Z2071 112),(R Z6770 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),Z7550,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z520,Z4056,Z520,Z520⟩,⟨(R u77 Z1502 77),Z4916,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2243 48),(R Z6950 u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3145,(R (R Z7708 u89 89) u119 119),Z3145,Z3145⟩⟩,⟨⟨(R Z747 u13 13),Z4234,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5211,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2388 112),(R (R Z7096 u83 83) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3351,Z7832,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3639,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1140,Z4486,Z1140,Z1140⟩,⟨Z1963,(R (R Z6413 u83 83) u99 99),Z1963,Z1963⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7379 u119 119),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z323,Z3862,Z323,Z323⟩,⟨Z1362,Z4690,Z1362,Z1362⟩,⟨Z2135,(R Z6813 u83 83),Z2135,Z2135⟩,⟨Z2995,(R (R Z7586 u83 83) u89 89),Z2995,Z2995⟩⟩,⟨⟨(R Z559 u67 67),Z4096,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1548 96),Z4936,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),(R Z6970 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3190,(R (R Z7737 u99 99) u119 119),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4288,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1771 51),Z5239,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2428 112),(R Z7128 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3415⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3677,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4534,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1989,Z6565,Z1989,Z1989⟩,⟨Z2768,(R (R Z7497 u83 83) u119 119),Z2768,Z2768⟩⟩,⟨⟨Z377,Z3880,Z377,Z377⟩,⟨(R (R Z1410 u83 83) u89 89),Z4740,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2179,(R Z6851 u99 99),Z2179,Z2179⟩,⟨Z3044,(R Z7607 u83 83),Z3044,Z3044⟩⟩,⟨⟨(R Z614 u74 74),Z4150,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1579 32),Z4972,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2329,(R Z7001 u99 99),Z2329,Z2329⟩,⟨Z3234,(R Z7769 u99 99),Z3234,Z3234⟩⟩,⟨⟨Z933,Z4342,Z933,Z933⟩,⟨(R Z1842 u52 52),Z5606,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u48 Z2467 48),Z7156,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3521,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z4406,Z1027,Z1027⟩,⟨Z1918,(R Z6085 u119 119),Z1918,Z1918⟩,⟨(R u113 Z2518 113),(R Z7329 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,⟨(R u96 Z1241 96),Z4602,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6732,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2864,(R Z7534 u99 99),Z2864,Z2864⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4018,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1452 96),Z4782,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2219,Z6893,Z2219,Z2219⟩,⟨Z3108,(R (R Z7693 u89 89) u119 119),Z3108,Z3108⟩⟩,⟨⟨(R u77 Z668 77),Z4210,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u32 Z1634 32),Z5072,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2360 48),(R Z7059 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3317,Z7801,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1100 21),Z4454,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1948,(R Z6349 u83 83),Z1948,Z1948⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7360,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z294,Z3830,Z294,Z294⟩,⟨Z1316,Z4654,Z1316,Z1316⟩,⟨Z2079,Z6776,Z2079,Z2079⟩,⟨Z2959,(R Z7561 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,⟨(R u32 Z1520 32),Z4922,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2253 48),(R Z6955 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3156,(R Z7715 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R u77 Z762 77),Z4248,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5215,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2401,(R Z7100 u83 83),Z2401,Z2401⟩,⟨Z3378,(R Z7851 u119 119),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z178,Z3654,Z178,Z178⟩,⟨(R Z1144 u85 85),Z4494,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1969,(R Z6429 u83 83),Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z7391,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨Z1374,Z4710,Z1374,Z1374⟩,⟨(R u10 Z2145 10),(R Z6817 u83 83),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z2999,(R Z7592 u83 83),Z2999,Z2999⟩⟩,⟨⟨Z565,Z4106,Z565,Z565⟩,⟨(R u96 Z1558 96),Z4956,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2292,(R Z6985 u89 89),Z2292,Z2292⟩,⟨Z3201,(R Z7744 u119 119),Z3201,Z3201⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4302,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1782 51),Z5261,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2432 112),Z7135,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3688,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1201,Z4550,Z1201,Z1201⟩,⟨Z1996,(R (R Z6586 u99 99) u119 119),Z1996,Z1996⟩,⟨Z2780,(R (R Z7513 u89 89) u99 99),Z2780,Z2780⟩⟩,⟨⟨Z382,Z3884,Z382,Z382⟩,⟨(R u32 Z1414 32),Z4746,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2186 u74 74),(R Z6855 u99 99),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3051 u115 115),(R (R Z7614 u83 83) u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u77 Z646 77),Z4164,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u96 Z1599 96),Z4996,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,(R Z7008 u99 99),Z2333,Z2333⟩,⟨Z3250,(R Z7774 u99 99),Z3250,Z3250⟩⟩,⟨⟨(R u51 Z943 51),Z4354,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1857,Z5634,Z1857,Z1857⟩,⟨(R u112 Z2473 112),(R Z7169 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1031 116),Z4422,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1923,Z6129,Z1923,Z1923⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z7344 u89 89) u99 99),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R Z269 u2 2),Z3762,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1247 96),Z4618,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R Z6739 u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z2879 116),Z7539,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R u10 Z478 10),Z4026,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1463,Z4906,Z1463,Z1463⟩,⟨Z2231,Z6922,Z2231,Z2231⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7697 u89 89) u99 99),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z695 u13 13),Z4218,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1643 96),Z5176,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2364 48),(R Z7082 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,(R Z7812 u119 119),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨Z1113,Z4464,Z1113,Z1113⟩,⟨Z1954,Z6373,Z1954,Z1954⟩,⟨(R u116 Z2665 116),(R (R Z7366 u99 99) u119 119),(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨Z1348,Z4664,Z1348,Z1348⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6797 u99 99),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7565,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),Z4074,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1530 32),Z4927,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),(R (R Z6960 u83 83) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3164,(R (R Z7727 u89 89) u119 119),Z3164,Z3164⟩⟩,⟨⟨(R u77 Z766 77),Z4262,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5220,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R Z7105 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3386⟩⟩,⟨⟨⟨Z182,Z3661,Z182,Z182⟩,⟨(R u21 Z1149 21),Z4510,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1973,(R (R Z6517 u89 89) u119 119),Z1973,Z1973⟩,⟨Z2748,Z7395,Z2748,Z2748⟩⟩,⟨⟨(R Z347 u67 67),Z3872,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1380,Z4726,Z1380,Z1380⟩,⟨(R u10 Z2155 10),(R (R Z6835 u89 89) u119 119),(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨Z3009,(R (R Z7597 u83 83) u99 99),Z3009,Z3009⟩⟩,⟨⟨(R u10 Z580 10),Z4122,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨Z1570,Z4960,Z1570,Z1570⟩,⟨Z2306,(R Z6990 u89 89),Z2306,Z2306⟩,⟨Z3207,(R Z7750 u119 119),Z3207,Z3207⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4316,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1818,Z5432,Z1818,Z1818⟩,⟨(R u112 Z2436 112),(R (R Z7141 u99 99) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3433⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3703,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1210 32),Z4560,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z6641,Z2018,Z2018⟩,⟨Z2784,(R (R Z7518 u89 89) u119 119),Z2784,Z2784⟩⟩,⟨⟨Z389,Z3976,Z389,Z389⟩,⟨(R u32 Z1424 32),Z4762,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2191,(R Z6865 u119 119),Z2191,Z2191⟩,⟨(R Z3077 u52 52),(R Z7624 u83 83),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u77 Z651 77),Z4178,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1603 96),Z5057,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2337 77),Z7017,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R Z3259 u119 119),(R Z7779 u99 99),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u51 Z955 51),Z4370,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u116 Z1863 116),Z5721,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2477 112),(R Z7311 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3505,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z991,Z4388,Z991,Z991⟩,⟨Z1875,Z6029,Z1875,Z1875⟩,⟨(R u113 Z2507 113),Z7317,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3721,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z4582,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z6720 u89 89),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2796,Z7523,Z2796,Z2796⟩⟩,⟨⟨Z400,Z3990,Z400,Z400⟩,⟨(R u32 Z1432 32),Z4773,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,(R Z6880 u119 119),Z2204,Z2204⟩,⟨(R u116 Z3087 116),(R Z7630 u83 83),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u77 Z657 77),Z4194,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1608 96),Z5064,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2342,Z7029,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7791 u99 99) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1050 21),Z4438,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1931,Z6159,Z1931,Z1931⟩,⟨(R u113 Z2554 113),(R Z7350 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3816,Z286,Z286⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4630,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6765,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2924 113),Z7547,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,⟨Z1479,Z4912,Z1479,Z1479⟩,⟨(R Z2240 u99 99),(R Z6946 u83 83),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3134,(R (R Z7703 u89 89) u99 99),Z3134,Z3134⟩⟩,⟨⟨Z724,Z4228,Z724,Z724⟩,⟨(R u96 Z1652 96),Z5202,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z7090,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,(R Z7827 u119 119),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z159,Z3633,Z159,Z159⟩,⟨Z1137,Z4478,Z1137,Z1137⟩,⟨Z1959,Z6393,Z1959,Z1959⟩,⟨(R u116 Z2674 116),Z7372,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z319,Z3859,Z319,Z319⟩,⟨(R (R Z1357 u74 74) u89 89),Z4678,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2131,(R Z6808 u83 83),Z2131,Z2131⟩,⟨Z2991,(R (R Z7583 u83 83) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z548,Z4088,Z548,Z548⟩,⟨(R u32 Z1535 32),Z4932,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),(R (R Z6967 u83 83) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3182,(R Z7733 u99 99),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4282,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1762,Z5235,Z1762,Z1762⟩,⟨(R u48 Z2410 48),(R Z7123 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3397⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3672,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u21 Z1164 21),Z4526,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1978,Z6541,Z1978,Z1978⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7493 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z354,Z3877,Z354,Z354⟩,⟨(R (R Z1407 u83 83) u89 89),Z4736,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2168,(R Z6844 u119 119),Z2168,Z2168⟩,⟨Z3031,(R (R Z7603 u83 83) u99 99),Z3031,Z3031⟩⟩,⟨⟨Z611,Z4138,Z611,Z611⟩,⟨(R u32 Z1576 32),Z4969,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,Z6998,Z2326,Z2326⟩,⟨Z3223,Z7762,Z3223,Z3223⟩⟩,⟨⟨Z930,Z4330,Z930,Z930⟩,⟨Z1831,Z5492,Z1831,Z1831⟩,⟨(R u48 Z2462 48),(R Z7148 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3514,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1012 u52 52),Z4396,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6065 u99 99),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2515 113),(R (R Z7323 u83 83) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,Z3739,Z255,Z255⟩,⟨(R u96 Z1235 96),Z4594,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z6726,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2807,Z7528,Z2807,Z2807⟩⟩,⟨⟨Z405,Z4006,Z405,Z405⟩,⟨(R u96 Z1446 96),Z4778,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2212,Z6887,Z2212,Z2212⟩,⟨(R u116 Z3098 116),(R Z7689 u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u77 Z665 77),Z4202,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u32 Z1630 32),Z5069,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2351 48),Z7054,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7795 u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,Z4448,Z1095,Z1095⟩,⟨Z1943,Z6261,Z1943,Z1943⟩,⟨(R u113 Z2558 113),Z7355,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z3827,Z290,Z290⟩,⟨Z1312,Z4646,Z1312,Z1312⟩,⟨(R u112 Z2073 112),Z6771,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R Z7557 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z521,Z4058,Z521,Z521⟩,⟨(R u77 Z1508 77),Z4917,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2247 48),Z6951,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,(R Z7709 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R Z748 u13 13),Z4238,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5212,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2389 112),(R Z7097 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3352,(R Z7843 u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3641,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1141,Z4488,Z1141,Z1141⟩,⟨Z1966,(R (R Z6414 u83 83) u99 99),Z1966,Z1966⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7380,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z326,Z3863,Z326,Z326⟩,⟨Z1369,Z4698,Z1369,Z1369⟩,⟨Z2136,(R (R Z6814 u83 83) u119 119),Z2136,Z2136⟩,⟨Z2996,(R (R Z7588 u83 83) u99 99),Z2996,Z2996⟩⟩,⟨⟨(R Z560 u67 67),Z4098,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1549 96),Z4938,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),(R Z6982 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3191,(R Z7738 u99 99),Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4290,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1772,Z5241,Z1772,Z1772⟩,⟨(R u112 Z2429 112),Z7129,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3417⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3680,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4538,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1990,(R Z6569 u99 99),Z1990,Z1990⟩,⟨Z2774,(R Z7498 u83 83),Z2774,Z2774⟩⟩,⟨⟨Z378,Z3881,Z378,Z378⟩,⟨(R Z1411 u83 83),Z4743,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2183,(R (R Z6852 u99 99) u119 119),Z2183,Z2183⟩,⟨(R Z3046 u115 115),(R (R Z7608 u83 83) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z616,Z4154,Z616,Z616⟩,⟨(R u32 Z1580 32),Z4979,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2330 77),(R Z7004 u99 99),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3235,(R Z7771 u99 99),Z3235,Z3235⟩⟩,⟨⟨Z934,Z4344,Z934,Z934⟩,⟨(R Z1843 u52 52),Z5609,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2469 48),(R Z7163 u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1028 116),Z4410,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1919,Z6115,Z1919,Z1919⟩,⟨(R u113 Z2519 113),(R Z7330 u83 83),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z263,Z3759,Z263,Z263⟩,⟨(R u96 Z1242 96),Z4606,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6734,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2865 u52 52),(R (R Z7535 u99 99) u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u10 Z471 10),Z4020,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1456 96),Z4785,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2225,Z6896,Z2225,Z2225⟩,⟨Z3109,(R Z7694 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u77 Z669 77),Z4212,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u32 Z1637 32),Z5125,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2361 48),Z7060,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3319,(R Z7808 u119 119),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1101 21),Z4458,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1950,(R Z6357 u89 89),Z1950,Z1950⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7362 u99 99),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z295,Z3831,Z295,Z295⟩,⟨(R u10 Z1317 10),Z4658,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2083,Z6777,Z2083,Z2083⟩,⟨Z2962,(R Z7562 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z532,Z4068,Z532,Z532⟩,⟨(R u32 Z1521 32),Z4923,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2254 48),Z6956,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,(R Z7716 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R u77 Z763 77),Z4250,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5216,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2402 48),(R Z7102 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3380,Z7852,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z179,Z3656,Z179,Z179⟩,⟨(R Z1145 u85 85),Z4498,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1970,(R (R Z6433 u83 83) u119 119),Z1970,Z1970⟩,⟨(R u113 Z2724 113),(R Z7392 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z335,Z3869,Z335,Z335⟩,⟨Z1375,Z4714,Z1375,Z1375⟩,⟨(R u10 Z2146 10),(R (R Z6830 u89 89) u99 99),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3005,(R (R Z7593 u83 83) u119 119),Z3005,Z3005⟩⟩,⟨⟨(R u10 Z567 10),Z4110,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1559 96),Z4957,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,(R Z6987 u89 89),Z2295,Z2295⟩,⟨Z3203,Z7745,Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4306,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u51 Z1784 51),Z5266,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2433 112),(R Z7137 u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3697,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1203 32),Z4554,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2001,(R (R Z6588 u99 99) u119 119),Z2001,Z2001⟩,⟨Z2781,(R Z7514 u89 89),Z2781,Z2781⟩⟩,⟨⟨Z383,Z3885,Z383,Z383⟩,⟨(R u32 Z1418 32),Z4749,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2187 u74 74),Z6856,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3052,(R Z7615 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u77 Z647 77),Z4166,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1600 96),Z5002,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2334 77),Z7011,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3253,(R Z7775 u99 99),Z3253,Z3253⟩⟩,⟨⟨(R u51 Z945 51),Z4358,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u116 Z1858 116),Z5635,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2474 112),(R Z7307 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3553,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1034 116),Z4424,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1924,(R Z6133 u99 99),Z1924,Z1924⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7345 u89 89),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R Z270 u2 2),Z3763,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1250,Z4622,Z1250,Z1250⟩,⟨(R u48 Z2050 48),Z6740,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2882,Z7541,Z2882,Z2882⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4034,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1466,Z4907,Z1466,Z1466⟩,⟨Z2234,(R Z6923 u99 99),Z2234,Z2234⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7698 u89 89) u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z705 77),Z4220,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1644 96),Z5194,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2375 112),(R Z7084 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,(R Z7813 u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z146,Z3618,Z146,Z146⟩,⟨Z1114,Z4466,Z1114,Z1114⟩,⟨Z1955,Z6381,Z1955,Z1955⟩,⟨(R u116 Z2670 116),(R Z7367 u99 99),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z308,Z3848,Z308,Z308⟩,⟨Z1351,Z4666,Z1351,Z1351⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6802 u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7566,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z538 u9 9),Z4078,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1531 32),Z4928,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),(R Z6961 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3176,(R (R Z7728 u89 89) u119 119),Z3176,Z3176⟩⟩,⟨⟨Z767,Z4266,Z767,Z767⟩,⟨Z1749,Z5222,Z1749,Z1749⟩,⟨(R u48 Z2406 48),(R Z7106 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3388⟩⟩,⟨⟨⟨Z184,Z3665,Z184,Z184⟩,⟨(R u21 Z1151 21),Z4514,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1974,(R (R Z6519 u89 89) u119 119),Z1974,Z1974⟩,⟨Z2749,Z7396,Z2749,Z2749⟩⟩,⟨⟨(R Z348 u67 67),Z3873,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1383,Z4730,Z1383,Z1383⟩,⟨(R u10 Z2156 10),(R Z6836 u89 89),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R u51 Z3016 51),(R (R Z7598 u83 83) u99 99),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z590,Z4124,Z590,Z590⟩,⟨Z1572,Z4961,Z1572,Z1572⟩,⟨Z2307,(R Z6992 u99 99),Z2307,Z2307⟩,⟨Z3208,Z7751,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4318,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1819,Z5436,Z1819,Z1819⟩,⟨(R u112 Z2437 112),(R Z7142 u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3704,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1212 32),Z4562,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2024 u99 99) u119 119),Z6649,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2785,(R Z7519 u89 89),Z2785,Z2785⟩⟩,⟨⟨Z391,Z3978,Z391,Z391⟩,⟨(R u32 Z1425 32),Z4768,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2193,Z6866,Z2193,Z2193⟩,⟨(R Z3078 u52 52),(R Z7626 u83 83),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u77 Z652 77),Z4182,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1604 96),Z5058,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,(R Z7018 u119 119),Z2338,Z2338⟩,⟨Z3260,(R Z7780 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R u51 Z956 51),Z4374,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u116 Z1864 116),Z5723,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2478 112),Z7312,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z4390,Z992,Z992⟩,⟨Z1880,Z6039,Z1880,Z1880⟩,⟨(R u113 Z2508 113),Z7318,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z3733,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1221 32),Z4586,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2029 u99 99) u119 119),Z6721,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2797,Z7524,Z2797,Z2797⟩⟩,⟨⟨Z401,Z3994,Z401,Z401⟩,⟨(R u96 Z1440 96),Z4774,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,Z6881,Z2205,Z2205⟩,⟨(R u116 Z3092 116),(R Z7631 u83 83),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u77 Z658 77),Z4196,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨Z1624,Z5065,Z1624,Z1624⟩,⟨Z2348,Z7030,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7792 u99 99) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4442,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1934,Z6237,Z1934,Z1934⟩,⟨(R u113 Z2555 113),(R Z7351 u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,Z3817,Z287,Z287⟩,⟨Z1307,Z4634,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R Z6766 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2927 113),(R Z7548 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z518,Z4052,Z518,Z518⟩,⟨(R u21 Z1484 21),Z4913,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2241 u99 99),(R Z6948 u89 89),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3135,(R Z7705 u89 89),Z3135,Z3135⟩⟩,⟨⟨(R Z745 u13 13),Z4230,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1658 96),Z5203,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2386 112),(R Z7091 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,(R Z7828 u119 119),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z160,Z3635,Z160,Z160⟩,⟨Z1138,Z4482,Z1138,Z1138⟩,⟨Z1960,Z6397,Z1960,Z1960⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7373 u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z320,Z3860,Z320,Z320⟩,⟨(R (R Z1358 u74 74) u89 89),Z4682,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2133,(R (R Z6809 u83 83) u99 99),Z2133,Z2133⟩,⟨Z2993,(R (R (R Z7584 u83 83) u89 89) u119 119),Z2993,Z2993⟩⟩,⟨⟨Z550,Z4090,Z550,Z550⟩,⟨(R u96 Z1546 96),Z4933,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),(R Z6968 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3184,(R Z7734 u99 99),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4284,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1763,Z5236,Z1763,Z1763⟩,⟨(R u48 Z2411 48),(R (R Z7124 u89 89) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3399⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3674,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4528,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1980,Z6557,Z1980,Z1980⟩,⟨(R Z2758 u53 53),(R Z7494 u83 83),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z374,Z3878,Z374,Z374⟩,⟨(R (R Z1408 u83 83) u89 89),Z4737,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2170,(R Z6848 u99 99),Z2170,Z2170⟩,⟨Z3032,(R (R Z7604 u83 83) u99 99),Z3032,Z3032⟩⟩,⟨⟨(R Z612 u74 74),Z4142,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1577 32),Z4970,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,Z6999,Z2327,Z2327⟩,⟨Z3232,(R Z7763 u119 119),Z3232,Z3232⟩⟩,⟨⟨Z931,Z4334,Z931,Z931⟩,⟨Z1833,Z5583,Z1833,Z1833⟩,⟨(R u48 Z2463 48),(R Z7154 u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3515,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1014 u52 52),Z4398,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6073,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R Z7325 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z3752,Z256,Z256⟩,⟨(R u96 Z1236 96),Z4596,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R Z6727 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,(R Z7531 u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4010,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u96 Z1450 96),Z4779,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2214,(R Z6888 u83 83),Z2214,Z2214⟩,⟨Z3101,(R Z7690 u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u77 Z666 77),Z4204,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u32 Z1632 32),Z5070,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2352 48),(R Z7055 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7796 u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1096 21),Z4450,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1945,Z6285,Z1945,Z1945⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7357,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z291,Z3828,Z291,Z291⟩,⟨(R u10 Z1313 10),Z4648,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u112 Z2074 112),Z6772,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,Z7558,Z2946,Z2946⟩⟩,⟨⟨Z522,Z4062,Z522,Z522⟩,⟨(R (R Z1514 u85 85) u89 89),Z4920,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z6952,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3152,(R Z7713 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z749,Z4242,Z749,Z749⟩,⟨Z1712,Z5213,Z1712,Z1712⟩,⟨(R u112 Z2390 112),(R (R Z7098 u83 83) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3372,Z7846,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3644,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R Z1142 u85 85),Z4490,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1967,(R (R Z6415 u83 83) u99 99),Z1967,Z1967⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7381,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z328,Z3864,Z328,Z328⟩,⟨Z1371,Z4702,Z1371,Z1371⟩,⟨(R u10 Z2143 10),(R Z6815 u83 83),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z2997,(R Z7589 u83 83),Z2997,Z2997⟩⟩,⟨⟨(R Z562 u67 67),Z4100,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1556 96),Z4952,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),(R (R Z6983 u89 89) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3192,(R Z7739 u99 99),Z3192,Z3192⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4294,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1773 51),Z5258,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2430 112),Z7132,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3418⟩⟩,⟨⟨⟨Z194,Z3683,Z194,Z194⟩,⟨(R (R Z1199 u83 83) u119 119),Z4542,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z1991,(R Z6571 u99 99),Z1991,Z1991⟩,⟨Z2775,(R Z7499 u83 83),Z2775,Z2775⟩⟩,⟨⟨Z379,Z3882,Z379,Z379⟩,⟨(R (R Z1412 u83 83) u89 89),Z4744,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R Z2184 u74 74),(R Z6853 u99 99),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3047 u115 115),(R Z7610 u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z617 u74 74),Z4158,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1581 32),Z4985,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u77 Z2331 77),(R (R Z7005 u99 99) u119 119),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3236,(R (R Z7772 u99 99) u119 119),Z3236,Z3236⟩⟩,⟨⟨Z941,Z4346,Z941,Z941⟩,⟨(R Z1844 u52 52),Z5626,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2471 48),(R Z7167 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,Z4414,Z1029,Z1029⟩,⟨Z1920,(R Z6119 u83 83),Z1920,Z1920⟩,⟨(R u113 Z2520 113),(R Z7331 u83 83),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z267,Z3760,Z267,Z267⟩,⟨(R u96 Z1244 96),Z4610,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),(R Z6735 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2866 u52 52),(R Z7536 u99 99),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u10 Z472 10),Z4022,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1457 96),Z4904,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2227,(R Z6897 u119 119),Z2227,Z2227⟩,⟨Z3115,(R Z7695 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z670 77),Z4214,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u32 Z1639 32),Z5158,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2362 48),(R Z7064 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,Z7810,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1102 21),Z4460,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1951,Z6361,Z1951,Z1951⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7363 u99 99),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z296,Z3832,Z296,Z296⟩,⟨(R u10 Z1324 10),Z4660,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2084,(R Z6793 u83 83),Z2084,Z2084⟩,⟨Z2965,(R Z7563 u119 119),Z2965,Z2965⟩⟩,⟨⟨(R Z533 u9 9),Z4070,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1522 32),Z4924,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z6957,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R Z7724 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z764 77),Z4254,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5217,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R (R Z7103 u83 83) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3384⟩⟩,⟨⟨⟨Z180,Z3658,Z180,Z180⟩,⟨(R Z1146 u85 85),Z4502,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1971,(R (R Z6434 u83 83) u119 119),Z1971,Z1971⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7393 u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z336,Z3870,Z336,Z336⟩,⟨Z1376,Z4718,Z1376,Z1376⟩,⟨Z2150,(R Z6831 u89 89),Z2150,Z2150⟩,⟨Z3006,(R Z7594 u83 83),Z3006,Z3006⟩⟩,⟨⟨(R u10 Z568 10),Z4114,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u96 Z1560 96),Z4958,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2300,(R (R Z6988 u89 89) u119 119),Z2300,Z2300⟩,⟨Z3205,Z7746,Z3205,Z3205⟩⟩,⟨⟨Z883,Z4310,Z883,Z883⟩,⟨(R u51 Z1785 51),Z5330,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2434 112),(R Z7138 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3699,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1206 32),Z4556,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2002,Z6601,Z2002,Z2002⟩,⟨Z2782,(R Z7515 u89 89),Z2782,Z2782⟩⟩,⟨⟨Z385,Z3886,Z385,Z385⟩,⟨(R u32 Z1419 32),Z4751,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u74 74),Z6858,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3073 u52 52),(R Z7616 u83 83),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u77 Z648 77),Z4170,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1601 96),Z5003,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,(R Z7012 u119 119),Z2335,Z2335⟩,⟨Z3256,(R Z7777 u99 99),Z3256,Z3256⟩⟩,⟨⟨(R u51 Z946 51),Z4362,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1859,Z5636,Z1859,Z1859⟩,⟨(R u112 Z2475 112),(R Z7309 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3555,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1035 116),Z4426,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1925,Z6149,Z1925,Z1925⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7346 u89 89),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R Z272 u2 2),Z3764,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1255,Z4624,Z1255,Z1255⟩,⟨(R u112 Z2058 112),(R Z6744 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z2885 116),(R Z7542 u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4038,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u21 Z1471 21),Z4908,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2236 u99 99),Z6925,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7700 u89 89) u99 99),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z706 77),Z4222,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1645 96),Z5197,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2376 112),Z7085,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,Z7815,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z149,Z3619,Z149,Z149⟩,⟨Z1121,Z4468,Z1121,Z1121⟩,⟨Z1956,(R Z6385 u119 119),Z1956,Z1956⟩,⟨(R u116 Z2671 116),(R Z7368 u99 99),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z309,Z3849,Z309,Z309⟩,⟨(R (R Z1354 u74 74) u89 89),Z4668,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2110,Z6803,Z2110,Z2110⟩,⟨Z2984,(R (R Z7578 u83 83) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z541,Z4080,Z541,Z541⟩,⟨(R u32 Z1532 32),Z4929,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),(R (R Z6962 u83 83) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3179,(R Z7730 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z768,Z4270,Z768,Z768⟩,⟨Z1759,Z5225,Z1759,Z1759⟩,⟨(R u48 Z2407 48),(R Z7118 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3392⟩⟩,⟨⟨⟨Z185,Z3668,Z185,Z185⟩,⟨(R u21 Z1159 21),Z4518,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1975,(R Z6521 u89 89),Z1975,Z1975⟩,⟨Z2750,Z7397,Z2750,Z2750⟩⟩,⟨⟨(R Z349 u67 67),Z3874,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1385,Z4733,Z1385,Z1385⟩,⟨Z2164,(R Z6837 u89 89),Z2164,Z2164⟩,⟨(R u51 Z3017 51),(R (R Z7600 u83 83) u99 99),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,⟨(R u32 Z1573 32),Z4962,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2312,Z6994,Z2312,Z2312⟩,⟨Z3210,Z7753,Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4322,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1820,Z5437,Z1820,Z1820⟩,⟨Z2453,(R Z7143 u99 99),Z2453,Z2453⟩,Z3437⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3706,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u32 Z1215 32),Z4566,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2025 u99 99),(R Z6673 u119 119),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2786,(R Z7520 u89 89),Z2786,Z2786⟩⟩,⟨⟨Z392,Z3982,Z392,Z392⟩,⟨(R u32 Z1426 32),Z4769,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2200,(R Z6874 u119 119),Z2200,Z2200⟩,⟨(R u116 Z3080 116),(R (R Z7627 u83 83) u119 119),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u77 Z653 77),Z4186,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1605 96),Z5059,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2339 77),Z7019,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R Z3261 u119 119),(R (R Z7787 u99 99) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z957 u17 17),Z4378,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1866 u99 99),Z5800,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2481 112),Z7313,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,Z4392,Z1001,Z1001⟩,⟨(R (R Z1892 u33 33) u53 53),Z6045,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2509 113),(R (R Z7321 u83 83) u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨(R u96 Z1229 96),Z4590,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,(R Z6722 u99 99),Z2030,Z2030⟩,⟨(R u51 Z2805 51),Z7526,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z403,Z3998,Z403,Z403⟩,⟨(R u96 Z1444 96),Z4775,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2206,Z6882,Z2206,Z2206⟩,⟨(R u116 Z3093 116),(R Z7632 u83 83),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u77 Z659 77),Z4198,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u32 Z1627 32),Z5066,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),(R Z7032 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7793 u99 99) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4444,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1936,Z6253,Z1936,Z1936⟩,⟨(R u113 Z2556 113),(R Z7353 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z1309,Z4638,Z1309,Z1309⟩,⟨(R u112 Z2070 112),(R Z6768 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),Z7549,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,⟨(R Z1489 u13 13),Z4915,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2242,Z6949,Z2242,Z2242⟩,⟨Z3141,(R Z7707 u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z746 u13 13),Z4232,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5206,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2387 112),Z7092,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3339,Z7830,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z161,Z3637,Z161,Z161⟩,⟨Z1139,Z4484,Z1139,Z1139⟩,⟨Z1962,(R Z6409 u83 83),Z1962,Z1962⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7378,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z321,Z3861,Z321,Z321⟩,⟨Z1360,Z4686,Z1360,Z1360⟩,⟨Z2134,(R Z6811 u83 83),Z2134,Z2134⟩,⟨Z2994,(R (R Z7585 u83 83) u89 89),Z2994,Z2994⟩⟩,⟨⟨Z557,Z4094,Z557,Z557⟩,⟨(R u96 Z1547 96),Z4935,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),(R Z6969 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3189,(R Z7736 u99 99),Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4286,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5237,Z1770,Z1770⟩,⟨Z2427,(R Z7125 u89 89),Z2427,Z2427⟩,Z3412⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3675,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4530,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1988,Z6561,Z1988,Z1988⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7496 u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z375,Z3879,Z375,Z375⟩,⟨(R Z1409 u89 89),Z4738,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2176,(R Z6849 u99 99),Z2176,Z2176⟩,⟨Z3035,(R Z7605 u83 83),Z3035,Z3035⟩⟩,⟨⟨(R Z613 u74 74),Z4146,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1578 32),Z4971,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2328 77),Z7000,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3233,(R Z7765 u119 119),Z3233,Z3233⟩⟩,⟨⟨Z932,Z4338,Z932,Z932⟩,⟨Z1840,Z5592,Z1840,Z1840⟩,⟨(R u48 Z2464 48),Z7155,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3517,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1015 u52 52),Z4402,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1899,Z6081,Z1899,Z1899⟩,⟨(R u113 Z2517 113),(R (R Z7328 u83 83) u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨(R u96 Z1238 96),Z4598,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6729,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2862 u52 52),(R Z7532 u99 99),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z4014,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1451 96),Z4780,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2218,(R Z6892 u99 99),Z2218,Z2218⟩,⟨Z3105,(R Z7692 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u77 Z667 77),Z4206,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u32 Z1633 32),Z5071,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),(R Z7057 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7799 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1098 21),Z4452,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1946,Z6287,Z1946,Z1946⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7359,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z293,Z3829,Z293,Z293⟩,⟨(R u10 Z1315 10),Z4650,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u112 Z2076 112),(R Z6775 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,Z7560,Z2958,Z2958⟩⟩,⟨⟨Z529,Z4064,Z529,Z529⟩,⟨Z1519,Z4921,Z1519,Z1519⟩,⟨(R u48 Z2249 48),Z6954,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3153,(R (R Z7714 u89 89) u119 119),Z3153,Z3153⟩⟩,⟨⟨(R u77 Z761 77),Z4246,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1723,Z5214,Z1723,Z1723⟩,⟨Z2399,(R Z7099 u83 83),Z2399,Z2399⟩,⟨Z3375,(R Z7850 u119 119),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3651,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R Z1143 u85 85),Z4492,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1968,(R (R Z6416 u83 83) u99 99),Z1968,Z1968⟩,⟨(R u113 Z2712 113),(R Z7388 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z330,Z3866,Z330,Z330⟩,⟨Z1373,Z4706,Z1373,Z1373⟩,⟨Z2144,(R Z6816 u83 83),Z2144,Z2144⟩,⟨Z2998,(R Z7590 u83 83),Z2998,Z2998⟩⟩,⟨⟨(R Z564 u67 67),Z4102,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1557 96),Z4953,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),(R Z6984 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3193,Z7743,Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4298,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1775 51),Z5259,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2431 112),(R Z7133 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3684,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z4546,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z1993,(R Z6581 u99 99),Z1993,Z1993⟩,⟨Z2776,(R Z7512 u89 89),Z2776,Z2776⟩⟩,⟨⟨Z380,Z3883,Z380,Z380⟩,⟨Z1413,Z4745,Z1413,Z1413⟩,⟨(R Z2185 u74 74),(R Z6854 u99 99),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3049 u115 115),(R Z7613 u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u77 Z645 77),Z4162,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1582 32),Z4989,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,(R Z7007 u99 99),Z2332,Z2332⟩,⟨Z3249,(R Z7773 u99 99),Z3249,Z3249⟩⟩,⟨⟨Z942,Z4350,Z942,Z942⟩,⟨(R u116 Z1856 116),Z5632,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2472 112),(R Z7168 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3525,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u116 Z1030 116),Z4418,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1922,(R Z6127 u89 89),Z1922,Z1922⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7343 u89 89),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨(R Z268 u2 2),Z3761,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1245 96),Z4614,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6737 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z2878 116),(R Z7537 u99 99),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u10 Z475 10),Z4024,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1458 96),Z4905,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,Z6899,Z2228,Z2228⟩,⟨Z3121,(R Z7696 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z671,Z4216,Z671,Z671⟩,⟨(R u32 Z1642 32),Z5163,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2363 48),Z7066,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3323,Z7811,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1105 21),Z4462,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1953,(R Z6365 u99 99),Z1953,Z1953⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7365 u99 99),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z298,Z3842,Z298,Z298⟩,⟨(R u10 Z1327 10),Z4662,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6795 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7564,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z534 u9 9),Z4072,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1523 32),Z4926,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z6958,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,(R Z7726 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u77 Z765 77),Z4258,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5218,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R Z7104 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3385⟩⟩,⟨⟨⟨Z181,Z3660,Z181,Z181⟩,⟨Z1148,Z4506,Z1148,Z1148⟩,⟨Z1972,(R (R Z6436 u83 83) u119 119),Z1972,Z1972⟩,⟨Z2734,(R Z7394 u119 119),Z2734,Z2734⟩⟩,⟨⟨Z346,Z3871,Z346,Z346⟩,⟨Z1378,Z4722,Z1378,Z1378⟩,⟨(R u10 Z2152 10),(R Z6832 u89 89),(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R u51 Z3008 51),(R Z7595 u83 83),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u10 Z569 10),Z4118,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u96 Z1561 96),Z4959,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2301,(R Z6989 u89 89),Z2301,Z2301⟩,⟨Z3206,Z7749,Z3206,Z3206⟩⟩,⟨⟨Z894,Z4314,Z894,Z894⟩,⟨(R Z1787 u33 33),Z5416,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2435 112),(R Z7140 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3701,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1209 32),Z4558,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z6633,Z2007,Z2007⟩,⟨Z2783,(R Z7517 u89 89),Z2783,Z2783⟩⟩,⟨⟨Z386,Z3974,Z386,Z386⟩,⟨(R u32 Z1420 32),Z4761,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R Z6859 u119 119),Z2189,Z2189⟩,⟨Z3075,(R (R Z7623 u83 83) u119 119),Z3075,Z3075⟩⟩,⟨⟨(R u77 Z650 77),Z4174,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1602 96),Z5005,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2336 77),Z7014,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R Z3258 u119 119),(R (R Z7778 u99 99) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u51 Z954 51),Z4366,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u116 Z1860 116),Z5641,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2476 112),Z7310,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3557,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u83 83),Z4430,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1929,(R Z6153 u119 119),Z1929,Z1929⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z7348 u89 89),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z275,Z3810,Z275,Z275⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4626,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6745,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u119 119),Z7543,(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4042,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1473,Z4910,Z1473,Z1473⟩,⟨(R Z2237 u99 99),Z6927,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3132,(R (R (R Z7701 u89 89) u99 99) u119 119),Z3132,Z3132⟩⟩,⟨⟨(R u77 Z707 77),Z4224,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1648 96),Z5198,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),(R Z7086 u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,Z7824,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z150,Z3620,Z150,Z150⟩,⟨Z1133,Z4470,Z1133,Z1133⟩,⟨Z1957,Z6389,Z1957,Z1957⟩,⟨(R u116 Z2672 116),(R Z7369 u99 99),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z310,Z3854,Z310,Z310⟩,⟨(R Z1355 u89 89),Z4670,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2116,Z6804,Z2116,Z2116⟩,⟨Z2985,(R (R (R Z7579 u83 83) u89 89) u99 99),Z2985,Z2985⟩⟩,⟨⟨Z544,Z4082,Z544,Z544⟩,⟨(R u32 Z1533 32),Z4930,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),(R Z6963 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3180,(R Z7731 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z775,Z4274,Z775,Z775⟩,⟨Z1760,Z5226,Z1760,Z1760⟩,⟨(R u48 Z2408 48),(R (R Z7119 u89 89) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3393⟩⟩,⟨⟨⟨Z186,Z3670,Z186,Z186⟩,⟨(R u21 Z1160 21),Z4522,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1976,(R Z6525 u89 89),Z1976,Z1976⟩,⟨Z2754,(R (R Z7490 u83 83) u89 89),Z2754,Z2754⟩⟩,⟨⟨(R Z352 u67 67),Z3875,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1396,Z4734,Z1396,Z1396⟩,⟨Z2165,(R Z6839 u99 99),Z2165,Z2165⟩,⟨Z3018,(R (R (R Z7601 u83 83) u99 99) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z600,Z4130,Z600,Z600⟩,⟨(R u32 Z1574 32),Z4963,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2318 u13 13),Z6996,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3211,(R Z7759 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4324,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R u48 Z2456 48),(R Z7144 u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1216 32),Z4574,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2026 u99 99) u119 119),Z6717,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u51 Z2793 51),(R Z7521 u89 89),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z395,Z3984,Z395,Z395⟩,⟨(R u32 Z1430 32),Z4770,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2202,(R Z6878 u119 119),Z2202,Z2202⟩,⟨Z3081,(R (R Z7628 u83 83) u119 119),Z3081,Z3081⟩⟩,⟨⟨(R u77 Z654 77),Z4190,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1606 96),Z5062,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2340 77),(R Z7027 u119 119),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨(R Z3262 u119 119),(R Z7788 u99 99),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z989,Z4382,Z989,Z989⟩,⟨Z1871,Z5955,Z1871,Z1871⟩,⟨(R u112 Z2483 112),Z7315,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44337 ok44337)
