import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20421 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9002902898769591320590) (lf 1138821) (lf 1138821)) (node (lf 12685058221) (lf 137452510462026) (lf 12685058221) (lf 12685058221)) (lf 16846315731) (lf 1135006073083625524)) (node (node (lf 1243022086335823893) (lf 84665750994966) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 48933166948361) (lf 14020102025499227619388) (lf 9371927861033094037534)) (node (node (lf 10671571086) (lf 1108019656671526934) (lf 10671571086) (lf 10671571086)) (lf 16443416725) (lf 3293509) (lf 1071947978161569800)) (node (node (lf 168229171789875) (lf 1098987168514752548) (lf 168229171789875) (lf 168229171789875)) (lf 1621361844068098120) (lf 734172511369134104) (lf 115458116829196))) (node (node (node (lf 188431) (lf 693635708891643924) (lf 188431) (lf 188431)) (node (lf 17114325179) (lf 909834881834975282) (lf 17114325179) (lf 17114325179)) (lf 9298262528114529304756) (lf 963880282359513160)) (node (node (lf 47832447000599) (lf 137447141048342) (lf 47832447000599) (lf 47832447000599)) (lf 8634058123378647646346) (lf 3187075) (lf 693631310173929480)) (node (node (lf 100617059377319) (lf 108861986488346) (lf 100617059377319) (lf 100617059377319)) (lf 1794139) (lf 3440993) (lf 115454224252936)) (node (node (lf 31339772796967) (lf 130853024677926) (lf 31339772796967) (lf 31339772796967)) (lf 1925227) (lf 837759151358033948) (lf 9224470992137856385036))) (node (node (node (lf 42334217805837) (lf 7453232284685629177876) (lf 42334217805837) (lf 42334217805837)) (node (lf 1663171) (lf 9224281871739832057924) (lf 1663171) (lf 1663171)) (lf 1117028513516011702) (lf 1135026963804553306)) (node (node (lf 50031738724379) (lf 16509747222) (lf 50031738724379) (lf 50031738724379)) (lf 113813078204559) (lf 3244315) (lf 9932275720)) (node (node (lf 3288703013) (lf 7453376403172240179226) (lf 3288703013) (lf 3288703013)) (lf 1126020317460381850) (lf 3178869) (lf 1071984262045827080)) (node (node (lf 8120639529) (lf 9003056034351061729318) (lf 8120639529) (lf 8120639529)) (lf 7583932461) (lf 837761900606865448) (lf 693632411296284686))) (node (node (node (lf 927837191354318991) (lf 909808493555761172) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8412634141899923931268) (lf 8781695125257353756746) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727731871803) (lf 9297996768450533867548)) (node (node (lf 15944730714125) (lf 1126007667169984534) (lf 15944730714125) (lf 15944730714125)) (lf 8929206032956583854226) (lf 3326245) (lf 137447140933640)) (node (node (lf 1450033) (lf 11140382756) (lf 1450033) (lf 1450033)) (lf 12987084340326780502048) (lf 3342715) (lf 693631310845132812)) (node (node (lf 138001528610971) (lf 130855037943876) (lf 138001528610971) (lf 138001528610971)) (lf 140203773255855) (lf 1080958479508570156) (lf 107761669537806)))) (node (node (node (node (lf 1335435) (lf 9224480000436622770190) (lf 1335435) (lf 1335435)) (node (lf 16980091053) (lf 135254024044626) (lf 16980091053) (lf 16980091053)) (lf 68727329169461) (lf 1116992774085738550)) (node (node (lf 117108525703317) (lf 1044919782924828694) (lf 117108525703317) (lf 117108525703317)) (lf 15570903236) (lf 2089087) (lf 9297969753449839362088)) (node (node (lf 270367) (lf 909811792090529818) (lf 270367) (lf 270367)) (lf 47834326425623) (lf 3244363) (lf 13153894408)) (node (node (lf 33538661834789) (lf 1071967769371164708) (lf 33538661834789) (lf 33538661834789)) (lf 132506789388457) (lf 837759151089598488) (lf 137448349712396))) (node (node (node (lf 581671) (lf 8781343814799604269076) (lf 581671) (lf 581671)) (node (lf 17114325167) (lf 1126007667169984562) (lf 17114325167) (lf 17114325167)) (lf 69826975031351) (lf 981896879892283468)) (node (node (lf 5838921751) (lf 1071947978161569814) (lf 5838921751) (lf 5838921751)) (lf 42336231399437) (lf 3350935) (lf 693632409685573640)) (node (node (lf 1384489) (lf 130852219371546) (lf 1384489) (lf 1384489)) (lf 67626072694811) (lf 3228003) (lf 891820483057057800)) (node (node (lf 65424633258007) (lf 909818389160411174) (lf 65424633258007) (lf 65424633258007)) (lf 8255299691) (lf 1116982328255512604) (lf 7748299121773691174926))) (node (node (node (lf 6346382602072256233604) (lf 9932521492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 178125984563269) (lf 9076870048736472842308) (lf 178125984563269) (lf 178125984563269)) (lf 113643749955258445950812216) (lf 1144052854756982908)) (node (node (lf 102815008792731) (lf 111055640870934) (lf 102815008792731) (lf 102815008792731)) (lf 7583965201) (lf 3375389) (lf 1125981278890524680)) (node (node (lf 12617908397) (lf 9076689881661633511450) (lf 12617908397) (lf 12617908397)) (lf 1794205) (lf 3211639) (lf 78074720927756)) (node (node (lf 12416639129) (lf 13288128562) (lf 12416639129) (lf 12416639129)) (lf 1639371844128178220) (lf 1080956280485314600) (lf 9002704740385986658318))) (node (node (node (lf 97316511015053) (lf 9076689878363098628116) (lf 97316511015053) (lf 97316511015053)) (node (lf 5839069255) (lf 9003083080138081812562) (lf 5839069255) (lf 5839069255)) (lf 13946297033705294348346) (lf 9150359766565317345310)) (node (node (lf 86322065875085) (lf 1126008766681628694) (lf 86322065875085) (lf 86322065875085)) (lf 64327135158341) (lf 3195187) (lf 945840589646282760)) (node (node (lf 7583703057) (lf 13556596772) (lf 7583703057) (lf 7583703057)) (lf 1876131) (lf 3441021) (lf 9224065668171392303116)) (node (node (lf 137451705688218) (lf 111063962566726) (lf 137451705688218) (lf 137451705688218)) (lf 1144046262788145326) (lf 918829992434565166) (lf 127552879132686)))) (node (node (node (node (lf 10000375941) (lf 81367216078868) (lf 10000375941) (lf 10000375941)) (node (lf 4228341815) (lf 135255500439656) (lf 4228341815) (lf 4228341815)) (lf 139104933028053) (lf 963872585778118714)) (node (node (lf 117110136348821) (lf 1125984577425457174) (lf 117110136348821) (lf 117110136348821)) (lf 12175328519692063703115) (lf 140204310388927) (lf 8043618184630142189620)) (node (node (lf 1368227) (lf 91269800181786) (lf 1368227) (lf 1368227)) (lf 14430126278) (lf 3162451) (lf 15570108424)) (node (node (lf 64324987297813) (lf 1126015363751493668) (lf 64324987297813) (lf 64324987297813)) (lf 136905372803273) (lf 981874339165716504) (lf 7453367388276404027404))) (node (node (node (lf 10403029131) (lf 882786895388770324) (lf 10403029131) (lf 10403029131)) (node (lf 1564857) (lf 1126008766681628722) (lf 1564857) (lf 1564857)) (lf 140204444672215) (lf 1144026466477916236)) (node (node (lf 84628054252200188107210760) (lf 409622) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 13758980293) (lf 3178773) (lf 891790796242665480)) (node (node (lf 57727112224777) (lf 891797393312727066) (lf 57727112224777) (lf 57727112224777)) (lf 14698569883) (lf 3178857) (lf 1071965570347876360)) (node (node (lf 104465954168998) (lf 7748524314949199642662) (lf 104465954168998) (lf 104465954168998)) (lf 16040943819) (lf 810737553727979550) (lf 945833992576483342))) (node (node (node (lf 25840603766799) (lf 115458653700116) (lf 25840603766799) (lf 25840603766799)) (node (lf 125907840344261) (lf 9224281872839343685702) (lf 125907840344261) (lf 125907840344261)) (lf 136905641238713) (lf 9297933711458680799248)) (node (node (lf 120409073901723) (lf 135247849472022) (lf 120409073901723) (lf 120409073901723)) (lf 185823505580115) (lf 3490077) (lf 180232)) (node (node (lf 61026049777679) (lf 8781559990880253329434) (lf 61026049777679) (lf 61026049777679)) (lf 2072781) (lf 3424633) (lf 81373255860236)) (node (node (lf 16711622837) (lf 15972810802) (lf 16711622837) (lf 16711622837)) (lf 13503584177088541573198) (lf 819749701120606252) (lf 909805195020763150))) (node (node (node (lf 11812348044) (lf 8560235087493820203028) (lf 11812348044) (lf 11812348044)) (lf 113263121064130) (lf 9372081034555501134042) (lf 8043591150937750011934)) (node (node (lf 10537312397) (lf 1126010965704917014) (lf 10537312397) (lf 10537312397)) (lf 14295916741) (lf 3326259) (lf 108856349065224)) (node (node (lf 16174686383) (lf 16509747236) (lf 16174686383) (lf 16174686383)) (lf 1089999767986520226) (lf 734170311808974864) (lf 909804095509135372)) (node (node (lf 8389107771) (lf 134153707094086) (lf 8389107771) (lf 8389107771)) (lf 16175186096) (lf 837768497676632116) (lf 137448483930126)))) (node (node (node (node (lf 122889) (lf 1044916484389912596) (lf 122889) (lf 122889)) (node (lf 8523341855) (lf 137454926381166) (lf 8523341855) (lf 8523341855)) (lf 9298276040563618513108) (lf 1116994973108994106)) (node (node (lf 7822230218758660702340) (lf 111055640756246) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 129207314800843) (lf 140204243271870) (lf 9371927876426256826426)) (node (node (lf 160532187676709) (lf 9076545766473557393434) (lf 160532187676709) (lf 160532187676709)) (lf 5973401625) (lf 3342675) (lf 16778215432)) (node (node (lf 134153036562613) (lf 108862791794726) (lf 134153036562613) (lf 134153036562613)) (lf 1117024664621449416) (lf 774708756574732316) (lf 7748542315054057996300))) (node (node (node (lf 13624369291) (lf 1098959680723779604) (lf 13624369291) (lf 13624369291)) (node (lf 1515697) (lf 1044950569250865202) (lf 1515697) (lf 1515697)) (lf 135805995245751) (lf 981902377450422358)) (node (node (lf 1507481) (lf 14093533206) (lf 1507481) (lf 1507481)) (lf 112713499443340) (lf 3277079) (lf 1125977980355592200)) (node (node (lf 127555161366694) (lf 1125984577425653786) (lf 127555161366694) (lf 127555161366694)) (lf 138003407855819) (lf 3244397) (lf 945866977925742600)) (node (node (lf 135252682399910) (lf 9002920926362240368678) (lf 135252682399910) (lf 135252682399910)) (lf 8389484589) (lf 981874339568369694) (lf 1107963581577740302))) (node (node (node (lf 113811198828687) (lf 135249863294996) (lf 113811198828687) (lf 113811198828687)) (node (lf 117111747289221) (lf 9224471024023693590598) (lf 117111747289221) (lf 117111747289221)) (lf 136905574121656) (lf 9371657643955939688476)) (node (node (lf 8043618172539944263818) (lf 945863679390810134) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 133605092909203) (lf 3195173) (lf 115454224023560)) (node (node (lf 105015105872015) (lf 9076743924857162055706) (lf 105015105872015) (lf 105015105872015)) (lf 6376087639) (lf 3219847) (lf 76968230043660)) (node (node (lf 1531963) (lf 108864805060676) (lf 1531963) (lf 1531963)) (lf 140203907735759) (lf 927836092177694764) (lf 7748380186566983991310))) (node (node (node (lf 115459056894099) (lf 9003083046053221351444) (lf 115459056894099) (lf 115459056894099)) (lf 57729259987013) (lf 9298289549712696230074) (lf 7822338308443889827870)) (node (node (lf 86441664369572614550798350) (lf 1108013059601661974) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 117112149942421) (lf 3506497) (lf 137447141048328)) (node (node (lf 16174686377) (lf 137447141163044) (lf 16174686377) (lf 16174686377)) (lf 134155989721284) (lf 918823943845543952) (lf 9395650572)) (node (node (lf 12685107381) (lf 127556905664586) (lf 12685107381) (lf 12685107381)) (lf 16846332147) (lf 963869287243235380) (lf 1107963581577969678))))) (node (node (node (node (node (lf 1204357) (lf 7748542316153569624078) (lf 1204357) (lf 1204357)) (node (lf 12685058205) (lf 127557442535506) (lf 12685058205) (lf 12685058205)) (lf 2007157) (lf 837769597188259894)) (node (node (lf 1243039680132481045) (lf 882790193923571734) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 57729259970569) (lf 16980599029) (lf 9298239963929923944478)) (node (node (lf 12751986842) (lf 10335059994) (lf 12751986842) (lf 12751986842)) (lf 134704470204565) (lf 3342661) (lf 1098969576328445960)) (node (node (lf 168229171806259) (lf 1126008766681628708) (lf 168229171806259) (lf 168229171806259)) (lf 1621361844068098088) (lf 756694357796782104) (lf 130851279847436))) (node (node (node (lf 319503) (lf 84672327663636) (lf 319503) (lf 319503)) (node (lf 12819292319) (lf 945863679390810162) (lf 12819292319) (lf 12819292319)) (lf 9298276040562678857908) (lf 981894680869027912)) (node (node (lf 3691241495) (lf 11140382742) (lf 3691241495) (lf 3691241495)) (lf 8634058124478159274122) (lf 3252619) (lf 76968229961736)) (node (node (lf 95668787273890) (lf 111061009776666) (lf 95668787273890) (lf 95668787273890)) (lf 52232909905947) (lf 3514795) (lf 130849266089992)) (node (node (lf 34638307680279) (lf 134151559610406) (lf 34638307680279) (lf 34638307680279)) (lf 909419) (lf 918823944650850332) (lf 5682263785514463297550))) (node (node (node (lf 86321394720901) (lf 8560036929110215540756) (lf 86321394720901) (lf 86321394720901)) (node (lf 1728707) (lf 9224317900536851087428) (lf 1728707) (lf 1728707)) (lf 1144050111280234678) (lf 1144034163059310682)) (node (node (lf 50031738740763) (lf 16778215446) (lf 50031738740763) (lf 50031738740763)) (lf 131405532717199) (lf 3277083) (lf 81367216062472)) (node (node (lf 4094009381) (lf 7748524308352129875994) (lf 4094009381) (lf 4094009381)) (lf 1794261) (lf 3277173) (lf 1108013059601661960)) (node (node (lf 8120639513) (lf 9003083055948826001446) (lf 8120639513) (lf 8120639513)) (lf 8389238829) (lf 918826693899681832) (lf 7748326143371455447054))) (node (node (node (lf 927837191354310794) (lf 1098959680723894292) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8412670170696942895236) (lf 9003083075740035301450) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69827243499579) (lf 9371783744745506291740)) (node (node (lf 10478020867438799962132) (lf 945864778902454294) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 8929206034056095482002) (lf 3359023) (lf 84664811470856)) (node (node (lf 3288719405) (lf 409636) (lf 3288719405) (lf 3288719405)) (lf 2900074) (lf 3375485) (lf 84671790792716)) (node (node (lf 104466222637210) (lf 134153572876356) (lf 104466222637210) (lf 104466222637210)) (lf 1144046262788374734) (lf 1116987276527599660) (lf 108861181181966)))) (node (node (node (node (lf 1335443) (lf 693635708220522516) (lf 1335443) (lf 1335443)) (node (lf 16980091037) (lf 137453047332946) (lf 16980091037) (lf 16980091037)) (lf 1675407239156768820) (lf 1135007172595253302)) (node (node (lf 117110136316053) (lf 1071941381091704854) (lf 117110136316053) (lf 117110136316053)) (lf 1663051) (lf 69827243729007) (lf 8043618180232095678508)) (node (node (lf 270365) (lf 945840589646364698) (lf 270365) (lf 270365)) (lf 65426781003799) (lf 3260747) (lf 13288128520)) (node (node (lf 29140480991253) (lf 1098989367538040868) (lf 29140480991253) (lf 29140480991253)) (lf 136904835899593) (lf 878304192119652376) (lf 882782497342373900))) (node (node (node (lf 22541666230281) (lf 9002704743684521541652) (lf 22541666230281) (lf 22541666230281)) (node (lf 17114325151) (lf 1071965570347876402) (lf 17114325151) (lf 17114325151)) (lf 1684415537923154006) (lf 1080976071694614604)) (node (node (lf 10256777044239291973655) (lf 1098969576328445974) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 5167996941) (lf 3449251) (lf 78067741605896)) (node (node (lf 31338833174565) (lf 134150754304026) (lf 31338833174565) (lf 31338833174565)) (lf 67626072629275) (lf 3260771) (lf 909834881834975240)) (node (node (lf 65424633159703) (lf 945847186716246054) (lf 65424633159703) (lf 65424633159703)) (lf 7449960523) (lf 1134996726765027356) (lf 8559955861018387841038))) (node (node (node (lf 7526974222789667537028) (lf 107762072190996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 178126521434181) (lf 7748542346939895201862) (lf 178126521434181) (lf 178126521434181)) (lf 113643749955258445145505848) (lf 6346391609265000529936)) (node (node (lf 120407194837147) (lf 115454224252950) (lf 120407194837147) (lf 120407194837147)) (lf 1728595) (lf 3391773) (lf 84664140349448)) (node (node (lf 11812577420) (lf 9224263834251578359834) (lf 11812577420) (lf 11812577420)) (lf 1745101) (lf 3252619) (lf 666609712141336588)) (node (node (lf 16711622839) (lf 13556596786) (lf 16711622839) (lf 16711622839)) (lf 1639378441197944876) (lf 1134999476013858856) (lf 747675606019506190))) (node (node (node (lf 9731948684) (lf 7748542319452104507412) (lf 9731948684) (lf 9731948684)) (node (lf 5839118407) (lf 9076897093423981297774) (lf 5839118407) (lf 5839118407)) (lf 13946306040904549089338) (lf 9297933719155262193694)) (node (node (lf 103914386186389) (lf 1071967769371164694) (lf 103914386186389) (lf 103914386186389)) (lf 46734814781461) (lf 3227955) (lf 1098962979258581000)) (node (node (lf 11879702701) (lf 14093533220) (lf 11879702701) (lf 11879702701)) (lf 1990891) (lf 3506557) (lf 9395535884)) (node (node (lf 1548349) (lf 115462009143366) (lf 1548349) (lf 1548349)) (lf 1144045712696787118) (lf 981880387217866798) (lf 130851414065166)))) (node (node (node (node (lf 13221601413) (lf 882786895388655636) (lf 13221601413) (lf 13221601413)) (node (lf 4228341807) (lf 137454523727976) (lf 4228341807) (lf 4228341807)) (lf 139104933028021) (lf 981886984287633466)) (node (node (lf 6641530511650192507012) (lf 294934) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1486246156383649867) (lf 140204511772910) (lf 9297996781644673400884)) (node (node (lf 29140078370853) (lf 7305658335394219212826) (lf 29140078370853) (lf 29140078370853)) (lf 16510542034) (lf 3227987) (lf 15972810760)) (node (node (lf 134702591025301) (lf 1126034055449444388) (lf 134702591025301) (lf 134702591025301)) (lf 136905372803241) (lf 1134996726496591896) (lf 7748515293456293724172))) (node (node (node (lf 13624254603) (lf 891794094777729044) (lf 13624254603) (lf 13624254603)) (node (lf 1564849) (lf 945866977925742642) (lf 1564849) (lf 1564849)) (lf 140204444672183) (lf 981897979403911246)) (node (node (lf 84628054252200188107194376) (lf 13153894422) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 112713566560397) (lf 3277077) (lf 945833992576417800)) (node (node (lf 128104984289447) (lf 909811792090644506) (lf 128104984289447) (lf 128104984289447)) (lf 16846119115) (lf 3211625) (lf 1098987168514752520)) (node (node (lf 1107989974287311014) (lf 9002902911963730853926) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16846250187) (lf 837759151492251678) (lf 1044913185855029262))) (node (node (node (lf 43433863553039) (lf 127553281785876) (lf 43433863553039) (lf 43433863553039)) (node (lf 112713432342661) (lf 9002956972751445442630) (lf 112713432342661) (lf 112713432342661)) (lf 136905708437736) (lf 6641584554839210524696)) (node (node (lf 6862900449933387776138) (lf 137447141163030) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 185823505596499) (lf 3359007) (lf 107756703105032)) (node (node (lf 11142328850567662002190) (lf 9002920919765170602010) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 1679517) (lf 3449251) (lf 7231790286609372577804)) (node (node (lf 12416524441) (lf 16375513138) (lf 12416524441) (lf 12416524441)) (lf 13503584177088541573166) (lf 837764099630121004) (lf 1071934784022020110))) (node (node (node (lf 10403094675) (lf 9002956945263654748180) (lf 10403094675) (lf 10403094675)) (lf 117661167575234) (lf 9372081034555501134010) (lf 8043618172535514284062)) (node (node (lf 1302559) (lf 1098993765584617494) (lf 1302559) (lf 1302559)) (lf 16443416787) (lf 3350935) (lf 111055640756232)) (node (node (lf 11879686289) (lf 16778215460) (lf 11879686289) (lf 11879686289)) (lf 16443580645) (lf 756694357259911184) (lf 1098955282677268492)) (node (node (lf 4094009373) (lf 135253218738246) (lf 4094009373) (lf 4094009373)) (lf 132507124957360) (lf 900818892459933748) (lf 909805195020877838)))) (node (node (node (node (lf 188425) (lf 1071938082556788756) (lf 188425) (lf 188425)) (node (lf 12819325111) (lf 135256305746036) (lf 12819325111) (lf 12819325111)) (lf 9298276040563618513076) (lf 1135009371618508858)) (node (node (lf 7822230220957683957892) (lf 115454224138262) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8634058124478226456770) (lf 1056895) (lf 9396297740)) (node (node (lf 1368103) (lf 9224119719063502241818) (lf 1368103) (lf 1368103)) (lf 8120901717) (lf 3359063) (lf 107756703334408)) (node (node (lf 134152768102548) (lf 111061815083046) (lf 134152768102548) (lf 134152768102548)) (lf 1117024664621449384) (lf 783715955829489692) (lf 8560199054298754662412))) (node (node (node (lf 1155085) (lf 1125981278890655764) (lf 1155085) (lf 1155085)) (node (lf 104466222612656) (lf 1098993765584617522) (lf 104466222612656) (lf 104466222612656)) (lf 140204310192311) (lf 1135024764781297750)) (node (node (lf 1269787) (lf 15570108438) (lf 1269787) (lf 1269787)) (lf 1695823) (lf 3408153) (lf 81365337014280)) (node (node (lf 127555698237606) (lf 7453367395972985421850) (lf 127555698237606) (lf 127555698237606)) (lf 120410684874907) (lf 3211631) (lf 1098989367538040840)) (node (node (lf 1515577) (lf 9224281855247157641254) (lf 1515577) (lf 1515577)) (lf 7181279277) (lf 1134996726899245086) (lf 1125977980355657742))) (node (node (node (lf 783713206245908618) (lf 137448886583316) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 125907840311429) (lf 8560235117180634153034) (lf 125907840311429) (lf 125907840311429)) (lf 2056315) (lf 6641584557038233780252)) (node (node (lf 8043618171440365453450) (lf 1071964470836232214) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8929206034056162730178) (lf 3227941) (lf 127550328324104)) (node (node (lf 131404458746023) (lf 9224317877447106904090) (lf 131404458746023) (lf 131404458746023)) (lf 6376087583) (lf 3244411) (lf 9395421196)) (node (node (lf 67624193450035) (lf 111063828348996) (lf 67624193450035) (lf 67624193450035)) (lf 140203907735727) (lf 954857689941966892) (lf 9002758783581515202574))) (node (node (node (lf 1220629) (lf 9224443974938138624020) (lf 1220629) (lf 1220629)) (lf 40136939708425) (lf 9372076526007534436538) (lf 9150503881753393463326)) (node (node (lf 86441664369572614550765582) (lf 1126027458379579414) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 134704470319253) (lf 3178821) (lf 11140382728)) (node (node (lf 16174686353) (lf 945863679390810148) (lf 16174686353) (lf 16174686353)) (lf 1908841) (lf 954852740864573456) (lf 107761535320076)) (node (node (lf 12685107373) (lf 130855440597066) (lf 12685107373) (lf 12685107373)) (lf 16443662547) (lf 981883685752750132) (lf 1125977980355887118))))) (node (node (node (node (node (lf 1335429) (lf 8781596013080202592270) (lf 1335429) (lf 1335429)) (node (lf 16980091061) (lf 130855977467986) (lf 16980091061) (lf 16980091061)) (lf 68727597867093) (lf 918834390481076278)) (node (node (lf 1243039680132513813) (lf 891797393312530454) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 128106595147973) (lf 16980549821) (lf 7527082322370501181480)) (node (node (lf 104464276209806) (lf 84665751076890) (lf 104464276209806) (lf 104464276209806)) (lf 1761367) (lf 3293511) (lf 1107976775717404680)) (node (node (lf 1482805) (lf 945866977925742628) (lf 1482805) (lf 1482805)) (lf 1621357445551554600) (lf 774708756306296856) (lf 134149814779916))) (node (node (node (lf 319511) (lf 693635709831168020) (lf 319511) (lf 319511)) (node (lf 17114325175) (lf 1071964470836232242) (lf 17114325175) (lf 17114325175)) (lf 2023543) (lf 954875282128011340)) (node (node (lf 5838725143) (lf 909818389160312854) (lf 5838725143) (lf 5838725143)) (lf 1679437) (lf 3285391) (lf 9395339272)) (node (node (lf 100066833784994) (lf 115459056353306) (lf 100066833784994) (lf 100066833784994)) (lf 67626072694859) (lf 3162467) (lf 134148203626504)) (node (node (lf 30239992635415) (lf 135251071254566) (lf 30239992635415) (lf 30239992635415)) (lf 1007723) (lf 954852741669879836) (lf 81373390077966))) (node (node (node (lf 95117487743109) (lf 8781397857995132813332) (lf 95117487743109) (lf 95117487743109)) (node (lf 1613893) (lf 8781695121958818873412) (lf 1613893) (lf 1613893)) (lf 2039929) (lf 1135039058432458864)) (node (node (lf 1270064576834273307) (lf 107756703334422) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 131405532684431) (lf 3293467) (lf 945837291111350280)) (node (node (lf 3020201997) (lf 8560181047596826542106) (lf 3020201997) (lf 3020201997)) (lf 1794253) (lf 3309941) (lf 1126027458379579400)) (node (node (lf 12416639157) (lf 9224471006431507546150) (lf 12416639157) (lf 12416639157)) (lf 1639378441600843852) (lf 954855490918711336) (lf 8559982882616152113166))) (node (node (node (lf 9346855575561) (lf 8560181044298291658772) (lf 9346855575561) (lf 9346855575561)) (node (lf 8412670172895966150788) (lf 9224444004624952574026) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13946306041455445885018) (lf 9371927859933582409756)) (node (node (lf 10478020867438799962124) (lf 1071965570347876374) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1744981) (lf 3506479) (lf 10334978056)) (node (node (lf 3288703017) (lf 13153894436) (lf 3288703017) (lf 3288703017)) (lf 1925349) (lf 3391869) (lf 7453178237092054122508)) (node (node (lf 137451705696443) (lf 135253084520516) (lf 137451705696443) (lf 137451705696443)) (lf 1144046262788374702) (lf 1135001675037114412) (lf 111060204470286)))) (node (node (node (node (lf 1597587) (lf 81366276554772) (lf 1597587) (lf 1597587)) (node (lf 9298010295745849426076) (lf 130857453863016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1675405039931916340) (lf 918836589504331834)) (node (node (lf 99516339626117) (lf 1098962979258581014) (lf 99516339626117) (lf 99516339626117)) (lf 50033081294923) (lf 115457138711704186097745982) (lf 9298140892434703007788)) (node (node (lf 270361) (lf 1098962979258662938) (lf 270361) (lf 270361)) (lf 103367511432038939215151126) (lf 3293515) (lf 13556596744)) (node (node (lf 64324987412517) (lf 1126010965704917028) (lf 64324987412517) (lf 64324987412517)) (lf 136904835899561) (lf 918823944382414872) (lf 909804095509250060))) (node (node (node (lf 40134926082057) (lf 9076491719979493965844) (lf 40134926082057) (lf 40134926082057)) (node (lf 96718788214909369626001440) (lf 1098987168514752562) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1684412239320891446) (lf 1117004868713644108)) (node (node (lf 13745439023113) (lf 1107976775717404694) (lf 13745439023113) (lf 13745439023113)) (lf 5436448837) (lf 3482023) (lf 747675606019325960)) (node (node (lf 22542605918217) (lf 135250265948186) (lf 22542605918217) (lf 22542605918217)) (lf 14698569931) (lf 3309923) (lf 909835981346619400)) (node (node (lf 135802102669479) (lf 1071947978161668134) (lf 135802102669479) (lf 135802102669479)) (lf 8255266891) (lf 1144003926019784732) (lf 9002677718788222386190))) (node (node (node (lf 7527046286980775231620) (lf 108861583835156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 178126521466949) (lf 8781560015069509140550) (lf 178126521466949) (lf 178126521466949)) (lf 113643749955257345633878072) (lf 7526983229984559317008)) (node (node (lf 102815008776339) (lf 130849266090006) (lf 102815008776339) (lf 102815008776339)) (lf 50033618231379) (lf 3440925) (lf 2416099336)) (node (node (lf 12617883788) (lf 7748542322750639390746) (lf 12617883788) (lf 12617883788)) (lf 2072789) (lf 3277175) (lf 5682263784414951669772)) (node (node (lf 12416622761) (lf 14093533234) (lf 12416622761) (lf 12416622761)) (lf 1957999) (lf 783720904101576748) (lf 9529753614))) (node (node (node (lf 96766755192972) (lf 8560199058696801173524) (lf 96766755192972) (lf 96766755192972)) (lf 1468220762757857351) (lf 140204578791611) (lf 9297942726354516951070)) (node (node (lf 10537361557) (lf 1098989367538040854) (lf 10537361557) (lf 10537361557)) (lf 64327135158293) (lf 3277107) (lf 294920)) (node (node (lf 11879702697) (lf 15972810788) (lf 11879702697) (lf 11879702697)) (lf 1925283) (lf 3359103) (lf 76969169682444)) (node (node (lf 4094124077) (lf 127556637229126) (lf 4094124077) (lf 4094124077)) (lf 1974385) (lf 1080959579020197934) (lf 134149948997646)))) (node (node (node (node (lf 13221666949) (lf 891794094777614356) (lf 13221666949) (lf 13221666949)) (node (lf 4228341791) (lf 134156391448686) (lf 4228341791) (lf 4228341791)) (lf 136905641074869) (lf 981891933633462330)) (node (node (lf 7822122132367603810436) (lf 3355738134) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1486246157188956235) (lf 140204511772862) (lf 8855419042361449857082)) (node (node (lf 160531650773029) (lf 7453232287984164061210) (lf 160531650773029) (lf 160531650773029)) (lf 16510542022) (lf 3277139) (lf 16375513096)) (node (node (lf 134702859460757) (lf 11140481062) (lf 134702859460757) (lf 134702859460757)) (lf 132506789159081) (lf 734173611149213724) (lf 9002893890470824935436))) (node (node (node (lf 10403045515) (lf 909808493555646484) (lf 10403045515) (lf 10403045515)) (node (lf 1548473) (lf 1071967769371164722) (lf 1548473) (lf 1548473)) (lf 136905775308983) (lf 981901277938794580)) (node (node (lf 1253524) (lf 13288128534) (lf 1253524) (lf 1253524)) (lf 13758980237) (lf 3293461) (lf 1044913185854963720)) (node (node (lf 128105521160359) (lf 1044919782925025306) (lf 128105521160359) (lf 128105521160359)) (lf 14698504347) (lf 3342697) (lf 1107994367903711240)) (node (node (lf 135252682408119) (lf 9224263840848648126502) (lf 135252682408119) (lf 135252682408119)) (lf 137454927306954) (lf 878304192522305566) (lf 1071934784021905422))) (node (node (node (lf 43433863667727) (lf 130851816718356) (lf 43433863667727) (lf 43433863667727)) (node (lf 125908377215173) (lf 9224317901636362715206) (lf 125908377215173) (lf 125908377215173)) (lf 136905708437688) (lf 6641539521041959993372)) (node (node (lf 8043492070650799079562) (lf 891820483057057814) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 120410953392339) (lf 3490079) (lf 108856348950536)) (node (node (lf 11142328850567594819598) (lf 8560235090792355086362) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 2072733) (lf 3506553) (lf 7453151215494289850380)) (node (node (lf 16711622825) (lf 16509747250) (lf 16711622825) (lf 16711622825)) (lf 13503521126143666798638) (lf 900814494413422636) (lf 91268994875406))) (node (node (node (lf 14161191059) (lf 9076743921558627172372) (lf 14161191059) (lf 14161191059)) (lf 117661570228418) (lf 9372081034555501002938) (lf 9297996769550045495326)) (node (node (lf 17044242358287) (lf 1071984262045827094) (lf 17044242358287) (lf 17044242358287)) (lf 14295916693) (lf 3408193) (lf 115454224138248)) (node (node (lf 16174686381) (lf 108856349179940) (lf 16174686381) (lf 16174686381)) (lf 15638241477) (lf 774708755769425936) (lf 91268860657676)) (node (node (lf 8389107757) (lf 137452242026566) (lf 8389107757) (lf 8389107757)) (lf 16175136944) (lf 918833290969448500) (lf 945833992576712718)))) (node (node (node (node (lf 319497) (lf 1098959680723664916) (lf 319497) (lf 319497)) (node (lf 12819325103) (lf 137455329034356) (lf 12819325103) (lf 12819325103)) (lf 9298276040563618382004) (lf 1144016570873266234)) (node (node (lf 7822230220957885309060) (lf 130849265975318) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8043708269824413548682) (lf 1056893) (lf 11141128230)) (node (node (lf 30239724216359) (lf 10335174682) (lf 30239724216359) (lf 30239724216359)) (lf 5973385241) (lf 3318163) (lf 108856349179912)) (node (node (lf 134153036538004) (lf 115459861659686) (lf 134153036538004) (lf 134153036538004)) (lf 1080992018976014504) (lf 810737553593761820) (lf 9002920912068589207564))) (node (node (node (lf 24740957921293) (lf 91269397528596) (lf 24740957921293) (lf 24740957921293)) (node (lf 1614019) (lf 1126015363751493682) (lf 1614019) (lf 1614019)) (lf 1144050661371822294) (lf 1080983768276009050)) (node (node (lf 32437673631771) (lf 15972810774) (lf 32437673631771) (lf 32437673631771)) (lf 61028197556295) (lf 3424537) (lf 81366276538376)) (node (node (lf 127555698294953) (lf 7748515301152875118618) (lf 127555698294953) (lf 127555698294953)) (lf 138003407855771) (lf 3244399) (lf 1107996566926999560)) (node (node (lf 3825655849) (lf 9224317884044176670758) (lf 3825655849) (lf 3825655849)) (lf 8389533773) (lf 774711505823563816) (lf 6125012664882062114830))) (node (node (node (lf 927828394321764490) (lf 882786895388885012) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8412670172896167502018) (lf 8781596046065551425610) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 69827377979483) (lf 6862999529118679597084)) (node (node (lf 8043618172539877081226) (lf 1098986069003108374) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8043744303020015894674) (lf 3260709) (lf 134148203397128)) (node (node (lf 131403384938639) (lf 9224443978236673507354) (lf 131403384938639) (lf 131403384938639)) (lf 6376054815) (lf 3277179) (lf 882782497342144524)) (node (node (lf 67623924949019) (lf 115461874925636) (lf 67623924949019) (lf 67623924949019)) (lf 132507191861423) (lf 963864889196724268) (lf 9224119712466432475150))) (node (node (node (lf 46731190542357) (lf 84664811470870) (lf 46731190542357) (lf 46731190542357)) (lf 57729796874309) (lf 2072701) (lf 9298077834343338311710)) (node (node (lf 105014032031887) (lf 1099009158747635734) (lf 105014032031887) (lf 105014032031887)) (lf 16443416773) (lf 3227973) (lf 945847186716147720)) (node (node (lf 1378133375436881971) (lf 1098986069003108388) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 62129453998121) (lf 981874338628845584) (lf 108861046964236)) (node (node (lf 12685107357) (lf 134153975529546) (lf 12685107357) (lf 12685107357)) (lf 16846348531) (lf 1080962877555081268) (lf 7748515294555805351950))))) (node (node (node (node (node (lf 1204363) (lf 9224443971639603740686) (lf 1204363) (lf 1204363)) (node (lf 12684992669) (lf 134154512400466) (lf 12684992669) (lf 12684992669)) (lf 68727597867061) (lf 981884785264377910)) (node (node (lf 99516339658901) (lf 909811792090447894) (lf 99516339658901) (lf 99516339658901)) (lf 15570903238) (lf 139105000128700) (lf 7822230227550390878248)) (node (node (lf 12751986830) (lf 891797393312612378) (lf 12751986830) (lf 12751986830)) (lf 65426781003847) (lf 3162443) (lf 409608)) (node (node (lf 31339638579237) (lf 1044946171204288548) (lf 31339638579237) (lf 31339638579237)) (lf 1621361843598065704) (lf 810737553325326360) (lf 135249326424076))) (node (node (node (lf 581655) (lf 7453178241490100633620) (lf 581655) (lf 581655)) (node (lf 12819226783) (lf 1098986069003108402) (lf 12819226783) (lf 12819226783)) (lf 66528440148023) (lf 963882481382768716)) (node (node (lf 47832447049751) (lf 1044926379994693654) (lf 47832447049751) (lf 47832447049751)) (lf 5167996997) (lf 3318163) (lf 945832893064773640)) (node (node (lf 100067236438178) (lf 127553684439066) (lf 100067236438178) (lf 100067236438178)) (lf 50033349713947) (lf 3195235) (lf 137447141163016)) (node (node (lf 65424633258023) (lf 137450094542886) (lf 65424633258023) (lf 65424633258023)) (lf 876619) (lf 981874339434151964) (lf 7453151216593801478158))) (node (node (node (lf 112709673787525) (lf 9002758786880050085908) (lf 112709673787525) (lf 112709673787525)) (node (lf 46734412161093) (lf 9003083072441500418116) (lf 46734412161093) (lf 46734412161093)) (lf 66528440393833) (lf 1135043456478969976)) (node (node (lf 1270064576834289691) (lf 108856349179926) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 130855776895174) (lf 3326235) (lf 1098959680723648520)) (node (node (lf 103365905588364) (lf 9002902905366661087258) (lf 103365905588364) (lf 103365905588364)) (lf 2072795) (lf 3342709) (lf 1126030756914511880)) (node (node (lf 12416639145) (lf 13153894450) (lf 12416639145) (lf 12416639145)) (lf 1639378441600843820) (lf 981877088682983464) (lf 8781343811501069385742))) (node (node (node (lf 82209907429036952849072140) (lf 9002902902068126203924) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1630279) (lf 9224471026222716846154) (lf 1630279) (lf 1630279)) (lf 13946306041455445753914) (lf 7822194193255813709854)) (node (node (lf 10478020867438799912972) (lf 1098987168514752534) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 48933972369477) (lf 3162419) (lf 909811792090447880)) (node (node (lf 7583703085) (lf 13288128548) (lf 7583703085) (lf 7583703085)) (lf 1990885) (lf 3416479) (lf 7748326142271943819276)) (node (node (lf 137451571470490) (lf 137452107808836) (lf 137451571470490) (lf 137451571470490)) (lf 1080995317913600174) (lf 1144008874291871788) (lf 115458251046926)))) (node (node (node (node (lf 873787397950750852) (lf 9932292116) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1564735) (lf 134155988795496) (lf 1564735) (lf 1564735)) (lf 1675407238955171892) (lf 954865386523361338)) (node (node (lf 117108525670533) (lf 1107970178647539734) (lf 117108525670533) (lf 117108525670533)) (lf 58829979623499) (lf 140204578889967) (lf 8043618181331607306286)) (node (node (lf 270353) (lf 1125984577425539098) (lf 270353) (lf 270353)) (lf 135804116164807) (lf 3342667) (lf 14093533192)) (node (node (lf 64324987412501) (lf 1098993765584617508) (lf 64324987412501) (lf 64324987412501)) (lf 128108474212521) (lf 954852741401444376) (lf 1107962482066341900))) (node (node (node (lf 9597722763) (lf 9932406804) (lf 9597722763) (lf 9597722763)) (node (lf 1564861) (lf 1107994367903711282) (lf 1564861) (lf 1564861)) (lf 1684415537855774774) (lf 1135019267223158860)) (node (node (lf 84628054252200188107210772) (lf 1125991174495322134) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 5167947789) (lf 3457297) (lf 9529573384)) (node (node (lf 57727112241189) (lf 137449289236506) (lf 57727112241189) (lf 57727112241189)) (lf 16846119123) (lf 3342691) (lf 945864778902454280)) (node (node (lf 135802505322663) (lf 7453376409769309945894) (lf 135802505322663) (lf 135802505322663)) (lf 16846282987) (lf 774708756708950046) (lf 9529638926))) (node (node (node (lf 1171471) (lf 111060607123476) (lf 1171471) (lf 1171471)) (node (lf 117111747322053) (lf 9002920943954426413126) (lf 117111747322053) (lf 117111747322053)) (lf 136905775554793) (lf 9297870661063897497616)) (node (node (lf 120407194820755) (lf 134148203626518) (lf 120407194820755) (lf 120407194820755)) (lf 185823237144659) (lf 3473693) (lf 91262015422472)) (node (node (lf 1433647) (lf 8560199061995336056858) (lf 1433647) (lf 1433647)) (lf 1745053) (lf 3408249) (lf 666609713080860684)) (node (node (lf 12416622745) (lf 15570108466) (lf 12416622745) (lf 12416622745)) (lf 69826572574767) (lf 810742501865848876) (lf 891790796242845710))) (node (node (node (lf 11812348046) (lf 9002920916466635718676) (lf 11812348046) (lf 11812348046)) (lf 118211393167559) (lf 140204578660539) (lf 6862999530218191224862)) (node (node (lf 12684861595) (lf 1107996566926999574) (lf 12684861595) (lf 12684861595)) (lf 64327135043605) (lf 3309875) (lf 3355738120)) (node (node (lf 11879702673) (lf 16375513124) (lf 11879702673) (lf 11879702673)) (lf 1990819) (lf 3383707) (lf 882782497342259212)) (node (node (lf 4094124061) (lf 130855172161606) (lf 4094124061) (lf 4094124061)) (lf 7584211049) (lf 1135002774548742190) (lf 135249460641806)))) (node (node (node (node (lf 107762072780933) (lf 909808493555531796) (lf 107762072780933) (lf 107762072780933)) (node (lf 4228243487) (lf 135255903092846) (lf 4228243487) (lf 4228243487)) (lf 139104664330421) (lf 1080966176089964602)) (node (node (lf 7822230220957885309074) (lf 108856349065238) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1486246157188972619) (lf 140204511707326) (lf 9298140900131284402234)) (node (node (lf 160532187643941) (lf 7748380193164053757978) (lf 160532187643941) (lf 160532187643941)) (lf 5973401685) (lf 3293523) (lf 16509747208)) (node (node (lf 103366442524820) (lf 107763280150566) (lf 103366442524820) (lf 103366442524820)) (lf 136904835670185) (lf 756694358065217564) (lf 9224254819355742208012))) (node (node (node (lf 13624270987) (lf 945837291111481364) (lf 13624270987) (lf 13624270987)) (node (lf 1548465) (lf 1126010965704917042) (lf 1548465) (lf 1548465)) (lf 140204310421719) (lf 1135023665269669972)) (node (node (lf 12349284500) (lf 13556596758) (lf 12349284500) (lf 12349284500)) (lf 13758931085) (lf 3326229) (lf 1098956382188716040)) (node (node (lf 101166882300070) (lf 1098962979258777626) (lf 101166882300070) (lf 101166882300070)) (lf 16846119067) (lf 3178861) (lf 1126008766681628680)) (node (node (lf 135252279746726) (lf 7748542329347709157414) (lf 135252279746726) (lf 135252279746726)) (lf 8389484621) (lf 918823944785068062) (lf 1098956382188781582))) (node (node (node (lf 113810124972175) (lf 134150351650836) (lf 113810124972175) (lf 113810124972175)) (node (lf 117111478853765) (lf 9224444002425929318470) (lf 117111478853765) (lf 117111478853765)) (lf 136905708339384) (lf 7526983236581629083676)) (node (node (lf 8043618172539944263826) (lf 909834881834975254) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 120410953375891) (lf 3178789) (lf 111055640641544)) (node (node (lf 97318524477583) (lf 9002956948562189631514) (lf 97318524477583) (lf 97318524477583)) (lf 1135026967093543068) (lf 3187075) (lf 9224038646573628030988)) (node (node (lf 16711622809) (lf 16778215474) (lf 16711622809) (lf 16711622809)) (lf 13503584176538449985582) (lf 918828892922937388) (lf 747675606824828942))) (node (node (node (lf 14161240211) (lf 9076843000750429503508) (lf 14161240211) (lf 14161240211)) (lf 1646665) (lf 9372081034554964132026) (lf 9371783745845017919518)) (node (node (lf 86441664369572614550798358) (lf 1099005860212703254) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 134704470319301) (lf 3440961) (lf 134148203511816)) (node (node (lf 11879653521) (lf 111055640870948) (lf 11879653521) (lf 11879653521)) (lf 16443547845) (lf 837759150552727568) (lf 7453232280287582666764)) (node (node (lf 8389107741) (lf 115462277578826) (lf 8389107741) (lf 8389107741)) (lf 16577896691) (lf 954862087988478004) (lf 1098956382189010958)))) (node (node (node (node (lf 581641) (lf 1107966880112623636) (lf 581641) (lf 581641)) (node (lf 12819325087) (lf 137455463252086) (lf 12819325087) (lf 12819325087)) (lf 9150688575524852891828) (lf 918844286085726280)) (node (node (lf 47830836387863) (lf 134148203511830) (lf 47830836387863) (lf 47830836387863)) (lf 8634004080183119200394) (lf 1056889) (lf 945847189870624806)) (node (node (lf 3154452519) (lf 107762474844186) (lf 3154452519) (lf 3154452519)) (lf 8120901657) (lf 3408225) (lf 111055640870920)) (node (node (lf 1499191) (lf 127554489745446) (lf 1499191) (lf 1499191)) (lf 1117020815994978472) (lf 819744752848519196) (lf 9002956940865608237068))) (node (node (node (lf 42333143965709) (lf 7305658332095684329492) (lf 42333143965709) (lf 42333143965709)) (node (lf 1630403) (lf 7748542345840383574084) (lf 1630403) (lf 1630403)) (lf 1144050661371822262) (lf 1117012565295038554)) (node (node (lf 50029859676187) (lf 16375513110) (lf 50029859676187) (lf 50029859676187)) (lf 131405532717255) (lf 3490073) (lf 747678904554258440)) (node (node (lf 1417261) (lf 9224254827052323602458) (lf 1417261) (lf 1417261)) (lf 138003407790235) (lf 3285391) (lf 1126010965704917000)) (node (node (lf 8120639543) (lf 8781695105466144456742) (lf 8120639543) (lf 8120639543)) (lf 8389533741) (lf 810740302842593320) (lf 84671925010446))) (node (node (node (lf 927837190414786698) (lf 891794094777843732) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 7822338331541218279556) (lf 9002956974950468698186) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69827377979451) (lf 8043591149838238384156)) (node (node (lf 1286173) (lf 1107993268392067094) (lf 1286173) (lf 1286173)) (lf 8929188018558074372242) (lf 3309861) (lf 135247849242632)) (node (node (lf 1071961176731410574) (lf 9224470999834437779482) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 8523603999) (lf 3309947) (lf 1098955282677153804)) (node (node (lf 138001394393243) (lf 127556503011396) (lf 138001394393243) (lf 138001394393243)) (lf 140203773485263) (lf 981879287706239020) (lf 9529868302))) (node (node (node (lf 46732801187861) (lf 10334978070) (lf 46732801187861) (lf 46732801187861)) (lf 44535120437257) (lf 8389615733) (lf 9298086841542593069086)) (node (node (lf 104464276209806) (lf 1126030756914511894) (lf 104464276209806) (lf 104464276209806)) (lf 14295802005) (lf 3260741) (lf 1044926379994693640)) (node (node (lf 168228903354419) (lf 909835981346619428) (lf 168228903354419) (lf 168228903354419)) (lf 66527500509225) (lf 1134996725959720976) (lf 111060070252556)) (node (node (lf 16980091067) (lf 135253487173706) (lf 16980091067) (lf 16980091067)) (lf 16577880275) (lf 1116991674574110772) (lf 7453376396575170412558))))))
set_option maxRecDepth 524288 in
private def p20421 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1a5b0c3ef07092d7e099812296bb0bb4167467787f219da5adc4ed03012c9e1938b2696b306a45a34b5784ca0b941684a7595c609cc15d827714e911de142827088eb11dc1b5847496ab009c00f86ce96a70af41364b51850a09ca5a7c2a505ca09925a6c2a709752cfe1ba83630a1a2abc14982a5167e09725a5c1d901a52d2611e837506e12d1e0c6817e968b11f41e24b43854e0a4c15d827104ee148a5a0c19f0252049247ac4470819152e2a583628e8323d400d8740967f0b941674b3d824e048c07e8b3b838e06d259cc2a7064e29f20f0c1df03c115960c7817e83c3078411d454f8a9e15942404b37856e099259ac185083d2cce0bc83f496630a9c175824c965f04c408a4b2d8a3a0a5c595c3050ab12ca6193827104e60aec1828b27852e2b2c28e4b25955e137a591c15d02452c861388b1f84ee092258ec2c504e12c6e13b8af7857609c257ac3f9090611e2574c2eb0a7d2b560c68a9b953605fa53aca750525196611e83f90cb12aee2938549085929ee13b82708ab710ac1c0848907da0f8a2acc2bb15c5155e153824c8a972abc167452b8a5614722a1c1a9114d150656582948a7f2aec1674539806201cc07480da8a6713c42874523854e092228ec32705a50d66085835882d30c740b444f380722ba204fc10d013d12be08584ae893700c457a444d893e1132225c49f0895039608580e481c7042c07140e78216039a246c49b0919112624f8448816704340594481893a120226ac52309a913c627984f0898f13cc26344b789e612da262c51d098912d628e84b48a6314fc2a144c38a7e130a259c53f096514b62a585388a53156429945218aae150227cc5570a610d8e296836286c314841b0422d89f208b2084c23d14f503de08480f681f3042407c40fb821203ea087c24115ed019e08780668a2f08f456a4261847a098214fc241053d097e11e825e84cb08f413242df84860b7a16ec24305b90b6e12182da84bb08f412e4273847e09ca138c23f04e10b8612182e085c7090c171429b84820a6a151c2410545048e0888122853b090414e42a184820a82092c1110249049e088812684eb08fc162827488530d8c544852d0a5214742a585170ab610a41694b19860e2c5e1928a8f852e29b656582d28a7b0d8c536853c8adf0a9c54743d787520f5a271c56f09c50486090839a962b135c08a4b1383ba0e945444ae986760a8a2a6c53f0a99157629f855c950b0eac5424a999532060226bc36315d2135a588c32105a52c3e2a5853c961b0ea42458b0896170eb41958296961311ac251c4a30ab52c1e1948b00960b0e8c2974ac788d62b1c1694b03860e2c0629582d295ff069454443d789160f5a29dc5590a752bf615d82968a5f14bc1b14429885211aa346c68b08be1a320f7c32b013b0eb453e4097813a000c04b40af821607bc06080e2813f0c6404f80ae95f706340c8885e95f30fec121807505f60b8257bc033053905a603e842280cf05a416480668d030fdc33bc37306e119962b584d18a461342331c3f706e119661bb837089ef13dc33286630186196227bc4f70cee02fc34c4553847e0dc227bc0c1017a1a02211c10d084502c611680b109ee12f62a984bc95eb0044039800e8a3f042c05f835b0a3e039225fc523097d2bbe01b800e95c301cc57044af83ee039a256c4ad095d134e2b784d2884702cc21180e689d313a42a4c5590a912a36552817e84d309a41254567849a2bbc08b452589f60932265c52506c512ee1b18a8d0525108e265856709751076211836708392bce019800e8acb159c2b24af186c612842924aef89be140628e850095db2b242a74aeb849213ee1b184fb15d3155c2924a8385522a0a573c07715c300d4007435986b22b82572c22d089612ac27b4ae3847e09d2570c51f01cd2b7e121831095bb07f410d823a81b30fe41b840d781b2001c06b4adb847a0d0c1a2826489eb13d411643d587de0f52131c23d04c504de08881368aa308fc00744ab8956154228fc3610996159c28f456d8ade15b24c8c991064e263256cc0c70a2613062a584c095af07744e34ad586ea098a569c39708b12b461fe8370959f08040cc415f8452123c0af4acd8436078a565c5090a252b262b384ca958f144c562c54b0ab5146e2b7851a894f145c20784a70a8914de2ab85368a4f149c1b144b98a7e12e2282c51d0a092b0e15d8a788a13152c284451589f6155c27344e185d22ab2254c4a909c11296252851495830a941264abf8482004c15982648943128426b8118957b0b4455dc24d157329cc2884ab785d20b4255ac015001d12c62ab84b095670c141694ab183022a941684aaf8a3a145a295c52b06c52ab61b182d10a5714ac555c53f0a292aa61428398894b129453fc52b14fd2a9e1698183154b145c28e84ee95130d8c544818295470aac53e40e181c20212550c52b06c52a7e0c68a9d95222a6e08c8a9989ce2a5e2ab84d6952b2a44549ca8906c52a460c68180951f0e9c53e4a8d94da1422545c36303022a2629584ed8a7e13b2543c2a514f929e653c8296950b0d8c15e852d0a1a0a5a541c29514eb29d4124450d8a3a1432540c2a7052929fe1d1836294fb29e414a4a7b802629c253cc4a30a1129de1538295049a29d62838a738aae13ea538c02f001d128e2518a6f8a520d8a536c54b0a51) (ReplayFast.packedGroup 6 0x13c45d4437f8a222a5c5398521022e092c1bf840c995f123c21f4cad864e0a52655c1d9152132a626f84ef194f2ea408b44a187861282652c18d059e129c651c511152e29cc08c83c304992ea60948ba902fd2e4e1938b3185a22e4c28844fb874e13ec59846ad80361ab264ccc9904e532861a1834b0541327e15f8ae28f4f0e9c3d34bad86c6140464c8bac993b00cc6404c9b8a062eb264cc3050a95325e54b84e715212ce61d38b38975b2eb41254bf9831a2fe2448c02511212d965b28294992b063408b4c93874e149615385249923069454943b9849a140c27f84a90a620ee408c4b9f954214bc29285310952103c1e181188777067c0be43b787760edc08c8b9f0a62137253bc325075a29da647c325075a2ab2646c305033e11142204c8b831a1fb2560c4ef0642140456082a09913060c2358c87833e12242214aa783ba0ca45534c85831a320e0ee83291561320615f8c7f853e31f61a282a298f70e943f84c7986ca31ca63bc0b901252af614f82a3054a0c8455e4c7585d20bac3d64c73955a1494638c321054a0a82637c329074a2ab229ec3a30a792efe1d48bbe816304340584ae5821a2b92636c21b03692fee1d18bfa969b0e9c5a64c6b8066315a634c3af15a10a4e1d38292970b0da45c24b7b86ee2dea09dc377002a0c0c1314139827608e409c4c3b875e30ea61ac03718692fc60088bf0989700cc6254c0d839202da279c3fd1819090e12184f298cf088c0814c6584561252631c1d708b12f7611f8bdc838708e411b819681630c7c0e180b098c310041b8465f817a197a253c18d094e0b3a1f0c47908ea0ff41f043d787520f5a62fc3ff061e0b8a622c2c318893176245842e98b70dcc227839898b30dcc227839a8a7714ec1e94a6d94da0a52572c1c3063e2b925fec35f17f9153e2a7844c98af0acc0098adb054131561838b5c977b001c1d98339177a0d2c16d497d868a2bd241cc27115c609dc1828c28906320c441c82eb12f920c617482ed10610ee61dc840e98a708040cb4c51829a0ca456c4c4f8296175a59bc013166d31361b58365083207442104c4b85660a72624c30f15c5311e1d184ca988b0ec41514c4389661372620c28506ea0e7261fc145022930f61858ac69877123c1f14c3987462df261bc30b154d2b1e1d48ac6986b0b0402e4c338316060220dc44f0835086607180f709a6132207cc35f043203e2618c1f7090111b62368496985f07340e28124829b0ca4169414b829608dc0a64c2d86520b42615c2e918530b3c55c824a87d300dc160829e87cf2b8c1f383e9075e10ea613c28904e130961d882c3053d308e18482ce98430a241394c1f8456041260ec1c90249306e1f18c1987d6305e0b883f496cf0c945b342838506092260ac15d024d304e22c843e982309ec1244b7586722dd2083c21f020d303e0b883f2981b123c21e4b3387ca2ccc0914bbd86720a82149c2a705252b4e01b83b305411a1e0ea8ad280c3018402f8223177910ee112843b0929196e0eb80b68ca7194c343807d0cb5302e1a28c0986960b82037c04d009605cc03741e9839e02e20f3c135035a04920cec1e7045e07a20cdc19d046a066a136c30704d92c560948b14980f14042a24c05881e0b44557854495170e945454c03894611a2600c4f103012ffe1768aac97fb086424646b780361ada5fdc5270a522d825d7c30b0a9513f627e82bb175d2ace537850915422aac55982908963037c2588084852f2abc14b8ab385762acc5714ac3860a2b0c5714bf9834a05fa29ec53d07a92fde26b811697eb0c9c1684bd9838211325dfcbbf17b12fce276817e97e300c4074804c97df0a9c1248501074e0d8a5f6c2d10a222aac5398aa1077609321bec37d02292fae0c28be9802203a4039809a97cf0c845804be5806e018a563c48b158d2f8e1858b0097c300e419d82a0808f011c0384bdf860e152a5eec11106e12aee0d48aba97b706345494bd9891610aa5ebc191022d0f5e29e83d6951b06345464aeb84ee2baa5eac1b502492f4e152824897a30c145e7c2e90a952f365c6824a97970ea42974bc9855212ea5e3c2e5178b13ec1254bc3864a0b4a5e0c32516012efe2a68aa095272a4c0bf4bbd806a040a5ddc27915d50f861f08498977304d40924bb782e20fc25bec3ef16fa0f225dac401067a01dc1704bb380c601745d8c16f00e12ebe2848292975b09dc1394bab81fa05640314ba9833e0492391c723003623325d3c1f903c52e960d4818295cf090c5734ba38206018a5d0c2a715d10e1e2238386882f0fe420b8478973f0ba42074b9d888e102a3c5c2ab054e1e2a540c32715011b560128029003a1b52291c2830a452e6e1938a6f06c614245578b2c97332cac28e4b97860a2b8a5cac507172729cc2ab4b9185de155a5c7c2cf171b09dc182827297170a941324af795ee0a5a5b7c2a716dd145628a81809713100419782e0970f072c22a4b858802001400581b984ca0d1417041b7837208c40db4b8383522a225b9c2a716e52e0603a82f505c1156e223855a96ff2ddc1704b7d8a6e132a5bdc2f716f30b7c5bbc00304c92dd620082e296e70d8c5b8c50116df2d34590c2bb16412db6539824896d70ebc33b4b69857a12ea44bc8970de3006c3784b67852e2d9656582d08d9b009c00f86cc96c70ebc32c43c788fa)) (q (ReplayFast.packedGroup 6 0xbac3e98c9912fe31c441c89890fa30b143e84b8f8a32140c5c74c9987021f4c670887313d22af426f8cf91a0604bc4cd4abd85d6333a3e9ccd5157a326415f82c118e200843e94c99957a0faa638c3a3129f0bac64c894e957b0bac670836503160f4c26f84ef19f204640bf8145034a1dd44cc8c9d19722682355cc71157a008416086aa98e333843784bf980421aaa46ac2e919c20d9429683050616235428083d3049609dc13989e891ab06341b384ef0a8a32a45fc817f081a067c222844113490f4e0038501155e0f161268c7105a10e061c088d5078a0f4c4b447d180421f421e9c24506f60de41e98d33804a266a1e9c0bb19c20d9c1b289e900421f9469889fb07460fbc6238a6f0a6e2c3c6998129024604940a7819f07a62c4c5448a93091228040ec8113078e11ca699c3a317f60e0c64cc277193134c6003815d182a0b146338062878b0e041e28d3107d534be1b280071a5d34c61b28007004234be1f487cc87d733844b343c5848a23541bd837906ca001c1f58d29078a008401283e90fa930e61b2800718710f161b28007004230e41d183c498730fa43f543eb99c20fac20ec02513310fae05d8ce106ca001c01087e307d627bc60c83c598f20e0c0948123024a053c0cf853d15260aec089829f054a30e21c1c2e5188e14dc27c8a9707de2fec1c18117048e11140c2841d07890fae003815d05860fac5d14d2d83ba27d220ec47d083934ae0988bfa92330e8c157814516f9235643988d506ca001c010891906e60fa43f6491987d21fa246acce10f5727c41b989ec87031eac1c08bc48f8b2424039883487a3240c039882e87030d9c3e28c7d1a560e8c1f78c4714fe29bc27c8aab161e009446a832105a60c14185827315c609dc15d8bfb070214f41e88129088a053c244843d0246246246ac3a314de2c3c623853707de0d9400382a305420aec152853d07a20f140a789110912049c46a819f125e117c5444d2b92520d94694c007190131f667089208f8b0cd43e24c75844a125a3e2c7c500e60d9400382a310db0b0401087a48f8b3384039884c8f5733841b2800710da1eac1b987c5128e00841f487c88f8b0dcc6708365000e01cc4338c8110f231e401083e918e91eae6708365000e1eac4a2802107d21f123d5cce106ca001c039886500421eac1f4c3e9058231f251cc3a7054e15020e5c1cb08b1232e4658075102124d651c8077126e0dcc49a4d279a4e28ca530ca6306e62982693c0771265349644d807710f9345e1d38a5f8a5e2a4c2548a5e91b3345c45c481391b201d44094d079a0e14ba52ec80f00e621fa4a8ca5d00ee2542691c3090a3934864298073124d347e1d189fa978b213c0398922929f0bac5e2486d929e01cc4364d1d821604340404a5b929e01dc52d494d9a3a01d4039894c9a3b21ac03b88269033206403988889a370c9c1b18a79155e09ae135851c97eb205c0398886937300944dc4b41955e32a2501ca0310a51506193854105d22fd252fcb411a05296e52d837314bd253e4a98373129d34660d2899a90e727e41b989fc90df22fc1b988ba90db21bc1b9886c90e321cc0398870947328ec1b98a389a2f01d4407495582fe06944ce487392aa0dcc4ab487190e60dcc4384d1580ea344e039892488f7123c23d4d0d85d63432688c18d0316215a687c1450ee9343617488569a17031c26284ee9a13067c60a48cf804e233a683c4a91a05341619f82a29a07062c08b4d01918a006c38d4cff803e1c1a67ec027118533ee1d2892e940701d45014cf9831632a267bc3a313c133d60d2818299e701cc40841c7824e071c0914cf182ee3292677c1dd18a121e61d1887899db06b40934c1b86ca306a675c3a313a10ede174818d076d2af61748abc994b048c09381c7027914b61748ca486fb0d8c53784cb0a0214b454b837d04911ac600d86b089b7136c1e44a8b83ba2a2a674c1dd074a10a2673c1dd074a2a52672c4f10ac1310e056819105da04c40418c4317ad33860138ce099c70e9c2974ce1803e1b4236bc027003e1b5a66fc8e30e5f006c3974cdd803e009c36c473580361cd239bc01b0e6d30ee19483a9155930661d189ee86fb0df41e44b4586ca123c60c8c3a91ab0d9c1b282a108e20a945a2472991aa006c3944cdb85d20bac4334cd9804e007c35d46dd804e007c36e46d3803e009c3694cd7844e040a66ac2eb157b001c1b28abc99a705cc0a44cd196360a4a667c501155e2e3e5c7824a999b03a404a4c07980e1032665c201029133260e88458818b037c0624b65864e2d92663c1cf0129331623f8468998703c404a4cc1864215ba657c1190796136e29684da973f01d40cd43b986ce32ba1dbcb9f076e0ee2552caa5059d32f6078804c97ab13c405481828fef1fd417487f6871b08cc11c813317a9057e1b38125024e04cc1c6815f087d2cee1d387e48d2308a421f4671824e2cec091466f843632f232fc22f046e08d40da813d024919762238aba8cab197432f8655018219c232fc0c30cbd197632e8691017e19ba65fc1a915251aae00d86aa96d30e8c1538b68959b2b340f18cbd843a049a050c17f0142020a1f5c36502b6049c11283ea9977123c2384cb987460d8a65bc0f1013532d608b8bf397e61372659c229092d32c6244843e994f12a42788ca69753155c15385030ace) (q (ReplayFast.packedGroup 6 0x2c4a63ac22503612dbe2208c7508791ba62658a7316dd1b1637480730d891ce639c88ca9a27088424c47b1874e27da1f3c2c502ba0f9c60a46d99a12060a22bc4210832074422b46b38d66008436c46b38d661ec2679c0bb00f601e2640c3b11901335616088ff100f00844034bc7801600341bc83ff061e0dc41398ae304ee0a645e382da95d72bac1394cd1874a0e9c5004a75854e29d25dec47d177932a600d86ee98fb1c7c4644c798a5e13c403b8971120630e45d28892987307744b94bed876631825dec18508412e560ee8b0c96df2dbc4b44b719a2621424c0c01b0e2d238e471807510290e060c7898086f30de41c08ce111690de61bc838111612ae6679888094d30afc63888bc8f930e9c15387c8913b2234039881c86f30e041bc889d14b921f6406807310f9227644e8a69136212a46818abd0702228c09686d08db3006436c4a6986f20e0443f80771171227653482eb15720e0444e8b6d874e34fa55ccc7114d122761b28007113a2262534c37907023492437c3a70f730a9c5b647b3861e09ca1bcc7d915721ee45ca83b707020d9469488bd172a1ecc451886f07460d94122800706f629a41bc83830252048c0a7853d057631fa3d9cd4107021ecc0978c7916e11ee63dc838111b11ee655c87b9177a26c427884a9096e0bac0c58119030202140608bec977b335415f8c7112d91ee655c87b907020d946948b95117a0e8c3e188a28f732ae46a0838106ca34a45ca818b117a0e8c5458a930046069c3dc87e6972b0e044494ab9870222da1bec2af028a0df23e3c2d3157209223d9c7b306e61f1a3d9c0230f652dc61c087c696c307640c14a6987462f324d8c2eb171d1f1e01187b68f7335043dc87c70f752276640889c870326c43ec838082a3054429e4a5f80361cca52dcce113310e064d88381004234bc4b44a5399c227ba4d8c38107d51bd600d86f48d67006c35949ab9a9228123dec00700421ef21eac3a307a924ce00d870e900b2c6c5b04381870234f23e4cb711a910a4e5ca82928e5f0eac2974381804a0e02375c2ef10a10e06375838100ea1cbc0c687c9054e0e9c5b8801b19521bea3e4c72f00421f240c6899b109e32a417784b51a851f266a087c180361aba1c0c3810dd60634402872f0f821e8c3e44805995226723e4c38113ed1f0637580210f921cbe012818d070233844f5899900ea32a442684b505de020c056870a8dd734f401286eb0e5e201401087c11227006c37d47c18176244c3e089331a621f0c4a6c3a71a3d24d619782f305b524ce48987c10f521f923e0c3651a521f0461c491380ea2d32438c1311a0521ae1538b7084fb09f415682488f8f0c3c3e3480599c2200e00d870a8e7300944d5472f8e5e1ce43ecc3a716e51ce6397838100421f2400d87388f930e046a087e68e5f0e04670872e8dd7009437547c786ce2ef23dec7e707d227da375c6eb12220e0403b899c8dd71bac3de87c700ea208c3d4891c8f8f0e0468a80788f87062c52f47bd8dd601dc039838110a227343d4c18b1a2d1e8e15385010a1a334412446eb8dd633843d18077122624546a080210f791e8e1c08ce1136e26c46a080210fb11bae3d1838119c20d94003837b06e6296c49a87a9128e0fa43e480190dd51ea61c0837b06e633841b2800700ee21c4529818b190221ac53447a38f5231f401087a28f83062c43547a38f4624cc6a087c08f470e043d1892303160d940038d41190221ac3e347a3929a35043e180750f451fd61528d468f5301dc1c083650042355c3d48803000e349c1f487f490070d94003818b10060fa40308d1f14bd200e0c58365000e200c640880510d70e8c52f47a980e601dc4358d410f51355e03b8d5599c227aa6a9c91d00e621226a8c7d5058a26826a7c2c51071353649580731a192e661938b989a9702a40bf4b9987562e62685cd0b03052af655e8cf8973335245578b9914f135261d583629a8f0cfc1504d4586522ab26a1c191010602b43864d4186ca20a600383e8904f001c1d383a3104e32044144d3f854e13f21c0c3811a7b006c38345418a8224c269dc00707d233c23ebc0210fad31e61d18007070631e269cc3a310a933c601087de90db21b442749a999c2272242fc02513511c7e00d871e8a8301cc42f4381870213ec2a04b2180361baa2a0c381054e0e9c69c8d3b1a7215041c08b4d00e60a9c01087bf06f600944888061164224a2030c2c502ba30545918cf100c12d3600d86c09643311c5a68a73164134e61c08b3919c221964268073124115061c082a7074e15045b6854107020a9c1d38d3910ca34841b9892a90cb15041c082a7074e34e405d80731a420dcc42b454187020a9c1d38ce110ca15043d5486590ca0e046708907128a0dcc4a3802505d206345d4891290cb0e0467080bb00e6241c432802505d22bec5d4883e9a770c9c559470380361c0a432c86706e6219269cc2e909fb155c27e883896db32b4594850704ee2db2483c83300e6241a050cae9049a140c25b84f101412f36623854b14e62f3269bcce113d134d601087e495b3006c396473181ea1cc246ac44706162aea398cad905a11ad600d87308d63008435846ab80361ad21c0c38111aa1aac00d86f2999f0fa465cc0210fd9327642b80731255326667089f0938700843ed47d3804a270a1c0cce10702) (ReplayFast.packedGroup 6 0xe0c08981a9061602ac59c8aa70a5a0de4228800d0016001c1b88c81016728641fc8a1481570c2c29681a907462ebc53f8abb06c62a4c54482e709722aac24f8501030e0b4c19180c3003602ac08680b3097e12f42aa836104fa1132228c00d00160dc450083f913f90a462178113070606a41858aa705b214b414883b308a22872148c2d9085e044c1c181a905220c2c296845113f90e0e217811305b20de4006800b10de0e0c0d383b71626141c1b886e3117e0fe42b082c100461eea371c8ed07f223c2283c6e3116d0e0e217811306f200340058383129e141c1b8883907f2230a41cc2d9076e22fa283c113085e0e0c4a785070dc70ecc46145079a4a10ba1c1c42f10de044c1bc800d0016141c1b888b70dc60fe46ab88fd070622a2371c561057e23fc1948ce88ac3001c63f4507917a0ec445b445186160de41d0836b12ba2a4c55d82e5166910be08982d9085e2974185852d193910be0058379001a11441b8811307f229740d4830b085e0e8c550854d18ba356a217c00b06f20034228837107f21f640898a5d061606a4283887b074a2e0c1b18aa1155e15341698463085d141e6948bc488a3044c1d0845107620ecc52e8d5b0dc61f1a228c5071789044e2b0886f022611444ff800707d21fbc01088c08ac3044c251845185b20de4006800b06e20ff41fb84510ac20edc654456188a221bc0058379001a0dc41fe82d90ac20ba40c68839163e320c4dd82c10fba0084457456188a221bc0058379001a0dc41fb89fd000e333c45f445180160de4006837107ee0b641db8c9c87070ba458f41138706044c251829113fe0ecc50f8d151181044e1c182d909462db41d883b3134a216450f8561118206140c68a1b022620e416080210fdd044e50b836b05b20de417281130842107c2288a1096db0e0c251829113fd11461aa84510172025a251c92d00e621621c1c4a3070625761d08bac87070b641d08b6d05220de417282e916fa0ecc601838319362574654c8bf1a2a28724aec3b30762001c4ae4383804a0e0c45f4c9b9426345445d4383825e0e0a601c3b30762349c68a8a1896fb009445b4b6d804a2972283c3a116e5128e28384a30522266c4518b7d10720b045b64b7d8522266c1d889a107660e8416c8379000e0b9417489a312ba267c1c1887d82621bea251c4a3052220e45be887c963f0b64534c18d0a5a329c1828c9a90fb29a44fd8ca9117915860ee832907420b6465381810a32140c2b084e7029a11a454b8305023209cc1e18b1e8947128c1e682e905ca0a441d08379000e21f41da8c0312ba22fc2978a1d03ba0dac12284f1004234d40c1495d86d62572601c4a3079a0a44174887d076a0dac1228c03117e287458980211a6b067c1cb87ec98070a44174887d05ca0dac1d082d906f2044c6018a1290fb0b941b582d906f20ecc4fe811310fa27e2601c32903ba2a2c0c28421179b11f460144a385d20b94148836b07420de453489fb0766286419481dd09462854234847d0842061454544a38742128a534c0bb0762226e6988d35116d0a4619382908a0f141c44d8bc507621f1c5348b7d87422f32534c3b10f8e0ecc1b582d906f2001c17282e91a9a044c690895d98b6113c20c83c7868e29a2089c2e506d60e841bc83ef188e0e0c2978537194e061408983c70841141e44d8c9305d20a44192850705b235344ae82a707422df439783830226329a4aec2e905ca0dac1bc8d4d1ab6348443ec44f09061062283c5070f8d21ee4ae807310f51f1e43e88548a0f0ebc6ad4291854e0e843e382bb0522141c2858a73155609245c682d28f8f09c45718277060a1f1a6adc85b00e624ba62dc36b18b6113c1378b6e98b7113c62d8d59873e05e41f84c73858a2c8c03083e787ce0e541384b95800e31ca447c33f06160a841528ae8903f223c039881e966b111459a494f86522e52371c30b03520f46550854d18b90e5e0938125058205641388497087e0e5c61342d98dc60e8c16c894f07a11b8e3718d5712d90f461e887cd0042224a1e8c2d90dc60f44160800707d20e841d98ae3060a2c1c4b94d57876234a26a1c021114534fe1a7806e98f30ecc1514b6d80421f52380c701003622a25b0c01b0e2529a61a8829c913720f403989108fa31f445e982bf0582226c6388c78913729a45e946a980360084354487d80e624a23e8ca5d0f9201cc5a647c980361b923e2c19f16c11cee00d873a8e7b006c39e473f80361c32374c01b0e7d1b8e16c86e30dd221f23dcc3af01b11ba616c82eb16da2264371c6e90dc60b6443789688dd31ba416c82eb16da26243e88bd28dd31ee444d87c90f891b8e37480730dc534be1fb86ca8f730e8c16c87b912d1349e0038c8111792f4e175883891172f4c14e46cb889e107a35dc6bb00e61b2a40dc81b00e6222a692c86f116d2ace180842090fb22641d382a715660c9c43e489b98e20b6237ac32b05290b6637a82d91135347e15a8cd5866a0a7237ac2d90de91ba600d86bc85b31ba41d083a507460e9c1bc800d00160dc420082d915c6347c5e38cd49a3f002c1bc800d06e210044c64bc7801a002c15f83b1178e2b8a68bc01b0e0132a61608c7980421faa371c01b0dc52f1e16c83708d57008435546e98dd232a444a46e9801600341bc86e917da2f1c63c4aeb854e0c3c5754d15834a)))) (q (q (ReplayFast.packedGroup 6 0x1f464a4807310d11eee4a3807310cd138618382ce885310a44618027085202044fa442988521f444584429874a13843e8837908511c761838ac68853077419484290fe62302270c32909c21eec38e47d1804e1c723ddc8bf06520c24580471d81021c743e880810f761f5a3fdc80311691f5e3fd832901020de4006800b116a1ef44f9866307ee0e941d887d713d11fee3fd8828905b1ccc00d88e6905302044b347d795020a9c28587d716c91f4604087d11391209e5e687f88fa302043bb80810f76209c194808106f21f444f889f30fe70fdc3f98aac8faf0b943eb4827865213823fdc2d7010227c23fcc3f7089e10623fbc3a519891fce1728aa10faf13b42ae87d703011f7e63782e91a2a26ca3ebcbbd08d11f4658687bd11c91c7638e801b118d1ef60d48c368f7707744e447b9864e2802134c4cb0a9629cc13447b193ea0eb44f4477793ea0ea44f74743804a26d239cc32914a11c861d68aa08dfb00944dd44db8756136a371c3f7089e2dba287c3270a32143c59646c587562742235cce508d512661158498837b0eb40de46b986160ba45528b588d533284210469f80361ae2340c00d00161ee2051c0a319dd0f461d483d08aab0ba453445078da200643d744f580421f0226dc32717c512fe55784be898b006c3a144bf8a3a0c9c56144518316329a1c1c4f1070510be50083a913f50a462628290872f120c21043838306028c06343239a920a5e286829685b306341b042d785d232120dec32515862f020d1c3271375050e45e83ab116d04860b98cca8227136c08a40ad85d62e52040c379022602b45e38081000e33ac1b18501116200843ef82c104e20484571411381021f644e5410d914606a44d24081815a0b64040810d03160de4006800b0226355c5f68143034613b45458a7f1431050e005800d06f202b40898bed05b2355c040810d0316329c545852f07462862089c0ad06f2044c0de894d0a5e0de40568113037a25340a182d9021a062c278817f16e6346445b411382860b64040810d0316068c27881131a6622da0d1c18102fe077446181a5134d050e16c810d0316329c1c182d9010204340c58ca7022602ec44d4113874e140c2878b42815b0204679810c810302b403b891d06f20204089800b001a2fb403b8143021a0b640d18cfb0a5d068e191887e82870b64086818b01020de4006800b0226329c03b8bed178e24bc5e589288103020403b891d05ae0b64086808100ee0de40d1814306460e5c0de8382872f062c4968923125e06a41d68a928647062c278817f034a24420a1c10d01020de4006800b07fe050c1b8850106450b5e08682d90316329c16b8383929a14ba16bc1a3010201dc69886a8837b003400583af18c1068e040807710fd050e03b807b06f200340058003000e0c3c1ff827306e209dc125824905ca0bbc15282af054e0b6c4a9876506920d1c0268421189a314a056c0ad139a044e16c810d015a02046ab8113140a0e8c21788b882270b64086818b194e02046ab80ad160a2812056c7d10103044c4e6811305ae043416c818b070602044a883a3015a32444db40ad87460e5a040c3a70a5e044c16b8451021a0b640c584b7095213c468e8d03023205fc0de8143028a05040d281a30d3e13d456486fd015a039404044b997e6340a217c42f0a5d11461d3839785b21f0c0864383822627dc08982d700420a9c08682d9072e0e0c217c18b09e225521cbc2a705b204340c58ca70707140c3f38249058a29ea089c2d7021a2f4c15d811307060b142178396886b316c340442f89f604321cbcc7114690e0e175829300421fca089c10d05d60b640c5811301420a9415782a71362062c0018007096e12a42788085023205fc06f813f034a01343bb42d785ae22e21b0cca70a5d0b5e08684fb116d044e16c8abd021b043408980751091048613b82d71115044e08681210e7204340908383086a001c640811307460e5a089c42f086a20a40058379001a0dc4086811302420e0c2288b9500461fdc1fb836088a320a43eb44358706044c59c8121021a217a217c38302262ce4090810d10be00841d983a113ae1f7c1608b97160d0e5e01289ac8707043445843618ff22ebc5f187f706520d82191c3a106c50486089810d02420c8c08688b1167234ec4e5436187f21fea090c10d02420c8e465801b0e4104861d08113021a2ce44e583b313ae0ca44588be313aa0ecc1d8836b017633c41bc8245058204846134291814a031a089cd53021b0b641bc800d00160d841b88291021a01d420083fb10b63444545410d86c2044c086832305161ef2191c113021a0c8c012899c864704343d8832313ed0a460058379001a0d841b88113021a0b641c1807500ee0ffc1fd8827052220ac0d48bda87070434089801b0d890d861d08113021a0e0c1b081a905ce0e5c03a8b73109e0ecc589885a872f044c1c183610352043417383a1133a0c8c4fb83b31626282a1c1c02502250d861d0811306c201d442c830f15c629d44364361821a0b9c1b583a102260914504899d064627dc1d883b314162c4c010819f072e1f9a090c00705820e5c571843518ce018c5db81208647043417380bb022621ac01087e71a6226aa173cb7100ea01dc4114291852201d403b882c85232564039887484fb0b04571411391b2043614882d9085e) (ReplayFast.packedGroup 6 0x5c41d9824115a20a4c1fe8bdd05af008401287d4852700241f4417186f605c41ca87ab0de21ac41d983fd006e0a4c16b81d9006e0ecc19082a106a211e216bc18d05a2328c6024293831a2ac45608a90834b146428183c482e30ecc1208ad102221072063c0c702e21ba439b83b101b2106a063c171034a0dcc16b837306ca0dec14982bf018e09c4571838f060a04940cf8aa685270774194838b052630b41cac2e90f5506960ee832902e202ec165839506820b5c1fb81a5047e0f1c172846907420dc40ce8612878f113c1fb81dd065230b464185130a32061456284f10142060c23e819f1962119a0d2c1dd065206941e382e50f6211a21e3c1dd185a0f1c28c87ff09e21b620d2c44f07ee07744d781a5154e060c18284ef088210f45578491185a06c417281c50d950b5e21f82d7094a077461683c70a3213c40c1819f182a1f9216bc2d705d226e216bcd4f05ad0e560ee832901760e5412083b10cc60674309834308690e561d883d3057e10a45ee827115c610e421b8125072a0f8a214c3b101b210a41748451034a270a228c2bf172e2a9a214c1dd185a0f1c28c84f10306069435640c781b2077419482d70d6e03d406384c10d7213ac67a42d783ba30b41e3851909e2060c0d287cb05ae1f6a1e9c7df07171fcc0ee8c2d078e14642788183033e30543e782d710010a4e2898519158a13c40c181a50fee26ca0b8c17106ca0f4c1498a6514ae0364403429387a605c41b9829314ce0edc4c6429386e60a4c1d18a1d17a20d9c139838b16dd0a4e4c1845105250f4e0b8837b07a610a453082d7131110a61b9836513de036421482e9142910a61e387ea87a705c41bd83d308520ba44394429875210a458344a585d21cea21fc97f05ae293a1e9c37306ca0f4c06c86e118750f4e3968c3a82e305c41e9801b0e8d0f4e0b8832903ba0f4c21f8a4d047e129461685130a3213041c144a582220b9417484a514c510fe08881dd0652090421f82e505d22854252c663074211a221fc24103ba30b428c84f10306067c4b6843f05ae285221fc111089e10fc33143d383ba0ca41e982e505d21f4c21ac3a508d10f4e0ee8c2d0a3213c40c181a51a2d0f1e0ee83290e6105c61e982e505d60ba425283c7022210d45288a67047e0fdc22786630d961fe40f3843f040a06bc11d8133024605c462c44358222007c12089f503ce28743fc8355086a0d1c1a880b9053a000400d80950d910f1e37e87430d761fe41e38021004a1f721e3c03705820f1a35dc025138912961e982e905ca0ca40ee83a9094a1cec234c3f70d961fe40c2847d0302339423444a585d2129418286bb04fa1b8c65c47d782221f461208aee8d771aec252830503ba0ca417482e50fa200841d4882710011f4640a872d07ee113c24b843c8e5b0ba452f46e180421ade17486b68d7707741d48aff05ca129418286b907ee113c3658441087a071463a46b985d21c0a252c3a9160d0f4e1e984a508521ba2252c42908a30c144fa8ae30582106a214c1dd185a2f5428c441b80421fc21e9c4a5059d0a4e2968a5881b300dc1f440a187ee106a00fc0d9014210a455c82eb0102231c1e988c9003e0a4c468830717410a4e1bc800d001631a446682bd052510a622880a101b210a435c86bb07a6007c1bc8bf51032207c183872d09760ba440d868111391aee35d845181420f4c21486b905d613ec4778307059e146401488a508a2226235dc6b908520f4c06c80a1003e00340058bf5103e0c1c25d881b16d622741d38bce89770eac15e83630a9614145a9824709751ae61bc800d0016007c6348ad1014203641e984290d720bac1d082688d732fd45b4881a87a7020405080d907a6231c55c82eb003e0ecc00386e111a20c1c29f82a5015a22021e9c6b90142224c00f83b30d760bac1e946b98d72028445146bb81b2028404086bb0fad036605088b1014210a400f80d9076622dc1d08d1a8f770eac68d472d84f20c1c61440d981b2028444940d98142007c1bc800d00161cb406c88be8e5b10a439683070a591cb6050801f06f200340058ad111811ae601484288a83146428182e9078910a604088b50143009c05040ad8766351a055c3b31a09028605580a1010213ec56c40ab810202ac43240a1803e020405080ad08520de4006800b18d20e8c51540ad814202ac0408541003e0ecc0564429810202ac2a0801f0766001c498888f145d028600f83b30102001c16580a1085201ec03c833f05420a94574830b13e60ecc37044298156020448340a1803e0ecc1bc800d00160364050801f07660de421486b88143007c1d98007059601ec175818b00f21fd405046b9815602043e886b90f7502ae013801f01560ecc040801b16721cb2055c027015602044e440ab815620a23f9c2e913e102ae1bc80ab003e02043f9868110721ae44f84839810227ca055c7f3010227cc16580bb00f201ec04080aa885b13a421640ab815627ba3f9c01f0dc30de4214c00d00162b4200fc4290fe60204474801f0dc11fce013842901021cda1e9c3d319f110a63f98839074210a417582688fe71fcc04088b4907320e43f9842905d6323c45b483988520e940564815835e056409347f3804e0204401443f86d6049c659843e88531fcc21488150d77007c35d4815804e1fce040842910c91f5e44280731029)) (q (ReplayFast.packedGroup 6 0x267c13c86230c42187c166828f04d109fe18386390c42189c123828f0a9505c619283ad08c9020e088836f0016020c171899d00de100c1b4800906a60d2c1a8837f0842265c0b8827f0c6a169c32082eb03ee20f40ca82b90076039c268856b0902116c1cf861307c706740f2821f01a90e7e0888995001600240ec81dd0503036c488427f822205c44cd808306960da41b7806f06a210840c2899500160b8c4ce836d064a269c57a81d9049b060427681df874e2a820b8c34b02220dbc005808305c626744b082b50501020e152806f022226544b0836f00160da41a9834b18160d4421081850106266c15a87750296051408c85df0bca13740868b5a81070da41b7806f083210840c28111132a2674182836d010607640c084ef155e0b4c19289a708e20246218831281070444037800b00120db457a80db134e24441d68090805b01bc088899512c20dbc005836905c22be417282f7107a265c0c5824d0ace140c09484b701061bec098802d133e17cc20a839e812314745658cac80df04444ca896106de002c002836906da268c0b883050122265c13f899d00de09941a2840d05da20f42138a9109de2abc16982b113360c9428e89a712220d4423c81df06a602541f1809a884f10340888171000a02444cb836900de09941a2899512c2268c0c6836f06da076421385fb06a2190423c8405134e18fc22f81d10c8610c422a442782220014048899706d201bc132835102220014048899706d201bc132834503b209fc4ce836f06da11e44d383250562266a086c1d906de04441b6847d021910360888171000a02444cb836900de09941a2899504fe267418289a312c20dbc1b682cf094e18d428c847d09e22a440ec810d88c211e44d3406f822209fc4ce8091132e05c4182806f05ca093c167810d0a2109fe0888091132e0dbc005800506d20bc40dc409180de05c418282770222268c4ca836f001630ac4ce809105ca0b8419789a7068e0cc4488819d03ba11fc30d4091822225844ca89a300de09dc0b88305185626740c6824b0a0613fc25484f10a620464207827f152205c416a847d022226544b089a3031a0dbc1b681d908f2269c23085fb0122066a13fc36f00160b841a283c30c4902460ec8111132a0dbc005800906da024416a80db08f2119a0b8c06f04ee04444b089a3132a063413f8997084e26741748c290496140c27f84f1155614c40b8840c884f109c0cd836f00160bd416f44278222258413f899700de09dc4d18995031a0dbc00585f908d20b94125850309fe13c45558531081a05c44ce834305c505c60888961132a06341b7817102fe109c4d24469822226544b0818d06de002c16f85f705d2267213fc27f06fd119e48881dd134d0dfe088800b06de0b7c4ce800506d2258456d8b3705031dd40a581450bbe176c16685dc84ff01bc088899512c2268c0c6800b000a0da4004836d049e2b6c17f834f05e232840cd899d133617ec193810d1222139c65580da821b0b940888961134626540c6800500122a5c2908119081e04fc1e181450bea1dd40cd8091009901be0868111132a25844d1818d06de002c0028369036e265c03785f705d20bbc4ce883d05c20d2404d406f82221bec4ca89611346063408685f306d20014234899904e206dc4cb828104fe1a74004836d069e0d341a58ca10686167430085f5133617ec0fb82a90eea147c037804b00ae16c20f4c2a1092104360888369000a07a44cc8273036e265c182810d133e0dfc0cc8237134604dc1cf8455061e119c4ce41e9822204344cf837f033208dc0cd8961134626540c6800506d204dc1cf844503d2265c13182e505f210344ce8545155e308c45141e9822204344cf836906fe066411b8137073e11144b086fb0406066c4d18995031a002c002827b03d202541728c0704950dfe1b481cd03a20e7a086c11114b604444d1899512c200141b48273060a04344ce837f132e06de131834b04c104361bd81111346265418781b7021a269422384530c110dfe0c682e906fe0b3a248c2a7133511a60888b5488cf04444ca852d12c111462f685cd077e17ba220c2e90dd510fe0a28118887300c468f4437880224d221ac11115a110a6088866281430dcc050441d86e61fe220dc3fb16f502b601c80ac815700e405543e981d2034a1f1c1cf03310f4e6088710818f009c06343c5847e29c2063c0c7078a21bc39f43c7868e11ca1e2cb3915b2031e4018021018e09143e082c1184d0e3e00d86fe8147028c55340c7804e0e3c0638803078e0f4c1e2801b047e044418581a9154e1c3438c84db16d61c4a1e2c2cb061606a45538021072a0f1434f43d3871e200c00d87150aaa1bb21e3c0c713010f16189827c872b090408883b30ced0e3e012891282bf006c38240c7871e057c1fe80c706e60c9c1d38a811662142c17284ed15561b2c28e81851a950e3e063886f018e006c51c873285af0eac6a8415f818e057c16b838380361c6216bc32703ba0eb428784c707050a4e1d689a682bf031c193828b1472297c3d8815f05ca1cdc1b981dd08d1057e1b983c713e9031e063815f0e7d05c6174818d081a0b3c646817e82bf0ecc0b8829306e60b5c06c815f033e2fe41d980d9071e2e3c17483b301b20e2a1c7c4f10042322c0bf438b8fda006438a42d782e20ecc06c82d68527) (q (ReplayFast.packedGroup 6 0x32841de85e10116066c0e18415094a0bcc1f8831f0efe17941de85e10bbe0dbc1b682a7051a1e4c2ec832507b211c43cb408b869e04ac2cc834d0bca07dc24e83430bbe0d2c2eb8005001201341b68ca100f60c0417f82f50116161418f8319055a1dc218cc2a70ef50ab63ce87910f321e3429682ad06320d6218fc2af0556276a095c00500120d3c1a5804d069a0db465082e5030a0c7c0cd807b05fe0bd404584a7025601040a2802d12d625a44b28423874e00a427e896682571dac0f9802d0efe1e043bd87790f0a0a9c2b3852d0b1a04ac096831908450c7e18081c3082a1294201834d06960014004834f009a129c0f984b10c5e191c02083c10c8a0fd41bd84b303f2065c11881bb039e078c2c980bb063e0394576844c89670d0c1a68641069618bc179834f06da0024650800b15ea036c30d81e901820a9c3b244b186960d341a784a703e60c040e182f3082a100c1b68005001201341a18ca100160f0c1df86290c5a18ac1fa837b096207e457a80db0c1a077c23080c1028a1da2258c197046206ec0e7858d063e153c22d846103ca1832253c5ab0786168a252c36f000a0da417e826506a21062250c0af01c6174c05d821f174d124606a81fd03c912261f7853b0a4d120624086ef0dee063c35e448189021c940c886c2890306340c586c688f70ff41d7847a88d30c9453c44678766036216fc34305bd11961d6832514d910ae01b8c44885308f41bb8428884f100416d441f828a2cba20bc2bd16150966001825884c300441304411806e3092206c3ad162d0f761758c28873f062c25c425984b20b821bfc2850a2d01be1fe806e85f70bfc59b42cf824a05b409342b982ee01c2147c28f12821ce4525428f851e29541958942851f0c9c192894a850316242c5800e84ff16cc2da800e8363048c0d8427985e6027a0e4c1c90171098601982b519790266049834f013107a60f48261064e0ca4520426194860cac51f41e9927e24f4192893a83bf077c487890b064a24220efc99106560ca44c241a3834626f448b832b136d068e0d18329064a24520d1c1a3123506e61ee8bb6830f040c02d410d82f601b204fc3fb05c102161fc845680df0ebc65d402d805a0d0c01683210222027c1828085133a0b4c2888a9700dd0216016832d0222266c0888369000a002c1b781b9010a265a054c87d022d01be037802d022225841a48345030d027e037802d064204444ca896106de002c16f899d06920d140868a9b0232137c55782d30152228a044c87d133d020e154829480df01bc1b78369030a020c210834700590216660802c81070d0c016c06f022200241b680830542266c01682e5010a20f41818c93132d0216088809f134e25844ca818b005a00241b680830542266c037808503b2105c2fa82a705fa265a042c085096a13bc088896118662652042c11112c226540c5802d05ca02140448a99022225844ca818b01be020c0c3c119021b04444b08005001204fc0268d0e8113037c044800b022200240ec80c10501027e0888961132a062c01682e5013e12cc2768085021a060204fc11100120db404182a10e42266a044c02d05ca01bc088899512c2022441e818b013e269c0c3899705ee26741688ab10a2212c41cf41878222020c147410d81be0e7a04fc06f005a04444b08995011220f40c585fb010618a4172800906da0a844cd841703b22ac44ce82f704c102260418629005a0444004836d0542266c13c806e805b0444004836d01060a844cd800506d209944cb82a702222584002808306d209944cb836f005a01bc20f8185083211f400582e1133a00241b682a11336189431482eb064e20f448883a7195e04fc0a28bf10ee900b6041806f022226540028369005a09dc0448265132e027c0c28413030e18a43178249021a14520c3c111000a020c1b4808904ca265c004836d03d103260788356813f04441b78089000a020c1b48265132e00241b682a1133601bc21082a702220dbc005808905c22674002808306d209944cb800906da0a844cd86250c520bac193883d06fe2442044c11100120db404182a1133601bc201899512c20b94208841503be18a431785f5021a062c0c381890c1a20f418182fb132e267429f8325064e120448885690ad612f426880e30b460224064858d013e16da0efc06f082a1044088800906da020c150899b03be20f413cc30304c30a9c4cb41df822226544b0818b0bf6180408681810942139a016c11100120db404182a1133600141b48261132e077c4ce82a70059077e13f830502220014041836904c2265c222800906da0a844cd806f132a0dbc13c89a505720c9419389a71222077c16782e505d620f420682a706fd1036210847108f2061424481d9085613a40c0437f80de04444b0841317d21dd40a28c4e83bf0444004836d01060a844cd8aab03bd0ae6088800501060da41308997051f00241b682a113360a9c3144279822209fc182800501060da4130899700120db4150899b00de113c4cf828f05a6188c55782791a9226641388d431aa10a3e088806f089e267c13f843112c20014041836904c2265c004836d0542266c1b78325064e269c48884710822104c1d384fb06fa20f45f4877484ff0444002808306d209844cb800906da0a844cd806f06de002c1718273133a266413f89a5089e) (ReplayFast.packedGroup 6 0x141328169015e0254061c36d00120a84320814503bd02be1b6800905421e24057862f0c8207a4058c2a70efd02be1e184610c5102561b68009054205141e181df0c5100a60cd807b0056019c045836f00160014088800906da02540e78199045e08dc0f581f9015e042c014847908e60d1402680b10bca18bc30d804101ce0f04268864507e20f6c24785ef0366058c109860b005a1a6c3bc81a1045902c6002806706da022c0cd800b012a073c0cc81f906de00ac0148479068a0cdc05781eb045e01ec061856b09a212bc071811d008202c4306411d8ba602f408185ae81870db4033802b0116066c002800b012a073c0cc81f906de00a423c834508e6116c0578237186204742eb85db077a10142f085e301860fc208ec3c3077e1894315840507e218b4061c48f08a900a605780290116066c002800b012a073c0cc82370056019c1b480c315b62cdc32085df00e215f401e812b0f11030e05780290116066c002800b012a073c0cc81f9045e00ac004811d068a190406d8613020616e405e80c2823b02bc045819b000a002c04a81cf033207e4015806700120d5c026811d02d2059c02081450c5e25bc23f897282cf059c3c441698c360f0c3064167825618bc0b0c77b0ef20a9c0ee877f066a1d8a09bc1db0ef104ae23f8784823b019c015800500120134057808b0336002c04a81cf033207ac11b807b0bae17942ed83bd0bc20fd41f8837b020a039c26684ab023a091c2ea8137072216f42f1831b080a2f6208ec79508fe1e5a082c5d7007e0abc155857500da10444ed40b1817a040c2db40af805200ac03385990b4e0d1425340298012002c045819b000a02540e7819903f20c8406d836d06de00ac23c8357045e02bc05880290c6e183c064c0c1019100a60e7845506da06640fc836f00560c8423c808b00160b84014861b0182249449782cd08c618ec21886488053073c664836d033207e41b7802b064211e4045800b045e00140048029018602fc14640c3925e11fc495402986de002c19082e1000a0444060811d08c2249448d82e9127e0dfc1588029051d02c6004800b0642036c1b6836f08f216ac2d0846102d224ba057c0090016022c0cd8005012a073c0cc81f90642036c03d802b016202bc2d485ab080a1692057c08b005607e4061836d06de0c8423c800b05c207ac11b822f00ce042c06080af099a134425580c90bca191c31b849f063624bc2318649092a109449282cd0c7610ec30581bf042208b4225816706f60fd432240c988c224ba061c61b0c32101430740b18012002c045819b000a02540e7819903f20c8406d836d06de00ac23c835703d608dc117806701620ad4064811d0ba6186c30c860f093a0c6c082861d08ba030a082c00906da0c84151849705860f6403681050c2e15dc2d982c9007a147a08ec0c1125503261b6836f064211e42cc85ab0b421184061c993028a1e82058c00900160c8406d836d06de11e417080b1018616ac2d084611439030e0058005001202fc060828c8163254c4ab832512bd00ae045800b000a08141aa802b0336331c0cc402b868e0db4004835105420dbc045800b05c20d541028067030a100c20984830056065c03d80b10256030c06a821f01b5030e1198cd1000a00240268111033a077c0d18161028e03242d080c30b2a04dc11182270b2e167c08e859a819307cc060860d0c32183c020831b0192039a0b0c1610b3104ae1b7808b00160d1c170800506a2120c033820506aa100c209802b032e01ec058836d00120a840f280db0222068c0ef823b19a201340c2812b0b3216840a381698186040c2ca412b825605862ed85e30ba60c6c05780c981921332095c12b0182051e0a28762819312ac0648bf6825707cc30686190c1e010418d80e7099a12ac06485c102f20f0430b40c9838204bc22640b18bbe18fc31a86290b4e07cc18d80410216039c26684d1095603240f280b10c25032624f820f046604dc2e38165038208b2058c23b02c202c40e085c702f20f0431e40b1893e04441168449042210940d9860680570014004804d06da0a841b4826506de002c1708231047206ec0e681cf038a064c0f280db0056177c2c886350c52169c03e80410eaa0a9c3a9402b800a0024026811103be068c01585990b52165c2c0859f0b42127c0b2812d025e08440f68ae5035602c2015c0710222068c0ef802b0aea15e42bd85710ae607cc020812d02d100ae1b4800504ca07a408881a303be037c064812b0c1e163c2e280c100561a82095c07d05d6160c09686a68243189403e858c81bf00f401f85d681931d543ab832b0e99019e064806706a20d5409540c98402022c005800503362b3c11c81cf1986051a033c20101160dbc1b4841903a2065c033832101be03240a540df811608041b78369083207440cb800500160d4c05c809480cf019c06f8353068a169a06fc20106de022c1b4841903a2065c0a580f10241019e100836f01160da420c81d1032e01ec20180df00ce19041a2812a80cf037c15682010016002425784cf09a2052c66584ad0ad60484119817302d605d461883450afa17ac31e845b00ce0794027805101b604142dc42ad8076052a146c10304fd022e1a7834b011604ae0a58121800a002402581210099022e1a7812b069a17941a585d706da0014004804d0686))))) (q (q (q (ReplayFast.packedGroup 6 0x25f40fc834508e2088411d805100ce0024024817b02de05dc228811f0b960efc2e4406d80aa00fc1b68029007625f40ec81850ed6258c15a824d12d101560288145005a0094449403b80a201540368091007607740a28962807700fc1a2808700aa0024005809501b6014401d80e68123021c01f834500a2025402a8091014e02f401d80090016036c2d080e501cf051c48140e58c26002c0028009017e09fc061c22b020502f6004800b01b616b432180c90c39029e0488087007e0d1404a806d08be1174309406d80a201b402a40918012002c043803f068a025406d802b0b56186c32080c101221924231892e812300ac0458637007e0d1432080090016021c04a80db06de302c30d85ab01822494166863b06d200a4048841880ab00240058087007e0d1404a80db06de302c015808b06d200a420c80550b5618dc30d86410182249405382cd08c618ec048864880ab021c01f8345012a022c05e80550c1e18d40608461014d02f60058087007e0d1404a836f181616842d38461014e1e2415a87b91415029e004800b010e00fc1a2809501b624ba02ac05103ea00fc1a2836f0056022c1b480290832074407380f900aa065c11780c308c2117c2dc8643042a02f424a80e5086210cc26486390c0e134c1ae80a701ed030e1b7802b01160da4014841903a2039c07c8055032e08bc02881f5010e00fc1a280950c2616cc22e835b017e187407284950992109421884330a36184430182cd014e0c5c18640558012002c043803f068a025406d805106de302c015808b06d200a420c81d100ce06541df80550c2616cc05f80c304c2248c192892480ab0014004846108be18f42dc8643017a030c024817b04760fc411483d90bd6018c31980550f7d03e607380090016021c01f8345012a036c028836f0056022c1b480290832074407c8195077e0434230845f0c7a042c321410d8012002c043803f068a025406d836f0056022c1b4802908320744309861708ba1874085cc1f18ca08ac20e823b092e305c0bd83d900bd03e6004800b010e00fc1a2809501b60dbc015808b06d200a420c81d1032e08bc08140e780a207d4043803f068a02541b7802b01160da4014841903a2100c618856b09a20394073807b00fa03e405b859081f3002c00280090182196c1404051807e0d14043802b00ce179407c8050820b199461840958016002404a40f980ce00ac2f280870b3207dc01f83450bbe0dbc0458369005210640e88403001600241b6845b12fa11c461881f9044215ac0cb81e309a201ec25080d480a3002c00480510ba602560fc83e280a3177c2cc800b022200240ec80c108c2036c448891a807f021c0158067011600141b4800904ca013404a85d70bca1664028803f0aea0ef42f0817b020a0fc2028c067005602542f280870b3207dc02885d30116176c2eb8369000a0024026835704ca0dbc0148419080603e422d8c310ad61344073807b00fa196c2c2409580a20da4033802b000a0024043804d01160d5c13280950b5618bc30d804101620ccc07cc1610f1102c6058877a81a31dbc15387708187051c3b04095818601441e1860d010e168c045802b005200140048067009a0da404a81f5093a0dbc20c800b077e18ac06880df028a15e44b1897302f604340ee83f51206113c06980fd092903463068789026e168c085800b001200b43b58779028207740a380e501a61344632822d0866068430240c380a20f0c30680870b46022c0158029080600140048067009a0da41ab809503ea09941b7841908b60cbc19983371862158c2b584e309a20efc31580af01ca039c05e807b024216dc0e18c0d183e0fd41f88605009e0e4c1e683db0422170c2f4816502a502561b7836d08e60f0c306863108be1e24036c14512e5014601580870186129c06181f9012a079410e8221046600ac045808706ae067406880bb06de0da4014841903a2065c03d80050012019c02681f301c61324269811d078619242dd85ef01f2013c028806d0afd047631885b70bd203e4027805100da15e2061c1f9012a079410d82210466083c015808b010e0d5c0ce80d1066202ec1b78369005210640e8819700f6019c2eb85e50b3217442f385af03ee0d7c1de82190bc2029c1fa85dd089e0c4a04ac1f900ce00ac045808706ae00a4201845b08de0cdc0f18233043e087404a85e50b32179c2d785cd1862158c2b68bfd079a0f3c1f885e0812b00ac045808706ae0cdc199832f000a0da41328095015f05144b5896912ca2ce4481409583f200ac045808706ae0cdc0f1821f0466083c237845b06de0da4014841903a2065c03d8403094e07cc07384c909a215b42b58095186218ba04ac3c10786191432485bb07e20d7c1e6848c810f0dbc015808b06d200a420c81d100ce06141b6820306a60d240cb80ed01e2021c0f1819d044211c2043c36d06de11e404381690ba5021e1b7800b05c20da40028265010e179406180ae810f0db41b48009054233441b7800b05c200141328087012a02ba043c36d00120a841b7800b05c2177c57881de805300ac033808b06de002c088800906da066c014820306a60d2407680f1010e066417082a1046206ec0e881cd03c611e408e85e50bbe16142ed85d30bc616f40d181df08c20c740f88405025e153a08ec36d06de11e400582e106d2) (ReplayFast.packedGroup 6 0x9bc1ba828680ab097c12e800306ce0b82028c2db05ba0d9c5bb404985360a741b2800104c901061ba8aa91882075422a403f83ae02e201dc967028a1df2016c1f9043a08ea015c3ab028a0aac1f781128053306c132400b957e0d0c625400986122302002c00500120db401f802b06960d341a78ca100a200ec0268029001618bc2f2804100aa0342014c02b069a0d2c028803b069e129c2cc400b86da00ac1a5805100760014004834f009a3284024803f0052002c03680df005a258c4b4896f0556101c0c7847f189e15e4316882f12e60efc04982ff05ea18ac0eb80af02f60782016c02b00da0bf4179836d00123284172803f005a25a44b589650556108a036c02b0696014401d800500120d3c026803f0ed50156002800900560d2c1a780510076013401f82fd05fe01fa028c02b069a0d0c01f836f06da11e4028805500da01f419589631872184a03ec00b00560d0c13c82f506da00246508049007e25dc41a818f131501b6005802b0686014413c82f506de0db41a68479009200fc4bc883b031e264a02ac00b00560d0c028827905ea00241a780db009200fc482890d031e208201dc02b069e0d2c01d405186da00240158ca1069e0d341a1803f06de002c06d847900a2184c036896303ba240a015c03f00520dbc005800506d201541a8834706aa0994170809b005601f404385db0122052a043c05506a200fc1b4800504ca00a4005835501360dbc1a382e1005601f431285a5001204fc020804d00fd00ae1b7800b00aa0d1c170836d00120d441508369000a09941aa803f09061214048802b0296036c0ef85a70c52177c02080b080ff1dcc024803f0e9e063c3b6405586de00a41b48421009200fc005800500120db44b1896f031e20bc04d80ed06a60d24481826505420b844b28969147225aa024c03f005200141b4800906da01241a98349069e17d413282a112ca0a9c4b4404980fe00a4300803f06de002c0028369009210842fb809b12de20bc23f82ed010e25cc4b58b8512c9012603f802906860154024408780fe00fc014836f06d20b94177842112dd01fe01f802906de002c002836900120db41a88347069a0d5413282a10bf60b842fb809b00fa120c24281df0056036a03ec83112f6263c177883680db25e461c890e80ab00a43008029069e0d2c2fa803b0786173a028c36f001600241b680db08f2077a01fc03f00fa00a4002836900120db41a88347069a02442fa82a104ca052c2e78145016100fe016807d00aa00a41b7800b000a0da4300803f0bea0d1460583530696012421085f701360764036840500a217fc15b82630d0e052c2df85cf025a0514352406d940e34340c089e309ce0adc54b843f0f0900fe014807d0c020dbc0028369077a0f0c2fe85cf02ea0fd40a58149040e07ec024834315b610842fb806d00fe343412385f3072217fc202803f140d01fe4f1847f00a20cbc4f3407d80aa00a41b78369031a022c04a8087014e01f4210806d00fe1e1203ec0a7012a021c0458055031606240c682e5069e0bfc18082f513c601f450340a7812a021c0458055031606240c6802906de0da4688842105fa0bcc172834f1096214403ec2a714ee2e4c317807d0b4502560458055031600a4005800506a20d341aa8091013601fc3a8408b80aa062c014800b000a00241b6808b06a20d1c1a683550542026c427408b80aa062c0c6802906de002c002836900120db4043808b19420a84210834901363442045c02906de0da44278ab313f9021e02a802906de002c002836906a60d2c04d84211a2101f608280e280db00a40058005196d0156004836d00aa01b4043835100f901b6053805500120db4036807d868e0a844e5406d805217d402a836f001600141b48601077a0f0c2fe85cf02ea052c0a48235040e07ec2ce808b06862b6c21085f7013601f4430885d10c601b4196847f05d228f203ec02900fa02dc2c340558052015405385f5012a0aac2e787790786024430040a780520dbc005800506d2302c1a883530696273421085f70136274c1768848812b052c014836f001600141b485f501220a9c30083bd0bfa05d40a4820703f6022c1a18adb084217dc04d885d144e0bb423f8a23065e28a2045c5f10b3a18041b7800b00120db42fd80db08f20304230893880ab022c02a877900ff05141558c4e80ab022c1b7800500120db4048805500fe06441728343069e01340258173029207ec23c89d305e6275c64789cc812300140048355009a012c1048cd280ff022c1b4800504ca00a41b7800b00aa10840c88a27054e1894175807f1476168c1a482e0811700a41b7836906a20d2c02a84210322274a043c055032200a41b7836900120db44e986a913950156014836f001600141b4800906da01542108849013603c41a9834904ca0a84043878b14420abc3c640878c5e189420489d280db00241b682b500cf0ccc150405586da002465082e51092272c17f83a70a4a271a028c44113ba0bb442540498bf61674300836f001600241b685f108f2036c064403f93a600a41978331033a287449581dd0be100ee002800903f6052c669804a8057002c00483e2805300b40368055007e0db4014803b12fa07640c2802b0ef206042738a97022e04b4352402b805a022c043800506de00ac1b480290832074401f836d0076)) (q (ReplayFast.packedGroup 6 0x2c08782c11a7d002e0118c6b0532002a0c3c023000e315a0b8c0230006001c1588adb0539008e0b88023112505c6011801b0dd9019e09281270252053c0334151926622e20a0cb4d101d03fe0bb81868047008c383802301c7006c45840b597ae2c945ae40a983a63072044c3a3091101ee03d8a3d065628ca03dc327065228da033c53d16362fea011c0670046046c044807b015206841bb889d00e62c82054c06703420ddc670882d00ce008c08d808900ea06841bb80a9016a35041c540df824e071c6528233036902d650389fd17322852054c02303420dd4030806706ee0e2a033c1a106ea338403389ed015203fc07180b500ce008c0d08375000e320403080df14222d642778aaf13f204be185851c815303fc03380230236022403981a106ea3384054894481ff019c011811b011201ec0d083751a4202d403381a106ea33844f68a0d074603fc6a08b9b13f103fe03381a106ea1aac071c06703420dd445d40b580ce008c08d808900f606841ba8a0280cf019c011811b011201d445c80b5031a06841ba800702822814640806101be27dc50483a7197d019e09780b5004606841ba800700ce320403080df01c603fc26f817502a1038e45b80e313fd054636880e30e2d019e011818d016a050409781a106ca001c6738a1902a22534158806682a30b640114141874604e66238a9309f2067c0938125029e04a4402853c825f02d40c680230236022403d80a903461f1a071c447061606a42168b588153008c0d0837500c2037c05440b5804633840a080b502ea1c2a05ac4dd152e13b46238b471a1227ba011c0230daa06ca011c1b3016a038c0c6812f004a008c08b8a97188e132c1d388b7000e32046a087b481ff0e9c25f40e381c606841ba838f114d038e01281a106ea007436d40b583420ddc1ba80b51382009447b40b583420ddc05a8703115502d60d0837719c2001c09780b501fe009468380e311cd03fe0d08377004a227205ac12f03420ddc1ba80ff004a05c40a8827704a2095409c88f300ea2e7c40e80b50316340c329868509b20d542948689077a0e120b8c1a106ee3384473415183420ddc13981511202069c1cf88d882a30c3c47940ff804a06841bb8ce1000e239c07f8b9b11da32046a0818911fa1edc15d815081ff001c071c3a3074e23f464088ec8153001c64080a900e601ec0d0837510fe0b9c493892309460e9c46a40df831a001c640811b011201cc03d836701be33440718d5b05ce248c23f8325052e13bc2a2855f168e102c0b8819f088a32c2071c11b0112038c06fc1a105fe01cc1ba836706ca000c0ca8b45159a07e40fe81ff012e01bc06f834509e609bc12f40e38236022403981a106ea0d9407180ff000e320403a807b033a0d040d788d90fce27dc50580f50656077433941af99a206340d781b7004222da0dbc18d194e143a0d7c7e50fe2143c0ee8c00828333840d74089811206841bb8d11034605020d7c7e3004222d20a0c0a916c222f2054c007028232040d0837500c202a40c58ca7035e338c45b41af8316329c0108b3b0a5d05060d08377033602a40c58ce1194e151c0a0837506ce22d40d78129073e067c0d489f3091e0ee40ea8c12835f338445a8b230d61050667081a106ee27c40c58003000e27d423f840f05da27ac03b8921033a07740a086930efa0d54243835104120132054cce1109a06841ba806106ee02a43d68021103902a60c680a9074e0d8206bc1fb01ad02a60038c81109d02260d083770112211c0c681af0342338441f8007190221041d38375108614bc25480a8835f06841bb8089108e06341ba8843108a311c54b80a982de1afa044c1af03420dd405489bf07460222054c18b0e02311c54b80a8835f06bc52d41b39226228a0afc15f115906be0d783a7011314bc0d083750952022468141af800e32044cd41ab99c227620d1cca7160906860d08379116506561b38365032906861bc819980361c220cac48f078e11ea0c9c0210ff906261b2856082f735641cc4175831a05ba07bc157026e03da0b7c131022d024603b809082d70eb45b34169875a2c6209fc073027d01b617b806c80ff100403f409586ea02520b3c3731a5d03461ff80d082cb113c1fb8373083208146974163981e048a0b0c23d1569056e001810a82a70c442214063800e05740314147828e28b457d8974828f051c0c5818d10cd051e1c08832828306340a28a9c827f0cc417a82dc826f06bc0d6823a825b11ac5d2412b800606da090c0371901024619d803917c20dac170834f0121042e142810a80bb017466b805e823f227c44a818f101904761a1829a82270bc417040e588fe0392061c0c30ca904460038367065a0b82086c6af00421b42085c375036d041e1bb82f707f6097412c8262820b0eb423440f996460b141f340f7902a0b3c11d40f1865615ba072c0f50ce9038e0ad8b33044a049a004c3070011037e08884291692318a068c003010f0c3c04340c986d62b8c221822107be11b2060c3f1073502f614287b2816f0ecc32c40b18a26142457b4095850a0252057c35301a9029e1578c10812b005417f826281270abc0a28cae8123035408380da81170d9c043c2df05c501fe19c82e080fb123c1d783e480db0ddc1fd8b7e80a30bc402a805104de01b45bf83ff062901b6178805100aa) (q (ReplayFast.packedGroup 6 0x1dc19e8bb5025608ac1a7834d01b608740f08365026a030205cc3cd0042019405c89cb123a271c3628bb505ca149205cc98101720f34010894c817306a40328a8903b200a4102803500ee0cf45da834f01b5019604c80b900ca07d445b88b11182230c0ee848b06562c2205cc09900ca0f3405c821304b201b44a688b11176203c45f80c5831e04e205cc09900ca091c45b409980520b0406c836b0189019605c819900ca07d404c8a1f13aa286c0ee8a9512e102661e680b90332027c03281f50132272c4eb89cf13a60cac2238a7916562efa04cc3cd0172026404fc0650456027a04cc0b9033207d4032802901be197c0ab8159047630bc07880a900ea005404c4199817234f4109806d079a253412c810181e225c45088d11027103c60d4852f152613c4688882f0aca25ba05cc9810332040405c89cb01e2275a05cc1f501720e0a0f7c2a903dd07d61e683ab085d040605d803d13ce271c08089da833307d40cc840100462f741d0808104c7259442587c3138d06664c0812b03ea06641e6894d15420d8c13184ed035205fc134c01b0901098e3d189ca84c308c424b40138562004a12fc7c3102d0976688836080a7014c19d8c08817307745c14021876610041658bdd00460082054c0a90171096603a82f917110956286823284a307741958d0a849f0eac1d68a18849b0ed40e7424995d62312123c7d91165090e1958b0b03ba142c276855d191108f600d87ae82db0eb44eb40ff82da03fa115c22b08a5084e0ad8212847301cc666403180e600c2119c3ad0de9044e03b811282030eb41958100845f0664459422d8e8208b41e888fb00361d12116c4c511f1044e1988112845711545c38bb8845301dc198827882d3008c00181691559089e0118680844b2e6c10241c5860a09dc0e284d88443238c0ad88130102238a037c27700dd087e04089da804b02d44fe401d803a009210ec4711a2611e210dcb3913b10866183852a842b04243a8406f85ca01ba109c2f1171107d620081f4804b00943684211854a2d5a107c2851651026e013875a80ff0b94166809a804301fc5ba840106720ecc1a68479004211c20b4c2e502d10826098802a840f09dc695406580ca01b2102c7c910fd07ce01781f28407055c5af4201857a12ec13482cd14f107f61c4807c83ef053c06f41f5865e2e020bdc3fb02f507ce008800e820b0af408241f189ae05d2088c4a90e5d01461878ae3065e044402841e3926e2ffc412400b8022078a002c005001502de00280b682c300140b041ed800a2d8a0f5c00515c1078e00283c483bf00143e841db800a2daa0ebc00515cd0756002865883a7001424d41d1800a1542084c0050211003e002800e839f00141b84169950e0992032c28506ea0bdc032834504b9039615e816880db01b407241cd820a0aec5cb8bc2839709cc1828bc2838324c40138880837f113c1fb81b903ce04cc0df82fd02c906e623b8123037231020dfc13704761a440934197824604940a7819f07ae2cac1e84193846a31da0bdc00502f5029e53980a682cf05940cb816681cb03941a2841a80db0c3c17b806c810f0ffc043417b86e6154a096c88700361b9a095c32f04f1048624880dc823b2d4423b830505761032048c43d0396110a029c0390676024414e40138026014c19680508027004c1b2836b05e22de2088c3ff18be0b6c011824f0255043e1978426820f05dc0234101891604b207ac9c91a5a2482073c36b0545039617b83fb05b501560cd820c8027004c158826f05e20cb402a401385620bc419680488017002c009810e818b00dc196829d056a302c03b806a81230b04048406d86ee0fec22b8351068e01b205fc987028a1e6a04fc28506ea05ea04dc0c5013501be001802304c50196142810680430084032406b80ba01c45d88233174501961878d1280670abc124402989ea141a010c029004204843594021865a048403783b1057e00cc14d82a504e209dc12480210a0231ec1b1403380660afc1d8824300de355c0e0827104ee0cb414d809f06a60a9443f82490a0613c445888c303ba06040c2809b117e063c4074029805201ac0198065065a0afc1d88243110601bc4708d5702420a6c04f8101033a00f446e847f06a60d4433a8661017e1a5a035c029117100ce15f83b1193e0b541a5829a805300a4019806585e20704640811105620992019c2bf076200cc029c32d053500ce09083b1057e090c080806f1aae0d141a5809f06a200cc01ec9e715ae247a019c9e70fc206744f180e5123d00a609080290562064a014c9dd057e0ec414d806f053e327c1a3834306920c4c01c8121020200cc0e081bf15b600a4035837708621c3c3f3814b007a03d44ad876712ae039c032847f0ca100f608e80530c9a19e432b867d0cf600f4202879e823b199c334866b0c961014032879e80a70f041e1867f0c9e1a0c0298c170cd901be1d882bf1aae327c08e807f06660a6c1a8806f062507162a485290ab5070e3a481450f99047615f83b1069604720e0c001190106fe15f8476837701841428b1c836f0a9c1e541b5874e10ba044c48b011106be00d87588117008c04541a7860e2c1a0d1c00518d1022e187808a83430d9417581a4832b08fc56f40ff846603fa0c4cc9702e900c601883e8821f0904579400b8046000c00382b3157e) (ReplayFast.packedGroup 6 0x58c0bc83f2815f07440118b3680a30af4028409d864a02745a78aac81570ca40ee871c8123079c0b340398156016401c80ad067e02ba042c6f30036226200cc0c1010a02440dd801881230344042801b101e22f404888ba81a30304064c015017208fc08080850033006411e408581a2021406080b905b203243e1836107fa1b1c0c2837705fa0e5a068c0c1047e005406881eb0219034611280b881832dcc06040c995422aac3e180de81630c9414280b1039502265c58294810b0074020c08502be0e9c06180c9010a02e4020811d143d010605c80c3010a0324107820501120064142827105762d441828a8f0642034402087ef03760e341f840c9810a26941d387a9019202140448019018602e45cd820501e200d405e885881e306f440440c98f8602e4061808501120b6400c87ef1736081401a80bd01e221da044c717010b030c07c8b5108ee0aec1828085019202e407f840d011103e607f8085019203e4149818b1a0e2a4c0988542820307ac11240ff8f5203e608583a7010a032406180b91736081400d880f047e00540f581bd0fe1021607c80850192030c08080b905da006407f8b5108ee0c1416b854a81ff006407f83a10756043a080c0f9010a032406180b902020a145a88477060a0aec1d38b3e820303fc1d081d5134503fe6838131133d03e607c8085018603fc06483a70201043e3ea899f134235440ba8b1d038a09d2085c019019104060f8899e81f3021406480c301f203fe04a883c81f3268c0f6883d133e2684103813a810b0324042818b018602e41b08ca707420eac28c854703aa006407c82ed16ba23d41828b51020103e63f681bb1429021606480c30516021404a80f900320b643d383ab0376215207cc0c3012a2d4423b82bb060a0a1405c80ff167d021606480c301f2021416c83ab003204063f481bb1419021607c885301f2283c04280c281f3032405c813101f2063416c8189194e32d41d081d90a3214d42a3819f070e2e740928127059e09dc23e813d04e609c4118830516220f8207cc0c9018603c607880f901ff0e840ea885681f303c409880b909962e6c00c801b152e04540a287a514ba0852078c131002a0e9c05c823f09962e6c00c8a97040a04540e981eb03850346000815b047e06e40ed81350266078406d80dd06aa126423a40c98192034206fc1cd0d91034605c81bd0e3103261d380c903160d8454981a90d9d032606180c9012a1b02064c0c30df61b0416c8715010b0ddc18184830109031623e81b68183030400d88b281871f6411740c18fb21c22000c001021502f603981608173004c0a84091822221c2045c91913f1021e19282a915062e342324081866e11ea03ac01300db0c4c571406983ba2c22030c0c7116d01461218305164d004e0148013061e0ffc13a805104fa01a2028c013061e00a4043827d00c2014405e821e80a3014400940618052004c187827d07fe09d40308069847e022c1264061803a00a4009830f01a2075c102808700ea01b421b819b017a043c1a6834f05ca0cbc1ff823f0116073c1d082cb04ce01a404082210492024403084ef0172030c23a40b983b20eec0644061896a14040708060810301a4489806d029600a4009830f01a2075c0438075086e066c05e810f069a0d3c17283ff047e022c0e7827304ee001c40a806503ce08ec10681d90192067c05c801b018205f4040871a818313bc280824b0e1102e6187808700ea10dc13440698052004c18780d103ae0814043807500da10dc0cd8c49021e0d2c1a7832f000e012c026805700d205240fd86550902006c048c013061e02f421b808700ea0ffc11f808b039e0e8416582670442047c0c5824880db00a4009830f04ea0ffc0288b6f012201b46104051861e014461040918122098422c409f91ae006c3954099818a2282049c6ed0036224a044c01b115d01de07780da80cb055c07f812280c31d743a58b910ebd014e0d48a93166a2aea010c8b717de22ca009c01d0026228c489801380a6008404f8012804331cc014401380421c8c01088bd0042014c036801313f6285c50a83a703522a4c0c6896c80a700a402980f9004222f40108b6080a70084014806100a600dc16080d904fa0e841b2836b060a0cb414e8c0b06960d4422b80811492236c5128a450cba291a029c021005201844fd87d913c100861e68053013e00844588d3d0043008403280df029e22ec460808911850196010805300da004c0fa8029017200d403b81610201014e02980991162014c010806503ea21fc11488c1118622fc2978197095204a464a889280a734f405c805300420f341da80c102f6024a062c01b0df1024e02981f5047e031450f89e512e227fc50d847f031a2ea404982ef0f0e074c42c40c5835203c455084ed018a0f44182813e818b28745a3897280a701dc01480d906d6014a060c0c113ca27fc5088d49054e1c5c28082828183030401083a306c606a41e680df029e03141168a13060a15641eb40c5818a022450040c58a02148c0448718818300844f389df03ee022205cc0650409008603283cd0802008406080b902560964036894d022622344408889018a202a095c0b900ca04ac1e68021129a2ed417283630a0222dc2ab88b28257008409687d9110502e603284010172044c10240c1880200a41c68205006a)))) (q (q (ReplayFast.packedGroup 6 0x13c1028c73033a06d400d8b9b1395006e102832918e6077402c89db0e12006400d837b0089016604a80d100321a544fd83ef13f1013e00b8047000a024c639803d040a06d40278b9b146d013e0da89e70192280201ec00b03be0b0413e8015184e0c1401e820300e230d407989e718a2247a023c03f002e00140238341009e046c0ce8059079a057460a8205033e26a419481dd154e342c347835d042e055427284d5014a03ea02cc005002e024c0238059007e081403689d1139204144e5406d83ba0ca40da806d1a6e014445a80a3052201fe6a489ee80a3077403f878300a22a541fb878480ff077409a84df09de060c0cf8125025230fa036c1dd065206d4036807f13de27cc61e88b480ff01fc4f080e513c901fe0ee813509de06040c2801500fe086450b407f83ba0ca415e8417151e05ac28584c300fd01b64f489fb015627fa02cc19d068200bc0848011001e00f40f48614808f1f5c00a81aa807f33f44fa4017802e02e400b8d54805b029c2654017800a00d405e803f18e6002c01681b5002e34044eb89cb010e1de200bc03f18e600b40da80050016016403680850aaa005c045877f0f0a011c00c408b836a021c4fd89fd0116011e1808046810b002c0368c73036a02640428087035e1a8a036c035017a08ba02cc02d000a00d405e803f001601b4032815900b20484190808d01da2d2a016c005006a00fc0e880d9058209f409f83a104e20c140548be7006a02f414e834b0512037410181e701da025c01680da811b31cc0618a0113fe2c344fd405d82da272a01fc9a9007e001402e80b1000a294c0ae8c15164601240cf8129019602340c2817f09ce2a5c0478117112d023e65a86cc811b0d0c054809680d30574032405d807e001401a806900ba205404688970222057460a8b23038e067c0948cb5030a06344f8808f194a08dc0f280c0811f205401a8203014208ec0ff820b01b502360468035000a02f4034805d007e1b34047810702ba03fc15d8027116633443ad8bc9116d023e01a88150406079c11d80eb01b607e40ff80a1020e3054591819f025232d40c686dc811b00fc21589ef0856041a034c01101d214e4337806880bb00fc032815d14a500fe02e803f07d60014046808f016300441a180a90471023e1e682c7064220540fa8035092e03b41a180a9012e0614617808f01fe055c09e8125033e038c01d8a9a811f0f3440a8497006a02f419081f50406039c0718ca713e21ca428c8ab6811b017440a8005011a14e400880e900d102361e6805d102a125c01f81f507d6001404680b101be023c55083f709da054c0d680f681bf00141f5803f00ba205404680b1079a125c0fa8aa109da03dc0d6815307ee037a07bc157006a03dc09e80eb024a1f1406d40b1806a079c07b80eb01b607640fc81ff014202c406fc1f505b21b72046c1f519da049c0cf8ce101bd01a60f281f90325019609386710446012202ec03f011a0f3408e403f87d60f340028065102a01a4190805d092e00fc06580fd155a0d8404782e5030a0fdc04b81c902a503f60718aad06c20b3c17281850392025a073c343008d00fe1e68815092e090402e81d30092055c0718aad06c60d8404782e5155e06141fb82d3060a00fa071c2d9155a0d8c1b082e5155e06141698305061200fc1fb88be807f110c21e8137007e03ac04b408f85b227c2034c065102a001401a824103a60fac1e68121092e023c0cf81ad00d21ddc06fc03b006a132c5448a9703b2045406d812901d603dc091406980d200d454481d9018303b406d40b180762a7c4f8408f824e054c02c80e6811b0f343bb88b515421cd418581a90a9a317439b4069875233f2032c06901fa001401a87d707d619c402c80650482074c151829d07420d941b582a50162023c046835508420b6464c40b1874202f406d81d903ca08d40ff80b118da00ec58a812481630e8416c8361099606145398a890162009c46f8c110dbd02c61b58365074206a45ef82e5084222fa034c005006a09040e9804902b20484032c32100ba002409c88b480132a84555800880bb0f341d48cfd0eed012601a805b0572048a023c8150406079c0b2823a800b00140a840459166083c45d40178706230a002c141000a038c3834005827600146398093157a005c4ed824f0181005e0c58c73002e093c00c8b51060a01141c18b411785011605888c2802f31cc00b40438e4e006c4694017885e1f0a002c13b03be00dc1608017033a012440a806500ba040c002804700e22f9414e8c27008601141a1834703ce024402a80f6809304ec00b80d9074231cc024885910462154424885b09160ca40344049858209c413b827d060a03641d081df07ba098c12b825317ce012200bc13b058209c401b81df01be0b0421c8016827f0b0403a413b99c21fea09ccbe30e6904d62868aaf04d62c2a099ca010f762862096c027102104ae427839f1395047e458839f101d047601388b71182230c07288bc82272a8427681dd0306321c58441118d6a2392004c00905a5043e1d28a18821b062c17587c3194e0e840d2410b806e0b0c0ae80dd0821041e01388bc82031f0c66c40ff902a33b409381b1194a05dc02f40f9875224ba06ec05f020e048a06ac0dd15ba0352078c037176501ae1898b50800b0b0401b800500d5037e1298cd481a3) (q (ReplayFast.packedGroup 6 0x14a008cb0304da0c8415d8c788013002466f8cdd001326a40048011000a005c102802113d2259c10d8c15033e04240f6803b15aa27c2010c205129a27a410d832702122a8c3be401780120014010815d1646071c00b807d02f207840404017964604a460a819f02ba071c01a801700b605dc0f0803112ce0e7c4264031802e00c40344021801200844b389ef13e2311c1db818d152e2764084803b02310086008894d006a002400283f913d2259c4f7802113da338c3e1884d017a27646498919194e0b945f5877c8043132c29b8ce306e61f0c42680bd13b2324c65382e5030a2fa4210803b018900565a386dc80131b3400880050042057459183af001201f42478b33002a0e4c0ca84f2805f344465a4009805e081436b83a7064e0022017c0170dae2c8c0948c15033e0e7c0ae81c7006a016c0bb80d506420784069804901d20e9c581885880431b34008894d0042081436b8327150a15bc53e89e1055604243c14021805e009c36986d104f60082017c94d006a02f4080401782ba2cf200ac3af03fa10d2008c01113d63374008c3eb002a001400b89c90fae00dc1d9802f0022276401c814719b6329c0d24039876609041fc81cf109a062c65381a0805f0ecc01b87d713b200e408589ef0efa27c448c839513d9005e67f83eb002a1f5c0858037005e004400b402f82160014016802e807306346538540805f0b642658a730da61b741ca802f055e026a017cbbb07a5005e0808cf7021a34e200ac7d7021600141d98241002a024c00b84350852096c5698321005e33ac4248bff13a500be12e8c19005b0e8c0834017802e024c00280b702121f5c00a810b005a2724675852f154212dc55588cf025a0bb40c88c5501c21e3a016c7d70216005405b825d183200b40c68ca70a320e8c69c8c55142d00b608580b7002a0ecc120845b005a0c84569825b039e0e8c059402d90f2062c653851905a60c1c1d18a6a802f1f5c0858015012600141d98241002e10d4214825b15a602b4190802f005a078a00bc093000a1f5c00a810b002e070405b802d005f0e8c494402d8f860b644154017821200e4032400582a2001400f801718e600b40178043040a06d401e4043800a00bc00b827d060a03641d0802d003e010c583891e8087007c4f3402f805a005c002802f003e030c04f402f800a00b400b802f058209c414482c1000e2eac039820303ce10e411d8335029603c4077829d019a0d2c1a8809100a900be09f8016805b00bc0028017005a31cc0da815b0126010c192801906461c8a021c093005e001400b802d18e606d40ad80230006010c40a849701522b6c0228205033a01e4081832905f60bfc132835306a2052c04b84f70d1a061405f870d09ae05ba022c073017600b40da80450e3e00b40da87c3109d011646487c317e9010e0da849300860d04102819d0652272c0ee80450f7a1cf2022c8eb0652077434c848b11dd010e39f807304be2322017c005002e00b463981b502b6024c5008019008500b61608170802f001400b802d003e1ca2016c01b0009005e00b800507d600b460a8b23033e04a401787b113d227244fa8325007e34b4128818301e613bc031850d15f900fe1cf8864805f00b41f58017000a00bc01f805d00f605a44e5403f800a00bc60a819f0046000c67e8329154e0774184818309de143455782d105ca09941528233116d00be102802700e62c8c0948c15033e047a016c3eb002e00140118003036a00fc01689e913920c9402281dd005e062c0c6884d13e20c0c132807f054a0952022c9c90f862192017c0230006060455884ef05ca1434044402d807e005c00286d7036a008c001809c802f001400f801713b2006e00f86d2802f005c1f580050046061c55f801b07420b9401f802d1a8a2482016c3a1005a351448e402d8742009c55687c30652297200dc023157e0acc0018007069e0134025833502e610e40a4805701ad005e002801f035626a4002800f07d600fc016801700361d8c3c1877d01561e1c673802e8037001401f80030296005c0ce80230036248401d80f506522b6c345401b87d60014007803f005a005c00d8107000a003c1f5803f005a0b64017c02714fe1f0c5558a5d117e053419483f7060a044a016c3a9021d006e00d8929034e285a00dc145004e14bc25481190316297405588c0802f0fac0028073001e00fc05d89a9000a005c42687770f85005e00b810f0f861f1a00bc3a90201003e0ae8c1508560b0c5f280cf18cd001600280b91aaa001600d8017001e00141028c73036a2e6c03089ca800b003c002800b0036091400b80370582309c1018071186a017c0ac8102801f005c0168341003600140078c15033a067c01787b1051e03d430a81f313d227243be81830a66020a017c02d002e003c1028c15033e33f401388b103ba060c2778135116d003e00b802d0682006c002819d001e0a3c10280f50c2a00bc0f989e903de1df2017ca31018e23a2007c01b07d600b40da8017033a0d040028045040a0ca40238051005e0044007861503ba013c4e84051809e274402889fa809f009c08288b6808f069c4ff8201142d0116016801702660812016c0050036005c3eb8011021600b467089c9018e22d2016c04512421d8c01686e4808b03e4494403d9736276a00dc017000a024c023803d0682) (ReplayFast.packedGroup 4 0x60028009012631cc23381090002003c63e89cf13a21de41048706801f00240078001012631cc04a8203050a2d441ba81bf07e20e741828129109202d44e9400f801201ac0848001001231cc4e88009000a119c63989cb129a29bc5cd8b0f040a01940a7807505760f544e7400182120014004809308ce31cc4a6800100320032000c009000a024c007881508ce31cc4a6809504060a145a88375000206fc0f383f1073a0c1411d8129002208141078025109d004619b81e100ed003e004810902360104035800d800a00242338c73129a14bc254877f13f2107c38640099aaa26a40048023000a003400881a3044e2c8c0948c15033e003c00a896713d227c44f9803f168e13bc45a8aaf025d00560118005001a068c1138c15033e003c3668017040a1b5c00a88c114362a346914015860e147428c84f10029005e5918129182a067c1138073005d00464d483eb001200443fd801f0da6009c00b814314de0d8c2848aaf0035005e00b80270285006e01088b6802f009c3e18a5c80230fac004801f0046003400283b3086a00444f789f313b2061c01d8c19188e2a5c08c818d031627c445a884d07f20c0c00b40118012006c002802d004600341d98435000e0d8c0138505155e2304270806f002100860118003195a0c9c10840178616))) (q (ReplayFast.packedGroup 2 0xb643e189fd109e002c3bf837d055e051461f803313f20f24094827706e60fb41ce400182a20024002846718e625340498001000e000c011815b001a00644e789d10e0e22c4098802b0ef202bc17d82fd1092310c4e9400d800a0024049800102b6119c0118c7313f21c344fd813100ce067c00682fb0255) (q (ReplayFast.packedGroup 1 0x6ca000c00305960002001c151002604ea000c029001200040618093000a00242338c7313f625340008c470a6e29cc54b89db043e272c002800908ce) (ReplayFast.packedGroup 0 0x1003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20421 : (runProg 6 (evenMask 217) (s20421,get4 s20421 0) p20421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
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
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h75 h82 h85 h89 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20421 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z7142,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1556 96),(R (R Z7666 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2936 113),Z4462⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z7296 u75 75) u89 89),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,Z1833,(R Z3181 u46 46),Z5306⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R Z7395 u75 75),(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,(R u110 Z2181 110),Z3639,(R Z6814 u68 68)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7536 u82 82),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R (R Z2649 u50 50) u51 51),Z4050,(R (R Z6975 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z7188 u82 82),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1602 96),(R Z7689 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2997,Z4566⟩,⟨⟨Z522,(R (R Z7319 u75 75) u82 82),Z522,Z522⟩,Z1922,Z3318,(R Z6716 u68 68)⟩,⟨⟨Z967,(R (R Z7425 u21 21) u85 85),Z967,Z967⟩,Z2295,Z3760,(R (R Z6832 u68 68) u89 89)⟩,⟨⟨Z1362,(R (R Z7574 u21 21) u85 85),Z1362,Z1362⟩,Z2681,Z4146,Z7035⟩⟩,⟨⟨⟨Z267,Z7219,Z267,Z267⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7747,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z3049 u115 115),Z4702⟩,⟨⟨Z628,(R (R (R Z7341 u21 21) u75 75) u85 85),Z628,Z628⟩,Z2016,Z3445,(R (R (R Z6752 u21 21) u68 68) u85 85)⟩,⟨⟨(R u54 Z1108 54),Z7453,(R u54 Z1108 54),(R u54 Z1108 54)⟩,(R Z2347 u111 111),Z3842,(R Z6870 u68 68)⟩,⟨⟨(R u32 Z1431 32),Z7620,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u54 Z2750 54),Z4270,(R Z7071 u89 89)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z7240 u89 89),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1761,Z7804,Z1761,Z1761⟩,Z3115,Z5146⟩,⟨⟨Z676,(R Z7361 u75 75),Z676,Z676⟩,Z2134,Z3496,(R (R Z6778 u68 68) u75 75)⟩,⟨⟨Z1201,(R (R (R Z7489 u21 21) u82 82) u85 85),Z1201,Z1201⟩,(R u48 (R Z2471 u46 46) 48),Z3872,(R Z6932 u82 82)⟩,⟨⟨Z1508,(R (R Z7648 u21 21) u85 85),Z1508,Z1508⟩,Z2833,Z4354,(R (R Z7108 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1560 96),(R (R Z7671 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2965,Z4502⟩,⟨⟨Z498,(R Z7301 u75 75),Z498,Z498⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),Z3211,Z5350⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7403 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2204,Z3665,(R (R (R Z6819 u21 21) u68 68) u85 85)⟩,⟨⟨Z1312,(R Z7542 u82 82),Z1312,Z1312⟩,Z2667,Z4078,(R (R Z6981 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z7198,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1607 96),(R Z7696 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3018,Z4602⟩,⟨⟨(R u3 Z532 3),(R Z7328 u75 75),(R u3 Z532 3),(R u3 Z532 3)⟩,Z1931,Z3328,(R Z6733 u68 68)⟩,⟨⟨Z989,(R (R Z7430 u21 21) u85 85),Z989,Z989⟩,Z2314,Z3769,(R Z6839 u68 68)⟩,⟨⟨Z1376,(R Z7580 u89 89),Z1376,Z1376⟩,(R u49 Z2692 49),Z4178,Z7046⟩⟩,⟨⟨⟨Z294,(R (R (R Z7227 u21 21) u85 85) u89 89),Z294,Z294⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7764,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z3075,Z4730⟩,⟨⟨Z647,(R (R Z7345 u75 75) u89 89),Z647,Z647⟩,(R u48 Z2050 48),Z3451,(R Z6763 u68 68)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z7459,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,(R u112 (R u110 Z2378 110) 112),Z3852,(R (R Z6889 u21 21) u85 85)⟩,⟨⟨(R u96 Z1445 96),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u54 (R Z2757 u50 50) 54),Z4298,Z7079⟩⟩,⟨⟨⟨Z382,Z7263,Z382,Z382⟩,⟨(R u3 Z1774 3),Z7827,(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R Z3130 u57 57),Z5219⟩,⟨⟨Z702,(R Z7369 u75 75),Z702,Z702⟩,Z2144,Z3555,(R Z6786 u68 68)⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u113 Z2510 113),Z3876,Z6945⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R (R Z7652 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R Z2838 u115 115),Z4386,(R (R Z7112 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z7177 u75 75) u89 89),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1573 32),(R (R Z7676 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2984,Z4530⟩,⟨⟨Z504,(R Z7306 u75 75),Z504,Z504⟩,(R Z1892 u33 33),Z3255,Z5603⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7411 u21 21) u85 85),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R (R Z2237 u75 75) u108 108) u111 111),Z3697,(R (R (R Z6823 u21 21) u68 68) u85 85)⟩,⟨⟨Z1327,(R Z7551 u82 82),Z1327,Z1327⟩,Z2671,Z4102,Z6993⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7205 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1644 96),(R Z7704 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3031,Z4618⟩,⟨⟨Z590,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),Z590,Z590⟩,(R u110 Z1955 110),Z3412,(R Z6739 u68 68)⟩,⟨⟨Z1005,(R Z7435 u89 89),Z1005,Z1005⟩,(R u110 Z2328 110),Z3793,(R Z6852 u68 68)⟩,⟨⟨(R (R Z1407 u75 75) u89 89),Z7598,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u113 Z2719 113),Z4202,(R Z7061 u75 75)⟩⟩,⟨⟨⟨Z308,(R (R Z7231 u21 21) u85 85),Z308,Z308⟩,⟨Z1750,Z7775,Z1750,Z1750⟩,Z3093,Z4811⟩,⟨⟨Z660,(R (R Z7351 u75 75) u89 89),Z660,Z660⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3456,(R (R (R (R Z6767 u21 21) u68 68) u75 75) u85 85)⟩,⟨⟨Z1167,Z7464,Z1167,Z1167⟩,(R u112 (R u110 Z2388 110) 112),Z3860,(R (R Z6905 u21 21) u85 85)⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2808 u51 51),Z4322,(R Z7087 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u80 80) u104 104),Z7272,(R (R (R Z405 u68 68) u80 80) u104 104),(R (R (R Z405 u68 68) u80 80) u104 104)⟩,(R (R Z1814 u67 67) u115 115),Z3152,Z5242⟩,⟨⟨(R u110 Z715 110),(R Z7376 u75 75),(R u110 Z715 110),(R u110 Z715 110)⟩,(R u110 Z2167 110),Z3561,(R (R Z6797 u68 68) u82 82)⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R (R u113 Z2521 113) u115 115),Z3974,(R Z6951 u82 82)⟩,⟨⟨(R u32 Z1523 32),(R (R Z7657 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4426,(R (R Z7117 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z7182 u75 75),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1582 32),(R (R Z7684 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2993,Z4542⟩,⟨⟨Z509,(R (R Z7312 u75 75) u82 82),Z509,Z509⟩,Z1911,(R (R Z3262 u111 111) u128 128),Z5746⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7421,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2249 48),Z3706,(R (R (R Z6828 u21 21) u68 68) u85 85)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7569 u21 21) u85 85),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R Z2675 u115 115),Z4130,Z7009⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7212 u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1652 96),(R Z7712 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3041,Z4674⟩,⟨⟨(R (R (R (R Z616 u68 68) u75 75) u80 80) u108 108),(R (R (R Z7336 u21 21) u75 75) u85 85),(R (R (R (R Z616 u68 68) u75 75) u80 80) u108 108),(R (R (R (R Z616 u68 68) u75 75) u80 80) u108 108)⟩,(R (R Z1973 u104 104) u118 118),Z3427,(R Z6747 u68 68)⟩,⟨⟨(R (R Z1038 u68 68) u82 82),(R Z7443 u89 89),(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,Z2338,Z3813,(R Z6856 u68 68)⟩,⟨⟨(R (R Z1412 u75 75) u89 89),Z7609,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u54 Z2743 54),Z4234,(R Z7066 u75 75)⟩⟩,⟨⟨⟨Z346,(R (R Z7236 u21 21) u85 85),Z346,Z346⟩,⟨Z1756,Z7795,Z1756,Z1756⟩,(R (R Z3104 u108 108) u128 128),Z5072⟩,⟨⟨Z668,(R Z7355 u75 75),Z668,Z668⟩,Z2125,Z3489,(R (R Z6772 u68 68) u75 75)⟩,⟨⟨Z1191,Z7472,Z1191,Z1191⟩,(R u48 Z2402 48),Z3868,(R (R Z6918 u75 75) u82 82)⟩,⟨⟨Z1466,(R (R Z7643 u21 21) u85 85),Z1466,Z1466⟩,Z2821,Z4338,Z7100⟩⟩,⟨⟨⟨(R (R Z455 u75 75) u89 89),Z7287,(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,Z1821,Z3156,Z5278⟩,⟨⟨Z748,(R Z7386 u75 75),Z748,Z748⟩,Z2171,Z3618,(R (R Z6805 u68 68) u82 82)⟩,⟨⟨(R u96 Z1245 96),(R (R Z7521 u82 82) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R (R Z2574 u82 82) u118 118),Z4014,(R (R (R Z6971 u21 21) u85 85) u89 89)⟩,⟨⟨(R u96 Z1546 96),(R (R Z7661 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2924 113),Z4446,(R Z7126 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7145,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1557 96),(R (R Z7667 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2946,Z4470⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z7297 u75 75),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z1834,(R u110 Z3190 110),Z5308⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,Z2182,Z3641,(R Z6815 u68 68)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7538 u82 82),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R (R Z2650 u50 50) u51 51),Z4058,(R (R Z6978 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R Z7190 u21 21) u85 85),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1604 96),(R Z7690 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2998,Z4570⟩,⟨⟨(R u3 Z529 3),(R (R (R Z7320 u21 21) u75 75) u85 85),(R u3 Z529 3),(R u3 Z529 3)⟩,Z1923,Z3322,(R (R Z6717 u68 68) u82 82)⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R Z7426 u21 21) u85 85),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,Z2308,Z3763,(R (R Z6835 u68 68) u89 89)⟩,⟨⟨Z1372,(R (R Z7575 u21 21) u85 85),Z1372,Z1372⟩,(R u54 (R u49 Z2682 49) 54),Z4154,Z7038⟩⟩,⟨⟨⟨Z284,Z7221,Z284,Z284⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7753,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z3051 u115 115),Z4706⟩,⟨⟨Z634,(R (R (R Z7342 u21 21) u75 75) u85 85),Z634,Z634⟩,Z2019,Z3446,(R (R Z6753 u68 68) u89 89)⟩,⟨⟨(R u54 Z1113 54),Z7454,(R u54 Z1113 54),(R u54 Z1113 54)⟩,(R u112 (R u110 Z2375 110) 112),Z3847,(R Z6872 u68 68)⟩,⟨⟨(R u32 Z1432 32),Z7627,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u54 Z2754 54),Z4278,Z7075⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z7245 u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1762,Z7812,Z1762,Z1762⟩,Z3121,Z5147⟩,⟨⟨(R Z694 u46 46),(R Z7363 u75 75),(R Z694 u46 46),(R Z694 u46 46)⟩,Z2135,Z3536,(R (R Z6779 u68 68) u82 82)⟩,⟨⟨(R u32 Z1203 32),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3873,(R (R Z6934 u21 21) u85 85)⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R (R Z7649 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R Z2834 u115 115),Z4358,(R (R Z7109 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7173 u75 75),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1561 96),(R (R Z7672 u21 21) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R Z2968 u50 50) u57 57),Z4506⟩,⟨⟨Z501,(R Z7303 u75 75),Z501,Z501⟩,Z1871,Z3222,Z5459⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7404 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2205,Z3666,(R (R (R Z6820 u21 21) u68 68) u85 85)⟩,⟨⟨Z1315,(R Z7543 u82 82),Z1315,Z1315⟩,Z2668,Z4080,(R Z6982 u89 89)⟩⟩,⟨⟨⟨Z158,Z7199,Z158,Z158⟩,⟨(R u96 Z1608 96),(R Z7701 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z3020 u51 51) u57 57),Z4606⟩,⟨⟨(R Z535 u9 9),(R Z7329 u75 75),(R Z535 u9 9),(R Z535 u9 9)⟩,(R u54 Z1934 54),Z3333,(R (R Z6734 u68 68) u82 82)⟩,⟨⟨Z991,(R (R Z7431 u21 21) u85 85),Z991,Z991⟩,Z2315,Z3771,(R Z6840 u68 68)⟩,⟨⟨Z1380,(R Z7581 u89 89),Z1380,Z1380⟩,(R u49 Z2693 49),Z4182,Z7047⟩⟩,⟨⟨⟨Z295,(R (R Z7228 u21 21) u85 85),Z295,Z295⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7769,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z3077,Z4769⟩,⟨⟨Z648,(R (R Z7346 u75 75) u89 89),Z648,Z648⟩,Z2083,Z3452,(R (R Z6764 u68 68) u75 75)⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z7460,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,(R u112 (R u110 Z2385 110) 112),Z3854,(R Z6901 u75 75)⟩,⟨⟨(R u96 Z1446 96),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u54 (R Z2759 u50 50) 54),Z4306,(R Z7082 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z7265,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u3 Z1783 3),Z7849,(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R Z3131 u57 57),Z5220⟩,⟨⟨Z703,(R Z7373 u75 75),Z703,Z703⟩,Z2145,Z3557,(R Z6790 u68 68)⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u113 Z2515 113),Z3878,(R (R (R Z6947 u21 21) u82 82) u85 85)⟩,⟨⟨Z1519,(R (R Z7653 u21 21) u85 85),Z1519,Z1519⟩,(R Z2839 u115 115),Z4402,(R (R Z7114 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7178 u75 75),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1574 32),(R (R Z7677 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2985,Z4534⟩,⟨⟨Z506,(R (R (R (R Z7308 u21 21) u75 75) u82 82) u85 85),Z506,Z506⟩,(R (R Z1894 u5 5) u33 33),(R (R Z3258 u111 111) u128 128),Z5606⟩,⟨⟨Z894,Z7414,Z894,Z894⟩,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3701,(R (R (R Z6825 u21 21) u68 68) u85 85)⟩,⟨⟨Z1349,(R Z7565 u82 82),Z1349,Z1349⟩,Z2672,Z4114,Z6994⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7206 u82 82),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1645 96),(R Z7705 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3032,Z4630⟩,⟨⟨Z591,(R (R (R Z7333 u21 21) u75 75) u85 85),Z591,Z591⟩,Z1957,Z3417,(R Z6741 u68 68)⟩,⟨⟨Z1022,(R Z7436 u89 89),Z1022,Z1022⟩,(R u110 Z2329 110),Z3794,(R Z6853 u68 68)⟩,⟨⟨(R Z1408 u89 89),Z7602,(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u113 Z2724 113),Z4210,(R Z7062 u75 75)⟩⟩,⟨⟨⟨Z310,(R (R Z7232 u21 21) u85 85),Z310,Z310⟩,⟨Z1751,Z7779,Z1751,Z1751⟩,(R (R Z3099 u108 108) u128 128),Z4939⟩,⟨⟨Z665,(R (R Z7352 u75 75) u89 89),Z665,Z665⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3460,(R (R Z6769 u68 68) u75 75)⟩,⟨⟨(R Z1172 u21 21),Z7465,(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R u112 (R u110 Z2389 110) 112),Z3861,Z6907⟩,⟨⟨(R u96 Z1456 96),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2809 u51 51),Z4326,(R Z7091 u82 82)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z7275,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1815 u67 67) u115 115),Z3153,Z5263⟩,⟨⟨Z724,(R Z7380 u75 75),Z724,Z724⟩,(R u110 Z2168 110),Z3613,(R (R Z6798 u68 68) u82 82)⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u113 Z2550 113),Z3986,(R Z6956 u82 82)⟩,⟨⟨(R u32 Z1533 32),(R (R Z7658 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2891 u104 104) u128 128),Z4430,(R Z7120 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R Z7184 u75 75),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u96 Z1599 96),(R (R Z7685 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2994,Z4546⟩,⟨⟨Z510,(R (R Z7313 u75 75) u82 82),Z510,Z510⟩,Z1918,(R u48 (R u32 Z3274 32) 48),(R (R Z6055 u21 21) u85 85)⟩,⟨⟨Z936,Z7422,Z936,Z936⟩,(R u48 Z2254 48),Z3716,(R (R Z6829 u68 68) u89 89)⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R (R Z7570 u21 21) u85 85),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R Z2676 u115 115),Z4134,Z7010⟩⟩,⟨⟨⟨Z247,(R Z7214 u82 82),Z247,Z247⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7715 u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z3044,Z4686⟩,⟨⟨Z618,(R (R (R Z7337 u21 21) u75 75) u85 85),Z618,Z618⟩,Z1977,Z3433,(R (R Z6748 u68 68) u75 75)⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z7445,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,Z2339,Z3820,(R Z6860 u68 68)⟩,⟨⟨Z1413,Z7611,Z1413,Z1413⟩,(R u54 Z2744 54),Z4246,(R Z7067 u75 75)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z7237 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1757,Z7797,Z1757,Z1757⟩,Z3105,Z5075⟩,⟨⟨Z669,(R Z7358 u75 75),Z669,Z669⟩,Z2130,Z3491,(R (R Z6773 u68 68) u75 75)⟩,⟨⟨Z1192,Z7473,Z1192,Z1192⟩,(R u48 Z2405 48),Z3869,(R (R (R Z6920 u21 21) u75 75) u85 85)⟩,⟨⟨Z1479,(R (R Z7644 u21 21) u85 85),Z1479,Z1479⟩,Z2822,Z4342,Z7104⟩⟩,⟨⟨⟨Z459,Z7289,Z459,Z459⟩,Z1822,Z3157,Z5282⟩,⟨⟨Z749,(R Z7387 u75 75),Z749,Z749⟩,Z2172,Z3632,(R (R (R Z6806 u21 21) u68 68) u85 85)⟩,⟨⟨(R u96 Z1247 96),(R Z7524 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2628,Z4022,(R (R Z6972 u21 21) u85 85)⟩,⟨⟨(R u96 Z1547 96),(R (R Z7663 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2927 113),Z4450,(R Z7127 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7154,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1558 96),(R (R Z7669 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2958,Z4478⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z7298 u75 75),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1847,(R u110 Z3203 110),Z5343⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7400 u82 82) u89 89),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z2189,Z3649,(R Z6816 u68 68)⟩,⟨⟨Z1307,(R Z7539 u82 82),Z1307,Z1307⟩,(R (R Z2651 u50 50) u51 51),Z4062,(R (R Z6979 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z7191 u89 89),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1605 96),(R Z7693 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2999,Z4594⟩,⟨⟨(R u3 Z530 3),(R Z7324 u75 75),(R u3 Z530 3),(R u3 Z530 3)⟩,Z1924,Z3324,(R (R (R Z6719 u21 21) u68 68) u85 85)⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R Z7427 u21 21) u85 85),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,Z2312,Z3765,(R (R Z6836 u68 68) u89 89)⟩,⟨⟨Z1374,(R (R Z7576 u21 21) u85 85),Z1374,Z1374⟩,(R u54 (R u49 Z2686 49) 54),Z4162,(R (R Z7041 u21 21) u85 85)⟩⟩,⟨⟨⟨Z285,Z7223,Z285,Z285⟩,⟨Z1712,Z7755,Z1712,Z1712⟩,Z3052,Z4714⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7343 u75 75) u89 89),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z2022,Z3447,(R Z6757 u68 68)⟩,⟨⟨(R u54 Z1114 54),Z7455,(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u112 (R u110 Z2376 110) 112),Z3848,(R Z6873 u68 68)⟩,⟨⟨(R u96 Z1440 96),Z7631,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u54 (R Z2755 u50 50) 54),Z4286,Z7076⟩⟩,⟨⟨⟨Z354,Z7259,Z354,Z354⟩,⟨Z1763,Z7814,Z1763,Z1763⟩,(R Z3126 u57 57),Z5186⟩,⟨⟨(R Z695 u46 46),(R Z7366 u75 75),(R Z695 u46 46),(R Z695 u46 46)⟩,Z2136,Z3542,(R (R (R Z6781 u21 21) u68 68) u85 85)⟩,⟨⟨(R u32 Z1212 32),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u113 Z2507 113),Z3874,Z6938⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7650 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R Z2835 u115 115),Z4362,(R (R Z7110 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7174 u75 75) u82 82),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1570,(R (R Z7674 u21 21) u85 85),Z1570,Z1570⟩,(R (R Z2970 u50 50) u57 57),Z4518⟩,⟨⟨Z502,(R Z7304 u75 75),Z502,Z502⟩,Z1873,Z3235,Z5501⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7408 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2212,Z3668,(R (R (R Z6821 u21 21) u68 68) u85 85)⟩,⟨⟨Z1316,(R Z7545 u82 82),Z1316,Z1316⟩,Z2669,Z4086,(R Z6984 u89 89)⟩⟩,⟨⟨⟨Z161,Z7200,Z161,Z161⟩,⟨(R u32 Z1642 32),(R Z7702 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z3023 u51 51) u57 57),Z4610⟩,⟨⟨Z567,(R Z7330 u75 75),Z567,Z567⟩,(R u54 Z1936 54),Z3335,(R Z6735 u68 68)⟩,⟨⟨Z992,(R (R Z7432 u21 21) u85 85),Z992,Z992⟩,(R u110 Z2326 110),Z3773,(R Z6848 u68 68)⟩,⟨⟨Z1395,(R Z7584 u89 89),Z1395,Z1395⟩,(R u49 Z2698 49),Z4186,Z7050⟩⟩,⟨⟨⟨Z298,(R (R Z7229 u21 21) u85 85),Z298,Z298⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7772,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z3078,Z4775⟩,⟨⟨Z656,(R (R Z7349 u75 75) u89 89),Z656,Z656⟩,Z2084,Z3454,(R (R (R Z6765 u68 68) u75 75) u82 82)⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z7461,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,(R u112 (R u110 Z2386 110) 112),Z3855,Z6902⟩,⟨⟨(R u96 Z1450 96),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2787,Z4314,(R (R (R Z7083 u21 21) u82 82) u85 85)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),Z7266,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R (R Z1786 u33 33) u51 51),Z3146,Z5233⟩,⟨⟨(R u110 Z704 110),(R Z7374 u75 75),(R u110 Z704 110),(R u110 Z704 110)⟩,Z2146,Z3559,(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85)⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u113 Z2517 113),Z3880,(R (R Z6948 u82 82) u89 89)⟩,⟨⟨(R u32 Z1521 32),(R (R Z7654 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2840,Z4406,(R (R Z7115 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z7179 u75 75),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1575 32),(R (R Z7682 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2988,Z4536⟩,⟨⟨Z507,(R (R (R Z7309 u75 75) u82 82) u89 89),Z507,Z507⟩,(R (R Z1896 u5 5) u33 33),(R (R Z3260 u111 111) u128 128),Z5743⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7415,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R (R Z2240 u75 75) u108 108) u111 111),Z3703,(R (R (R Z6826 u21 21) u68 68) u85 85)⟩,⟨⟨Z1352,(R (R (R Z7567 u21 21) u85 85) u89 89),Z1352,Z1352⟩,Z2673,Z4122,Z6998⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7207 u82 82),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1648 96),(R Z7708 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3035,Z4654⟩,⟨⟨(R (R (R (R Z613 u68 68) u75 75) u80 80) u108 108),(R (R (R Z7334 u21 21) u75 75) u85 85),(R (R (R (R Z613 u68 68) u75 75) u80 80) u108 108),(R (R (R (R Z613 u68 68) u75 75) u80 80) u108 108)⟩,(R u110 Z1959 110),Z3418,(R Z6742 u68 68)⟩,⟨⟨Z1024,(R Z7438 u89 89),Z1024,Z1024⟩,(R u110 Z2330 110),Z3800,(R Z6854 u68 68)⟩,⟨⟨(R (R Z1409 u75 75) u89 89),Z7604,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R (R Z2731 u85 85) u118 118),Z4212,(R Z7064 u75 75)⟩⟩,⟨⟨⟨Z320,(R (R Z7234 u21 21) u85 85),Z320,Z320⟩,⟨Z1752,Z7781,Z1752,Z1752⟩,(R (R Z3101 u108 108) u128 128),Z5060⟩,⟨⟨Z666,(R Z7353 u75 75),Z666,Z666⟩,Z2110,Z3465,(R (R Z6770 u68 68) u75 75)⟩,⟨⟨(R Z1174 u21 21),Z7468,(R Z1174 u21 21),(R Z1174 u21 21)⟩,(R u112 (R u110 Z2390 110) 112),Z3863,Z6909⟩,⟨⟨(R u96 Z1457 96),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2810 u51 51),Z4330,(R (R Z7095 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z7276,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1817 u67 67) u115 115),Z3154,Z5266⟩,⟨⟨Z735,(R Z7384 u75 75),Z735,Z735⟩,(R u110 Z2169 110),Z3615,(R (R Z6799 u68 68) u82 82)⟩,⟨⟨(R u96 Z1242 96),(R (R Z7513 u82 82) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u113 Z2551 113),Z3990,(R (R Z6959 u21 21) u85 85)⟩,⟨⟨(R u32 Z1534 32),(R (R Z7659 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R (R Z2892 u104 104) u118 118) u128 128),Z4434,(R Z7121 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z7185 u75 75),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1600 96),(R (R Z7686 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2995,Z4550⟩,⟨⟨Z511,(R (R Z7316 u75 75) u82 82),Z511,Z511⟩,Z1919,(R u48 (R u32 Z3280 32) 48),(R (R Z6403 u21 21) u85 85)⟩,⟨⟨Z941,(R (R (R Z7423 u21 21) u85 85) u89 89),Z941,Z941⟩,(R u48 Z2255 48),Z3756,(R (R Z6830 u68 68) u89 89)⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R (R Z7571 u21 21) u85 85),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R Z2677 u115 115),Z4138,Z7013⟩⟩,⟨⟨⟨Z261,(R (R Z7215 u21 21) u85 85),Z261,Z261⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7717 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z3046 u115 115),Z4694⟩,⟨⟨Z621,(R (R (R Z7339 u21 21) u75 75) u85 85),Z621,Z621⟩,Z1989,Z3434,(R (R Z6750 u68 68) u82 82)⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z7446,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,Z2340,Z3821,(R Z6861 u68 68)⟩,⟨⟨(R u32 Z1418 32),Z7617,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u54 Z2748 54),Z4254,Z7069⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z7238 u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1759,Z7799,Z1759,Z1759⟩,Z3108,Z5116⟩,⟨⟨Z670,(R Z7359 u75 75),Z670,Z670⟩,Z2131,Z3493,(R (R Z6776 u68 68) u75 75)⟩,⟨⟨Z1193,Z7485,Z1193,Z1193⟩,(R u48 Z2408 48),Z3870,(R Z6922 u75 75)⟩,⟨⟨Z1485,(R (R Z7645 u21 21) u85 85),Z1485,Z1485⟩,Z2823,Z4346,Z7106⟩⟩,⟨⟨⟨Z472,(R (R Z7293 u75 75) u82 82),Z472,Z472⟩,Z1830,Z3158,Z5283⟩,⟨⟨Z764,(R Z7392 u75 75),Z764,Z764⟩,(R u110 Z2179 110),Z3635,(R Z6811 u68 68)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7528 u82 82),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2647,Z4030,(R (R Z6973 u21 21) u85 85)⟩,⟨⟨(R u96 Z1548 96),(R (R Z7664 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2930 113),Z4454,Z7130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z7169,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1559 96),(R (R Z7670 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2959,Z4494⟩,⟨⟨Z497,(R Z7299 u75 75),Z497,Z497⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z3206 u118 118) u128 128),Z5345⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R Z7402 u82 82),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,Z2203,Z3661,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89)⟩,⟨⟨Z1309,(R Z7540 u82 82),Z1309,Z1309⟩,(R (R Z2652 u50 50) u51 51),Z4070,(R (R Z6980 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z7194,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u96 Z1606 96),(R Z7694 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3009,Z4598⟩,⟨⟨Z531,(R Z7326 u75 75),Z531,Z531⟩,(R u54 Z1930 54),Z3326,(R Z6724 u68 68)⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R (R Z7428 u21 21) u85 85),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,Z2313,Z3767,(R (R Z6838 u68 68) u89 89)⟩,⟨⟨Z1375,(R (R Z7577 u21 21) u85 85),Z1375,Z1375⟩,(R u54 (R u49 Z2687 49) 54),Z4170,Z7045⟩⟩,⟨⟨⟨Z286,Z7224,Z286,Z286⟩,⟨Z1723,Z7763,Z1723,Z1723⟩,Z3054,Z4722⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7344 u75 75) u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z2024 u104 104) u111 111),Z3449,(R Z6761 u68 68)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z7458,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u112 (R u110 Z2377 110) 112),Z3849,(R Z6880 u68 68)⟩,⟨⟨(R u96 Z1444 96),(R (R (R Z7633 u21 21) u85 85) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u54 (R Z2756 u50 50) 54),Z4294,Z7078⟩⟩,⟨⟨⟨Z377,Z7262,Z377,Z377⟩,⟨Z1765,Z7816,Z1765,Z1765⟩,(R Z3128 u57 57),Z5215⟩,⟨⟨(R Z697 u46 46),(R Z7367 u75 75),(R Z697 u46 46),(R Z697 u46 46)⟩,Z2138,Z3553,(R Z6785 u68 68)⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u113 Z2508 113),Z3875,Z6939⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R (R Z7651 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R Z2836 u115 115),Z4366,(R (R Z7111 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z7176 u21 21) u75 75) u85 85),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1572,(R (R Z7675 u21 21) u85 85),Z1572,Z1572⟩,(R (R Z2971 u50 50) u57 57),Z4526⟩,⟨⟨Z503,(R Z7305 u75 75),Z503,Z503⟩,Z1879,Z3248,Z5537⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7410 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2229,Z3670,(R (R (R Z6822 u21 21) u68 68) u85 85)⟩,⟨⟨Z1317,(R Z7549 u82 82),Z1317,Z1317⟩,Z2670,Z4094,(R Z6990 u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7203 u21 21) u82 82) u85 85),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1643 96),(R Z7703 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z3025 u51 51) u57 57),Z4614⟩,⟨⟨Z588,(R Z7331 u75 75),Z588,Z588⟩,(R u54 Z1943 54),Z3395,(R (R (R Z6736 u21 21) u68 68) u85 85)⟩,⟨⟨Z993,(R (R Z7433 u21 21) u85 85),Z993,Z993⟩,(R u110 Z2327 110),Z3774,(R Z6849 u68 68)⟩,⟨⟨Z1404,Z7597,Z1404,Z1404⟩,(R u113 Z2718 113),Z4194,(R (R (R Z7056 u21 21) u75 75) u85 85)⟩⟩,⟨⟨⟨Z300,(R (R Z7230 u21 21) u85 85),Z300,Z300⟩,⟨Z1749,Z7773,Z1749,Z1749⟩,Z3080,Z4782⟩,⟨⟨Z657,(R (R Z7350 u75 75) u89 89),Z657,Z657⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3455,(R (R Z6766 u68 68) u75 75)⟩,⟨⟨Z1148,Z7462,Z1148,Z1148⟩,(R u112 (R u110 Z2387 110) 112),Z3859,(R Z6903 u82 82)⟩,⟨⟨(R u96 Z1451 96),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2796,Z4318,(R Z7086 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z404 u68 68) u80 80) u104 104),Z7269,(R (R (R Z404 u68 68) u80 80) u104 104),(R (R (R Z404 u68 68) u80 80) u104 104)⟩,Z1796,Z3147,Z5236⟩,⟨⟨(R u110 Z707 110),(R Z7375 u75 75),(R u110 Z707 110),(R u110 Z707 110)⟩,Z2156,Z3560,(R (R (R Z6795 u68 68) u82 82) u89 89)⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u113 Z2519 113),Z3881,(R Z6949 u82 82)⟩,⟨⟨(R u32 Z1522 32),(R (R Z7656 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u54 Z2841 54),Z4414,(R (R Z7116 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z7180 u75 75),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u32 Z1580 32),(R (R Z7683 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2991,Z4538⟩,⟨⟨Z508,(R (R Z7311 u75 75) u82 82),Z508,Z508⟩,(R (R Z1897 u5 5) u33 33),(R (R Z3261 u111 111) u128 128),Z5745⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7416,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u48 Z2243 48),Z3704,(R (R (R Z6827 u21 21) u68 68) u85 85)⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R Z7568 u21 21) u85 85),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,Z2674,Z4126,Z7000⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7208 u82 82),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1649 96),(R Z7711 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3037,Z4666⟩,⟨⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z7335 u21 21) u75 75) u85 85),(R (R (R Z614 u75 75) u80 80) u108 108),(R (R (R Z614 u75 75) u80 80) u108 108)⟩,(R u110 Z1968 110),Z3420,(R Z6745 u68 68)⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z7441 u89 89),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,(R u110 Z2331 110),Z3810,(R Z6855 u68 68)⟩,⟨⟨(R (R Z1410 u75 75) u89 89),Z7605,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u54 Z2742 54),Z4218,(R Z7065 u75 75)⟩⟩,⟨⟨⟨Z335,(R (R Z7235 u21 21) u85 85),Z335,Z335⟩,⟨Z1753,Z7793,Z1753,Z1753⟩,(R (R Z3103 u108 108) u128 128),Z5064⟩,⟨⟨Z667,(R Z7354 u75 75),Z667,Z667⟩,Z2122,Z3488,(R (R Z6771 u68 68) u75 75)⟩,⟨⟨Z1180,Z7471,Z1180,Z1180⟩,(R u110 Z2399 110),Z3866,Z6916⟩,⟨⟨(R u96 Z1458 96),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2813 u51 51),Z4334,(R Z7096 u89 89)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7281,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1818,Z3155,Z5267⟩,⟨⟨Z747,(R Z7385 u75 75),Z747,Z747⟩,Z2170,Z3616,(R (R Z6803 u68 68) u82 82)⟩,⟨⟨(R u96 Z1244 96),(R (R Z7514 u82 82) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u113 Z2556 113),Z4006,Z6963⟩,⟨⟨(R u32 Z1535 32),(R (R Z7660 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2921 113),Z4442,(R Z7125 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z7186 u75 75),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u96 Z1601 96),(R (R Z7687 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2996,Z4554⟩,⟨⟨Z519,(R (R Z7317 u75 75) u82 82),Z519,Z519⟩,Z1920,(R u48 (R u32 Z3283 32) 48),Z6423⟩,⟨⟨(R u3 Z942 3),(R (R Z7424 u21 21) u85 85),(R u3 Z942 3),(R u3 Z942 3)⟩,(R u48 Z2261 48),Z3759,(R (R Z6831 u68 68) u89 89)⟩,⟨⟨Z1360,(R (R Z7572 u21 21) u85 85),Z1360,Z1360⟩,(R Z2678 u115 115),Z4142,Z7019⟩⟩,⟨⟨⟨Z262,Z7218,Z262,Z262⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7741,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z3047 u115 115),Z4698⟩,⟨⟨Z622,(R (R (R Z7340 u21 21) u75 75) u85 85),Z622,Z622⟩,Z2015,Z3437,(R Z6751 u68 68)⟩,⟨⟨Z1095,Z7452,Z1095,Z1095⟩,Z2341,Z3823,(R Z6862 u68 68)⟩,⟨⟨(R u32 Z1420 32),Z7619,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u54 Z2749 54),Z4262,(R (R Z7070 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z7239 u89 89),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1760,Z7800,Z1760,Z1760⟩,Z3109,Z5122⟩,⟨⟨Z671,(R Z7360 u75 75),Z671,Z671⟩,Z2133,Z3495,(R (R Z6777 u68 68) u75 75)⟩,⟨⟨(R Z1198 u85 85),Z7487,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2411 48),Z3871,(R Z6929 u75 75)⟩,⟨⟨Z1502,(R (R Z7646 u21 21) u85 85),Z1502,Z1502⟩,Z2827,Z4350,(R (R (R Z7107 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z478,(R (R (R Z7295 u21 21) u75 75) u85 85),Z478,Z478⟩,Z1831,(R u54 Z3163 54),Z5290⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R Z7394 u75 75),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,(R u110 Z2180 110),Z3637,(R Z6812 u68 68)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7531 u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2648,Z4042,(R (R Z6974 u21 21) u85 85)⟩,⟨⟨(R u96 Z1549 96),(R (R Z7665 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2933 113),Z4458,Z7137⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20421 ok20421)
