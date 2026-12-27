import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s28934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871619387416) (lf 57349) (lf 57349)) (node (lf 61026184060971) (lf 990890333439754248) (lf 61026184060971) (lf 61026184060971)) (node (lf 52232641372183) (lf 738671709997269012) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 1044957166589247582) (lf 8121131109) (lf 8121131109))) (node (node (lf 29138736029715) (lf 131954281152576) (lf 29138736029715) (lf 29138736029715)) (node (lf 1515699) (lf 135800692768804) (lf 1515699) (lf 1515699)) (node (lf 122610245099679) (lf 8560280126788628873242) (lf 122610245099679) (lf 122610245099679)) (lf 1153060609606975676)) (node (node (lf 1810581) (lf 7084360464600666636328) (lf 1810581) (lf 1810581)) (node (lf 2072765) (lf 135804450865244) (lf 2072765) (lf 2072765)) (node (lf 128108608643271) (lf 8560226089090658467876) (lf 128108608643271) (lf 128108608643271)) (lf 3260675)) (node (node (lf 15369314469) (lf 9372026949020989390894) (lf 15369314469) (lf 15369314469)) (node (lf 15638012103) (lf 990866692060708872) (lf 15638012103) (lf 15638012103)) (node (lf 1648386740300070958) (lf 1044931877821808688) (lf 1648386740300070958) (lf 1648386740300070958)) (lf 3309885))) (node (node (node (lf 4764803079) (lf 102265185058846) (lf 4764803079) (lf 4764803079)) (node (lf 105015105904783) (lf 891811142040076302) (lf 105015105904783) (lf 105015105904783)) (node (lf 16711950549) (lf 8117459186528457113620) (lf 16711950549) (lf 16711950549)) (lf 1040503)) (node (node (lf 5838725143) (lf 139653010145376) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 1112510066051481648) (lf 4362543157) (lf 4362543157)) (node (lf 53332555735073) (lf 7305676353091263610912) (lf 53332555735073) (lf 53332555735073)) (lf 140204578824383)) (node (node (lf 122608365609119) (lf 9150449844055423057960) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221944865) (lf 5682236760618164142088) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129454243913) (lf 7674692304856976687146) (lf 62129454243913) (lf 62129454243913)) (lf 3195157)) (node (node (lf 1384489) (lf 9150449853951027707962) (lf 1384489) (lf 1384489)) (node (lf 15705260238) (lf 7674566188674247294990) (lf 15705260238) (lf 15705260238)) (node (lf 62129856946225) (lf 990895279363031100) (lf 62129856946225) (lf 62129856946225)) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 138549740404776) (lf 40134926082057) (lf 40134926082057)) (node (lf 11216124835161333678120) (lf 1071955127537877012) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832853147) (lf 1071938082557493268) (lf 14832853147) (lf 14832853147)) (lf 16712016057)) (node (node (lf 10268876937) (lf 8855193843688383250456) (lf 10268876937) (lf 10268876937)) (node (lf 16711622825) (lf 135802303381564) (lf 16711622825) (lf 16711622825)) (node (lf 15101305041) (lf 8191291205416773091360) (lf 15101305041) (lf 15101305041)) (lf 70927023743041)) (node (node (lf 1297071879269629976) (lf 9150611973642008690728) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 9445602264933595480224) (lf 693629116653715464) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 108807751488355205487591464) (lf 990885383758381098) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326241)) (node (node (lf 101716705222793) (lf 9150611991234194735176) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513271053890756680) (lf 8117414147233648443406) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363561) (lf 990900776921169990) (lf 141303419363561) (lf 141303419363561)) (lf 3457383))) (node (node (node (lf 148437156880390) (lf 123157382692916) (lf 148437156880390) (lf 148437156880390)) (node (lf 1532083) (lf 990890335050367008) (lf 1532083) (lf 1532083)) (node (lf 16980386013) (lf 792718204060696602) (lf 16980386013) (lf 16980386013)) (lf 70926889492573)) (node (node (lf 14698373275) (lf 9297969747952281223198) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 1112510068198965328) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 8117333094534983532580) (lf 1876069) (lf 1876069)) (lf 141304224751857)) (node (node (lf 11476983971) (lf 8486340039101441851438) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 7674692286165279014920) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9150666052579047833768) (lf 891809490490933296) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178801)) (node (node (lf 11745452195) (lf 9150666050922397696102) (lf 11745452195) (lf 11745452195)) (node (lf 981902380739747986) (lf 990869990595592206) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023669) (lf 1044949470007853136) (lf 2023669) (lf 2023669)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 102264782405656) (lf 286727) (lf 286727)) (node (lf 61026049810447) (lf 98415418376200) (lf 61026049810447) (lf 61026049810447)) (node (lf 14967038151) (lf 765693307761541140) (lf 14967038151) (lf 14967038151)) (node (lf 7852433461) (lf 9445804944504986124382) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182836929063844724740) (lf 123158724870216) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 2023609) (lf 891811143919124522) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161194654) (lf 999883786920116250) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1153060609204125884)) (node (node (lf 18144022454295) (lf 9150395800859894513704) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523341855) (lf 135804585082974) (lf 8523341855) (lf 8523341855)) (node (lf 131407143297191) (lf 8191345250811324891172) (lf 131407143297191) (lf 131407143297191)) (lf 3178761)) (node (node (lf 3154452519) (lf 8486367063997741006900) (lf 3154452519) (lf 3154452519)) (node (lf 15638077641) (lf 1044909887589253128) (lf 15638077641) (lf 15638077641)) (node (lf 132507192058031) (lf 7674737350748855124028) (lf 132507192058031) (lf 132507192058031)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 131951999451166) (lf 9597689991) (lf 9597689991)) (node (lf 131404458745999) (lf 999897533097164814) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711852185) (lf 8191291198819703324692) (lf 16711852185) (lf 16711852185)) (lf 2089207)) (node (node (lf 14429642899) (lf 138553766936676) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 96765010083888) (lf 4362543145) (lf 4362543145)) (node (lf 12987084341976450596896) (lf 7674638256163890004000) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9445881521099733975230)) (node (node (lf 122606218043535) (lf 8412616109902717845544) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691323553) (lf 6936615357632695353352) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273269289) (lf 9445579735936314867754) (lf 57731273269289) (lf 57731273269289)) (lf 3408153)) (node (node (lf 31338833158153) (lf 8855446067257749012544) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448519) (lf 6936714440123032567822) (lf 14027448519) (lf 14027448519)) (node (lf 70926084202577) (lf 9445732868219250393148) (lf 70926084202577) (lf 70926084202577)) (lf 3195229))) (node (node (node (lf 79791760605869319544422404) (lf 105564793733166) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 106114751783081) (lf 936847139119169562) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 8117288053041151606810) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 12416393353) (lf 9297942723055982067736) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665770) (lf 936857586157355078) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248821457) (lf 9445669802431304302624) (lf 17248821457) (lf 17248821457)) (lf 70926889590849)) (node (node (lf 12953329823) (lf 9371981909726180720680) (lf 12953329823) (lf 12953329823)) (node (lf 15302557896) (lf 720650714417987592) (lf 15302557896) (lf 15302557896)) (node (lf 128108608659625) (lf 8781650071668893925418) (lf 128108608659625) (lf 128108608659625)) (lf 3260709)) (node (node (lf 6789194545579406164104) (lf 9150666034429723279432) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 123159329751240) (lf 8117459183229922230286) (lf 123159329751240) (lf 123159329751240)) (node (lf 141303419363505) (lf 1044943972449714246) (lf 141303419363505) (lf 141303419363505)) (lf 3195245))) (node (node (node (lf 95668115988614) (lf 136351522422836) (lf 95668115988614) (lf 95668115988614)) (node (lf 33538661720085) (lf 87968917061664) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701911) (lf 846761399589240858) (lf 69825498701911) (lf 69825498701911)) (lf 68727329235005)) (node (node (lf 10805797013) (lf 6641611585233067819048) (lf 10805797013) (lf 10805797013)) (node (lf 68723839311925) (lf 1112516665268830288) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241507) (lf 792723701618835492) (lf 15638241507) (lf 15638241507)) (lf 141303956119745)) (node (node (lf 29139809902627) (lf 8486367060699206123566) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729796874311) (lf 9445579717244617195528) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 8560226095687728234544) (lf 16040943787) (lf 16040943787)) (lf 3309873)) (node (node (lf 1053944579064422562) (lf 9372081028500401651824) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1745107) (lf 8781650056275731136526) (lf 1745107) (lf 1745107)) (node (lf 2007219) (lf 1153035862406955088) (lf 2007219) (lf 2007219)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (node (lf 131403519221931) (lf 806225706689396750) (lf 131403519221931) (lf 131403519221931)) (node (lf 15101255893) (lf 792714905525813268) (lf 15101255893) (lf 15101255893)) (lf 16712114357)) (node (node (lf 10182981059645083369476) (lf 138551887888456) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564839) (lf 98417700077610) (lf 1564839) (lf 1564839)) (node (lf 1843297) (lf 1071941381092376602) (lf 1843297) (lf 1843297)) (lf 115457138711704186634616894)) (node (node (lf 52229017165839) (lf 8264979106917989695528) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114341567) (lf 135805256171624) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 9445723847825856102436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293449)) (node (node (lf 11745435815) (lf 8855337974269622157364) (lf 11745435815) (lf 11745435815)) (node (lf 15638012041) (lf 7305577264003856629774) (lf 15638012041) (lf 15638012041)) (node (lf 9372026984762366017710) (lf 9445624781828193304636) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3490121))) (node (node (node (lf 10134610055) (lf 102265856147496) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959783715651726) (lf 1071955127135223822) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1008923978503880856) (lf 9445669795834234535956) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 13872528070710259515496)) (node (node (lf 1253401) (lf 136355548954736) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 891816092325429308) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490653) (lf 8117414157129253093408) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841401)) (node (node (lf 8191210140627843104918) (lf 9298059825442386935848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197728417) (lf 8559928836122088685576) (lf 141300197728417) (lf 141300197728417)) (node (lf 66527500738601) (lf 8117504234619358806058) (lf 66527500738601) (lf 66527500738601)) (lf 3277083)) (node (node (lf 97318121824421) (lf 9371981922920320254016) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 7674611224670521081870) (lf 14966972615) (lf 14966972615)) (node (lf 62129722695761) (lf 1153024867290677308) (lf 62129722695761) (lf 62129722695761)) (lf 3277151))) (node (node (node (lf 110512261111943) (lf 126455514972206) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174817457) (lf 1071955127940530202) (lf 16174817457) (lf 16174817457)) (node (lf 8389402717) (lf 738675008532152346) (lf 8389402717) (lf 8389402717)) (lf 16980598971)) (node (node (lf 155033153003538) (lf 6862945487022662680606) (lf 155033153003538) (lf 155033153003538)) (node (lf 138001528610987) (lf 108858899480627) (lf 138001528610987) (lf 138001528610987)) (node (lf 9445746397716005126304) (lf 8781641058972081029152) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 70926621089889)) (node (node (lf 15100813465) (lf 9298275998224501112872) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 738665112927502344) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 9445804915917683802154) (lf 136905372803301) (lf 136905372803301)) (lf 3457321)) (node (node (lf 8560118009301034123400) (lf 9298240000213807661152) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5839167571) (lf 8117504219226196017166) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 8560280156475442823248) (lf 132506789224625) (lf 132506789224625)) (lf 3211631))) (node (node (node (lf 927837191354310790) (lf 131953878499386) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 93091568007182266614972436) (lf 806241101328810020) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1576329145255452758) (lf 891797395863027738) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 141304224768221)) (node (node (lf 12684845205) (lf 8264925063722461151272) (lf 12684845205) (lf 12684845205)) (node (lf 16980091067) (lf 1112519963803762768) (lf 16980091067) (lf 16980091067)) (node (lf 15638241445) (lf 846766897147379748) (lf 15638241445) (lf 15638241445)) (lf 9482770506747171569856)) (node (node (lf 10773348927599102173218) (lf 8265042160611307880494) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1477237857751474184) (lf 8117504215927661133832) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 1639378441600868452) (lf 8191345257408394657840) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3408183)) (node (node (lf 1548459) (lf 806232303356608520) (lf 1548459) (lf 1548459)) (node (lf 16443482325) (lf 9445804900524521013262) (lf 16443482325) (lf 16443482325)) (node (lf 2056419) (lf 8781650099156684619868) (lf 2056419) (lf 2056419)) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (node (lf 131404458762415) (lf 806237801317482510) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101255881) (lf 846758101054357524) (lf 15101255881) (lf 15101255881)) (lf 16443547861)) (node (node (lf 14295441557) (lf 139652339056726) (lf 14295441557) (lf 14295441557)) (node (lf 2023591) (lf 891811144321777712) (lf 2023591) (lf 2023591)) (node (lf 70925010329681) (lf 7674584212968361459744) (lf 70925010329681) (lf 70925010329681)) (lf 141304358887647)) (node (node (lf 88521357582479) (lf 7379562412976084877352) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819226783) (lf 135805658841196) (lf 12819226783) (lf 12819226783)) (node (lf 66527500755045) (lf 1071946878650515492) (lf 66527500755045) (lf 66527500755045)) (lf 3260687)) (node (node (lf 15503515811) (lf 8855473082258443518004) (lf 15503515811) (lf 15503515811)) (node (lf 15638012041) (lf 7674539167076483022862) (lf 15638012041) (lf 15638012041)) (node (lf 9372022478413690945710) (lf 936852083834486844) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3293521))) (node (node (node (lf 13356032135) (lf 125355600674856) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 1112503467102568468) (lf 62126769446959) (lf 62126769446959)) (node (lf 1117015867118911640) (lf 8781641052375011262484) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 13872528070710259417144)) (node (node (lf 88520954929289) (lf 139654620758136) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526441) (lf 1112510066856788028) (lf 12953526441) (lf 12953526441)) (node (lf 15101321377) (lf 7674737335355692335136) (lf 15101321377) (lf 15101321377)) (lf 70927023808625)) (node (node (lf 35736342749209) (lf 8855446054063609479208) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197630113) (lf 8117233999950018412552) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129453998121) (lf 8781587021274110623786) (lf 62129453998121) (lf 62129453998121)) (lf 3211553)) (node (node (lf 101716705222821) (lf 9298276011418640646208) (lf 101716705222821) (lf 101716705222821)) (node (lf 14966972559) (lf 7674638246268285353998) (lf 14966972559) (lf 14966972559)) (node (lf 70926084153425) (lf 8560226107782356140102) (lf 70926084153425) (lf 70926084153425)) (lf 3440993))) (node (node (node (lf 900812294652502150) (lf 102266661453876) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 483379) (lf 846775146974248992) (lf 483379) (lf 483379)) (node (lf 14832853205) (lf 765696606296424474) (lf 14832853205) (lf 14832853205)) (lf 16846250171)) (node (node (lf 10671579283) (lf 9297915704756752678942) (lf 10671579283) (lf 10671579283)) (node (lf 9224227824150620029098) (lf 1071965574978715718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 1044923081728786464) (lf 15369789603) (lf 15369789603)) (lf 116061638510497148122693696)) (node (node (lf 2617548835) (lf 8486313017503677579310) (lf 2617548835) (lf 2617548835)) (node (lf 1468229559387742214) (lf 765686710691774472) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136905372803241) (lf 846773494217146416) (lf 136905372803241) (lf 136905372803241)) (lf 3244331)) (node (node (lf 1342104577880973346) (lf 9372081019704308629600) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 14295916691) (lf 8781587005880947834894) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367650955440) (lf 8560289163674697580624) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3309935))) (node (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1112503468176310308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195735) (lf 936833392136814618) (lf 123710025195735) (lf 123710025195735)) (lf 141304224719037)) (node (node (lf 1548449) (lf 9150368779262130241576) (lf 1548449) (lf 1548449)) (node (lf 16980123837) (lf 1112511168515915868) (lf 16980123837) (lf 16980123837)) (node (lf 61029942616135) (lf 891802893421166628) (lf 61029942616135) (lf 61029942616135)) (lf 3162371)) (node (node (lf 10773348927599102173188) (lf 9150593962542034059310) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13490512009) (lf 8781587002582412951560) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740367253606) (lf 9445723854422925869104) (lf 1648386740367253606) (lf 1648386740367253606)) (lf 3359035)) (node (node (lf 1548453) (lf 846775145363636232) (lf 1548453) (lf 1548453)) (node (lf 14832803989) (lf 8117288049742616723476) (lf 14832803989) (lf 14832803989)) (node (lf 1859763) (lf 9445777921807710224476) (lf 1859763) (lf 1859763)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 92369177608216) (lf 155653) (lf 155653)) (node (lf 34637904994319) (lf 999897532694511624) (lf 34637904994319) (lf 34637904994319)) (node (lf 12618104422856248672278) (lf 9445471637450629873684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131093) (lf 8781695136252470034526) (lf 8121131093) (lf 8121131093))) (node (node (lf 46730922074131) (lf 136352327729216) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564857) (lf 1071955128611618852) (lf 1564857) (lf 1564857)) (node (lf 140202699612319) (lf 990876587665358874) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345000124)) (node (node (lf 1810621) (lf 8264952085320225423400) (lf 1810621) (lf 1810621)) (node (lf 4362592315) (lf 1071977669606621276) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777095) (lf 936838889694953508) (lf 131407277777095) (lf 131407277777095)) (lf 3293443)) (node (node (lf 125906229469349) (lf 9298276001523035996206) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512009) (lf 8781641045777941495816) (lf 13490512009) (lf 13490512009)) (node (lf 132507192090855) (lf 8781695110963702595632) (lf 132507192090855) (lf 132507192090855)) (lf 3326269))) (node (node (node (lf 1543626759) (lf 105563719991326) (lf 1543626759) (lf 1543626759)) (node (lf 131404458746027) (lf 936847138313863182) (lf 131404458746027) (lf 131404458746027)) (node (lf 15101239449) (lf 891794097328144404) (lf 15101239449) (lf 15101239449)) (lf 974951)) (node (node (lf 10671562903) (lf 126459138850916) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 1044933531652653104) (lf 3825639465) (lf 3825639465)) (node (lf 70925010313249) (lf 7674611234566125731872) (lf 70925010313249) (lf 70925010313249)) (lf 140203773386943)) (node (node (lf 87421577519247) (lf 9298023796645367906344) (lf 87421577519247) (lf 87421577519247)) (node (lf 70922862567473) (lf 6051171642093026263048) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129454243881) (lf 8117414162626811232298) (lf 62129454243881) (lf 62129454243881)) (lf 3227925)) (node (node (lf 22542605918217) (lf 9371810782835944980538) (lf 22542605918217) (lf 22542605918217)) (node (lf 761937) (lf 8117288046444081840142) (lf 761937) (lf 761937)) (node (lf 70926084202601) (lf 8781641074365243818044) (lf 70926084202601) (lf 70926084202601)) (lf 3359063))) (node (node (node (lf 9740061028098481635332) (lf 139649252048936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1369155863667154984) (lf 806234503587856410) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14967070931) (lf 1153002877058121748) (lf 14967070931) (lf 14967070931)) (lf 9445854497302812360888)) (node (node (lf 101715631349897) (lf 9150341748868272947224) (lf 101715631349897) (lf 101715631349897)) (node (lf 9150449853405299277976) (lf 1071960077420576828) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 17248821469) (lf 8560226086891635212320) (lf 17248821469) (lf 17248821469)) (lf 70927023611969)) (node (node (lf 1297089471455674392) (lf 8855473075661373751336) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 9445602264933327044768) (lf 7305631303900850290696) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108807751488355205353373736) (lf 8781641064469639168042) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178789)) (node (node (lf 128105521225897) (lf 8855473093253559795784) (lf 128105521225897) (lf 128105521225897)) (node (lf 132505178595529) (lf 846754802519474190) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 8781641079862801956934) (lf 132507192074449) (lf 132507192074449)) (lf 3309929))) (node (node (node (lf 148437157003279) (lf 125356405981236) (lf 148437157003279) (lf 148437157003279)) (node (lf 1466531) (lf 1112510064977739808) (lf 1466531) (lf 1466531)) (node (lf 16980353237) (lf 8781442897289941483546) (lf 16980353237) (lf 16980353237)) (lf 70926889492541)) (node (node (lf 102815008776339) (lf 8855446048566051340318) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026805) (lf 999913478498795600) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162520101) (lf 7674638258362913259556) (lf 59930162520101) (lf 59930162520101)) (lf 141304224686305)) (node (node (lf 15235113123) (lf 9150422825756193669166) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575462789254) (lf 8117414143935113560072) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052578913616040) (lf 8781541988576371720240) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211569)) (node (node (lf 12550791339) (lf 9372026979807314968678) (lf 12550791339) (lf 12550791339)) (node (lf 1744981) (lf 8781641049076476379150) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 8781695128555888640080) (lf 2056437) (lf 2056437)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (node (lf 61026049777679) (lf 135798813720584) (lf 61026049777679) (lf 61026049777679)) (node (lf 14967038103) (lf 9445498659048394145812) (lf 14967038103) (lf 14967038103)) (node (lf 16980582645) (lf 1071984262045859944) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182981044251920580612) (lf 126457259802696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564851) (lf 936847140192911402) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161129118) (lf 8781650062872800903194) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2089087)) (node (node (lf 18144022454287) (lf 9297969753449839362088) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575611) (lf 1071978769118249054) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394310) (lf 8560280132286187012132) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211529)) (node (node (lf 6912548903) (lf 9150449850652492824628) (lf 6912548903) (lf 6912548903)) (node (lf 14027399305) (lf 8781695088973470040072) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735759) (lf 8117459208518689669180) (lf 140203907735759) (lf 140203907735759)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 1044933529370951694) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16711950537) (lf 8560226080294565445652) (lf 16711950537) (lf 16711950537)) (lf 2023655)) (node (node (lf 10671546503) (lf 131956831289446) (lf 10671546503) (lf 10671546503)) (node (lf 8120705081) (lf 135801498075184) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976316379168) (lf 8117360113933724549152) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 9445881518900173848766)) (node (node (lf 122608365592719) (lf 8486403086197690269736) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197744817) (lf 7305550239107557474312) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642341) (lf 7674737340853250474026) (lf 66528037642341) (lf 66528037642341)) (lf 3162395)) (node (node (lf 57727112224777) (lf 9150593972437638709312) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966989007) (lf 7674584203072756809742) (lf 14966989007) (lf 14966989007)) (node (lf 70926084202545) (lf 1044938474891575356) (lf 70926084202545) (lf 70926084202545)) (lf 3277149))) (node (node (node (lf 9740205152083657170950) (lf 109962840309806) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 132503030849705) (lf 1112503467505221658) (lf 132503030849705) (lf 132503030849705)) (node (lf 16846119067) (lf 720660610022637594) (lf 16846119067) (lf 16846119067)) (lf 17114833147)) (node (node (lf 6789122479188201341064) (lf 9371729699350954491928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550665754) (lf 1112503470458011718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101206689) (lf 8191345248612301635616) (lf 15101206689) (lf 15101206689)) (lf 70926889525345)) (node (node (lf 15100813471) (lf 9150666016837537234984) (lf 15100813471) (lf 15100813471)) (node (lf 1736904) (lf 6936714436824497684488) (lf 1736904) (lf 1736904)) (node (lf 132506789404873) (lf 1044928579286925354) (lf 132506789404873) (lf 132506789404873)) (lf 3309861)) (node (node (lf 8560118009301034123428) (lf 9372081006510169096264) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131955422773448) (lf 891790798793261070) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507191877809) (lf 1071965570348187718) (lf 132507191877809) (lf 132507191877809)) (lf 3309933))) (node (node (node (lf 113260302033030) (lf 138550545711156) (lf 113260302033030) (lf 113260302033030)) (node (lf 64324987297813) (lf 135800424333344) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332690001951) (lf 9445579727140221845530) (lf 53332690001951) (lf 53332690001951)) (lf 68726792364093)) (node (node (lf 1319067) (lf 6862972514117985091624) (lf 1319067) (lf 1319067)) (node (lf 1423172670715281460) (lf 114361222660176) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 128108474425509) (lf 7674692301558441803812) (lf 128108474425509) (lf 128108474425509)) (lf 141303419248833)) (node (node (lf 29139809902597) (lf 8855301942174068244526) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120453641) (lf 7674737322161552801800) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772442795) (lf 936845486764720176) (lf 15772442795) (lf 15772442795)) (lf 3391797)) (node (node (lf 11879669925) (lf 9372081032898448162936) (lf 11879669925) (lf 11879669925)) (node (lf 14295916693) (lf 1044913186124136462) (lf 14295916693) (lf 14295916693)) (node (lf 2056439) (lf 9445804936808404729936) (lf 2056439) (lf 2056439)) (lf 3506553)))) (node (node (node (node (lf 1335443) (lf 123155503644696) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 806229005224329230) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150857) (lf 8781442893991406600212) (lf 14430150857) (lf 14430150857)) (lf 16980549861)) (node (node (lf 10182981059645284720644) (lf 123159664394326) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564823) (lf 135801095421994) (lf 1564823) (lf 1564823)) (node (lf 53332690051153) (lf 1153006175593005082) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985967)) (node (node (lf 52228882915343) (lf 8855274917277769089064) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 1071984266676387944) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 999889284478255140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162383)) (node (node (lf 11342766215) (lf 9298113875234985246772) (lf 11342766215) (lf 11342766215)) (node (lf 15638077641) (lf 7674512145478718750734) (lf 15638077641) (lf 15638077641)) (node (lf 8855513644349823500462) (lf 8117504244514963456060) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178833))) (node (node (node (lf 11208351879) (lf 105564391079976) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 1153019920428040206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1117015867253227672) (lf 8191345242015231868948) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 113643749955258445950943288)) (node (node (lf 18143619751945) (lf 138554572243056) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622761) (lf 936852088599216188) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212065) (lf 8560136014899087638560) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841393)) (node (node (lf 8191210140627843104910) (lf 8855392010868080934952) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115288670369) (lf 639585921125171208) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139051561) (lf 8191291210914331230250) (lf 57731139051561) (lf 57731139051561)) (lf 3293467)) (node (node (lf 97318121824393) (lf 9150666030031676768320) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714439) (lf 8117333082440355627022) (lf 16040714439) (lf 16040714439)) (node (lf 62129722695729) (lf 9445804925813288452156) (lf 62129722695729) (lf 62129722695729)) (lf 3318163))) (node (node (node (lf 92369178402950) (lf 131953073193006) (lf 92369178402950) (lf 92369178402950)) (node (lf 1080969475564880040) (lf 1112519960179884058) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8389369941) (lf 9445471640749164757018) (lf 8389369941) (lf 8389369941)) (lf 17114816747)) (node (node (lf 155035032076315) (lf 7084306415907579953182) (lf 155035032076315) (lf 155035032076315)) (node (lf 138001528610971) (lf 108863664521286) (lf 138001528610971) (lf 138001528610971)) (node (lf 1594330349893869602) (lf 9445723845626832846880) (lf 1594330349893869602) (lf 1594330349893869602)) (lf 70926621089857)) (node (node (lf 15101075617) (lf 9372080988917983051816) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 8781388844198808289288) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789388457) (lf 7674692308155511570480) (lf 132506789388457) (lf 132506789388457)) (lf 3522857)) (node (node (lf 8560118009301034107016) (lf 9372026976508780085344) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1522263958689046546) (lf 8191291195521168441358) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 141303419117745) (lf 990906274479308880) (lf 141303419117745) (lf 141303419117745)) (lf 3244399))) (node (node (node (lf 1543675923) (lf 136351925076026) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 846775147242684452) (lf 134702591025301) (lf 134702591025301)) (node (lf 1576312652513853470) (lf 8117504225823265783834) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 141304224768189)) (node (node (lf 1548443) (lf 8412499016312405999656) (lf 1548443) (lf 1548443)) (node (lf 12953559221) (lf 1153035865829670992) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 9445579732637779984420) (lf 16443547813) (lf 16443547813)) (lf 9482770506746634698944)) (node (node (lf 10773348921001831055364) (lf 9371846805035894243374) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399367) (lf 8191291192222633558024) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 8560280138883256778800) (lf 1957999) (lf 1957999)) (lf 3424567)) (node (node (lf 12685025445) (lf 806234502379896840) (lf 12685025445) (lf 12685025445)) (node (lf 2007253) (lf 7674539170375017906196) (lf 2007253) (lf 2007253)) (node (lf 2056403) (lf 9445732885811436437596) (lf 2056403) (lf 2056403)) (lf 3375485)))) (node (node (node (node (lf 2483200005) (lf 92369580261406) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221903) (lf 806241099852414990) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101255833) (lf 8781496937186935144468) (lf 15101255833) (lf 15101255833)) (lf 16443547829)) (node (node (lf 954862087250813074) (lf 126458870415456) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2023575) (lf 936847140595564592) (lf 2023575) (lf 2023575)) (node (lf 53332689952801) (lf 8117306070738196004896) (lf 53332689952801) (lf 53332689952801)) (lf 141304358887615)) (node (node (lf 122606352326807) (lf 8265006128515753967656) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325167) (lf 140749501890668) (lf 17114325167) (lf 17114325167)) (node (lf 57731273498697) (lf 1153011673151143972) (lf 57731273498697) (lf 57731273498697)) (lf 3293455)) (node (node (lf 15503581351) (lf 9298194940028278063156) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 8117261024846317568014) (lf 1794255) (lf 1794255)) (node (lf 1974385) (lf 8781587031169715273788) (lf 1974385) (lf 1974385)) (lf 3342673))) (node (node (node (lf 7305658333200028598407) (lf 126455112319016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369129474381430824) (lf 990890334245060628) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967087323) (lf 9445723839029763080212) (lf 14967087323) (lf 14967087323)) (lf 16712114409)) (node (node (lf 10805780631) (lf 139654889193596) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 999902483382517820) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490641) (lf 8117459193125526880288) (lf 141302345490641) (lf 141302345490641)) (lf 70927023808609)) (node (node (lf 53328528793625) (lf 9298167911833444024360) (lf 53328528793625) (lf 53328528793625)) (node (lf 7121298999747529801888) (lf 666607518889443336) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 66527500509225) (lf 9445669807928862441514) (lf 66527500509225) (lf 66527500509225)) (lf 3244321)) (node (node (lf 97318121808009) (lf 9372062987713613070400) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714383) (lf 8117360104038119899150) (lf 16040714383) (lf 16040714383)) (node (lf 70926084153393) (lf 936857581392625734) (lf 70926084153393) (lf 70926084153393)) (lf 3490145))) (node (node (node (lf 109962438312073) (lf 105565196386356) (lf 109962438312073) (lf 109962438312073)) (node (lf 417827) (lf 1112492472791433248) (lf 417827) (lf 417827)) (node (lf 16980353243) (lf 8781415875692177211418) (lf 16980353243) (lf 16980353243)) (lf 16846119099)) (node (node (lf 12550660251) (lf 8855220868584682405918) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 1153030368271532102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772475619) (lf 1071944679627259936) (lf 15772475619) (lf 15772475619)) (lf 141304359002353)) (node (node (lf 2885984291) (lf 9150395804158429397038) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 7674638242969750470664) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 9445579739234849751088) (lf 132506789159081) (lf 132506789159081)) (lf 3260715)) (node (node (lf 163830319898658) (lf 8855473108646722584676) (lf 163830319898658) (lf 163830319898658)) (node (lf 14698602707) (lf 9445669792535699652622) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731607728) (lf 999913473734066256) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3342703))) (node (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 990890335318802468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025195679) (lf 8781587012478017601562) (lf 123710025195679) (lf 123710025195679)) (lf 141304224522429)) (node (node (lf 1810593) (lf 9297942731852075089960) (lf 1810593) (lf 1810593)) (node (lf 1548469) (lf 1044956071842349148) (lf 1548469) (lf 1548469)) (node (lf 61029808136231) (lf 9445624768634053771300) (lf 61029808136231) (lf 61029808136231)) (lf 3195139)) (node (node (lf 11342749859) (lf 9150620984139798331438) (lf 11342749859) (lf 11342749859)) (node (lf 14027399367) (lf 9445669789237164769288) (lf 14027399367) (lf 14027399367)) (node (lf 1648379043718676526) (lf 8560289146082511536176) (lf 1648379043718676526) (lf 1648379043718676526)) (lf 3440955)) (node (node (lf 103365905563812) (lf 891811141637423112) (lf 103365905563812) (lf 103365905563812)) (node (lf 16443416725) (lf 720657311487754260) (lf 16443416725) (lf 16443416725)) (node (lf 1728691) (lf 1071977664976093276) (lf 1728691) (lf 1728691)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 95667712540696) (lf 286725) (lf 286725)) (node (lf 61026184060943) (lf 1044933528968298504) (lf 61026184060943) (lf 61026184060943)) (node (lf 14967038163) (lf 7674611227969055965204) (lf 14967038163) (lf 14967038163)) (node (lf 8121131061) (lf 1071978764487721054) (lf 8121131061) (lf 8121131061))) (node (node (lf 46732801122323) (lf 138551351017536) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515687) (lf 1153019921904435236) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194702) (lf 8781641055673546145818) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153060609606779068)) (node (node (lf 990895282853200020) (lf 8486313014205142695976) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4362592303) (lf 1112519964609069148) (lf 4362592303) (lf 4362592303)) (node (lf 128108608413863) (lf 8781587017975575740452) (lf 128108608413863) (lf 128108608413863)) (lf 3318163)) (node (node (lf 15369412773) (lf 9297996781644673400884) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147913) (lf 9445723832432693313544) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735787) (lf 1071953475720282160) (lf 140203907735787) (lf 140203907735787)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 117658348077086) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971407) (lf 990890333842407438) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711852233) (lf 9445624759837960749076) (lf 16711852233) (lf 16711852233)) (lf 974935)) (node (node (lf 10268893319) (lf 131956697071716) (lf 10268893319) (lf 10268893319)) (node (lf 3825639449) (lf 96764271419440) (lf 3825639449) (lf 3825639449)) (node (lf 70925010214945) (lf 8117333092335960277024) (lf 70925010214945) (lf 70925010214945)) (lf 9445881521099734106334)) (node (node (lf 105014032031887) (lf 9371810772940340330536) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862567457) (lf 6272532570977943535624) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500755017) (lf 8560136020396645777450) (lf 66527500755017) (lf 66527500755017)) (lf 3277077)) (node (node (lf 26940786647049) (lf 9298239979323086733370) (lf 26940786647049) (lf 26940786647049)) (node (lf 893009) (lf 720654012952870926) (lf 893009) (lf 893009)) (node (lf 62129856913489) (lf 9445723861019995635772) (lf 62129856913489) (lf 62129856913489)) (lf 3539287))) (node (node (node (lf 9740205143286557491204) (lf 98967723868206) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702697) (lf 806241100657721370) (lf 11879702697) (lf 11879702697)) (node (lf 16846151899) (lf 9445804903823055896596) (lf 16846151899) (lf 16846151899)) (lf 8523849851)) (node (node (lf 10805780617) (lf 7084333434206809341976) (lf 10805780617) (lf 10805780617)) (node (lf 33539064422427) (lf 1153024870713393212) (lf 33539064422427) (lf 33539064422427)) (node (lf 141302345474257) (lf 936836690671697952) (lf 141302345474257) (lf 141302345474257)) (lf 70926889590897)) (node (node (lf 1297089473536073758) (lf 9150620980841263448104) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 9445602263833815416992) (lf 7674566185375712411656) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789404901) (lf 9445723851124390985770) (lf 132506789404901) (lf 132506789404901)) (lf 3195173)) (node (node (lf 128104984289417) (lf 9150620998433449492552) (lf 128104984289417) (lf 128104984289417)) (node (lf 132506252353737) (lf 9445579720543152078862) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 9445723866517553774662) (lf 132507192074417) (lf 132507192074417)) (lf 3342697))) (node (node (node (lf 1215997190170861574) (lf 126455917625396) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466515) (lf 1112516662047604768) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520916) (lf 7674692296060883664922) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70926889361469)) (node (node (lf 120409073901723) (lf 8855473070163815612446) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311931) (lf 1112511167710609488) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930430971941) (lf 8117360116132747804708) (lf 59930430971941) (lf 59930430971941)) (lf 141304224686273)) (node (node (lf 8338730055520019054755) (lf 9297996778346138517550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575865442438) (lf 8560136001704948105224) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943843) (lf 8117504237917893689392) (lf 16040943843) (lf 16040943843)) (lf 3244337)) (node (node (lf 15772016811) (lf 9298276037806919712880) (lf 15772016811) (lf 15772016811)) (node (lf 51132995624981) (lf 9445723835731228196878) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007267) (lf 9445777915210640457808) (lf 2007267) (lf 2007267)) (lf 3408249)))) (node (node (node (node (lf 1161947396767268868) (lf 109961363914776) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 61027123585039) (lf 1071955126732570632) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430036119) (lf 7674638249566820237332) (lf 14430036119) (lf 14430036119)) (node (lf 16712114405) (lf 1153049056546488424) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981059645284720658) (lf 131954818023496) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1466535) (lf 1112503468578963498) (lf 1466535) (lf 1466535)) (node (lf 9371954918370892693662) (lf 1044919783193903130) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023726687)) (node (node (lf 34636831121435) (lf 7084387486198430908456) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953575599) (lf 1112519964743286878) (lf 12953575599) (lf 12953575599)) (node (lf 9076870068535266394278) (lf 990882085223497764) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227913)) (node (node (lf 6912598055) (lf 9298023803242437673012) (lf 6912598055) (lf 6912598055)) (node (lf 1908937) (lf 1071931485487726600) (lf 1908937) (lf 1908937)) (node (lf 140203907735727) (lf 8560181066288524214332) (lf 140203907735727) (lf 140203907735727)) (lf 3227975))) (node (node (node (lf 11208302727) (lf 95668786282536) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 98415821029390) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101141145) (lf 936830093601931284) (lf 15101141145) (lf 15101141145)) (lf 2023639)) (node (node (lf 14429708439) (lf 136354877866086) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 1071955129416925232) (lf 8120639529) (lf 8120639529)) (node (lf 15101321437) (lf 792721502595579936) (lf 15101321437) (lf 15101321437)) (lf 9408965512754617893054)) (node (node (lf 7010483411371519295630) (lf 8855337967672552390696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197744801) (lf 7674485120582419595272) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454227497) (lf 891806191956049962) (lf 62129454227497) (lf 62129454227497)) (lf 3195163)) (node (node (lf 57727649128457) (lf 9298167925027583557696) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040730831) (lf 8117306060842591354894) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 9445777904215524180028) (lf 62129856716849) (lf 62129856716849)) (lf 3162463))) (node (node (node (lf 9740205152083657170948) (lf 117659421818926) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12953460905) (lf 999897533902471194) (lf 12953460905) (lf 12953460905)) (node (lf 9224371956933029675162) (lf 7674584209669826576410) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599019)) (node (node (lf 1269787) (lf 7822230218754297856024) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 990900781685899334) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248821409) (lf 8560280130087163756576) (lf 17248821409) (lf 17248821409)) (lf 70926889525313)) (node (node (lf 123705863954585) (lf 9298239969427482083368) (lf 123705863954585) (lf 123705863954585)) (node (lf 1867976) (lf 7674584199774221926408) (lf 1867976) (lf 1867976)) (node (lf 132506789404841) (lf 1071950177185398826) (lf 132506789404841) (lf 132506789404841)) (lf 3326245)) (node (node (lf 8560081976655523119240) (lf 8855473106447699329120) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131956429430990) (lf 8781541969884674048014) (lf 131956429430990) (lf 131956429430990)) (node (lf 141303419314385) (lf 1153030364848816198) (lf 141303419314385) (lf 141303419314385)) (lf 3342701))) (node (node (node (lf 113261375774854) (lf 105565599039546) (lf 113261375774854) (lf 113261375774854)) (node (lf 93091568025198314593337380) (lf 1071955128343183392) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701855) (lf 7674737332057157451802) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792889672658419772)) (node (node (lf 14832378011) (lf 7084333443002902364200) (lf 14832378011) (lf 14832378011)) (node (lf 1423205656265465914) (lf 135803645558864) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15369789605) (lf 8117414159328276348964) (lf 15369789605) (lf 15369789605)) (lf 9482770506747171700960)) (node (node (lf 55528894308389) (lf 9150449847353957941294) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259986953) (lf 8117459179931387346952) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 8781587024572645507120) (lf 16846250155) (lf 16846250155)) (lf 3473717)) (node (node (lf 1450155) (lf 806222407751811080) (lf 1450155) (lf 1450155)) (node (lf 14832804051) (lf 1071934784022609934) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 8560289170271767347292) (lf 2023651) (lf 2023651)) (lf 3539321)))) (node (node (node (node (lf 10872832134) (lf 131951596797976) (lf 10872832134) (lf 10872832134)) (node (lf 131403519221927) (lf 806232303759261710) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711868629) (lf 7674692292762348781588) (lf 16711868629) (lf 16711868629)) (lf 16980549845)) (node (node (lf 14295408787) (lf 131955757547606) (lf 14295408787) (lf 14295408787)) (node (lf 2023615) (lf 1071955129014272042) (lf 2023615) (lf 2023615)) (node (lf 70925010329693) (lf 9445804907121590779930) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985951)) (node (node (lf 52228882882575) (lf 9297996775047603634216) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 1153049059969204328) (lf 12819325087) (lf 12819325087)) (node (lf 1908841) (lf 8781650068370359042084) (lf 1908841) (lf 1908841)) (lf 3211535)) (node (node (lf 15503532199) (lf 8486511179185817124916) (lf 15503532199) (lf 15503532199)) (node (lf 14027399305) (lf 8117234003248553295886) (lf 14027399305) (lf 14027399305)) (node (lf 9372026984762365821102) (lf 8191291220809935880252) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3244369))) (node (node (node (lf 13355835527) (lf 109962437656616) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 891811142442729492) (lf 1450033) (lf 1450033)) (node (lf 1117010369560772760) (lf 8560280123490093989908) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 13872528070710259515448)) (node (node (lf 31338296188949) (lf 139654083887216) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416622745) (lf 1112503469786923068) (lf 12416622745) (lf 12416622745)) (node (lf 15101321425) (lf 846764698124124192) (lf 15101321425) (lf 15101321425)) (lf 70927023841377)) (node (node (lf 8191210140627843072142) (lf 8855401018067335692328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197695665) (lf 8781289765007005958152) (lf 141300197695665) (lf 141300197695665)) (node (lf 66528037642313) (lf 8560226092389193351210) (lf 66528037642313) (lf 66528037642313)) (lf 3326235)) (node (node (lf 128104984289447) (lf 9298239982621621616704) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893165199) (lf 765690009226657806) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186161) (lf 8117504250012521594950) (lf 70926084186161) (lf 70926084186161)) (lf 3342687))) (node (node (node (lf 109961364447366) (lf 138550143057966) (lf 109961364447366) (lf 109961364447366)) (node (lf 1466419) (lf 806234503990509600) (lf 1466419) (lf 1466419)) (node (lf 1567320846489067604) (lf 7674611231267590848538) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 17114816731)) (node (node (lf 155035032051730) (lf 7379454321087469649950) (lf 155035032051730) (lf 155035032051730)) (node (lf 138001260044443) (lf 108859637989446) (lf 138001260044443) (lf 138001260044443)) (node (lf 15504023779) (lf 999887085454999584) (lf 15504023779) (lf 15504023779)) (lf 70926620958785)) (node (node (lf 1008911880453079192) (lf 6862999539014284247086) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1468220762355195910) (lf 7674611221371986198536) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 136904835899561) (lf 8117414165925346115632) (lf 136904835899561) (lf 136904835899561)) (lf 3162411)) (node (node (lf 1400875) (lf 9298276029010826690656) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 8560226076996030562318) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731804368) (lf 8781641085360360095824) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3260783))) (node (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 891811143516471332) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1576329145255452702) (lf 8191291202118238208026) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 139105067049149)) (node (node (lf 1810587) (lf 8486285992607378423848) (lf 1810587) (lf 1810587)) (node (lf 1581245) (lf 1153057308252569680) (lf 1581245) (lf 1581245)) (node (lf 1099005867797004452) (lf 7674737337554715590692) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9482770504547611443392)) (node (node (lf 88255274414891845003001860) (lf 8486511175887282241582) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646791) (lf 8560226073697495678984) (lf 1646791) (lf 1646791)) (node (lf 62129856897071) (lf 990888682293264432) (lf 62129856897071) (lf 62129856897071)) (lf 3473719)) (node (node (lf 1450149) (lf 806237800914829320) (lf 1450149) (lf 1450149)) (node (lf 1745045) (lf 693635713723482132) (lf 1745045) (lf 1745045)) (node (lf 2056371) (lf 1044956067077619804) (lf 2056371) (lf 2056371)) (lf 3391869)))) (node (node (node (node (lf 1105927) (lf 95668115193886) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 846775145766289422) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430052505) (lf 9445579723841686962196) (lf 14430052505) (lf 14430052505)) (lf 16443416757)) (node (node (lf 2080579607) (lf 131956428636256) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 1112503468981616688) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329633) (lf 738678307067035680) (lf 70925010329633) (lf 70925010329633)) (lf 141304358756543)) (node (node (lf 105014166282383) (lf 8486367057400671240232) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 1153052358504087662) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 8117360119431282688042) (lf 57731273498665) (lf 57731273498665)) (lf 3326223)) (node (node (lf 15503515783) (lf 9298239976024551850036) (lf 15503515783) (lf 15503515783)) (node (lf 1925327) (lf 693632415188598798) (lf 1925327) (lf 1925327)) (node (lf 62129856946281) (lf 8191345264005464424508) (lf 62129856946281) (lf 62129856946281)) (lf 3342675))) (node (node (node (lf 1122313) (lf 131952670539816) (lf 1122313) (lf 1122313)) (node (lf 1369155862660497448) (lf 98416223682580) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14832853203) (lf 999880488385232916) (lf 14832853203) (lf 14832853203)) (lf 17249018089)) (node (node (lf 10268893321) (lf 8264898033328603856920) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 1044938479656304700) (lf 16711688377) (lf 16711688377)) (node (lf 123710025113761) (lf 891800694397911072) (lf 123710025113761) (lf 123710025113761)) (lf 70927023808577)) (node (node (lf 53330676293663) (lf 8486529186987256873000) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595545776) (lf 7674539163777948139528) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108807751488355205487820872) (lf 8191345254109859774506) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277089)) (node (node (lf 128104984289445) (lf 9372081002112122585152) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 792711606990929934) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 8781587036667273412678) (lf 62129454063665) (lf 62129454063665)) (lf 3514795))) (node (node (node (lf 1171471) (lf 109963242962996) (lf 1171471) (lf 1171471)) (node (lf 417811) (lf 936847139521822752) (lf 417811) (lf 417811)) (node (lf 139103322218709) (lf 7674638252865355120666) (lf 139103322218709) (lf 139103322218709)) (lf 9372081034554964132026)) (node (node (lf 14698143899) (lf 6862999530218191224862) (lf 14698143899) (lf 14698143899)) (node (lf 9224218816401005428890) (lf 990906273405468723) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504007331) (lf 1153009474127888416) (lf 15504007331) (lf 15504007331)) (lf 141304358969585)) (node (node (lf 6644080675) (lf 9297969756748374245422) (lf 6644080675) (lf 6644080675)) (node (lf 1035945575865450695) (lf 8117360100739585015816) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052579048063176) (lf 7674737344151785357360) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309867)) (node (node (lf 163831125229611) (lf 9150621013826612281444) (lf 163831125229611) (lf 163831125229611)) (node (lf 14430134419) (lf 8191345238716696985614) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011328954544) (lf 8781650092559614853200) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3482023))) (node (node (node (lf 7748434236364146507923) (lf 125357211287616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 98417297424420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025162911) (lf 9445669799132769419290) (lf 123710025162911) (lf 123710025162911)) (lf 139104664395965)) (node (node (lf 14832607393) (lf 9371729708147047514152) (lf 14832607393) (lf 14832607393)) (node (lf 16980091061) (lf 1112516666074136668) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563297027211302) (lf 8117504231320823922724) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3219847)) (node (node (lf 125905424130211) (lf 9298194936729743179822) (lf 125905424130211) (lf 125905424130211)) (node (lf 128107132035271) (lf 8191345235418162102280) (lf 128107132035271) (lf 128107132035271)) (node (lf 1648386740367253550) (lf 999895881548021808) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3178813)) (node (node (lf 1433647) (lf 936847137911209992) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 7674584206371291693076) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1153042459476721756) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3178881))))) (node (node (node (node (node (lf 155655) (lf 98966247473176) (lf 155655) (lf 155655)) (node (lf 61027123585067) (lf 1112516660436992008) (lf 61027123585067) (lf 61027123585067)) (node (lf 14430134471) (lf 8117333085738890510356) (lf 14430134471) (lf 14430134471)) (node (lf 8389566517) (lf 1153043558988349534) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801155093) (lf 139650862661696) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515671) (lf 806241101731463210) (lf 1515671) (lf 1515671)) (node (lf 8265145767599913156766) (lf 9445723842328297963546) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1139548161054572732)) (node (node (lf 1302559) (lf 8855247895680004816936) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 122057804054622) (lf 8523341883) (lf 8523341883)) (node (lf 131407143526599) (lf 9445669804630327558180) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)) (node (node (lf 1026919682362613922) (lf 8265006135112823734324) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1712329) (lf 999873891315466248) (lf 1712329) (lf 1712329)) (node (lf 140203907735783) (lf 1153018270220910640) (lf 140203907735783) (lf 140203907735783)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 123155906297886) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 1112510063769780238) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295834777) (lf 8117504222524730900500) (lf 14295834777) (lf 14295834777)) (lf 2040055)) (node (node (lf 10671546515) (lf 136354743648356) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 98418102730800) (lf 8120639541) (lf 8120639541)) (node (lf 12987084341976450695200) (lf 765699904831307808) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9445881521099734106302)) (node (node (lf 122606218076303) (lf 8265042157312772997160) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862469153) (lf 6493893499862860808200) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500754985) (lf 846770195682263082) (lf 66527500754985) (lf 66527500754985)) (lf 3293461)) (node (node (lf 57727649128485) (lf 9298059838636526469184) (lf 57727649128485) (lf 57727649128485)) (node (lf 893021) (lf 6272631653468280750094) (lf 893021) (lf 893021)) (node (lf 62129856913457) (lf 999902478617788476) (lf 62129856913457) (lf 62129856913457)) (lf 3178845))) (node (node (node (lf 9740205152082650513412) (lf 102266258800686) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174686383) (lf 891811142845382682) (lf 16174686383) (lf 16174686383)) (node (lf 14967070875) (lf 7674566195271317061658) (lf 14967070875) (lf 14967070875)) (lf 8389615675)) (node (node (lf 12416458905) (lf 8264925054926368129048) (lf 12416458905) (lf 12416458905)) (node (lf 67624059232299) (lf 1153057306910392380) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890896033) (lf 8781587015776552484896) (lf 123709890896033) (lf 123709890896033)) (lf 70926889590881)) (node (node (lf 1297089473536073752) (lf 9298194933431208296488) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 15369674953) (lf 8117288043145546956808) (lf 15369674953) (lf 15369674953)) (node (lf 136904835916005) (lf 999892583013138474) (lf 136904835916005) (lf 136904835916005)) (lf 3227941)) (node (node (lf 128105521160329) (lf 9298194951023394340936) (lf 128105521160329) (lf 128105521160329)) (node (lf 1080987069898670280) (lf 7674737325460087685134) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363537) (lf 999907976175927366) (lf 141303419363537) (lf 141303419363537)) (lf 3178861))) (node (node (node (lf 96217938911367) (lf 131953475846196) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 98417028988960) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 8560136011600552755226) (lf 1826911) (lf 1826911)) (lf 68727329366077)) (node (node (lf 981886983952621714) (lf 9372026940224896368670) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860085) (lf 1044949474772582480) (lf 68723570860085) (lf 68723570860085)) (node (lf 64328745918501) (lf 8191147092427720228900) (lf 64328745918501) (lf 64328745918501)) (lf 141303956250817)) (node (node (lf 1351717) (lf 7379562416274619760686) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 846751503984590856) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 8191291214212866113584) (lf 16846282987) (lf 16846282987)) (lf 3260721)) (node (node (lf 129205167055019) (lf 9372063014101892137072) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531287651155091538) (lf 999877189850349582) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2007251) (lf 1071971067906326608) (lf 2007251) (lf 2007251)) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (node (lf 97318524510351) (lf 1153019920025387016) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076798001593970114710) (lf 8117360107336654782484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114389) (lf 1153052355081388140) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980840614172431630340) (lf 136352864600136) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466519) (lf 1044933531249999914) (lf 1466519) (lf 1466519)) (node (lf 9371950412022486253726) (lf 8781695098869074690074) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 69827243663455)) (node (node (lf 52229017165851) (lf 7822257249148155150376) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575583) (lf 127555362193512) (lf 12953575583) (lf 12953575583)) (node (lf 9076843046387410583718) (lf 8781641061171104284708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260681)) (node (node (lf 11342766243) (lf 9371810779537410097204) (lf 11342766243) (lf 11342766243)) (node (lf 1646729) (lf 1152996279988355080) (lf 1646729) (lf 1646729)) (node (lf 9372026984762366017742) (lf 891816087560699964) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 135799216373774) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16711950489) (lf 8781587009179482718228) (lf 16711950489) (lf 16711950489)) (lf 2039929)) (node (node (lf 14429642887) (lf 138553901154406) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 1112519961656279088) (lf 8120639513) (lf 8120639513)) (node (lf 123710025212113) (lf 7674692299359418548256) (lf 123710025212113) (lf 123710025212113)) (lf 2105473)) (node (node (lf 8191075032088930599054) (lf 9150485872852442087464) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197728433) (lf 8117206978352254140424) (lf 141300197728433) (lf 141300197728433)) (node (lf 66527500738633) (lf 8781541985277836836906) (lf 66527500738633) (lf 66527500738633)) (lf 3244315)) (node (node (lf 89464347826474012186542088) (lf 9371954901322555981888) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14027448463) (lf 738668411462385678) (lf 14027448463) (lf 14027448463)) (node (lf 70926084186217) (lf 1071960072790048828) (lf 70926084186217) (lf 70926084186217)) (lf 3211615))) (node (node (node (lf 92919001325703) (lf 123156980039726) (lf 92919001325703) (lf 92919001325703)) (node (lf 16174686377) (lf 98416626335770) (lf 16174686377) (lf 16174686377)) (node (lf 1810525) (lf 8117306067439661121562) (lf 1810525) (lf 1810525)) (lf 16980599003)) (node (node (lf 1270046982769172498) (lf 9297969744653746339864) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 105015911211163) (lf 1044943977214443590) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345375905) (lf 990879886200242208) (lf 141302345375905) (lf 141302345375905)) (lf 70926889394241)) (node (node (lf 12953329817) (lf 9372026945722454507560) (lf 12953329817) (lf 12953329817)) (node (lf 1867988) (lf 8117306057544056471560) (lf 1867988) (lf 1867988)) (node (lf 128108608430249) (lf 1153014971686027306) (lf 128108608430249) (lf 128108608430249)) (lf 3424553)) (node (node (lf 8560118005452542083208) (lf 9150666047623862812768) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 131956429430984) (lf 9445624756539425865742) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419314353) (lf 8191345275000580702288) (lf 141303419314353) (lf 141303419314353)) (lf 3162479))) (node (node (node (lf 113261375897743) (lf 125356808634426) (lf 113261375897743) (lf 113261375897743)) (node (lf 93091568025198314593337364) (lf 806237802793877540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825364418591) (lf 8117459189826991996954) (lf 69825364418591) (lf 69825364418591)) (lf 114852675792889672658288700)) (node (node (lf 1269909) (lf 7379481348182792060968) (lf 1269909) (lf 1269909)) (node (lf 1423205656265465908) (lf 1071971072536854608) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 16443580645) (lf 8560136017098110894116) (lf 16443580645) (lf 16443580645)) (lf 9482770506747171700928)) (node (node (lf 10773132748219717271556) (lf 9298023799943902789678) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57729796874249) (lf 891787500258377736) (lf 57729796874249) (lf 57729796874249)) (node (lf 1126030764498763946) (lf 9445669811227397324848) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3359031)) (node (node (lf 1400997) (lf 806229004821676040) (lf 1400997) (lf 1400997)) (node (lf 1810645) (lf 1152999578523238414) (lf 1810645) (lf 1810645)) (node (lf 2023603) (lf 999920070803832924) (lf 2023603) (lf 2023603)) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 136349643374616) (lf 1409359877) (lf 1409359877)) (node (lf 105015240155279) (lf 806234502782550030) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150809) (lf 8560136008302017871892) (lf 14430150809) (lf 14430150809)) (lf 16980549813)) (node (node (lf 12147957909) (lf 138552827412566) (lf 12147957909) (lf 12147957909)) (node (lf 1368215) (lf 846775148047990832) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 7305649331493499338784) (lf 53332690051105) (lf 53332690051105)) (lf 141304358985919)) (node (node (lf 88521357615247) (lf 9371783751342576058408) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325179) (lf 130853897093228) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 1044925280752042020) (lf 62129454243941) (lf 62129454243941)) (lf 3244303)) (node (node (lf 11745419427) (lf 9298167918430513791028) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035209) (lf 666610817424326670) (lf 128107132035209) (lf 128107132035209)) (node (lf 9372026984762097385646) (lf 8560226102284798001212) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3260753))) (node (node (node (lf 13355901063) (lf 123156577386536) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 936847138716516372) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867253129368) (lf 990873289130475540) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 13872496543863466164280)) (node (node (lf 10330428900450345598996) (lf 138555109113976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622837) (lf 990895284127760444) (lf 16711622837) (lf 16711622837)) (node (lf 17248821471) (lf 9445579730438756728864) (lf 17248821471) (lf 17248821471)) (lf 70927023841345)) (node (node (lf 1318945) (lf 9298122875837170237480) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 7674512142180183867400) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642281) (lf 936842188229836842) (lf 66528037642281) (lf 66528037642281)) (lf 3178785)) (node (node (lf 128104447402121) (lf 9372026958916594040896) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040845519) (lf 7305703364793423233038) (lf 16040845519) (lf 16040845519)) (node (lf 62129722499121) (lf 8191291226307494019142) (lf 62129722499121) (lf 62129722499121)) (lf 3375457))) (node (node (node (lf 109962438189190) (lf 139649654702126) (lf 109962438189190) (lf 109962438189190)) (node (lf 434227) (lf 1112485875721568288) (lf 434227) (lf 434227)) (node (lf 123709890978005) (lf 8117333089037425393690) (lf 123709890978005) (lf 123709890978005)) (lf 17114816699)) (node (node (lf 1270046982769172498) (lf 8855193846986918133790) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 7010609527555859234970) (lf 135802974470214) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15772459235) (lf 9445732852826087604256) (lf 15772459235) (lf 15772459235)) (lf 70926084087873)) (node (node (lf 1335331) (lf 7084360467899201519662) (lf 1335331) (lf 1335331)) (node (lf 1468229558448218118) (lf 8117333079141820743688) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 136905372803273) (lf 8560136023695180660784) (lf 136905372803273) (lf 136905372803273)) (lf 3195179)) (node (node (lf 32438747488291) (lf 9372063005305799114848) (lf 32438747488291) (lf 32438747488291)) (node (lf 14698586323) (lf 936826795067047950) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731804336) (lf 9445723872015111913552) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3285391))) (node (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 936847139790258212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1576329145188270110) (lf 8560226083593100328986) (lf 1576329145188270110) (lf 1576329145188270110)) (lf 141304224719069)) (node (node (lf 1319061) (lf 8855220874082240544808) (lf 1319061) (lf 1319061)) (node (lf 16980123837) (lf 999920075568562268) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 8117459195324550135844) (lf 1892455) (lf 1892455)) (lf 9482761497348356702400)) (node (node (lf 10773348927598900822020) (lf 8855446057362144362542) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012103) (lf 936823496532164616) (lf 15638012103) (lf 15638012103)) (node (lf 69826438291503) (lf 8781641067768174051376) (lf 69826438291503) (lf 69826438291503)) (lf 3522871)) (node (node (lf 1548465) (lf 806241099449761800) (lf 1548465) (lf 1548465)) (node (lf 16443482325) (lf 7674566191972782178324) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 8781695135152958406748) (lf 1859795) (lf 1859795)) (lf 3416479)))) (node (node (node (node (lf 1006706695) (lf 98966650126366) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 1112492471583473678) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101239497) (lf 7674737328758622568468) (lf 15101239497) (lf 15101239497)) (lf 991351)) (node (node (lf 5838659603) (lf 138553498501216) (lf 5838659603) (lf 5838659603)) (node (lf 1515577) (lf 990890336124108848) (lf 1515577) (lf 1515577)) (node (lf 70925010313297) (lf 6936741471616401489952) (lf 70925010313297) (lf 70925010313297)) (lf 140204578824415)) (node (node (lf 122606352326799) (lf 8855301938875533361192) (lf 122606352326799) (lf 122606352326799)) (node (lf 1581121) (lf 5460875831733246869512) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 792727000153718826) (lf 66528037642343) (lf 66528037642343)) (lf 3178773)) (node (node (lf 8486285992611741450374) (lf 9372080995515052818484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 7305631307199385174030) (lf 1925339) (lf 1925339)) (node (lf 70926084202605) (lf 8560280145480326545468) (lf 70926084202605) (lf 70926084202605)) (lf 3375445))) (node (node (node (lf 22541666164743) (lf 136350717116456) (lf 22541666164743) (lf 22541666164743)) (node (lf 1369155863667154990) (lf 135799619026964) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16846135515) (lf 1044916484659019796) (lf 16846135515) (lf 16846135515)) (lf 17249018041)) (node (node (lf 10805780629) (lf 8486258962213521129496) (lf 10805780629) (lf 10805780629)) (node (lf 12416524441) (lf 103366106382396) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490593) (lf 8117504229121800667168) (lf 141302345490593) (lf 141302345490593)) (lf 70927023743073)) (node (node (lf 53330676293657) (lf 8855464068462118993960) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 8117261021547782684680) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108807456308923179341512744) (lf 8560280135584721895466) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293473)) (node (node (lf 101716168319113) (lf 8486529204579442917448) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510223433) (lf 7674692289463813898254) (lf 6510223433) (lf 6510223433)) (node (lf 70926083956785) (lf 8191345269503022563398) (lf 70926083956785) (lf 70926083956785)) (lf 3342691))) (node (node (node (lf 148436083138566) (lf 117659824472116) (lf 148436083138566) (lf 148436083138566)) (node (lf 1482931) (lf 1112503467907874848) (lf 1482931) (lf 1482931)) (node (lf 15101305045) (lf 8117360110635189665818) (lf 15101305045) (lf 15101305045)) (lf 2072701)) (node (node (lf 12550627475) (lf 8264952079822667284510) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 990906279244038224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1053968771944571042) (lf 7674611236765148987428) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304358904001)) (node (node (lf 15235063971) (lf 7084387489496965791790) (lf 15235063971) (lf 15235063971)) (node (lf 963883583378350214) (lf 792708308456046600) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9150634525732254580904) (lf 8117459201921619902512) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326251)) (node (node (lf 163831125205026) (lf 9150666049822886068324) (lf 163831125205026) (lf 163831125205026)) (node (lf 14698569875) (lf 8560280120191559106574) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 9445732879214366670928) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3391859))) (node (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123072213014) (lf 90167940317220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 8191345245313766752282) (lf 140202833862815) (lf 140202833862815)) (lf 1153060609606975708)) (node (node (lf 1548437) (lf 6862999535715749363752) (lf 1548437) (lf 1548437)) (node (lf 16980091061) (lf 120958292426844) (lf 16980091061) (lf 16980091061)) (node (lf 131407277777123) (lf 8191291207615796346916) (lf 131407277777123) (lf 131407277777123)) (lf 3227907)) (node (node (lf 15369281699) (lf 9298239972726016966702) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614601) (lf 8560280116893024223240) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503584177088541540398) (lf 8781650074967428808752) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3277117)) (node (node (lf 26941189349391) (lf 1112503466297262088) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232641470535) (lf 8117306064141126238228) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389599349) (lf 9445804943405474496604) (lf 8389599349) (lf 8389599349)) (lf 3309953))))))
set_option maxRecDepth 524288 in
private def p28934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be63f786f88eeb1fbc3e747738fde1eb2269c7bf09a50f4e3ce83d284ff1dd413f47018ee609fa006c70100191bee37d800c8e071c0c00646ff8dfe003237cc6f900193a461608e909cf3151c73c4e778c5639da0e9c62b03a51a9631486a485bf098416f42dd84c20b72356c6290d591a9e31486a685b3098416c46438c4e190a355c6290d5501f6132807c84f3097c13c450f8c56143a289c62b0a25142e315850a9c2318ac708450d8c561432288c62b0a2105961318164881f18b420742278776089a2f7c5ef1d713d9e1d78ec28faf1f543d8c7d70f613d961fb8f6389e60d3a7b0c3b307413d2621f8f488427084c14e47d98f661f627afc4e909de17f27aec3ef069d3d6e346857c9eb30fbc7abc38f06953d561998f5180563d427a9c3290432094a7a8c02d053914f627c853c9e9f03143efc1c500b51dc61f7834a898b13141e645df84fe177c3ef8770844f00cc113806c9e9b184c3434f4b82460a727a4c43d0bf93d1e0028f458012010a7a1c39900a93d060e3829c9e7f395c399477784fe1e1c3bb4f3d8c7a10e2396c7f10e593c4e1128f129dc315ac77045638ac6158426a8512956f2adc55c829c9e7706040e64e1384c2384a79cc00f00d53cde32a86a89e6b254449d86bb12a53cce78380ca85b7098418a82da9e6312ec7564f2f8be2159c28785989e5b098416d4f2b858a329a794c4a313593c9e331866b17c93c96331866b19a51cae395808b0fde1c7a791c1ad04853c86190823e9e3f15b42fe4f1d86460bb278dc3d50bf93c6602181ad034a365c6758f1789e20d3a78ac1ad1cbd3bce25b8ef29e2715a42ca4f1198fa0b1469d4ee5844a15a47724f0f8d3e17f2786c49d10f53c2e44083c510ed3c2604587218e1601363f8872080970134000804a9df30e2477c4f0785260cea386c2430e1a1f843b24f039e061192782c3f707da3baa781c3f71e030fb477647238fc21c8a77fc7e70f713bf62b583a09df715b42b585fc9df317341e34ef782823bd639587ef0e6d3bce2e0863d0dd93bc6014806c9ddf00a402b47418f0a1d02776c3a11dd7159c2b285fc9dc70dbc7714ee98cca3702773c32102893b960f4801100e138c603a80888f9338c43e44ee3835a011a770c16303d13b7e34c85949dbb194416c4edb922a0b8c4854ed985760cea76bc32d02a91dfe3eb877e9dab170434985948e7b1f5c39e47558eaa1fbc3b047a98fe21ea2769c56907413b4631e86f49d9f0b1443a4ecd830e07bc275856e9d9710ec2454ec988761a64258848a9d8f18543404ec589e20d32761c02900d53b062b481e89d7f1da43cc4ebd8c5a18a42474ebb8c5a18a42424eb9851a17e428647318fae1cc275bc5c90b2919e633986790bf93ad6017837906c10cb6196833705393ace132826300293ac6281837706c11da63d987689d5f0cdc37b43f987f20d2a3e5c119023a0a72246c7b30f951226246839b0911162e1ce839f090d16162c5858507411dbe31483170edd1aa631486a89d5b171c1e64eab80be0114389c7130fde1c223fcc7e10e191f763ee87f89d531fc43e446dd886e10c436e8ea78c1e3a962ac8ea0859709641654ea3850e0a0c09647fb8ff61fe2750c6270582190a74fc11301a13a760a983408ebb1ecc3ae81dc9d37009c1ab805f1d331e343f087169d2f017c00380d09d2b030402a47798ff61de2749c31904553a4631385550c853a3e2df85b50b56379a746c0c500a939ce3138e729d170c6c2c94e898c261a02743c3ef08c909be12b826e9d0b18a432586a48f431fdc3d04e838c56151473b47dd8ff61f8a3a8c7dd0ea13a0615881868fcf1fa43f3427d84be09f216bc26105ad39fe12f82b104f139f63b587e482670c74096412f825e0a4c0994e7b8c260d3a30bc6170d050b5e18582d68f831f743e04e798c4e183473b82850c851ca63b587289cef13542874e7589aa0d323b5c7f70ed51dbe32b86a88e0f1c1c3b7827e8e9f1fa43a74e738c16190a3d1c0c500b11c96210842b069509de12f827684f7097c13d42c984b20b22118c7fb0f4508be117829104611a263eb872484eb097c13a46858d12178c3424e718c261a1c737c5f109e939b630a8686868b18ac0cc84dd0a190d061a28283068139ae492891b0d762482734c9af13a61b4c4eb4e6785060a440e74e659366279435b89e6866b0cd4195829c8f8710241af47058e0a1f0a731c2910679398615c82bf02a9074e0ca8510839b073414281d29cbf0db472047578fde1d5237ec6fd0eae076a3d5c7d70f5539760858e5b804e017a72cc0190356011a72bc7050eb91d2e3d9874a9cab38740ed4e538fe21d5a728c01f00c1393e0138e4d840a0182725ce270e8539260308e1d9c3a1d5a723c3af0795391622383a09c870eb42e183ca9c8300840234e3f8402076a71ec1c500ad38ee02b80551c730afc0e547df8fee1f7a71bc7430f131fbc3c44e35808e38ce3a28e318fe21c2a0ddc1bb00ad38be28183609c5b02cc0a14e2b804e0182714c3ad0795389e3f787129c4b02e414e4e238e1238863f7872a9c3f1cb470ec7f10e291d1e3f087469c370ebc0364e19873a0f223ddc7bd0f75385e1e884029c2b0edc2cb4e13862e195c16d417d82fa0052296ce1313c214b44a24e138a2e14744a54e11832a14320dac1c3036a0a72318c61f0c61) (q (ReplayFast.packedGroup 6 0x3e3e03a8f8e993f2acc1b3802120ca00640d58c9f1fca1c243fc87890f2a3c4c1aa83fd20ce056c1d283a320be0f04248849b094a41a264fd065193e2acc00c81ab074a3f94385874520ba0e8c2708f5d1b4141b63a687cc993f327c07d8d23074e349a835c1f519e141a66d78db11b4e368434c83b708761212833c3a51a4d41965599065074a33c2832cab303ea418e1d28d58a0c31a64244505f8e161c243a2878902e6145c1ab505d82b605ca82dc3b9090d41661d28ab2a0af12e42435055823e3ac27d6c11f1f59414e11e806320a3389c3b0504f8222018a826c1ff1c4e1d5c726800903b509de30d82769f9f15a47e7504583564112825c3771d8941261b39008a08f03047a146518ca23cb2822c01909ca3f94821ce3302e541061fa809a825304a4035503f800e010a81ec4450ada0e8281dc72d1ca63e440685039888a0e8281bc40d06bd30561cc805a84ef061413b4ab39566040460a5035871a4022815c3f5205540ce76183191de140c61d98eeca05f0814031501b8ad23912809c1ff03b53ec601783830c493e4600581da9ef30a9c3194f71841238aa78cc7730f4d39261c086249b3701d48094d998cae0c5c3534d97841239247aa489b80520de41da8f78911322244498353113536561dc81271d85364e1f48eea9b13082472a4d53807214341ae4ceb8222125c7fc4caf83da049c223806b00de0e8400782172036039a632c021002e0db47898fa31fc5305660a8d92956736645598f70982b0e9c6cc4bbf8af62d863ec871a956740b45594ab5802e007c7f187091c4e3fc2559cf5918ca2d847c88caf19d6354c6c48c150166005c5df80751f2232bc0108ab3156a0fbc78c834b069e1c2c3848367071a1cb43c48d9720263c4c6ca8d9b095a10ec78183a10c2619347758681080a3e72690c10b09fd33ae6328d8916c200847c88caf182a02cc00b807503ea33ac0f68d2102b61bec3858fb0977f2efc816c3ef20570dd41a5502989c2197c2b84fe989e2061a5dfcbbf18cb03d46324bbf9b1230545df8fe89f1f009c08586fb1f1d2efe7c88caf002e02cc01090291aa607d46758bbf1f610036398800c9f630fbc1a58367071a3ec4024502980423e4465780b3002e2efc1f78f18977f01d47c88caf0e161c243968e2720263fc46ca83b9177d409e25684649e8306dc7a05025819202f414e50238c2613d2109c06b042601b2810c12902560a72109c3190425407e01481baa03b0ee41d0501b8cb20b6280cc43b08c9405e1a5834d09d23eaa80ac2830261404e08780d0a023130c232500f806200cc14e500d87ca0d3a7a5c1251e95402e18b865705b140261fa834aa00f3bd40a150058216400e7ca80d0a0033bac7224fff8b2a15142cc4ffd8eee1e927fdce1d00c53fe67f68ff782863fd639e87189fe700e414e4ff18216017a7f7c07501153fb6088805e9fd710141f04fe99eb22d827f3c3b107413f960d58e5e9fc702cc0224e2f876638ba7f0c1ff00c102060ad816f01021bfa7efc11300c53f7608f83b91d853f6e1dd82270f963b0a7ecc2b304ed3f5e30d827c9fab0d5c0fe84f70b253f4e7298f549fa31da411e4f5582b63d527e7c22503d13f3626f871300850d261f783489f9711242fe4fc98226017a7e3ce570e4d3f161dd8ec29f870e3c02a4fc180120d5a7dfc63d099a1bda7dec6f70dea3eee32586ac9f730c5c32b86ac9f6f13542864e5183fe38aa3e0c2091ca109fe3e0827e9f6b07f411e420f876a00d4107806c9f6701ac018829c9f6306ac6cb4faf87ea0d3a7d6c3b909153eae1f483f30bf938960618e249f531bfc39780ce9f4f18541a74fa587ea3d5a7d1c7890e113e861ec807c9f3f0de401780549f3b1a642424f3d899a3cf27cdc65b05b53e466cc83a71f213e6614e80ab814e02ac00a4f979c4e017a7cac7310e32017a7c9c07501a13e4607d8d929f1f1c5402f4e559caa01927c6c3670ee13e2e00780549f13056c0ed4f878a060d727c2c4e50a7d39161db8e449f0713841a64f8186963dfe30c84f49efb006c0bc809109c20f8c1a74f7b805e00527bcc34b00aa105c1af4f7788120d727bac4f11ee70e341a64e1783fe392470b4f71874e364a7b7c0c500b53db67a880529ed713c47ae44df803e39320afc15f09bd3da626684369eab08240ed43ff8b32122427b83fd06b10f9627684f30bf90f4e1f283ff00ee0f4a7a7c6990de502e605c87f09e6300bc1bc80569e5f01d406a4f1389f20d5a772c3571dbb15ec76ac7d90f1d3b2627b868b0af10ca61948f549d7306d412944ff803e017a275c3b306bd137e27584ff09bd3ac610d83bb00dd385e0ff81dc8fff08142be47f7806a1e1a3fac1db001201923f8c1b303820a723f7c3b5006a01aa3f4ce2700c11f861dd8ee48f9f17ac79747c387323d3a3dfc3b71e611a462648ef88c73159c76a462587621f0a27ec62309f9100e31284028c6b189470b461f8c3e18d231bc61f0c7118ce30f86328c43187c31b426d8c421a4212bc25704d909c612b82708f7b098476e47b387763c4a3c3c3b31d611e161db8ec88ea71e1c3a947018fd21c023c1c7850f051d7e3c2875e8e9b1e143a647358f0a1cd238ec7850e391bee3f886fa8e8b1fc43a247918f7a1e423d6c7f70fe91e763d987fe8f031ecc3c046ff8fc21bfa3c6c7e10f19) (ReplayFast.packedGroup 6 0xad46d480c101ee2da40758c1d003e31ac0898f951f2545361c583ca829b053402a514b86ce0dcc7898d90a2930da4789514386da3c4a7fcc5cb071638a23efc15b1b11165e0888ff8856b0eac15a40c1872e030402d914300a903061cb8e431b662b1456387d7178a03040e281ed03ea174402b8d2919e60f3c1e5801d02b608240a883ab1caa32dc0888da881832b1456383970fae2f147218db31ab645246d480c100ae452c0d083cf02a2165c65b40c1a29236a40588ac5158e0e5c3eb8bc5003a00bc6c887df196e3fb467587151b4a030439680f5183a366c635514b872e015c2a990d8a2930e5c1d583c9095e451e6d89145874e36928a1c02f1b221f7c65b801d158a2b1c1cb87d7178a390c6d981a1038a356c10285971c9a36a438d83ab0ed20f2c2cd823c8fbf2b1456383970fae2f147218db301ee03ac60e8c6b00ea45140a884bd0fbe450a8a2ce431b660f241e783ab0ba2450e6d48d5b227f081474f47d780523d9c3eb90f2a0a701d474f4597840a044482985a11b6116462cb839d0b2139f689f8e7d0ef119be323866e8c6711ac0504603855a18ca157c2af0c0500961838024a2830c4c11547038e961c0a89fc60504ad187e302861ea27b0c6c3554ffb8c8a09b230dc75703b90ade7fd8f5484f7192413641838566186c0c1827a804b1924236826c8047008c012870084f30adc13c513b8ff2010a799c2bb029e3cca3ebc31920f915fe72780271d323c4a238c57f0fae11c287cd0f908e53a7e0898e9f1c3e2712874c2c521d23cfc4e05139857e0a7289bc2f50681018e0319135a0a208fa899c3230cca1b62898c15b1c7d44be20484848cfb19f42fe512d806a0052895c40d0a120a72894c15b03bd449e26f8205224144960d68240a24707fc7f09121a0a208f288fceeb20cd44767fa84fea2370b14874800b196543b619190ec9dbb13e41008edc81ab01d439680d4856b12f41e44275856a09d237ec15b047a1bf43b1511987623dda88bd10900c1445620490c8a22700bc02b5111858a077a887c0271e2504e6067813905d5443610d841aa217030402d5071843641c2884c71b0fb215f2883c011068a0d82882c36d09f20d5c881c78f0fb215e27f2c0191fc93b7676e8356a20315ec3afc75f0fb543fe1d4837f21fb00bc1b0450b89aa142a87dc4cb079143e63da871d00bd43561d490d4a1ef012439080889f473e8c02450f584d221aa879c0291c3543c638c87b108e943be010836d1cbe3e8c78950ed8cca0bb2875c7331cae077a874c2c501a9439e1598274a1cb0ee403550e385ee1a12870c1111a49437e2de83c0a1bb132c06281549fab009c71387891faa0182866c321048542fe25a90be85b70e541d482db219932ce710875701a607640838cb2a1b73bc4819907c86930e341a450d987220d32844c7891c4e009c83b805f07fa422286bc4c1078d43561bd83c886af00841ab50d3895e0f22868c06b02aa00c4019832ca19f0dcc1a550cd86fe0f221f0c07b07c118d61ba8624816f0a9405b40a1814218d230fc2a70c3d431e85381349ed318f47b44ff3806e3fca862d0c72189432e1d483ab081d0b1e16385dea19310ec1d88484a18f0c941918caca18b32d41938d58a18716fc1e050c1806a0ed41af4f8787663e1a19fc2bb067d42fe1d583c8a17b07941d050bb816605027d3c6131f4d42e603a8e9ea16f044c27f46038c06187a30ac45d0c2a19fa497c47f12570c7435545358a6a24bc28f892a9a4b007c6928046a12f0a3484b50b594120e944fe50b38b120d82858ca17003e27ca857c3a5141142b610f822305391e5e3988796a157069c1348178a15302a400a488f8a4e223a853c319062a3b027bcc7fb0f6d271601380648fe706b40d38b508ef318147bc45398ef21fca29ac5370a462712290c5210a6a14e44a250a58c7a0e6421b50a3873e0e6c850c62b0c52163a84fc019213b007c023509b806e0d8284cc3a51479425e147803b1d65425603a9090a12708fc8288e2aa1233f7c847ce1f1d3d42367a8805886b7103c1ad8438a1170eb42e383c69d6f1a6475b5089820e121a843c0350c4942160138356a10707fc11f87630ec2394c71387f4a1030e7c07281e8a0ff015402b81911c7141f602a80570322409283dc3af079141e634684748ebb1d743995077804e0d5283ac02106a941ce059807501161c7c7138d20a0e30eec036506f87763bc2300c6010c61193e2aa81ca8c9b193432783a09c5f08a408e806e938308040ee49bf870a00bc71746218c0a1882494c30b1e59106e01a83b500d90b6e017835f0836015205bc087016d036e06d82da8a3b1474497892b0a3224a228ec51d0a62149c4df451d938a14744e0506788760edc1d05003804e400a831d06720c62aca833c1ed182d419627c905e9c2b1a6470a505f8a7e416e382878e8edb0e742c58485063a1a9a3a8c7510ed93f8e08f81549f3b10ec82d433580620cd27cbc4b11aad363600b8fe28177031c05d829c9aaf0edc7ce4d259f2e1c22677c3b9023e01aa60bc38d182d32ce0fe806e993f056c37d4c17982e2acc1d2810118cf0e8c6d04c1786ce2acc64f8d8d1aae2d9460b8d250042005c82f8cb31fc61c2c1d18d9f03ea33bc0ad86fb00ea03d4633505f81f6367c1d38daa993f2acc64f83a51b1d327e64f905916cd))) (q (q (ReplayFast.packedGroup 6 0x1a6e1d986f70de618fc34d8ff306be44ac1b052098ba6402a903c68b0de548167e580e6a017133c1e747bd8f7a402c379520388120ec4243520184321a6c2c851ff8b9a47f626483cea3f71a7437a4f1f83d23b8478f5019895e40627edce130fc1186e162861a818700a40618fdaa3f306b487751f78b4216cc6f151f5864e051a8bcc25f013541862da9178894f12dc83044418882039a136c26d1ef2129a8d6c5c10c7a46b28f9c2e5047d0ac6158829ca3e3324427c8c8ca3df12941e051ed8c8210da8f5c035076a0d8420d819b1b65270616289c09daf133476b51e98c5a18a42444e819cc23a028f3c66b0ae147967a08e2500b53a067408154837f13e429f40c3818606fa8f1c19103954786186833ca3bf189c21b4e31816609a471851dd864633228edc10f02813bd68c18ef5234d47661d38cfca3af16848e04ef7821e3bdc6cd47678e7a1d9a8e8c3110d550fae1f591d08cef19dc88f51d58742196416e51d388ca10543765183858a460a8e8c0791d21473e0fe8f88810b02140b751cd84d205ba8e5c13f0485472616280d2a38f0c848e051c5880a355a8e1c67708c94706100823ea37f1a1c37751bd877618a431582250ad216628ddc48d0ae146e618782f5067546de1748e7c8ebb1d7406751b581e607ea8d9c25f04c6061a8d8c10303f546be27c9194a35b1a648d643ed8b4a0fb28d6c4b70de946ae1dd822500d946a6051829c9b630e646d840e380da0e741dc801503d201a405380e2a34f043c77351a59f7207a2837c2250835382e2d685bd1c15335e1da8cd69e73089483747cd8772049c79c80e688e7125c23947838f061f328d1c0b31b361ccc397874b22ef1fe48bb519ba33615c28d0c00b0121467e34c84b70915157e31e855ea33b0c9c24e81449de71a64779472b8166366c03a872aa337090c7548762a3330c84162823f0c361d828cbc68d136d36ce3f78db308354656100857aa3270c3c19d40e3862a038c09851919bc2463e1d38dd0a31b128c8c5c325028946260148eb2825300c409442138066084a8c3c21700dd335e315862d006a0d9208ec217023a01a224fc493093e335a8c2cb37167a366c5b95183821e034a8c0c49b094a37ca0dfc1bf00a545fe25a848a9f97112c7e54fb38772047c03747cb8f963eca8abc62d015a0a724f1c4f90b461a344f150ab86f6455a839c01b2155405e1c69016856f082415b4caf877232ba3ffc5a10ffd1536017854c9cfb0a9c73e4535802e41ca290c5210a693fae1dd8ed284f70c1c13d4621854e1882717c3bb1c5d3a462218fea82bf15940af48bb8c1a3a4245cc8b9110e1b2445d517d8df21c24023517b87520dfc1e55179864e08fa8bac30d046545ce2d0857aa2e31dcc23a5165892a41e28a5c4cb079d3a2e745858e9c2313542a48e10a28f02cc04450278e861d5c0ef4f7786f20d322a6c3791eee015c2a68ac684b7097412d86f89fa70dac1ab4f77875243f2776c4c120f53a8621d902681733a8402a80b900ad3a86016802b1c4a1fc402d4e8d87d2103a71ec553079536ce18c822c9b63409402c4dad80523a325b4c3911c790fb627c88aa818303041f6838f16d136961d4835e818303046d28ab2818336b41f68b6901820d2c3b88fa507e60fa408280c50996016c02a83c91d4200ac86584369b5b03d48a34da989c236461c5834c9ab71d1c3ac4d29881233ce1c08f86996f007c7f64c1d9dfa17f25e2c0b31fdd0fb66d890591b620fb46ad81f503da33cc694815b178a0dcc1c48d91208a36b25e2cc1d07da356c0f68d2903ea33cc8b48db3196e364456385d1048e36b420d81ab178a08244164cb787da356c8b48db303ea33cc0f68d2902b636c401090451b5a17441e583af1b522f14635cfd30e2930761f68d5b03ea33cc0f68d2902b600646d881a1049e2b1c6c88021208a36b41c4834d079613846d48e4b20b92b1e1d4837307950fb61f68ac5870e0d321f6d16707da2f148a583ad1b622b1c56283470c323bb483d43eda2960eb46d88ac7158a0fb46c88373219e0d341e486191dd90fb61f68dad035a3ddc11a803d06da307472f87110ed245c48b24c1d803e000c00b8c1d01ee03bc65b900518d545c611e81ff22e5452e1f68dad035a3ddc11a803d1b66175c8b88cf322961d8411e820122e707bc694514b846a0fb42eb8db31b5a389c3c484df178a0ebc1e58373229600846c85171846a059c8a2c1cd10790fb67bb8389229e0d341a58cf309c213bc2748019034a45c46d991751a520fb41d7912717890fb66d89173158e2b141d0856d0bfa0fb48a25177808600240b951758402417411e87470ec945ce5638ac51e9245128b8c38906960d342778db1158e2b141d685c31dda0f1a7bbcdb1158e2b142cd85a10b6636cc6d683ad07120f1c1a6834b09de3bb68a283ed08ae3bb2764c3b108123ddc7648488a2df00d431a516d87423bf42b68faaa29f0e247624da9875e0eac5e28da9229e3fb465b516b89f2222a8b4c5cb1c51459e1c3834a88ff164c2c8831d0ace11fc3545165839a458e1c38834a2c30e1c804515f86f20d2a7cdc373078d03960728f9aa2bb38cc0b74da58ee20e8c6d2515b834a007c00c9159a2a6011a87cc111092e43e28abc4b51eee15141e35155881210c21fcc38707f1454e3848e271fc145461d583cca29f) (ReplayFast.packedGroup 6 0xa2c1478467085604c41d18eb10fde200408087a1021e29440398a4690032c0c0398acc8f431fbc40780b905020a3c065880101661e82408c3a5149d203e05c8a0d00e627ea3d0ca4100e628d2215c0f50746138c05c8add1c6e10ac0778a3a8857280424d8467077a0a04147825f00fe02cc0658813100e1344357841f085610644078817102218241e8861f0fca1e841f34e3794020a0414780ef019628ec059880c95bb02e4500836b159a1f3601a8eb28f4b098c1328f7a8eef111c3e6466f864a15d6332898c8a1b181c33744fb80ea4012271c3a5154d100e7c8808a84cf136c286425d9bae125c6ef4245874a2d2203bc3a5048901ce03980b900ee081e08081a395ba0e940d4407780e607b408081a303ea3ebc2708077074a0e8c6868fa31be901de1038d371a06378400c8076840f0e9c67e86f91ba1068e81a807282731a3488140d58cbe404203bd1431c6e48aa039c0b900e6068c5a481a300e62fec06a81f500e6068c64e8019004207b40fb8ca7196a1dfc62580f50746333a039c1f501aa07b405c8077034601cc1038b3b03da02e40fb8139168203d40d4420781722d42039c2071f4630fc7d1801906d600842b98d8d00e61c2c3848103009a1e247e980f523e238c46d542079802319468b407783ea03540f68e91034601dc05c81a987462e0203bc073074630da039c36b0042005c6c6870b0e121fe43a287890f2a3f4c83a83a30c4613ec6868d4102b6138c37d8575040e097403b80730782126c20187a50eee099c0d4816e89c7394c7c441a3874a035209ccb6724ae2d6206ac0b903ea417c0d180d5166e30ac5fe86f91859035605c80d515ba035482f81a303ea005c059813909c6464209cd1d91a05035682f81f503da02e409c81031566417c0d181f503da008400b80b301ea03542718d350efe31da06accdf1a0231348a182c501aa1e2a82fc1f503da02e45fb8b451932328c010801703ee3314559877f188e03d4122477f82b6417a0d1c1a322523e343bf5129985a20a61d38c268eff068c51c81f517fa07dc5598c2d03da301405c8b37146e03d45f982c522521d643ad878d0e621dfc83a918307fa30a492588291861492e21d83b9074212c42428653202d068e05c81a31f1a2b741b381f503da005c059834b069a07dc1f184e1156649d46818d3704d2056c9255275a3b209a404987270e9605dc0ad83a71a6104e65a6813916a9068e0fa81ed01723a440fb81a315bb2dc41d38b7683472acc00b80b30346340c69b826902b63dcc27081770e921a2493a435787c60d2a0d1c0b3002e2acc8ec8269074e2b74698927500421c7c0d187890c460d5a748c3ef1d2149d604983e31d230e341a5407b80f63a424c8c2691321450e0109142a49b043c9268d9a858f09a433182c68b5312942d483c0a0bf01d416286ff0eb244a209cc10301ea2acc59e826900ea0b1489487590eb61c8c398877f027249627d1c0191f45134e0ae84d29f4706ac87748298cc636923c1c8b5125e20a237cc4f90b3a0db40d584e520be0d5a271c36d09c5139e1c9927489c700840d58fa31e250b1e17787830ae1068e134815b00361c9c38f874b1cae1be40bb816f1f12077c03b807309c6139c0d181a9040e0b1a93ac5d107953f062bd87d10fa6394c3c68fc103b5407e3968f92817302e41c7901e8a831c142a04dad871e36b205cc02916d202e42f685e124e713d4938c38f069902e60148eb3017149be1d283a31b8149b61d28e95874637ba3e2cddb074e373a122c3a7197d02e605c8029071e3a5208ec53f0e9a1f1205cc2450052047405c4f3f9e7e3cba05cc38f017149ae1d28d16a4d30e9c1d28db4a4cf135c2b785e309e949961d18df4848b07dc014838f1eb23bbc08281c1036609147a58068a4c7144445547358e6a1ed2930c38f204a0152880d1011f11497e1c587d6837f0da40df525d9f1213e4880525b8be61a0292cc01b04d2022292bc2c502b643ac797525584d205da929c4f90b3a15ea928cf3f019d493e51f8a3d053904a61dc8128a49b1cb43d78474a49705dc04992498d121d22923c42300b5491613a805aa4872c5c58c829ca483299c535829c8cfb028c09846758cea19f28c0c4a1230148fe2518dce939314844e489c30a4e24b291ec01f1b19369619282ec837310ec90141b1837206c414e437f805e0dfc6d250d78726435a01fc16f000e00fc0444f9b87523e6a888c15b2221455625c9154a46f05840f450a1a14248da91dc11320f148e60888e5aa46f0a7410a8253246b0c442ca510b8732442a10cce1d03b9085610a8218a2f309948bc52338c56189c2b052318ba647f2917c3952215444e1bf91128433086414e44c58ba61312916ce2b0aea4212911c3a9244548ae0d5905ca4530e4c8ff437d86fa0ea41e552278726489625a83cea4470dec86b522189220f3a158c25f0561487e1088ec0a43b12dc6ab521b858a077c00580ce9cfb1ac473e42ef8cc60c94177521988c61a1a90bcd5b20b946fe2f085eb0c5246fa7f1c26104c607a2199cfb3042e12e408f91e919de00cc1dc80bb0f960ccc7f1521594a2294c14e521380220152908c02f06c5281e2f6829c940b281c502829c9d57007c755520f8c5216422eac3c50ba948361cd83caa417198c459514b8726452a0ddc02f037544ae31386290de9)) (q (ReplayFast.packedGroup 6 0x36bc94783f318ce2acc16d8b6715822afc27b84d51f5646546ac81f506fa13d28cacc6715660b6c5b391611832005c1d48ac1157e137c10287150e361d143ec909518d2112c8b68d27250a465467885a7229e36aa946cabf1582319c559834d069642ac6ce83e907e645a48188d59251e1354281928ca51f319c559834b0752402c1e4528d87e6319c559916118322b0455f8fab09ea112c63481ef00ea42440ff8d26a1570fa41f983a90c6a4464855803909aa3edc7d58445206141a66338ab315822afc92f8bc301d603dc63490531831319e83483750ee2319a8ffc0b31d5541e6349858ea0d341a47ac8c66a0d341a465a83a301f63682834cb670746363c1de8ac1157e368483c83ef1d22124424d84a51b56367406081011d4230646328daf20d219de2028676a0a3111c0939050a0f32acc1b5802106a200f40808c191b1a1fe43ca8e910ee236ac86f906286fb17441be914b19690df62e8837d1b1e00849138d9d02223fb438c87b1072647fc8b483cf018236bc2489078a5170eec1138e2f0f954a266cd849b200f02cc8034f0b8b763c2a75bc37b210d2ea61db8eb6943f2ea450f8a1d07c94a1e1c88ec49b4f00640d280469b3b36746d352859f1e06941b38f8320b936766ce9058a13f069484f52838ace405a940c0192086427219ad071044e0cd293fc5f709e9305e2d38c16a4fb0d3479d8834a4f70e5c1e552798b1e3a2c79b5277864e030293ac34d069613b47d54d9d9b4e443c1d38d9ca4d70124719922aa4ab0e1c1e7524f870e41ea072d1ab0ad2089400883a100de0394760501fa03e1c52925c38b0791443e1c38770a01710441ae4f67872e1734805414d9ece00a40a64ed5a21e3b54929458d8b1a0c6c353521f8022015a90ac30d063205528fac9e91cca27ae4f489ea8d731ae473289e923e91ae635c86c10d6626e24f5c6cd13d527a636986bd13d147d635c86b1136927a636489e8a3c71ac435d89aca3c3092415c91e08f231e443f5512187aa432c1e44d0ba2420182125c24b23c534069358d01070e1dc46854357870e0d5a755c1111d5543ee1c390fa9c3f044c7c98e1f1cb547c624e868d104e24ac45051d989c20d3a8eac5071efd474e1a6834b0c3246de26b84f4a33f0edc2cc859323231a642ee515989aa3eaa896c205047d44a622383ab07413f9e2238fe6a20718d488c8d1780723edc1a6456b8ad613d2685cd171a15434e2d08062a1670eac86950af896210ec6ab8699080a19dc8e95099824e122a7a7c4bf1e9d345e1d38d169e0b3c148334e29a16638a282fcf771efe457a23ec7ef20f611f4860475185ba196c8ea42eb8efa0baa35fc19909ba143a152c6c9236d095e12b8751035d09c6152808704e1029605286bf13561b044eb46bf8d7e1b5c4dd40a58da61b4435c89ae8147028c052806a9f431ac444240a7882a10941af4095814e036404a8fa0898b0ebc262464980da0c6403542c98c920b22828c3b7233d0f7625191f481530f74054807ca0830ebc1e64239907a20cc11c882c83770de40dd41bd837a20327f4c3a508553e4601a83b506c100360ad82c5003601d40068f2e9f1f06947c74edf876e3b7a7c7c01f22b13dee1c085030ac13afe0d581a713ed38de1048a86885710ac07d8098957707f40ff8205157500fe004803e9c3b0dbc72c4c179c7e08043aac75504792006130825f10012bfe13182611f9d2aee131826115223b0458b4819903208041028a1894df1ab43764a43809e005251ecebf0781206651881ff1529202600f8fe0813328f40fc8099046a28f40f88eb3051a0a2c1478abb005208ac079812d01fe202452a8a6f142e290c0ff810b1039202651e8eb3157600a407987a503e220241d2828d05160a041478a91249e2b4c5168819149d2b7670e8f889577202404c823515760a0414681c9215e02641478281147a03fc06581a521322b36059880295770e9453e4a4786d6363251ec3a5074628f47ac8afe947b291c1d183a5013208d4145828106760a3c5338aff14120c840808a3d019602cc4054a47874a2afa520c26104be204642d886d05ce2212403ca0d034a2a0a271d0511e41026627180991012201c1d28a2c888309841328440900f20444034a3b82b628d600d9254940707dc0824811940603d44084a03900e0a2c14780cd025a042c13083a503da208454882c502062afa4fdcab50a6a0d9c1ab481982b6006c7c7481784c6098490f480f8cd643d2406c26304be3fa204cc09910130e945334807874a10ae1d18afe813310ac04c47a1874e280204cc4e303ea097c1329099208217e42f48099206a13d41a7442b89c610ac3d0821b083607b405c85f50bd20a04147826100fe032c0fa81f7100e1ddc07a8a03160e2aec57b8687016619ac40c480784c2097c40780b3100e2024406826914860b14537480d877a2ac460b836b1019203e130825f13de27d44f989f9100309a416288588f4309843d08777074603d457b47a184c609943d08107225a07b405c83bd05020a3c130880f100201cc5238a8913f6032c51a80b310120b145588103102d27ee080881787462b32400c3bd101e0a341458281051e485456c836b100204041d18b029003203c56c80211482363480f870a8f430a341458281051e1e841d292428f431fbc1de8073074a2b4a215c4e3077a) (ReplayFast.packedGroup 6 0xe9c54f513986e644e2902c5c30f7e0e94902522b944a040c50e52058b861efc7489203874e2b7a8fbc26304c207f47608a2303fe2a2a8f6c0f903f547ae1d28a9aa3c721ac1718874a37328cc50e8ffb8646290256ec1ff15ba39422b3c3771f0e159c1a5834d07aa3d7a77fc56d202d2786016805693bf105c1a549dd9b1e121244bc2910395224644888af06a6225a4e4c6b1108525063e58484927b19741f248a19c4e1c7a415c30f061a20aa322ceff095511b61d28d7484270a641094309806601aa136c64508da0c241364899874a320a449c46d06123fea415c02900d114b635d852c84f71fec13d4825855a06240d747dd874e347a299c3a3074e34da296c6310fba09ea291c3a5199d11be2378523105611a4412452388d611b444c4521861e04c228fcb3d058a2d52237c8a1112611bc4134345a4220d7c1d983448a3b14744e485210a4a14ec4a1451d939214844f085291295146e28e851f0a3614cc29789448a3f147c29285291281147e49e853b13b9058628f852d13be148c4ee40e382c200cc0715195806601a20c7c193031d45f68448708a2af031489fc38f00b5418e0628c148e07056c381905c8c9f0b043274d55a27e32d46aa8f5922ae0e1c8315157996a1dc46aa513f996a40b46aa513992e247aa87cc567074112ee25d85d68027004c9024ef989763be27b0c0b11ed106761ae835f09aa06742fe8fb70896159c7b04e29a21e25ce6938ab292e300d41d48e290835259e4b389710d8625ca87bc0bb23d943ae088902ea1930eec014822700aa015c32480a32271063e0c78014a157136400a508b828e416639c87a908a93dbe32986a48fe30644119432986fa41641d3910f16c504ce256843b0812189490190c9006e04ca08dc0c51ede07040d983290242046c8ab91df0fe10ca606291e902aa0ca402a41798032010a0b8c179000a05c25b2d07d19ca2d945a7507da0fa35cc0d28b7ea0fb069c0d58b5ca0d71cb4729921aa0d3174c563475b8eb61cc40695039858a3eea72bd1830e66395c8884fbba1d6034a795c2091da93c8e1c4834c9e170e9c6764e6f8bc639ba0b2c4d902c917de2fb85f10899276e00c922a927f174c785453786fa3cac62545238a462502295c3af0741147e28f852b127e14644a1452b8a62149c4ed451f8a6e147c295893c9e1b0ea41d044dd86060c144234199833213740b24f0b8976454276ec2910506072275bc01923293ab62d38edc9b0f0e9c66e4d79888e480a6b7c387217d16366b7910f0b1a35e26b7cd6f074a361a732c3b7250619b272ac05b00ae00b4812466da072405a323c44b08923d7a024c7f9009116361d38d8682fb05f46334539890e1224222858c8597191c3368539059539062a38fb69c170c6c7dd4daf8d8227626d5c0b30115368616a8f1e9b1f0e6c1ce865c93d31ae473289e9136d356601783791f3e015c20b8e112421349e1d2837c99e300841b5917c996b0e9c1be45418a821e3a634c019034a3902633c379005e01625a5cb4b183306945b2c1ad1a012d2e5b281a716952d9e087928881cb0eec07246b98d161ae2575c6bd23c51436173850c958304dc0394abf8b6e47da395c5b71c1512860a491b8893f005c39543078942127a138c60904e10b2618382c894bb462492f4887813229723dfc42b15d50ffe1db83fe88e3005c87b4139a28613e409c437d98ce2acc1c3837d18ce2acc1d783cb18ce2acc1be87bf1ab23bb46d080b916ce166c2e585d30ba236bc0608dab08e2363c7d1906a8f7f319c559837d110e1efc265907a88e33adc8608f91083636741fe84f703fa1a3424a8470910f319c1c38ab28f97194c1d047bf822e36bc11a8c6715660df41d783c9217e13246ce80c106821a348628887045324bc89e806e822f0df46338ab315822afc08b8b6700520e54879822920f9045e08b8dab18ce2acc15ec3931c85045e1be8117057a0d9c1b68d8f218210441a541178f7e319c55981171b1e0dec1be8c6720f62aca3dfcc671566005c60c42bd846a319c55984cb099203041a090c51e15045e0d68e5f0e121e24385872d06da08d43df8d9d20ea0ff408b8c6715660df41d78ead196a03041a090c51e19045e6338ab306fa0ebc5608abf1c5e089c3e580bb057a0df46338ab302aa041c08b8c6901a201d460cd16118310af66338ab3057a0e1c21b47bf8e221da40d6837d18ce2acc5608abf19e232d408f8fb31c5e1efc11381fd017603040aa85bb063e0902678c7110ed204dc11a8c6715661efc8a880c10b364314791437d98ce2acc1c3837c9787132484548898a0e417a1becbc318ce2acc1be8d8f215636744448da101ea13040808c690792306403a83ad1d3e36bc10482051a4e07b46ac488998ce2acc5e1837d1b1e4a145b390ab1b3a009c9478c1919e2356472a8cb50222125c87c83fd1cb633ac38c80b10e7a016c8ce80c1069a13248458e11111139566338ab32156367426580eb079231a41d68075227e36ba678d0ab1b3a319c559928516ce009c8b481f503da36bc6788d270412056c72a811120d232d2947cbc306fa363c9428fa516cd4a1685592851b394a361049052a50b319c55991611832443c6d080271c3e31a40758cb5016633aa8cace511c964a12855cc67217e2aca1becbc318ce2acc5608abf069a0d2c8558d9d251a)))) (q (q (q (ReplayFast.packedGroup 6 0x15f47ad8571144a28a425786e4855b01443bc80250b9a43fc2cd82ad14ea2a245698adb2262413472987c70ec236443e8823f09c215f435b8570855b01443bc828b004a0e5c146823321fe17ec147884b10a20d4c42690bf081d0a960c480250c8a0a2c1408257072e17341a1814f00b5095e94880248313009401e8645051a0a2c0288233050246cc0fc8189162628ac55e820507160d2c152825722ae0cea152c26104be0a8e42282e3108d095e2fa85e904c2097c4ab895f05ce48644b7418982ce0a3414582330bea17a4140826104be17342a8833d0d02062412b88ed12ae257c4b4896f0546181c3a9425784c2097c15682a904ae25744b2898312fa0b8c302860284af0aa4130825f054a25ec4b1895b03160b943038256854b098412f86c9054a03041728954855b23a447c82a511f506260c4823702da2b0c1028a1c83130a2c2fa86a704c2097c0c489bb131e26f44d189b1124a0ab42ff875385ce180e0c5825683131eb4442818904c2097c301898b13420a8c30382e704ad180e2ff88250d621d4c3f686028f5b098412f8901121a248449182e71cf91de640c8aad1c6e286a322c64505020a340e58181004a1914140828d1b220742322c0250aa6453c32246eb8646198c4b746e78d0246e2372c6b10d6a25e2322c28d050236440e4455b955a2a0c5188ad915ba2a52012c0250dca191414682810ab646240e846e59fd22a6c0288aef004a06842cd8a23040a342c00f802713fa1b6e3d28ac88c8b00941468281231207442c4c553069900967f4852f004a19142c489fc8ccf0c8c11f46458a5a3d6456f4589835a0694573880d14ed14c653981a513f10096012852f9fd22a6a012cfe900491436134890a804b009428685f50bd203e4559816d01f61a1a286c025110e0c842868ab28a5b0e9c3df450d820609b690187be822f0814685402580a217643df8117004a18f428a826d15661abc130825f05ea240448689210ef21f943d683a70a1909b655982f515660c04491402580a217643df811704da0094293c6e70dc2248a012c1170f7e01442ec826d05c2145435785f50bd20a2c147826104be149c480890d1246248437186870db618143bc891b089e24943f187eb0ff61eec29680250956119c469813701ea04c2293c2e10d5e0a2c140826104be1b7c37286eb0676254c48a890b12a224ec3bc87e302921fec01288d884db0b8428a86af05160a04130825f0cd6199c28c86df0dce1bac19d81370a4e0b9c48b8911029209b446845279206242432286308a33098412f890105ce24320b6c26104be3b6c130825f05ca0ba447f41178bb6014602892050bf217a4146828104c609840b687bf14122c3c2e585c7154e07443218527035a2b4c08b84f50a5e3b042c485188a5f29f42f485f909ea2c3c3df91391522006455381ad051a0a2c1158a2d15763e3c479852f11f1045e58d8aa7051a0a2c14081ef0f9a2a440fc822b145a07fc19e8117064623b20b6c051240a27bc40b85cb02da02644fe8a8b03ea3acc00e8ae70bf217a427a8a77069a00640d584e520ba0d9c71a416da40a0a042f489ef0b92190c02885f90bea0a3407c81f50d02073c27a816d10c613942988a8514e6198c420486384c2097c431886f1152229c12882e7252621f2298c26104be14c4272887310d222dc1738a7282db097c58a8abd1a02198c420886b02da22a24f7d205159e27bc1d28ae693df2b3c140828d00a248140e885f90bd247ac75f89fd13e602644f78ecfa51e13d441c49ef8bea17a413081ef03f203ec4fa89f914021a1c075866b1d9e27ba75fc051159e48148f585dd05020a340e8826104be06b44178831074a3afc0fc8ab305c60b9c41986e510813afe2fc85e909ea4a6c53b4acf80a248142e38ebf159d2966191832714b13afe140828d03a217e42f4927d253207e427a8a711d7e4a6e2728838a53316342fa85e905160a04130825f067a1a0454b866323c6290293ec2810bd2190c14681d10bea0a2c12f927d03f20cf434088a3035a20fc417883310820ba4949c6c9018149f62fc85e9051a4a3c27a883f10721464297850f06e620d2567d27d0b8e48142fc85e915462b3c94981f9252f13d494ac37306994a4e2fa85e9252549f62e38051240a4a1429385f50bd249f40fc92938d024a5a93ec5f90bd23fee27a8ac48a4f17e414683510a1e0a042f4864303a2149c8d9928f0a31149e14085e90bf217d414584f503f20cf434088a3070e149a451ca0f1ff627e2293c1ad06da49f2028d205252a1efc1d280510f7e17e4902828d0f4a143c2f4828115362b9c2e481f50c8613d453b84e51146229c12785270a310146902859b25264a6402852739a1600747594051a4e6017411a828d05160a0494d81ef045601440c091570132221c19d91f715664a76190884880a33acc1a6805123654a6e759801d0f7e08d4131826103f63b040fe8d0b074a2b9c0d38a76a4e717e42f481f924e54a669029294a52f08d4140828b067a2c547fd8abca52748147f49293252b0eb4923d24724954a4e8c48a22a52317a42fc84f51b212bee1d38afa93e71384146828b05020a3c50284e5236627ca28cc83f1076146441c5247872a17e42f48d911eae13d40c09246a51f3064146828b05020a3c50281a713e54a26331832312454a16553910f24bf) (ReplayFast.packedGroup 6 0x174414085e90c86094458e828b0bea1a9c2f480670d02040c33f409f875e43ea033ce6b1e6a1adc36486cf13ad00963ba92528047009401183af00a217e42fa828d05160a3c8c48067045a15bc037852b01ba06bc09f80fb013d04fe0118025075e0a2c028828d045a01bc06e85f50bf6113408f847b090605ac09f87a082d70e9c530413f804a008c83d828b00a20a3411683af00de0a0425085f91b66144c0c5828f0712074457d81ad105a20cc41d883710860c8409f8577100605ac56141af804600941458051051a019c11683af00de0a0425085f50bf215bc29580dd020e36cc0c591890b3617a41478a09162e293c5488ad3040240ec3c587d1228615f458785cd16363d6c583811f087611ec920867f20f62bac193855712d9019e0f8802500460a040f783af05161f34033806f03ca0e840d7833b067a133c92741af83aa0a34011818b23120a040e481af148214c441941af83aa0a3401280230316462414081c9035e0c8c0b6928f0b9a228c0d28a8483ab17d42f4845b0d0d06be02880250046062c8c4828d05160a041478ac313f20df45588a730df22af42e6825480cf01440128023031607bc759828d0bf21f342899189050207242fa85e905160a3c03384a1035e1734353868103aa07740b682558182296407d8cb5156d0776130825f046e0a8c29841d583aa290429841d584c2097c476890d123a240449289230aee0b9c56141af8bf217a427a928f035e20cc947826104be20e4418882f13e60b8c5618ab114e61be455e41af94122c3c58b8ad31f4629f20c5c023231227dc0288025004606bc5388aa7155a0ebc2fc828d1d6600d4289818b15460e241a583c908be497a0d7caad075e17e42fa828d051607bc0fc822d0ade2a1c6d98a9700de14ac54c810701ba2914835878b2286453c551418b8df22a640c4c3731f21027e21d81308047008c50d809f13ee007c0288aa703121de454380610e2a394c0ee83a7153e040c07a8a97058a29120c4c023154e027c01281ef03e206242e69298831317e42f4828d051e3acc94b803a813f008c5538f5924bd008e2cd8051004a027c0118189031606bc146828b0466214493985290716212a0d7c515051a0a2c119826304c206ba0c5c025013e062487f80230a2a1914146828b00a208cc13182611442062c0d7c81903d20e74923418b80a228c427c859b04c2097c47a896112b2069c50b91b309c228b492987d11d5215c41d382e7245506260c48a2d0312027c011828d051601442cd8281051e062c0d6801f022e490a0c5ca090313027c011851500a2175c322828d051608cc012859b0bea17ec147826104be06240b391b303de13843bc8eb303f2007401d8373031627b450f81ad11ea23bc47488eb0a4a0b9c171852711f1062e0c58a0d13ea27e48268e170f8e1d848f98570831706b468541898a2a01442cd928f0312062c2728a832162045a0c5c5150bd217e476741898a2a17a42fc84f5146227b450b86f9252a288204fc0510bde15142a5834c8047191401280510b360a341458281051e008c04f85cd162628ac5028b0f040a137c00f8d0b0e2a1c6c9478ea90ed208fc8d981ef09c22a3c2b88e1703f20b9455e409f804a027c02881698712175a04fc0230c8a014404f816913da0a34145823303161de40c48a2d146617d42f4828b05020cf434086eb1439062e5168a330bea17a4145828103de07c450b833d0d0228740d2928882d30a2c2fa80510046191414685e905020a3c0b48819040a490c58e81d503de09520b4c09f00460a341458051046605a40d7818981f20a04147816b81fe032a0b4c023051a0a2c0288233004a166c0b4816b047e08f40d28189229e201a0c4c4df0e361f648a78a8514fa0c9c1d387ff14aa29ec36184c7109d05a602885d6813f0a2c0288023051a08cc2cd8281051e027c5898a2b140a081400f8169022d027e14585f500a2191414682330bd20a04131826104be027c0c581e90312081455d8b1d03aa3b3412ac1f1100e0cf43408ac30cc6248a0eac32303e22b0a0c4c28d05160144119818b031207c40d7ca09141e17d42f4828b050227e419e86810dd5062e1458051051a08cc2cd8779031228345078a0913ea41343b083a7047e4184500832313e203f44fc41898b3605ac11e816982d2212a0b5c01f0fd21d8204fc025051617d402886a7051a08cc1408a31013e0cf41a181f10ef228cc42b868d056a28a204fc9ed146601445188025051617d43538645051a08cc2fc909707520d7404f87790ade05ac7868479201628a48bc868d0996284446580b3142905ae4b3816b0082232c46286c3118d05ae47e88ed0d8623c20b4c0411009027e2fa85e903e21b9a011c645051a0a2c0288233004a17d4131826121fe06241528257072e173435382ad03aa07a40118a331442016c1cb8e190b9a0e5c2fa842f0696105c30a84af11221adc45c4023851617d43538397051a08cc2ad8205007a0954130825f1092016c4228851108e215c41682a909ba0b8c311818b05921dec3a780230e0206bc726816b02d21c5437d809f0696105c426455b872e43fc56c8b1d20c629b419384af80b621fc43b835313be21e2156c02521fe01442ad80510ef200942e6828d051608cc2cd82ad145a28cc50b8a1922621d5c7298d910f8e1f442708551074e)) (q (ReplayFast.packedGroup 6 0x2e4194414d829a41ea360c6c110f922a60798cae914f0eac77c48938d6a224a3aac3b30ea91f9618087e4837312b40dc48a387160d2a284c3b30a111a6e895869a9123005c8d140818e8e020201fc001007d21fe710911a8ac748cc2b1487d8b3627aa0dfc5a5037d21e600b914690eb189c8df4657803238c218bc113099d0b7e18b86571c2607c416f40b7861a48d204ec09d016d21ce186822c90df0a14731486b8302072a434ce270f1248b2431c61d04f9215e005816e90a303147a1484d834202c4029484782b606946784845877220e622290f89063179c92d465d8d261972416c20913892096013811100be20667fa8ee6902f1aec4e6480d91ea39dc47941b3900e07040d98f5124c1201e1c78e5484e30afc138430f861e052419d4805888e0ee484c4803861e0c3403742f385e639fa3f2c46110051dae3b587e50c3d200e371868488c7118c73648018572093419e47fb829e3b623f6c2b9049a0cea3f5c3a51a811fa67f983648f77007c89147b79e820e6484647ada01e01c22c7cea32325066e2c7819b0b291b8681e8c1c89eb170c27a46dd872a42fa2acd217226109ee13d87b685470e9c6564155872a031426587a100b60f3c01182a31cc20c540aa87e8862b132c86a42a38f760e5406284cb00b60f3c3d69209086e1b842ac86dd058210c40118e1905463e2c3d08d911f860fa40c78f5103960c5449e47e99ea23f0a3ddc3950f7610541a547bb872a132c05680c5224210e20aac4cb05460f3c148828b052a0a4c0aa8ed706221eb43dd85e707aa3a9421c47bb881e432c24547ad88623a9c21b431586160c5486e47a18c5a477a151c39b079109c60c88270817f02fc1fa82a28ef7273c4e886c913511d561c1850721f91d4e27285708e9f18b4315835c86933d7c1a4415f9eca13c40af834f1e923c02394c287050604d2160c2bf058210da389c1a500321372380c64d1d8d1bee1d2918e812f025c13a413381ea04ca375c1c522151b9e1be8e291e151b962e8914a82370e3c25c811a8ca317140e28f5308810e162e883891c8d06c60d8825280b300bc1c280588c8b069428c4643a11e42da2afc1910abe0742311d0b70226407a30bc3e9069518567a490108c231c54303c72d01a5180e1d58443074117ee1c392748bf3169c0d691268bab1924098455f850608ca2adcf3b1259142601c850906c1155e27c854b84024402298c4f90a5f08047e0445987761162293c3990abd146e3aa913089bb007c84e87131c99133e62584dd221e133a28cc5a1224d13761d28c4688b3117c22c84631e05133e1d38c4886330c647cc4271863246a205bc2710e5202da263c18f00b112ce222848485ff0bfc30b44af88be134213cc61104f102be05790a888f30bc43284441888200b401591e48883015402b81b71c490ce619c8f4e878b0be434142c99fd2480a156c2ad0222043c512844114250ab65148af70216110452642a9a23a050a152c4e102e10a8e1c68f3c84c706bc0c44257896e44ba0f9c425083e1bda0d7cfe9035d06f6346924c835f008c145828f04c2099475981af037a45840fa81f703e6095c22f84cb070e42fc08283cb241a0ebc09a80e684af008c146828f079e0f341c583af007507ce2fc85e9069e0d2c1c484f483bb132c92a41bd8bea17a4130825f037a03e407d81f501ee07b43df8ab315be1a1c53b8a37151603ac33582691492073e1628984837b06bc56481bd017207b403981f5151607dc5778a7715663ac40ad8107039e40e452441cf95661efc4fe88870bea17a4140828f04be03d40778adf0d0e28dc065866b016609a446741bd83ea07b453b87bf151607dc55981bd01ea480a0deca23110e0a2c147826104be2924096810b074e0b1456f88dd020209a451b41af83da008c0d781f503ee2b1c5458adf14ee2acc08080f5146e200452441af83ea07dc2fa844f0bd21a1c011826104be2b1c5458ab314ee1efc335886b10ea09a41628a3701de29220c4d2850a5d05b61d6813f8046019e1c383ca80a31ae48fa89bc804706bc3df813f004601442e885ef00ce06240de40678046174414085e90ba6190c14585f500a21a9c0b681af06fa2c6c58785ef027e02e450480670bf213e4128824f03e613d453e851b03560f1473589490d7a25120b6c02303ea0b8401181af027e02e4504806700a217e4146828104ae144c0de82630ba2077458781cf14fa06ac27c816d128e094428c4263835e1efa12bc13f00460956123841a83bb17d42f485d30d0106f656981af874a008c0d785d1027e019c0de80730f9a2b220dec023027e06bc2e881bd14ee077407c8ab283bb02e44fe801903da3acc07580f715160074524877f146d07561dc84b3023e3b2a0dec023037a06be0d780230bf217a40fa8ffa835f04fc0118247083602e403383a513fa2b9c56486f903ea29da09fc023035e07542e8813e83ab008c2fc85e9051a0a3c759803b03ea06bc2e89296835f008c0fa8fe914ee019c7f48a231d66007401181ed1b2e2a2a0c5c0272291019e028806702d73fa4577406780461744033813f83ea4a42033c0510046174c2e882810bd2190c58985ef0bf2019c2ea813f0a3607d427a413f849e008a033c051141a008c2e88281051a019c0fa81ce80cf014401185d11626019c0d581f51505019e02880230ba6) (ReplayFast.packedGroup 6 0xdf40858e5d0e2a1cb40f691c91a810ffe1d1846d074a03bc1ff83a301fe0df4641821903de35021ffcfa5206a0e8c4aa8faf09c203bc44c85b116ca29a4236897d004e342c0fe83a50afe03340138b811bf6006470e928114aa15a4692870902ae437c08381130f1207a42488def05be0ffa2d8c5b10b7a35d2534c02714d216f468581ff0fd529a66728b5d1a3a29660ad928092ab0e8c81a895494ab1e4c3ca8e270ff239444868d41149f07bc6864839876e20e2526c3a317c12926010801701661c845234a458b923852426c79b0e821e643b483bb109929061cc8e549447111c90e47218e423fba50fc0b1011928767ba8df49427284c1974a1b896e3662509c3a51eea49924f5c29b052a04b475e432f93d60cba507c0b90a3646c24f5c3a5141a09144f5810106d600845088d8d020603d4385837d141e284a50cc43b095a040c7508d571d11285e1628fa8912b22541a54a139d223232508ce91187d283e0268656941b3d64504ce91171128167488bea9403126c77a49f992d216341928d5493ef10ec80e49f585360a5409691e893e720ac3f649f1840244c44f7c75f1eb527ae7488d0093bf15947d5432f87460cba4ebd01b1b3926c605c91b4909b00a47788ec303fa041c11e884d0285268e60881ed1811260e6808baf15020e4486c80b90696432467488950b5a3462197c32f048a260c4aa83a51a1a0e4486c89a31aea07b43758d41140630dc07983f706f9268e1a583e309c22b746a089a30b5a26c24d1c34b07c6268c4d8cdfb0ad226c438a804d0e8a402461b8991122f006c48b49b1804e3fb472e8def1c8a320a4d1ce4f040a1c6c3b489a19e4226460f8837c93070cbc4aa89830489262e0058a34912b00a444a4983874a260a44aceef00aa06542a98417115622341a98894930702645808be1017200a46ba839121b243241a590db1dde01546fd83b90aa6108c2d68def09362272197c3a3065e25561d28df4865f0e8c197486984360c12197c24512aa25f44c18985074a0cba2d4c3b721463aea197c01906d602644c5832f1bf616a46f78eab016640d461b45a996020264732432f80320dac2d48dfd206a0cbc61b91ff1bdd0cbe2e78b01004e0e3481a9017096e18f461b85e30d2a1bd46c6832f1cfe1c241be88691321262e01387930f2a389c3fc8e5d1b1a320c0778c369307260c4c244e39c9e0814271498386d60e9400c8d75034a1c4c8ad8d2521c237ec6a0810b1bde406c641495592fa260c1d28099077a2c045f0895512d9260e1228099130626161d28b8093070e941b58d7516022f84486870b0ff2394c3ca89831bf6262c24d898493170dac486870b1ca61fe43ca89831bf61c243c48fd309ee2c041e090c30b3637f44c58693202d262e3d98591239e35024c2ce651bdd260e58091310b5a35041e0849b1bde405c1dc903c92fb0e946864979966601cc5c6496d9bf601cc5f04969864249da4b1c02712c5259e08381fd07fd25961838cd292c708247724961838a30524afd0e72489148e104925c848b09147ac852290bb423c7e4467383fe035a32ec38f1eae218c42e43f784d207141c890d900b60d2c27080b107c628ec924808c83b30fdc277834e81af0b140898fdf0e2a1cb472981d901ad0b369419017059a19cc32e41db840200140ed421983fe0b1410c8e5083b3002c0ec40d39f2a034a3aec2c50eb9096e92881de848b096c122495389ca069c4a9475d80ea1d724aec1a71f09256e1dc843b217a3bc23f1c04d0e8a3df229bc9c1058a3cfa22cc4590695146e0f880e484b70e9412d405f804210ec3c284b11aae041c1fe805f1d3241d2182c62b241d096e29b825b0a36148c1828f5d09c233647f2870b0e8a07b44ed8ca68e0f11ac83a453784b607d44ad441f869a107c1a7425b84b60e94656425b84b616dc2de8cd9060b3a4429142ab88763e5a12dc5230a3600841b58537003224340d2870b0e221c243fc87450ed21c143c48795074a3f4c83a83c104b629a411e8243031a0c147488cd91eba3e8c2708cdb13b6150c0b88ca705561b5430f85690fc6419c383840119a9256e1d28c9c8a6f146c29183a5193a040c0f78f7519b203d4267853702022fec4abc0171e5e388c78a45238746148a4aad28304360eec4a883a092a715c40b882e9048525461c69017069a19547ff49498872249421b451b874a32f217ec201034a146a0cac1950a9239da13bc2fd04ed16e62dc91ee928b3e041a6493d8c3a39fa49dc44b2061249630c8f1a86ff0dfc87f8d911146384420b8c6692370e946be491784d2468451a49118d6e1af445b409388ce04448f8408d8126000c04646a99e6e1f2c354490d86d631a2484c36f21bd24065c581a716a523f61c38bc2833f00b40cf435d87520dcc1af8d1706b90bee60c8d7b035a06ac673427985f609e247dc2f7067518e610d863891f337d46e084f91bf523d647a8d730b3a35da47ac5a10b6637da479c3a31bf523c61438f0691df0a2414a833c91db0e8c6864897874a358215cc2b90fda060444b48eb874e2e22474c3a716dd23761d18d7491b30c0434248d38b9a1a12181c289052a0cea165c303059523460fc810491970a1c14b81d0918b06448ba476d802e36aa1a2c39f0ed90ab608382ac8673172419c421d805e0d12071c21d01c521f61b68eac8653))) (q (q (ReplayFast.packedGroup 6 0x17c08483a304b2295413783a501d614541de85b113623ce407188f90bb2498a137c3a3074a2e0402f83a3037e09641a8810914aa03ac12283a51fca3e8c3fc87950b7216c46fd8dfd0782126c8288dee84b3017c1a880eb1425075e1c7888c82130e941a8810914260e8c0eb823082eb023400583e323b205d2118c51506a237ec47c857f0b4a35d44b1821183da35020ebc1bf07460e941a881091426091402f813b03ae03cc61b8def06fa406c1348d4102b607ac32e8b8083d7006c91e81ab22b9075e0df83a3074a0d440848a13048a009c08892390936181438a87170e32389c729878d0f621e4c8428475078213dc345859b0b2207f46ba82111f1235020dfc3a312f906360f889d6821303ac02f40a189c23dca02fc3a5021207d408480a100be030c09d818d18a22fd400d81ab1fca07b43858c5902061d140ad91cd06f90636061835101f60cba0c5c8d11e0a3e9c750410980be042463040a181863d645a0805f874a030c7ac805f03ae06fc28a818d026e030c1de818b014225e45b38c651c0a2fb44fb81f503da499c7ae40a1818606340df805f031601d40eb844f03d600845238a4916ce1c2c384804d0e5a1e2443c90750c120f441f3879f046202847c941eb80ea2ccc0fa81ed20e23ac45a88b5902060074083801b02b6285c1be418b80ea397455a885d0e2e389c5c3878d0f26062c83b85b9171a0ff41558b8e80bf075c0df818d0212030c09d805f167602e44d181f7172e29cc1be405f826e04ec1de805f172e07d40f68073180230240818c411fca0df4758870b058a041c303405f8276397438a87171c4e1cb43fc878d0f263f940c585b918023104621810303d6017c1be8c09230630f20ebc0c31eb204ec0848c11037e06340618f5d16be00845238a4916ce319438483e31afa36143c4883920ea0ff450c41bf831a04dc1a8832f03ea063409b8351065e0424061813b1822360494384f114120d3c1f18a48831b030c1a8810d81f60912084c3a506a2075c12280c302760fb4010810902060df4190810d0b7a06b47ae84e1037e0634523824194e21c420c6cbf5188228fc081837d1eca026412281ef11a230245008c3c821b030c0108351048a04340598a470e121c3c3c4873d20ea051c0a083fd0922126c0838e91191a38044fd8f9d14090436061813b142104261f6835103ae0914061813b065e3d74270810902060df2084c1ad0b7a0084190810d148e1c2c38887450ed21c1483982410a7e150c6288a7f031a0422086c26f180104260108a470ff21e5486f87090f1241d4385872d016606b403a8a4912ae11c412c8f93021a042431982a71ff90fb61f680c31eb22d021f6c0c31eb20d440eb8245018602641f68a0d108e1e5c2de8f6514162e1c4688b8d09f207bc2978b5891a33d747828839223e101450c48478276211a1f6c35103ae091411a80c3077a0cbc28a88d1121a1e5c5278a69141e46c407185d912b614441f68e0494d32e1c7ae89f709ae408c7bf8ea0949f3d64599490d86a20cbc28a813b077a2cec5cb8a0f2362038c62085d90a220fb2468c13b07fe211e7ac8b3a8f2f126c3cb8d9a83af03ec061c13b0746030c501846d074a0e8c64180c302762344061813b03ae1f8e0f8810483af2a141a880c3142616f40eb8099048a0e8c3f18b011a1a35042ab8dfb071e43223f1cbe107ff3974085901e83af0e940eb80c3074604ec5018d7483af0e941d18c8301860e8c1ff81ef06a2284c2de8245027630dc03a8d411702008400b81ad12ae33c452381d71fa21c421ffc3a31a1a030c1d183ff03e20d445098515046a2d942de824506fa29a486643ff8746243400d80751a82211c5c040c3874a0ffc1d187e3043235d40618c82843307d468640c3949e350421580f906a234349438b0106fa37d42de821917c2030c6fd88f90a5d1e5e3cb90de8fc72a141ff816701f204ec1be82690cb90ffe1d283a302761f8c07c81f503da0df46418b81186e3504686802107fd1f8e1d18c8307461f8c6a0890d00ea2e046ba8017108e343407c837d058a255c50e47e387462a1403a8b811aea03e41be87e3149d2a161d1890d827630da3f1c1a50fc62432541c32916512a061c7915703020d3242bc01b04d2215c1348f7c8fc709a43f1870a94fb006c64f489582760d445cb8c3f14fa0e4486c85ad112929f65cb8c4114f703e407281fa94eb2f7c05c8b7e90bb009c42e4a7382163974536c2c50c2104ee080813a84df243438587110e8a1da4382826e8c0b3fb424d8e270f26437a1ffc0170efd04ee82483ff02760e8c3028a5981722952302c13b0c0a0e8c7d784e103ea07b4536413b9f4a0e8c2368a5903de03fc6938351074618142d880f7048a1fac1d28b81035a43343b187650ed21cb43fc879901de012c86f8c8302764722538c769219929667d2835101ee09141d18605206a2d942d8846d14d2433452c81f11a4d29665348faf09c203fc52c4a6d8fd622661d28d0d1702008444c8e1c94d31d943fc83a51a1a3f945c041bfa286416c0df4a5994b233b45b18d2302b6008470e8019208529662de90cc94ab0e945f048998e161d144ed476b858a32ca302c35101ee284a137c5bd034e43340b8854304861814153826f064e1daa1ffc3a507fe0e8c1a880f7113209124aac1ab14b1226607780ff1906) (ReplayFast.packedGroup 6 0x49b40514059805e104421183630a9201621b0c3b506ee0d2c1a6803506c2140486086d1082e13bc28287f71c82226632684110dda194c0cd83a08abb43644df8898880f0e3431e8f870a060ecc31684070aba4a0c83c8f5e8f8b0e94051445983e22aca051c0a31d221f12051c7c51ace376c6ec80a31bba040c07d88b91ace16cc0f78d671b3a3304699820108b1028e3e28d671bb2040c05180fb1173376c6ec8cff09ca069c6ce85b319820c8412187630e8a41cc45c40a39bb636742d980a317a6231407d8cc08f7706b43dd48c5918a07bc69948c583fe11668cc80f518e9028e5728ae301f6116466083670642028c5b981ad04861d943fc804b016622e60808c2881470eec7e2903301ea028c09848b78d0e39b47b148999ab2457a01fc019007d1ace3598daf135922560888cb71fea1e4a3bfcf6f0d4a19541d0457d868227e44d4427f840209fa01fc2690efe0b147978733007e1cba13fc57d2261045608a827e90f3081400f911690e308244f78f548ebf274c8e889a88afb1d7c2be48659d0a274a35cc1cd0a5e20f2052c0a50d72219436a86c313cd219635c80a5136e1aec4d947a390e222cc17388668cb7196c1d04405896e47121edc40507b51b4e1cd92788d9b169c8d743e7876e0f9a172cc1912010b2e17282ca8573093415c4133870204ca263c5f3098d0f6e1dc83da8d671b3435942578762095a1b4c44506d10fb621f83ec82770e4409d46d18c5a2492109c28d04251b268fb82628c531724900424984922312040c01b010114c62d085308aaf169c2ab4133a10e04ca263c5eb1b41126601684c684270a5c1094435888a2772182c299052a08ac18243db823e415a0bdc2451971028e014806b0c920a1c14d80a3015605ec7b64383818a10da0cdc6290caa17f41ed83d7086902be057840e816f02dc0cd4307805e0e0c3d1425d84ba0c1c24c923f19811ac64e786b113a11b1636486c50d9a1b4c45b46c591061b1444246cb8d961b4212ec86504ba332224cc49d092a32fa183c4a5060e126466546b793a6274435b89a890db3fcc81b829c90b30f6c1eb84328d631ac44e946c9916622c436488808daf02a400a46d18da21b5c4dc477b8ef621644ea86d31359216636686cb0d8a26aa359c6b30d9626ba408c8b912223e8444146c19082272441f4595863a1aa20cdc19b0456165235ec81123c60b9417488588d73029473489cf0d7a26a2028c6b900a227a436086c5137521968c089648cb7196c16c485f8642126c320485d8166215e00f8cea8d4704843518488807f1d2c391803e909b0dd486048478646071a320ca3d048506d63c380371fe606d43208f7a8bab17540354813863e481a3cbc9bf0f2d1fae39c87370e5a389c74b436583320d923dbc1ff0222018a3cfc7691f691e5e1bc8f9f1e62142471c4091803609a4839924901210a960d082a48f2b063c0e54793893a462a308c10b0c223972383c3271ded19ee00c867a862f044418b46bf947228dc2fe467b834a3f848a9867b0e2d1a7e7a08db08cf702040214671864e128c0a2408582b6006c059849700861c2c3d4874508aa021453e41c7838e3f8232ec497104919462fb83a08c6701343a288568c130c844364605892e3bd22dcc87f18f1129e1fe80b306420f740a081471bd2041c23584a71bb516c607c8cc50166005c3df8aed01e631e47f78f931b360f8c0838ddb069e129c422840507c9150e5a58d54830f061c559452f8a5e150c5ba418793f247746544161830e1afc0b045a59c6605e22a1c52f16b6069c5a643df802a0f7c03e452f983235a40d58ce289e31014787441f8cc63c721f6c67120210aae1db843b055612c433d862d1e050f9e34f87ce87a33eac34f84b2878342243848f1486d71fe478a436989721a7c7d643338d421642197c0c51f850b4611a826306650a9e03a80908483389c3c487071cb508c65d680b9169d075e19591fa8277171411a8263038a48cc32841099fb61eca071c5691dbd030e0138e270f1201844b38e5a80bf017c1b387710185017e06180f500bd030e07181f5027604241d280c30746038c1a880eb250e09145098231077a35d42d88be11b2a37bc24d83c103ae21342ec4231804e0d4408480c301d6284c12280f3074a0e8c6ba85b104620df430283211bde406c6a08e51038f07fc89a413b81c607d40e38109074a030c1d1813b06a203cc0758245186e2e046ba85b106fa00846c681ad0481071e1d283a3143a038a084c3a301c60d441b48a1315020da41b583671d8a2dfa071c3a306a2038c1b48a1306d60e945c081090f8637d2084c0e306d20e8c1d28df50276038c1b3834d069618641a8836914260dac1d183a5170203e413e80eb085630dc6ba8c8323da071c03a885d021109be79e8ed71ed2048474641c788560d440718369142603e4075836706960f8c1a684e106fa22544c18dad003609a40e38b9c84b309a42a98866838f01d48ab8091034206fe393874b02e1042607c8367069a0df4274834b07d203148ab88512426071c2a485550056042425c84370f4224943db8eff05a248540f4410986a2344c207826910be0d4c43240e382120e8c0718a5901c609640df83a30212017c52a80eb06a209140f6813b11521fac44c84e109ca0d3c1a6841f170230dc6f780b30936109c40940e386a2)) (q (ReplayFast.packedGroup 6 0x2acc07791a718f1021624b80211a0600640d280b300861c2c387872d0e8a394c319873d1b360df40a381f11a6e056c042816f04d60b2c0ef40b78f7e2bb41ba902b205a0d341a58c2d1ba60fcc05b40bf998a02fc0c78dbb250e3d646e984970a322f5c412821d83f20df20c7c18f198907ce01783d907aa087400a418f91362f5c088928715da3d643008fa51ba6379c616849721d6081438c90950e7a31e4074cee701d102fe6628b77017e36ec6628b77031e374c0818ab301ea0c8463c8101185a02cc77b418f9eea37846628b77031e30b407f8ab301de31e430281ef1a6d063e1b68021016631946c68ceb1bce1c2c384870f17ae013439687890e7a16c483a84a7156503a6079837c817f1efc5768375205640b41a6834b185a374c27980b7855e02cc42b8bd6812302746f487bf15da02dc07b80eb01f230b463c8501156601d45408d03012237841c8844105260a44062826e81230e3c7ab834d07c6138404840b7813a37a405180b7031e36ec0748b771b76008468181a50f7e2bb405f863d202e0e3461685f30be20d341a5867909c20f8c55982690c6605c43c58749081e1a2450f8f6881d313345bb8de106da340c7d18fe51bce1c2c3848a7b0e8a389c3c48bd7216e42141208c7908d203e40748517156641cc616418f96ee340c0c78377069a0d2c274861906ee06943df8aed017e101c1f48631185a379c33c8bd709be2acc3198714831f2ddc0e68de10f7e2bb41ba834d069618643188f7f17ae135426b85f90a3a379c31f83b30a123a2c43640b7813a37a405b8f751b7607bc69b8b771bc221f46f380f91566063c3848f15002e03dc616418f9c4e39445eb80eb077616e205bcb77209637843df8aed06ea13341a6834b09da13cc1f486311f562f5c2fc8de703de02da0b0c0c5099a429431e8306813b0b3413c809d0b6603ec37d409d84f203ec13b845904f218540f780f70c2a09e433e8277059a0dc407c8ab301d6157437d80f902ce04dc0d6836d0ab613340f98337029e05240b0818503020d1c49988c111ae02744834161869e0fa4212893d02c2232c0e8807d031d07ce0f9834f0706061411c869706261ef20f9c42503e61bd432588b68cfb09dc22c8615059a19f234bc90712260b8c48f467d86ea463c0d6867c860b0c1405b85fc8cfb0d340c0883c816f0ecc77586930c9a02dc379463199ae1f34157461584f20b3431885b30c2918de0ff86fc8c630b3413b86b88c4333f41348c268c2b03ec8c744ab8bce49fa234c1cd0a5e24e2157c3b5006a43047c880a70822105c26a8899129109e613b82cd014609e42d98cc3231e040c55983210202188213cc277059a028c30a8cc919862d140d683a7197e1dc47ae83ef098603d40808f3b17ee24e449984ab08d21ee446087e7010e0abc48382791295185613b82cd014618c43b88f5d07de0404081836709c22acc19086b91eca13b430a46318c620fd435c81f915660c8422c88811e66205405988288c630e0c37d8459035a20f230ac6210c6206b4121919b0eca197c3fc804b016628dc6188a390c2918c65bd89ff13fa130c07a8f49230a1194399865f237518865ba8c2b01ea02cc77b8c7688d3107449a846908d6253c46b831d0cf909de16682770b663d6437d427784ee14068af8f771e6214046ac4601a2be0fa41bc90091eee1e943aa88d11289158641587fa8a330e3c1a68f5700523bbc7e181811c7241fc0c78095232909de1668f57007a0e3c1a68195115609dc214841508423e2c02d82c1093221aa13bc88d04ee1494458450183021e5a1c1cf3b069d065673b819513c10b361c182cd0a020ddc1a5834d09de3a4436983a70a310d863e683608a33412c67e8dd715be37540d283610a322f42166cf75059915761d38db4859b028c1c18e91071a40241a684e109d20d2c1f482cd0a020e9c67e8db51bae2b8456f8c27034a0064010863d0cf22acc13481710e861d2c3c48711081e3d8402145019d221162166c38d06960f8c1a684e120123a4422c855d074e138467e8db51bae2b8456f8cbf184e37540d28021093e02cc63981790c8e1c2c16685008abb16841d38cfd1b6a32fc61381a505fa00840598d3102f207c438585018a022aca22cc3a716e1103e1fe840f06b20a1c14b84f7039215821c1c55d014611646d680f915664a1c1c880f712be03ec075834b069a214483183e9018a00442aa80af07063da40a58dd71a0e30c45ed8c7d0d0a19ac134811311c1116622c80a28bff1c54280c04d0e8a245a22cc3a707224024748834b07c60d3427092871bae2b7c5708cfd1b6a32fc613829f17a2009c7f68add0e2a34c40268745122e116214fd0170c7a0e441a580291dde3f0c0db9025084620ac14f4307899a0c1c0db802f0c5a103434f832d053e405a1b8c3a71bad09de44688b106e21e4413b429f8d2e1bd213bc6010c6e18c431085ff114a0a7c43382771165028e05185011235156e2ad834c8f8b0ecc4448eb48a031404051805f0f8a371c70085bd118a2e1c1b78375111924061a6834b1f2223e626a8f7e91a30f94017861909d624ec0bec02f082e02a40be48c59eb23a5233cc3310cf122e68f387f7a0da05c2369c3e920960ddc28183b319e614243a784151ef6072414084072062159c36946798cf23efa280ce910a0114164c592588a03) (ReplayFast.packedGroup 6 0xecc1ba8439069a1d3c1e84267821629b47f841b9874606e413381ed077a07d40fb83a506fa0a5c07d810101ea091402f8c231a5a33e463883bf8cae3f1c888429783ee0df40fa81ed00ba37046868d41004225b407580f71906003461b426788d206e61d181b904ce017c1d28bcb01ea040407d824500be308c4fd8c7084cf017c1df41b987461472099c3b1081210ec4f581b90a2e04cc1d08ea3063a1fa4096829704cd147681683a517c240b400f851d1bf5158600c8017180115760d584708ab7006400b8bfe8a3b07d40f68d0d1b2e350228bc4ad2229138e806864d08c909be316826e894f0c5c27f447180ea09a4238449b86260b62249d00d07ca104c1a64427869a109c1a7448f874e2e32240c05f074a2dba234c37503310f461f284f3127504861e8812088c70ec481e42d985b2196432d445986ea18d488c80391f6d048609081ca88730dd430b41cb86ea440a090c377076218d420484b90e9e00e421c812121ee21b20cccf91006a07d40f6834b0332072c3f744418c9a118c738834e88730ec425c84090b1619b21e8c3b707a20dd43a743d186ea14241d984b908124464351850701760f448aa44078762101a0dac3b306ea1d3c2e285030ace3a2c0da427784d209da183c3b306ea0d341a5874f095618647bf8307081f0dd41a5834d223220e48ac440d876a00d420684090ba9101e7248409088e35e4007848f1436039a1efc3410d0a2212029c02913e615840294293892e0a4a160c5a109c50a4e088881921d5031607c80c48397025400a416189ca41ca062c161018a0e3c1a6855322ad03161c780c502c2177426687a1004617645408f570526455c0fd81cb07e60fa41db86e11cc2120416043d98cc619946ba4333822601d491d873501a10cb67938bc0859b0cb4378429f84d2069c27288b88397015402d802d0395088e0f0816482c3140414f82cd0a0203ec0b082230b7e0a7c07c83d884470a7c0b083df0b763784943829f02c20f7c74785bb1bc20a7c1c88aed0f7e11048ab834d23da405c2a4822306650f7e7ac829f15da05843578dd301f20df43428665064626d454083df23d90a7e540816123da03ec35780f90d0a0e9407d829f02c203e455986630d5e16d419189b511de0f7e0a780f91eae0e3c8ab83f307d2484c8f0880105160c2c78f43d98d5e1a141be805f1dd222ca1eac05f1b8a309467d880f1b9905860b0850101f608e21dfc3a51b810dc60ff82051a8509b62de85b71b91064e1af91070dad058607d816106e237a20b0c0a301f212fc07d8a81018a0e3c8ab8fc30f420d340c983bf04da05821dfc64f039639c475743838cd609a44c9436389f22662086c10d14dd028e02c80a3066f35ac19b805f205a358219bc8dd1ad50b366b5805f1ac1028e0518059059a0cdc1d28ca9205a3d643b88d5d16b603d41b3802118ba040460683479b36388c6c64337874a016414f43078bee40c2149ca8105250b3602c83a505990c1600c8d24811f002c04742cd81f60a7e1d38d648527140426680c522ae0e3c7e1834d242600b432780be84df18ac1b14161872211041488293018a0584137427986da41d213bc7f70ae1063e2d98242823316cc4a940bf887202fc21b410d8dee0c4437640bf87aa02ba02cc0591eb20a7a02cc18f017e028c02c829f00be373413b8e9104f216f426181190936043213bcf6b04f2040c1be805f16de03ec122849b12121e6c07a874104ed0b2e02f8dc0853f063c11c805884f3017c6e44277a34e31c211cc05f24dd063e280902d04720ddc1a5834d09de02fc02c86d3031e16b4479418f8146016405f87bf04720ddc1a684ef06961b4c13b818f2012227421183a3102a2e0461b80b3199d09de1bb834b07d240241a684e909de3b1404282770b5a37ec7078d1918822c6424984cd0cf20df413e826910c109de0d483a317c234346fd8241803e069408b4119839a046449c4239817e016411c85bd24c908e60518059017e08e41ba818f06960d34446889d1e76108c1d1883d102a01045c0423986ea0d2c1a68619017e1efc02c82410b7a1cac5888e0d07661424266863104723dfc73784d521360cb407c8f4d0d3508e61ba834b069a18641f484ed04710906120826b874637f2120c37506960d3430c84cd0c6209040e6811912720efc4964241899a0dd41a583e9069a186480484ed07462e046fa8c3717c206b41b7801709ba37ec11cc1ef0609063e249849b199d046660c87f3171103661d18d40817f0e9402c40b7975a13945ef409d9a0230d41348d9e81232cc42728b22810b00d41da80eb01f203dc20d87ef03f6079408c81e107be0e82040c1a709ca05ca02cc0a3013a37a4048808500b236ec05f8d03198a1efc5768f591ba6125c040829f17ae20941be81f115ba34da040cf591ba63e9461684971bc214640d38bd70222009c72d882519d61c5c1be808103e234da02cc0bf198a226c5eb811122be0f8c1bc8f771eb2374c24b80b7137e01646f390eb0e2a1c643d4873d0f6211540a284750cbe204a05bcfa522be0de40178f7715da378482f860109aa42ac6f392110b4e02a420880d911c5021604e80a31bd2024405f8d0316ee331405b8dbb010a374c7488de101ea3f9463c870b0e5a366c0808c2c810b36ec6818b77092e021461690351bc23f94387873d01fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e0028a388f3300145fb4797800a30323c8c0051bb91e1e0028b788e8300146ea4735800a37aa395c0051acd1ca60028ca88e27001463b46fd800a3322379c005197d1b860028a8c8daf00145f946d3800a3152368c00517311ae60028c788d63001463d46a3800a3132350c00518e91a7e0028c728d37001463e4697800a2cf234ac00518d919f60028c5c8cf300146b44673800a2dd232dc0051bb1192e0028cc28c8300146f24631800a2ba230bc00516a918560028d308c0f00146954605800a34ca300c0051a6916fe0028d3a8b7b001465145b9800a2ec22dbc0051a7116c60028dbc8b5b00146db458b800a307a2b3c00516d5152e0028cf48a8f00146dc4529800a36d228ec0051ab914260028aca89fb00145b844eb800a2dea271c005168913760028b5a895f001467f44a5800a341a250c005169911b60028c988857001466f4405800a33f21f8c00517f90f7e0028d0487b3001453b43d5800a29e21dec00517250ece0028bd8874b00145d043a3800a2f4a1b7c00517a90d860028baa865700145e8430d800a2f1a169c00516590b2e0028bd6854300145ed426f800a2ee2136c367034214ec294805b085222b2135cd910716142c44542459df63c3211cd17b049e444a115c00503da07d407c8d3119fa374c55984e5035108561028ed483e73cac68e41eb9766471c5e041bb8e5212820daccab0a9632920bec4cf0ce6329a0aec66507bd02666aa83d90b19017e1f891c2800b00140f583bd00be03140ae8099036a00be1d98eb50a0e00bc1bc826f09d626fc1a6834b09e61b440f9893b201205f20dac15d000a0ecc75a8507137e417a02fc1f703ea06ec0da8005077a06bc0ae838f20123d5c1a6895f14060fcc1f4820323a62514738805f1c8a17b43aa84d506fa06cc31482cb095e097444f866507a9080e1c781c50b8a2da44b084e9246600b401580c9204a17f4941821521421a8416982531b1e0cac871405f800a0e3c1a690091406257c7ab83bd035e05748e989451ce239142f6875509aa06cc31484af04ba0e9c02f889f1b16198c1ea41bb82ba001409d81eb03761f120f5c239036b3d64002415d800a3d640ae41a99eaa356c51d415d82ba08e20cdc1a7033505760028379069a35641a541598886101208ac0171e12012a002c3a5000902162e080a2800b02140f58085085606d402f8ad7035204547b281591b9209b47ae81ad09da3d240028bcb03de007c8918d2c800b06b41b7810306fa017c56b842b01f6091419083ef03de34b442f86411b8e124425280050772138c6e684051b9500160d691c1182e1d9400280090ff23b8a0acce91035104560da805f010a06a45688ad5046a33e400c81a51d2237241368f5d039a0dbc270822b17961c4c8ad909f1a4a372c696870b0e2215a43a287690e0a419c0b98171047a090c29f8dc702ba05641508203022a13f2115c05f1d2237241b7826d19f2069407d82450456372c1358d2d13b61d2c3a387110f321d9402591cb21bd09ae02f8569020627dc1be885f1b8d08ae02f826d19f2069411a83bd0ae6176441e41a980be49bc042d02d010a06a20cdc15b182d0216816808481b306b426e4085810a066c0da822b20960dd48048a4d003e036440487170ff20e8c6fa8c37002e3b8a115c085033606d41158c1906ea0d341a58f7f09aa44642368a4d003e448c06c422b810a066c0da842b046a0ddc1a6834b09d213bc21c8361076633cc2848d290e9e105436886d30ace40c432685c112a21954115830d102209aa1b0c1b503360ddc1a684e906960d8406c88f305fa23b21b0c42b0b5a11b458c83b10cda3eac1cf85bf0b5a11b4707869504ad0abe10280a783fe3532042d02d006a10ac0da916f010a029c1ba829720120d3486080a902fe0052053d04b006a0ed466b842b046a0ef42ec80590d5e1dfc1ba900908720d347c8834b03260f947db80a701e619344378050810b00d40428787055d02160da916f08da10ac1de82af046a02141da8377069a3e44860834b09d2151c2a286d106c20164326841104ba1dfc358419b83de40b40cd837524ca0dbc0da8235039a306441a419ba05a0ddc1a5834d09de3b140cd81b5085608d428e846d0b160ecc28185690f0e33cc769874f2136007420b8415206a1b4c4a8855303fa42b40f88fd7149a0b0c030831f2269162e0da8a4d11e611b489381a511d914761bb842b0762118c3a79016833707bc0cd82af86ea24020cdc1b5205a0ed466b842b046a0ef41bb8085069a3e44860834b09d213bc2a285470da245bc8b682af0822105c326846d00b2066c12e86b089bb005c26e45178d1a21e2240c23518324512236c235077a166c2df805887a306443d643658b8a3ae212dc2c50433042c30387151fe20024003825a837335041628c82815b00d41da87ef0baa02b41b280aa836b06d40dc805f205a225a0dcc1b5074611b2099c0f5026506d60da81b9090107ae02f8b6e837306d41d1902d130906d61d181b9036a0e940f582cb01f607dc122837d00be308c07a8c7113f62f2c0f6907103ea34b400e800d19f107ae02f81011b8106d60dc83a304c60e948168219036a37d41b7910d17c2007c00c81ab1c3a1c2c38487451c4e07b46a0815b07a2333c6908c8301e603bc1be8c3704d207aa1e8c0f901ee0df48e68c36852f) (ReplayFast.packedGroup 6 0xe3c1f68a1b09e2215c43083371026125c41280f312e513c61a684e109e2275c4b983a70f5a1014404883f1032392c83944f181e613c435780a3074e166c07989730ff620640888321210613fe0f7861489e3097426885dd113e14621f6cec5010a286c1f6885710c20cdc4098851022219c47fa8e5a87db134412e89d712e61a1431242039eae0fcc1f4838f069a06bc0fa81f7140625cc10189451ce206542f681b30c52183c27842e7820240b41f78f5900ba3a447ae877101ea13841b3812f125a29fc543874f14de13fc081818503de1abc1f687150e2e25cc40f82dd01463aa43fc88210b362a1453882e70ae12a1e53f81f7125a13fc38b87f9150a2a1c544c7990c461fca543c973003e099c0f68924950b1b5c91e84ce94ff159c34b87e91c3e1ea21e3c023078d29f61d38404913f227c0514a7982aa031213dc27b09510c16085830494ef1a141a0858d13f23ca2538c2c503de217a505c18714b1275e0f883a7141504b685380ab0259206e539885e8f771d4c34f8809100218542d782c513491d3e0e6852f103518960c383410ea626b2307c75313ae204a301c49721e10f061b683c08b0f16cc3dd4583a2fa48f2283ccad10ba35f2218c5cb244900de1bd8625006e446428383b70e9e102425a8f9b1072008c2c3858309123f9c3018ea30bfa032c218860f086d27be25189ee94df017407a8103125a04bc89b8187104529a62e1922694bf0584658415d866e20f44b98321102605744284a5992e61a141a087531109282e505881894ab1fec6cd869e939307e44b9489f947e2722278c4d104ba227a243c4ad08760edc24384f11d952546088919c925b24b44a84a4f990234fc6cf80d71bd929361348996949703e40f68973001a217a19cc00d0c29073e22083390ea60e9c002869f039e1852524c633148f03e44b94a3f8b3616d40514a3d874e1852042c6af01091d4e331866b100104ee09d80c48a07200420285af0cc61d4a261c389075a170c1e38503098528e627281ab24d528de0ad905d1ab6404a3e4c5b309ca369c3e491e6943f0e9c66d4119993632ac00c8f150e161c4475487450ed204640f88cb0943b329464d8cbb1d6e32aa50dc0771079285e3de86b113f61e1a509c3a71881284608581111915283e1d388dc8f0b0e9c59f458f8682163c3c24a0d8a8e069c2a54a0b8a52185456e840494130e9c35c4a058b661902500cc35180e16cc0d6912293ff0ffc34f49fda036185456e81ff1ca2101438d928701e61da440489730b663c824f9ce932282039a4f7c3270cc2422a4f5c79107be16dc4b98e570d6127a63f487c513f61a824f3c4e513b5278e0fb8b6293c30e9c6c249dd8c9a22da4ebc66510a127567fb8e5a939f0e9c3a049c98b5e19e24ddc3f102b61f324d8c269131926be1d38b5c93570e9c42b4319863207a24d4c10109f9264e1d388b2925b042c496498b874e2d7a4c2c3a719d1260e1d38c6092fb229c2c64979874e20f225dc3ab09760f2a4b6cc8d228631c2447cdf522863702122c3a90e9e3f2c122483f8a5248e43fd483b9b220e2c28a8195114609b441a888f04d509b6136805b107610a4292883e8c3b3f5c13e861d069d259e1f2834c92770eac81e48a191420232486c239085d1e961d3882a8be7340489886008bd70e9c43340598b363a3c02c45e7874e0cda2bec3a710d5124e316849280a70bd40294481807a120228cc1370af9024e3578092853f16cc14f44c78be617aa261c373121900be3d2802e80bf130c02f44079a52101a02cc23500b1112605c8518888717d426343db8bd2179a142c44307b5084e142821287c311241f0419d8e9e0672049c573012517ae2f5893a92cb193433f45e78bc2179c2f183fb20191a965b68b8116fe3cac5ab46559d0a1a9432a8464897712ec1e4454189f2150237bc6f51c161bda4adcb7f16da2df44f18b8491f30ea41b990cf07920d3447c900a92af0e9c59d49539a1a167c6884951862e1fca4a4c321047524f600c801f034a3f3249ac4dd0cfa27ec3cb493385c204dc085881d0b1e2122496c1110d411d1e7aa87590e8e13944ed81a90f5124963e6861713f61b4a48dc86b105627ec35c491787e21a8c4fd84a0921b0ea480590ce921308147278b6124a523ce2ce85228a0b01343a285048ffb45c43fe48efa2c22fe40fa8c9b1e4607b42708ca503ee06a4658445f89c206a20bbc45f0695023e134808f02ed10be1c481c50ba22da402d83cf005a10bc2b146219d32137a002c0050c4114be002852e830f00140c3451f800a147a35fc0050d7d1b6e00286da8d93001436448ed800a4612471c0051e2123760028de691a300146f148cb800a2b9a462c00513fd22e60028a4a9167001457648b1800a2b82456c00515c522ae0028ac8914b0014663489d800a2bca44dc005146d22660028a8a912f0014615488d800a2bd2445c00515e122260028a5e89530014254486d800a3782435c00516ed219e0028d0290c300146dd485f800a34da42bc0051bb521460028de8907b0014662482b800a30b2414c0051ad920660028d64902b001454e4813800a374a407c00515bd20260028dd0900300146eb47fb800a373a3fbc0051bbd1fce0028cc08fd300145b947cd800a30123e2c00518511ef60028c2e8f5b001461347a9800a2cda3d0c0051861)) (q (ReplayFast.packedGroup 6 0x63603d804501ce02a4227802f076e0d440c68367071a087c0e6852f04be25cc22088410cd61ae4435830510cd097e07f81f1126a245c56e8924843f00bc41c805d212e113c0fc81ef12e6041425383f507d6403203dc0450152113c017821f01e6406c41c897303f622dc03d825f04c20a04145833b0d7901ee722856510720a5c284807a843f017402280e70152113c017835101e6425c722901b107215940fd807b0c5a22cc5118a0a80f73eac03d900c81cf01140178fb1071e039c10f86db0d2a147443085091cca042c1a5834d2012151c41c83e907e63eac1f2858b0b663bac26a8a0d1f26467c3cf8732843f039c1c780a9031b009c80483a702331ae427d882a81cf02a4017901b088e011402e899307c209941308281051a098c07986c913e6039c187929d12e502a6022802f00ba06341c3916114d2489401180a90dba00dc8878cbb1072333c5318ccd168e17ec08c8a1c815306341c3802f244a008c25a916100ba106401b910f06960fa41f98431043e02a4082421f984231bc4fd8b6c815300bc02e8387244a0d2c1f983e9004612d421889f5221e45840548c8307fe30da054c02f096a0e1c9128023008a0d2c1f483f3086220e488791610b3629a42fd8b6503e2131a01dc539043e102c054803b2155131e01384c707fe303c5008b38898f009c62f912318ad10c61db84471d76400220cc18d05f71b74017418d808a00bc1db818d1112221c3798729081e39940808f59095a10ec0bd864b0f32138c00b83c0831b106401782fb031a22c4407840f0a510636816818c85f710c417d8973083201140178351031a22c4407881909fa1a7c73283211a42202438d81ad0ed2063c409418d80ba425c0c642fb8832040c40780ff05f510c6017901b01ea204c0178419008a03d4458880f103213f430a8e650b0e202220cc045005e3ec41c78f590a52204c40c900913fa27fc3d64045805e0f54022883d111201dc41c823504c60fbc750834f03ee286433b8e8887ab0e1c2184045808a113c1ea8419020a40ac0f68973074e1ae440d8860894f22e43708a730a11106622783f701fe0e9c48d43f79f4a280a1eac045005e0f540778447076e0fdc462879b1d7a3aec0838491098d0fde7228565107207b411a82631cca3eac1a5807b069e0d9c80684e1074e21ac42f886712aa21b21eacfa5071e08d4131802f03ee07b40fa8e4507c225cc8e9879b07aa0fdc37043e1871e39141a5883913bd011611a8263005e01140c182fb020222c434f80ff081e042c4b981ed0a52396c536861485f7063434f84fd13f61eb20c6c02f076e12b421d83ef1d423aec8338103069e20e42b28e890c2605642fe4183871e3d648048a02808b03bc0178183088e08d413183b701ea22c427e87ad01e63994207801f0166005c722883912e62024294856506da3eac022858306960d3c38584191d5212dc1f0881307ca140a0c1c23504c60e3c7ac88b103ea39948e98e44811f329c33d8c9c805f023c253802f22c2060c017838722c223f4887834b07d20fcc0c68d87005e0e1c8b088fd221e0d2c1f483f3031a0bec07983410d0a0df4862866511090bee1c3916111fa443c1a583e907e60e9c0c6c34d09c20eb46698a6314c22fe46558eeb0742333c225864712ce19fc6668c9b034e006c51b8ca503e232c41a0861d1e4a0c8c4d8408f811e00bc8b08183870e443c1d682bd020a07e48e986511289023e01788fd22c20e1c0c6808f0306129c01788fd074e2e1c00f8e07070e0d2c1f983e9069a458425183ad160e2c246be8c3d1dd60c9c00b80b30742051c22586470e76259c17d913a894f00bc154c38722d1060e8b483a70306310c42e8b8e83070d2c1f183a7092e044407989f906fa05143329058811f00bc88788fd22c20e1c1d68d9111463fe4047924b057a03cc211805b226e23640c08d9d0306474c1d080e10d790636017910f11fa45841c383ad094e0aa46198df315f22bdc5be801722d20d2c1a68d7107d20fcc2708eeb074237bc22586470b6a259c5b28d09146e0b1c0c68d3c855323f48b0838722d203cc4fc82a905ce2e02154c111196e0aa438c8c3b0e7a42ea173c68506822e141738b62855332dc38c873d022212744a882a90166303a263c0b30551129e01788fd1eb23fe40478df31bde35c40798969226e23646ce82e78cc62212047c111005e228c7fc8d9111fa0e1c1d6805d249603cc2118e9d13f23f0c02d9213104600ac0c090c703f500be173802f07ea40247ab903520560d9c0778a1b01fe023c4d58973092e0e9c43086b9104a184419b82c504cf07b442f408f8a521fec27e869f1012009c65b87170ff2396420280ff12e6099c27f402f85ce00bc50d803d011e246c4f484a70e2a1cb41d383ed94aa1eb2047c08f06ea0d2c1f980f312e60fb410187c510ae22b43358297098e18742578e6d21e90fb61ba834b07c61eb440787fb01660a5c65b80051141023e50d803d011e246c1d383ec811f03cc4b9808f1356080e42e87a4811f1eb429487fb107e005c059871523fe01343a2836706da0d2c1a6880907c61384762808f080900be173820303461d544df802f20bd080e17381a305ce080c278879902f61fcc70f84ce89e30fb427883a71056218470f86b889e31f142d683ff0d410fb63d685290ff6387c34f42038406) (ReplayFast.packedGroup 6 0x32b40fb81ed06fa06a4653445f874e01840aa8c9d22c22fec6c886dd19aa0b6c017844f00ba08d4102845f19b248a489b8cdd092a0ccc26780f306fa3f5c34290c504d215d222fc235193a2fec65e851509f2169c2ab81a70a16329c0f8837d1fae09a44cc890512b2092c14187f0880f36a403043f7a2c22fea16ac4f909b1080e2d5919680c70814149811113f2018c06041d78fd619c2069c36d1d35018606980f703ae0e9c0698061105607b407c80eb10be25cc92b86b883af0e9c030811983ea219a078c4b70231034e07880d300c2113c50140f181a625e4078820301a61e9416a853300c203cc4b981d7074e07d41c7886708be0d32101c3a704050b560f68060840721ac101885681a70184069826783ee25ca069c97901de099c1d386b905aa042c162801f01a50b56030844f07ee21aa133c061074e099a030c06101de0b52030c3a700c2215c504802f08ce075c2f383b10e321ec408991650146176481a82d48763081426f902f1fbe1a5c062831685ab0ec416a89730bce075c1d389790526018442b43b183ae0e9c2f382051056099442b909501d61ae216ac2d5074e03e441e43818b36449a16ac0f3074e018409b81d70bce24b481787150e5a20ac1d38061026e24b47c986b884af194c25941d7805e283a08cc63d0b9e075a078c3a700c30184430802f11ba0b5442f8f710e2a1c6c72987d901e2219c0fa83370d9a3dd443640f19eaa217a030c37501e221b4132883d1f6221ac01788dd05aa217c104801f00c21c6c3ec9119023213dc223857b0b02168c345825710a103c6132883d1f6221ac01788dd05aa217c104801f00c21c6439e871b0fb210241d88381223213dc2c0868b0232111c2038257090a041c4288491231a38b44b980f11055046600f900902310b5601788b30f7e0b5401cc63506ea118c01c9119069a405c7db42d590c207bc132883d10ce13fc43581f112e60e3c7d28f57069a07b441583e309c20cdc2ff82d489ff00bc46e8265107a3e8c4369035105602cc49e81ed066d13c66328fa307e113a650b88a489b308245df8f7084bf097c0bd426584ca135e1c382b484cb135c1d3802f11ba039c26c87bf10da04847ba903510ce20ac2748265066d13a626f81a514921c5226cc0e709b2098c090833701ee07d4132c0eb04c9136626f87170f1a450c3df812110c1135e073857c898f442403244a78b361062031c5ab00c5110e8b08c1086bf0dec88c8409075239d41af413d91aa249c09e891886bf354c1af41bd893a06f2218c395246110661c392248807135c7d543c1840a169c1e043ff92a23fd47f643eb8bb2028a1f0c59f1eb50f0671584f9177d08de11b814085ab00bc46e84df040a21ac8278e2b10ae3ec443040d581aa13aa009c5e30be20b5400985e3088504e66888cf71a1204e468043778b3a04e219dc49506650cbe0178b8c860f03143c343059c0a16ac70342fb90de21ca16ec3a705950a8e46e807310c1099643586b91056218443380211495098642f86b910ce0b143ad9110843f2294039817a839f1fcc3c88ac10b5907062d082fc835f2afc46e4199809a394c201418d86ee06620b1c1110c0632da096c4e5035616944ed411b892a353a01dc34d02c63dfa017c03b005e030e1d690fa807700bc061803b00f703dc415403b818600bc08d80e710d6005c3df812110c2007c01d86b911663994436836d00f6219c52581ab066e427433d870b10be18cc0f8897280f7030c3df802f0236048443080e710d607bc0fa885f00f60cda08dc02f01ee030c415803b01861ae403a8857005e046c321886a82370314540832f10ce007452540e7818a06bc08d40c3805e03dc09680e7031a00bc07d83a7005e12e41db80c50f5a203c40c84fd1012005c090852906da0f0478a839f0e12030c7ea418d907200bc25c80c5007601741c68d29206a0d2c1a6909707d20fcc2748e650d7e22e428491e900ea0632061d19101850636083900281cf00bc09680f7005e03ec062803b01cd04ee1d3869e825b00ec017812d076e04ec07d81ed01f207d43a880f712e618740e7413b835e00bc09684b90b8a16a4732412d835e00ec096818d027607d4183413b805e03dc0c6812d035e00ec01781c1074e04ea0e0c02f01f225cc0fa81ed00760e3c8ab832f069a25140e0824f032a39bc73885ed1ea20b7431483a70f75063607d802e82771a7c3d684fd03da03e40fa861512e600fc202412d871a00bc09d803b20123a44073c3a701531a7c3d687fb0c4613f2047c1a50c6d01ee7288eb70e2e219c3fc8f751e2a21b2022c35106960d341f48f7f1ce2135426c8931128e02bc1a98936807703ac017c045005e0174054807b070e458447e84b514d248942cd802301ce00dc1a5834d10720fa41f9843113ea3bac7d583e51cea00ec09682a3011e2d0c6508c97183218da047c027074e2fec0478b48825b0d2c1f1812d074e2dbc6388535184504b61d3812d031a042c1ff87eb0ce2310a0c6cb4118a23adc62c412d98222d7c4fd8c60807713641db812d0076166416f8ee080770edc01d40e785f601ee05489790152011401780e700f6063410f82610a3a159c43085091156152c12f801f1cca402407f854706ce1f244b9426186ea34a488c834b23aa0d3212fc5670d2a27ec2c5421f889e07e410f902b0209))) (q (q (ReplayFast.packedGroup 6 0x8342bb868f080202d433484d30bbd0116233811b026e01745af8507008a3044077812e808b046c088849700c2225441384c90b19004e0538061023600bc0098d6f033e075c24781f522c20e54218890d03ee257c1d3844f0d0a0e5416d813706fa34646e58e0f04d20c943328d91008a0ae44c6427d870e09e2009c0611ade004a0bac09914ed004e13e8013005e046c42e8d7f02ea07d468a417582362174009802f1afe067c00b801f0166010c38581f71b3a1d14026925904d205d213ec3a7005e0cbc030419f805e01848b08a13089e0d14030819f22c200bc0fa8d6f070e48c408d81f70d0a0d2c1f9827d0676217468a8e051b3a198487a43458236067c009802f00c22abc0c49161070e304c42e80b313f635fc63183ab096a44a4223827902e612cc2458409020e358c20389d506da128c4be8d82833f00bc0308d6f033e075e8b08a12833f00bc053848f00c207d40d0802f02360e54218890d03ee016c0cf859b04a2075c68a8e091c0a380c6ce823789ca0b1a0ebc097023600bc24b83a706fa34647078f57064a09a42118986833f0e5402d83cf0846228a053c013005e2782009c06122c2067c1a881d7003e00f408d802f00c201741a283ff016613ec00981ad034a029c1d59097027a44a4529866d191d04f60308387073e01849128023075612d475d811b046a00bc02e834b04f245b432681730cb208bc21a917f082e041c72d89d50e32114439e82371191029e0178e031eea3452009c11b033e075c00f83ff09f6005c0598345014e00bc02187091c4e394472d8e2b020e07f4009813d08062c345858d49090a380a201c0a70236067c0eb83ff003e13ec059801700861c247138e5b002604f40838061075612d48f49129088e101c245836702e648940118279869a100c1a5413d805e046c0308a11192a229c64740138236067c0eb83ff0166005c00f80430e12389c72d81071ca21e2427d80a7007a08d401780610a2a0db413c83fd002628445298c9514a2316c25a8489070e106449d86df0bf6073409e4013833e075c1b687091c4e38ac0fe8e5b020e3944385874507fe0d140178061080e2c345858d4900260e1c1a681f10bf613846ce90731a29101e08d8061075612d4223858287ff00bc5094345814e075c08d813700c20174233849702220cec2648345025e209a1a2c11b03ae21740178497022232dc38c873d1dce03cc60d40a783ae007c08d83ff005e284c08d84a30d5e067c0eb80b313aa0f7439b873b1c4e1fe4715923d06ce0e9c0838235005e01840538e05127612d48f492250046405c2eb433b805e046c704885d18890cce8b08060833f0e9c0cf806103ae00bc08d8e0510ba0cbe8b08c40833f00bc03083ab033e1a440e583a7005e372a0cfc3a700c212d4017819f04ca10246e5419f874e00bc648811b033e0e9c0178e0e84cb0eac8948447047725041a241d783ae018413284c900ba00bc11a823b045e046c36e832f03fe213c24b8332865f08ec01783a71a99099602e802f046a08ec117811b00c2075c16d86dd065e0994697432f846a046c09b9137005e07fc4248327074e383a132c0271aa20ffc6a4423b874e26441d3802f023601840eb82db0dba372c32e8e0483af0e9c197419f8216075a0bfc1a5129105ce22287ca823705fc0b9811b0476067c1d3851500c20c54132802f089e03e41c3834d03ba03ac1be850b0b3617e422f833b06da13e44b189c70d0a39c42e981ef1a3d0cee03080f71b8e308c638833b080d117e0308665080e0db48b544079ac248246e6419f874e067a1fbc36d22c50cce1d38e04847700bc247823b00c20c5447480f712ae0e9c0758b4100ea3a7c104820516b207b45af423b84ca0cca08dc17304ca05fc08d823b06670e9c5c3423b86660b841d3823b00c2132c132802f089e0cbc5c4914b2452234c5c7868d092a0c8c33289d923a226b2199c3a701f20df211dc98b00c21b94475411b82e6046c1d3806104ca00bc11d86e5245236146be858d092a03dc608833301d6318211dc01f1b0208ec0f68d4a847703e41be81f51a0203dc61f800d0475046e0b9817f074e067c26f871b0f3a1c5403080f704ca03e41be811b03de0fdc8a592290b3609046898d1b0d1a125489943f786fa08d468081cd183230fc134861d105d046e1be8e53040a08d403084cb04ca00bc227805d045e213c08d89c108a221543429229047703ac646411b9a96351c914811a833f018418a8265005e03dc0758c411b96381470f8c9082e70e9c0cf806102e632b41fb81f5193a0e1c1a684e108bd05ce0b98cd9033e17e411d43818d1a210a11dc17f169105ce0cf817f00c2101c2318173074e2d246568c9d19aa06941c0922682e701841c98f8308ce118c203819f02fe00bc03083a7169232b464e801f09be00640d282050e2a1c6c08b87450ed2166c2d5905d02e608ec66e8ca702ae0c7c264863d0d221bd437b839d23491216009901688c7101c0308393033e3e0c03083a7193a0fdc22fc06122c2113c0f68a03194e03cc0d4837c880f453c030419f805e287a0bfc02f00c205541d38cdb074e018416d8155197a009c2038395005e01746c888a308be07d40f7914f02fe0604656822f19b2142c02d819f040a13e42d38429101a3b9429d897a88bf0e9c030815522c22fec2038c9d08be) (ReplayFast.packedGroup 6 0x30403086dd02aa37bc66780cd022243ac6fe82b70e3601146a087690b362682085c0c100c2452c2cd824081d303046b7802f0182018400180e902aa0c5437280d71bf62e04447878b1ca63d5410840e98182000c074910f1bdd03a601780c122c2018400180d7199e37ec61b8111003603a45c091ff196e0d9c38c92310e7a37f43c981f706f903a60608061000608e40f68dc11a82009c3ef40d7a21e0302066c0e921d50306017806111ba030442f8c6b019a21ac01788dd01821f0442f40cd80063d6440940c18006204c7ac81ed066e00bc46e8003102621ac2fc8e9110d9018603081ef0182217c066883d0006204c081897304b603d435c40cd8182000c07d8812818301840fa80030182443c6ba40c183f20df40f7802f0236042c00180cd170237046a08dfb003e0ea406085f91bfa1a446fa40cd819a046c08580fb01ae0c8407a8b4118e2316400f92230b36071a06bc0f5099d0336066810b0006035c6e08d4103720c5410c8cce81af00bc157810b03ea03ec02e802f045e04bc017805d14ce32f4653813301ae3352097c0cd00ba0c84499411b821607d40f781f906fa046c07a810105b631c46b08c231a5a01d436e81ff2122371a085c1f5021607bc0fc837d023603ec08d810101ea00bc36e839509820f3c2cd812f1b0a347c6308c11251a35f2097c12f064205f466a412f804e424c0e382051a99046e001805d1aea350401786dd02aa07fc1178def199e0444190881d03762122085c35103ea000c0858515005e443c6fd8b811aea1884447410ba29e000c8878df481d31c6c3ec85ab040a3d6a060c5ab108d01860308866814f3e348ff40618006443c6864013803e47fc05983672442165a001c3a7014e018400181f50026046c1c38d6f069648c40fb8d1307c6346c3738497022219948b28f1908a9029e1d38061000635bc053916103ee36741c3834d09c207b40098d47035230f2053c0130236029c0b1868d10ba01840019161070e0e9c9188c42814f0e9c053844f000601841c39231023645840fb868503ea18741a684e103da08d4131811100260df413481a916b2353c549868d0cca06cc4cf831d11c1029e001806122c20e1c91883a718862cec030800322c208d4009802f121a268c61f85a310e101161ca91fc8007004c05382050236018400183a7008a0eac34880c109be1c6c3b480e906fa0c84097810b0b4e4492085c06107561a44017810a825f029c0098003074e011403083ab0d22030426f87170f1a007c08d9143027a04bc646413d80c201140538003074e0eac34880c10026137c38b878d228604f46a5893b161e2c4413e9128827b000c1d38061008a0eac34880a70182004c26f811b01d20df4190871b0ed2129c8e040e98026030426f87170f1a03a41a89143027a03cc4b6413d803e046c030812f89f6458461f40e9805e0184074810b86be3722074c0130bf2030603086dd005e2e2406083c1002503061af8b6e808b000c1d38013014e081408d804500c203045c382db072a48a48fe8dc71c02166c84982d5064226446a340c1874e004c0538045018217e470040c1808a0e9c0608c890236029c00980ef187a02cc49e8f751a25030600f83a700c2046c02284fb22c230f2001c3a70006004c053811b008a00bc7038305064e03045c384df0e361da489640c18026029c102804500c20b6c8498dc68007029c0098061096a1b740609225244e3e6c1b383a700062e242bf8b6e80070d9c08d8013005e018400f84df0e2e1c643fc878d0e7a48f4074896d0216401433880031c1a3c546e640e986ce12d413283fd06aa03bc61140c180c21b74053859b018204bc1d380610dba12d41d58013040a046c0178b8f1682128c223826508122dbc0138e4f222e1c64345873d22fe041c074412f814e166c009811b09be1c6c3b48333074e04bc193912c825f004c26f87170ff2007c03086dd018212d408d802f1926310c89482650166005c2048043027a3732060c11b00c2042c1d387eb0ce22e3c00f84fb22c2310a05ac4b5217e05a48a840a78182018405386dd023602d42c684a3025e042c1d387eb16be38b4608412f9306046c09b844f016a018405384b501e605d2060c11b026e113c05a8061014e12d407f8174816b018405383ab0d220e9c01780b50396358205ac061014e0eac34886dd074e004c08d8b5f1b02319422140a7874e01146be40638b3a4412022c11b0222125c2338013005e018402e8045040a40bc14987190f62459403180a7099248a4427822f0abe07bc41b81f10a85029e06080a703e208ba053c137014d018e08d80450026044481787190e7a0a4c102849708ce00bc09b806100ba0e540a180b100aa016c00e81a1022e166c2d091fd1322018c11780a781e604bc40e4045808a1f74030805d005e0114117811b0222125c0098209109e13242c691650f5e1ed4729871d0fe9025e27c8974808b01140f88d54808b046c0888061016a029c0d0804505c207bc0c48497026e113c1ca8057243e016c917802d0192025c3f183a7155630447ab880704d20fa41f98423059e3bec18c88de816b07bc4c240a7814e01161d38044814f0e9c03082db0236044424b80131ac22aa455291611eae364460883e309c209a40b887430e921d3471387730d121eac1e989c508ea11cc04684550416)) (q (ReplayFast.packedGroup 6 0x2769148ccc80cb004c00580a701d2011401780030a2a23d403280a9013a02fc06680c9195632ec10284f924a606d43e881f10e8a297a064c04509ca006c28a800302aa2d745b28b6d040a28dc9298b570fa207c43a2816116c502fe02280030c8a1be465583151abd027628a802f000601846bb8155062a0b945c181cd07ee370a032c013001603a4017800300ca01846bb80eb03de027464240658026002c05380e9008a000c03280c901b232ac18a81ef03e602fa064c515008a000c06680c91956085465d40c9800605540f786a480cb029c00584c9002603a4017800301920334032815501d607bc5ae8b6d167e0dc482940658006029c00580cd0a2a004c022802f00ba32ac65d820503de009c27c9253045e1f4c3ed878d0e3a2b141ac80650a1611ac4ba40cd862a0b6c5a340c980060db405f83150bf232aa05fc0030bf2357a054c02f000633946878c9b02aa0c545a78cf706da0362009c0a7025e03a400980a70016119c00180a9017e01844778ccc817f000c053800b03ea119c0748013015202fc022802f0dca37e46fb859f10e207b469f40bf9a021b9464d40a983ea00bc00185150152343c4a98c9b062a04e2054c045005e000c0d584e5017e01846ff80f90b5e02a46d140bf808a13940d5851503ea1be42ce88f9008a000c65d8dc501f2362c054c66304ed024e83685708027029c0fa800b008a00bc001812f002605540f682db121a018464d8cd3194a32ec0a18ccc8027029c0fa812f008a00bc0018b83170a2d3c2cf887103da2d5a005c0a7001604bc053800b03ea03a40018093003e005c0598cb70e2e1fe402180130b2e174424e8d11035637e2049c0a7001604440748045005e000c05f80a90ba224345c2868d0b3e1e0c04940a981d2029c00580bf03ea02a205fc1f5008a00bc0018d0f1bfe2e0c0fb890d1b4637dc2d78236815302a40f681f705b6011400180bf1a2237e46e288f31a8902fe0888045093a1a342cf80bf064a198c3fe86d8817f000c3738d9f1b16148c69140a9801607d4074804500062e145a78b7f0b3e139416389e2801701140178003001635dc05480f31b460c8405f8f7511ea1edc0f78d42817f00bc001800b1aee03a405380a901e6368c1908ac509c20444687861d04d204f45c180bf103e216c064830e815304dc074802f000632143f1809d86e24252005c111026e029c074802f00060e1c562834b07c6033400582db020a02a40fd80bf016203242118429079e38640278057107600747f687150e32013439e808d0282027491489f8809f013c2a98e3b0f2a092c06f9236817f029c16d8ac5070e04442338fc300b6484c7c58499003a193c7f680bf0e321244264873d13f20512054c0a700160b6c066838706960f8c56284e1022203a4022802f000607bc7ba8181015223d402d87150e3202c42148ea9009a1cf42b8808d005e000c41d814105d2367a005c0cd014e0e1c1a583e3158a138408880e902d2007c00b80b3196e05d438a87170e323dd402687f90e7a010c0f780b3002e007c001808b0282002c0be8d891a3905f619081ad1b3d05a60018b5d02d22d8a0bac003196e1c6c3b4817519ca04f46aa4175808a000c2d082050c8a3c8467640cd814e0e1c1a583e301d2000c066801f002e02cc65b89fb0e2e1fe4021817d03e203a400b80b3000632dc38a804502ea34743228ce082eb05d4074417d9eea03cc64081ad18bd05d61048198819b0334074800316ba081484a80f3167d033605380e900060b6c0f880f303f202a438a872d1ca6366c6278f5518ad02a6088800321d6357c4168d1c814f03a4233802f000602a405387410de60334079869f07da27ec39884fd0e32060c8758818819b000c05380a90de605d47ba81f5005e000c3a08467103203341f5417592e6000c05384050006029c05486f3022200bc3a082b70c2a05a40f6881882d30c8406040a788ce029c7ac902d01ea29fa053c0e9002e02a423380a701ea2a2426740a981f605a4074802f000620643a080a909fa1f0c11588088153000c0758467007a02a20b4c467005e000c11a8a7902ea1d040b4816307d505d611a8467005e03ac0ba817d0d1a3a441f5417d808a08d43ff87db0e3a0ec20bac02f046a03ac07483070c461ac20b8c10312e505a6233802f00b2000c3a0851709f9058e022800309fa19147ba8404827b02cc65b85050e2904be1c3923081d3058c074812f01af00bc3de80fb01ae1e62097c13d01d2059c097413d88ce00bc11a8169007a058c3de8059027a21e43468f7507d505a607481631eb21ea20b1d10f01d1042e2e68ed081d30114017800318721eb40748c0f02162ce40aa82db17f230840668909187648a461a410b800601140178c3901d2303c2d087ad003e191443c8bff0d1a30ec0f79229140103a6001802f187207d45ff810b1672007c6cb80e88217000c3d681f517fe0114017810b1871050e2cf8522827b011401787bd07e219143d4412fa21e046e3cb81f507e1042e11c890d03da308461a88f3180d03a60f68c0681af3a447ac902d112e1ea4278858a8183011410290d280c3000c0178cd0808b0304030800301d200bc06b8d751bf608140228b8109be1c5438d87171ca61da43c691311a82046c66783150216223a08dc17f13210116074800301ae35d40178dfb040a) (ReplayFast.packedGroup 6 0x2c0452e8812805f08d42b983af21e61924116829914b9009e1c58e3a803f000c5f0401597ca3d9c5d1401390122bf452e400b80062cbc27e83af001616ac2d38b850d222dfa005c00309fa2cbc5c083af046a15cc005801507123c8c3b1907b079615443f285cd00262e140fe806f029624bc89b88108017000c27e8b2f075e15cc5bf801f158e0f345b6800b09f200cc931401f89fa08d42b985d70992000c27e924f165d005600184fd165e394c75483af229e0e247918b4f0796138489885cd0ae22d5c5c281f10cc62d8a009c003047e2cbc27e83af0026453c1c48b4f079609fc2e68b57170a07c43338b628027000c59784fd075e0e2479183cb0aa2173446c89111709002e0018b2f09fa2e0411a8e1b03fa004c39f87690fb208f40058b7f16ca494c0f7913916d9004e0018b2f09fa0ebc0358107092213f40a58b47028a0c9c2648b848017000c59784fd075e01ac70d914f07120d2c7918095002a065c11140038026018400180270072017400f839300162df415a8b4707561a445c28327096a01140178b83040a168489680c121261d840838b6d0eea3b22030c05d003e00bc01c800b000601846f892270b362c145818013229e405c687893b011d0186009805d003e0e4c01c800b008a000c10284df0c8a1c6c3b480611a120ad44538c9b20c23442030c05d229e007e01380390026002c022802f0006007c5c18b7f16fa072c4848b6c803f017401c800b005e000c00f80130bf2000c01c805d001635bc6f6405d804e00e4009802f00061d0427e805d0bf2202202ec013007200bc001874102c6009e01c801300160114017800300ba1fec3a08fb10b42081429480271212393c88b88090e2a1c6c3458ea90fb245cc27b8061100212dc31e9093022e0c7c0d086f12052149a030c013000600e411a8a7900ba1bcc022802f0e82002c3fd8fb10a52393c38d8769040a418202ec013046a29e401c800b008a00bc00186dd05b637c46658dbf0b42081448490931bda0c9c9148df28073443c0b880fb221e018402e80390202004c022802f1d223d640e580f504be0b042714061a21e004c022805d0b42081426f871b0ed23c842fc80fb1d22192a02ed10f020200bc0304039a21e002c01c8f590fd100e6009800b007217e48878e910cb500e6005802f0131004e01c805d0016004c887872a807302740098f5900ba002c01c865b00ba0194009800b008a04040fa8103095e36743a381ed0c090176009910f0026040402e80fb1eb21ca407a893480bb07d4009810100ba03ec7ac80f5122e11b202ec05d013a02fc00981030202029c06b40bf802602a62708f5c814f25cc03281a903da019400980450c021be47ac8616813b3a44009405d813a0174009843b095a040401780a70152040c1d5893f21660e8405f84132032193434085e503da15ba05fc23b074102a60098f5901ea097a053c0fb00250176009802f00ba098c07d8132813b004c01c902d0a390266887879080cb004c01781010072018607d8f5901ea13a201cd10f0027002c017800300261d0400fcd6f1be1004e0058045005e000c009801f00722df46b882db03da24340fa8dbf1a7a37b44798d08803f007c0058003007235c40fa8d091b2e07b469e40399ade004e0308013008a002c017800304c620643fd88b103ea101404c880900ca007c37c8d970a5200e430a40658006002c3fd804509fa3ec429488f300c902664b98045000607d4458800b0ff6026427e89610dd607145208275000a03c440087530d0a167c192899d04a2263204cc00303ea101400f8d9700cb07b430a40618006018440c806503ea1012032c00300c2098c40c801312e61bcc03284fd0132202400f80eb0d3e40d40f683390f590266001800b0ff601140fa84050df20484294406580060184379800b01ce1fea030c00b0006018403281550dba332a032c1f5001601140018d6f19962df468486e5062a37b437c8dbe80c3002c0018cab09ae35c2009c01300c2002c00180f91ade332a030c013000603e437940138006004c03081f71031018600580030dba07dc6b8401381e6002c001801318fe35bc34f40138016000c0098b7d1ade13f2009c0ff0016000c4fd8c331ade1eb2005c00b22c2002c0018061002603bc34f4013805e000c3a080130016044c81a902b101214a427c80d280c30404005401380160fd48b080031eae26a2005c0a7221e029c017801300ca002c03085150bae0772030c00b01f2029c00584cb0026000c04e8d7307263864022802f1aee01942c6859f0d1a0c546af80e900c2005c00f846701321a140758c5f022601d485c84c70e661cbc39681fd04121f6437f87af1a3a15e40ab847703d20d4c7dc89ca813b018400580e9005e000c04e862301d63212047c08f1a850276005806501d2011400185a1040a21e434680eb212a321a030c0a700160c540aa806500260114017800317062e145ae8b6d0d1a167c1028027098e044c0758b3e80170194009800b014e119c022802f000601846558cd30b4208143468f5b10f21f6c066871d1976271489b831701e61a146588f25064626f489e896e80cb004c00580a708ce0194054809d000600bc91481f903de35cc66680eb06e2293a054c02f000648a46fb409d800602749148045000635cc3228d00813b02740aa922916fd)))) (q (q (q (ReplayFast.packedGroup 6 0x11a000c5310012000427081ef158a067a000c4f90b420004789878f0e0a002429883510ae614f429f862f034206b40f7819f10760442004c5a109f20004789878f0e0a257407883510ae6002429f84e1158900260788515035a09ac0be40018a6213e428a83510b4208d400e8021019e0004078817d02fe07c46c8838b00ae01540ca802723a639bc4e182bf0522064491b804f1e5900060008009034e139408e8080819f07bc0cf81111b220e2c0c08056817b453c1ae407d8d5e167c24e868d10c9014e35882010da500960298973019e00e47ab802901fe03cc1c783e9004a112493881f11f863bbc0db8165017a01f452140cf80a625cc08181a280a706c485a88c5017e014c25081db0776068c0af867310d608ac26e85b31eca0fbc1a784ed1e923fac27082070f5203d434b851f00ea035439980cf11da041c24340d5834612343c08571083e0352103c1b1040d08ae0d8805303ea12820edc053036212840fa81b109ba0c843c380530942068c7b288c5216a21ac2d081db1e2e0d3c27084ed1e9208ac3b18ea90ae2197c331846509d612c41f5422b89ba1e1c8eb81ef0c2d076e0d883ef034506661008e5303b606620d8cf590361088666b85088363014c0d88025007106c62f5840480a7014c080816705c218740d882210f5209a402982e109ba02fc0b3886b1d22073429786730b6607ec48380e50bb1088602981b103da185c3d480f524ae1a5a0d8cf5900a7068c7ab83f503460b8401c802901723d5c0b38137020a36541c7927108923f0c77785550aa6108c0fd805301463ce40d88fbd0d5602920d8c125044201a20bcc163036625cc01c80bf0166050c6cd8e210e6e476c19081f5011d05be2e4821b077641c40378335006204940d8408d84d2006c0d280b302f202340b7868900121c3c021417981661d243a586890e22496400381788447125c6cd810f200d086619081a50cae090c3b4872683d73bcc17b91ac8007000c0f5421580060cb2048c003012108460018a82841f000c516420d800628ba105c003145108260018b32840b000c59a41ff80062e6a0f9c0031795078e0018bbc83af000c5d241c780062eea0e2c003164d070e0018b968377000c5ca41b980062f320dac003164106ce00186d0835f000c5e041a980062eca0cfc0030b71066e0018b90832f000c510419380062caa0c4c0031791060e0018b2e82ff000c5d3417d80062c8a0bac003173905c60018bde82d3000c5f2416380060ef20abc00317d105460018bf0829b000c5f1414b80060eca0a3c0031745051600183a48287000c1d1414180062f7209ec00317cd04e60018bb68267000c5cf412f80062f3a090c00317d9045e0018b1e8227000c1b7411180062c92078c00306c103a60018bae81cf000c5d640df80062fba06dc003176903660018bea81af000c19540d3800627b2066c003144d03260018a248183000c18640bf80060b4a05bc003059502be0018a2a814f000c519409d80060a8204cc003146102560018a14811f000c13740658b5627c2030c83d092e215a02ec5a7035d011601d886d0b6a19e201dc5bb0b5e0cda01cc00305963d641d3832a806b002c3a0402f8d6201cc34a402d844e0ee410d85c9148a443419a806f1752136c12990210386143a015c035076a0dd40c9401580060b72009c573064e1a3424e875e8017000c0058013002a2eec40c8aa114b90056001801301722f84001801301720cac2188be50ae6167c0fa800301720cac2188be502aa2e8c118916103ee24345ca8bc1016e0b1a009c00309fa2cbc927800300262db40058b5d09fa2cbc1d782130ae612445c0801516fa13245c2859f0d1a08a40158a750a2213e44ad85790faa1ec423a8107048e01ba015c0030ae62cbc27e800b16ba0ebc00a84c904522df45c2868d1702167c27e85d11169005625a84fc80272e040018b2f00162d741078b57083607f400a8b7d00261f447298f8903ea08c200ac003165e13f423e837309f9004e0018b2f00162d7427e841b03fa0f848348b848017002c01c8013002a00967ba8448802b004c0f780030656004c11a8573176608bc100801517be228c1c58d910a02212c0c0850b04d90056001832b229e004e00185a1046a15cc00a801306562eb45d9822f23da08040cd8ba303f60bd44298bdf109217341938be4802700540128013005618540cd8404805700a400a802e804b00a401580150b421854202839904023e243ab8761047a068477740158b4215cc00a802480570ebc1cb8d911c7a015a00ac003046a00ec1958a25144e0e5c0f88bc1008a0044016802b002a01742e686850b123c9c02d8885029e0d0202ec1f10a9a0e5c93d83cf11020e740a983410dd2158c02e8f40802b000c19583230642005202ec30b049207a2022c00306562f041cb805700aa06840588589079e12440a88ba30642090c3b38146807700a4759803b075e43cc1cb927b03e219240f187d7029a015c2e686850fda178455c8fd90d7900ee01484050732411c0f8834d00ae1eb430e825912e5009601280138006004c5ef4025800608d42b9802503fa07c4224832b05b62f2427c88a3071636448e9803b097639bc2558e710a1607a45ee80af115e036c7dc832d099211ba012c0030b4208d42248bad034e140411e8bc9004a1d8201cc00b003e) (ReplayFast.packedGroup 6 0xe1c104812b1c8d06f6264924e818f068c0b38235018e060c53d800a818f027c06340bf858a1dac1754039807202fa0b9c3a701b1057e1d381e28067135c019411f8006070c0ba837d0a6e036a063c3a7041102d61d38120806700cc00a803301f6135c06b40998006007a019c0991f6612f401980c72082091c05a4099823e00cc06383b902e6026208fc0c700660b442ed81d505a2047c2f38818823f047c25c84891f5a1114142815f0926031c0ea84b9100a072408f80330e6a3eb422291e905a23f740d1815f026e119c1ef81a51d1e405c0e681bc83930b447ee81e7039214bc25c8fad073e047c8f4815f077219b20f3c11f097212247d68445050a057c24941c983aa047c25c848908163eb4222880523d20b447ee815f00660ee409b8467039206f476e8e6103cd07262d585a110a106f646b8939129e06f44a682ff120e0724254827b0f72244c3f3847905e2187c1418683129618ec73941c98d761b0c4a5891f0c160f120dec6b511263de4254415f8066031c7ee828105160a342fa802304c61a9c11a809502d642d444e85ab0972057c0e483d9034a24e44a786c30d6a247c4a682f9067900ce0198263046a0a2c10382050379081e0198023097e4102102c033040a27dc0b6420583ca3eca0dec0c7023e0ee4184822d1f6500ce019811f097e47a41dc81bd082e43420f3c3d1053906f6019811f097e47a41dc834b083a4342019c11f097e47a41dc90d1023e12fc244869d23d202ec0198cee832f0e9c00541918cd6245448582e3124505b6296880e82bf3acc01980c703ea3ecc0f7822c82a339b473d8686818f05441b49055023e12e48f48285251633bc53d80c700220f947404157877210ec1f7911f1cf63c0a0a8c0950f7e03ec164413f827e443c3fb413f9be60e9c70341358412000c1024131874e060a095c025041241ec1d7812b026e45846b78eed0992175c1a5834d020a0fcc0fc84f5236e1942095c0250256170c2e68b8d171e02d481a8b87037a2cea095cb41004a06d41c38eed0f09049e8b08a0282131ecc22384830211043609591868217458408240d3875e049c3bb80f3225201bc0f3849a815f138c5a483a7221e2d1a053c225235601bc0088031214e420409840998d4e04ac0af409580461064009c16d04c6004c09f83af070e0f1a009c235027e0a2c2fa86ad00460a34147820b013208cc0698095026a004c05785ef02a2169c24b82ad11b623942bb88e68027034c00980a7046a0a2c09f85f50d5a008c140863d021623ec0864151846a0a2c14682330132008c05785ef0b4e27344e9857712ed034e00980a7046a0a2c1468233013217d435680230502055406980fb02a202bc2f781d10b4e06b44a789430aee23da0a8c13f051617d435680230bd218f4085810d06621a1a009c23505160a341198099041604fc2fa86ad00461abc34685ab13a6004c4c08495012a1de406481551fc6488c069820f073a065c1bb90d7015d04fe14585f50d5a008c14084cb099204fc1058099012a029c1318235064e0d0c101413f875e04fa030c061075a0ebc0c8815702a2000c06f4157832201841d780d502ae081a0c9c1550325081e1d483ad075e0e9c09081f303c60554914820901b2450c0d685a706da13e43c781dd0e0a0f0c7c1853e82af055c0ffc3a701bd055e2e981dc81ab01841d683af0362055c03083af092e02761d381d680c306c404e83a700c1027606a809d037f0e9c08cc1ef10cd03160df82a6813b113c04e83bb076a035406281a3036206441d388dd10c23e8c4368167018a07b407b80f9066e028c41589730c3a0e340d28269069a0594417409d81aa06c40c8809d03de03c204ec0f912e603dc0b180b70002052c0f6808f013a0a7c08940d5802a0eec1da8533074e113c06281a311ba218401080f701d620ac35c807501f225cc874800d02320cda062c0d5018902761dd8085013906460d8819103b712544d54191892a06441d7815782ae06de000813c83630ee41d583b7032b013c0a5419187760eb40a1417d82fa1e5a0bfc509102a18c48fc888a80cf0ebc033417d87e21f3417e87bc82cb154c0e6415f863601ba005c00b170504760a081c702d21c1c0ff40d5817200e2027c0b70003000c06a808f074e035c748800301ae013c05f8113000240b406040d5800603540fa80f081ab000c1d380d7009e02fc748902d02261be406040cf80360694059903f0ed900061b68000812745840798a02810307140fa817c80070e9c0408093221e002c07381c70006051c18a80f901d607bc0c481af03fe06a4100887d058a186c0b8877d2452107c0b440038102443c0e385a10192024c073800b0ae60e1c8b08ac5229e13b4279834b037605c41f183e9002e02cc8fc818908b2050424f81ff01e609140d4800303321d8a049d10f0102013c0b380930a2a07342b9800b038e2d9437c8189062a0dec0a3834b069a011c8b0835d1efe06ec20a841709aa02cc4618525117d024e040910f0016071c0b88389206a3c8c2d081a5069606ec1f18093028e023417e81af03e206a2049c1bb02ce452c07c922911a6154c0d7821510c61432040c1f703da07d48b08387221e48c456280e7035208540d78169037613842cf80931475013e01e8f59074e002a023c235007a073441a402780320084004c3210e1a)) (q (ReplayFast.packedGroup 6 0x5411a8263031a405c02783bb0c71013e02389cf000201cc93440478546000201cc34f084a0d3200fc6fb10d9005600083af003e00540fb924f070e2b141a5842300020ebc27381f522c202541098fd7249e0e1c01c8725069609441278f7f0586281a01cc067000100de332866106f9007e0008031024601aa00ac001075e085c092806e8027106c08381fd0eb9000e19f809a800300048b08014800300e400f80010026013c00a8839000605c400580cd01920e1c1ea840f0bf6071c0c48b65006d007e00f80150832000200fc099000200cc04e80150026013c2e5815f0026002c0598017003d00de1b68046803f000c0b9801300160054000804f0b8e00cc1d380df07ba1cec3fc8f15006e07ca001c0030027005436e8000800700540008a69009d0006000803902820e9c09e4001802a004c01c801f00b600040dd8189028e0ea41b9808f098623f40b88169093a4a5416d834b22d210e430c800b038e02cc0d6811d052e06740e68411082e22f2000c01f002a0194000837f0372000c0f9406580720054032800b1ff2025c451406580b6004c032801511fa0dcc1a5916907c60e9c06f81c303ae078c059849f07ba05d439c873b052e01343fc80cf01d1019602d801f002a066c099838711fa02cc097834b22d207cc1f189ef0271016e00f801500b6030c00a8001007a0dfc0c9405b803e005401c83150311007e0098039002a01fc03283ad012606ec87d83e907e60334775801511fa0eb41f18147015e023400580151b22138447e8169070e0eb48a6924b057a0e8400f859b0846016c0c08f7f01ce17dc16380f3035d02360e380cd002a0e1c0108017016604741d0844b24ea039c0d2808d008606bc3858745158a07c4270905d035102be1548014812700541c3806500fe004c049916902bd024e11a83e907e6005447e83ad07c600e456290fb012e002c0498099874e070a04bc015075a43ec56288fd07e625941c3924b057a44dc211842100b63e2c0c0879505061aa440881fe812707fc1d38017002a0eb410681d71dd602cc24f83a107ba05d4323873b06d60362032c07f06a2005401c8387158a023c000815500ca07bc0c0914f03ea08bc02d850b0846492c06a80b50006036c06c81e30402025a032c039011e02d401c808f000200540aa8ac5070e000c0e181d701d2125c04981e300ca036c0f8899112be09a419080992452037c89b86850ae902661a880150a16036427c89951312132474e4093802a000c07481c30072023c0008ac5070e0d440fb842f0862257c1be850b01b239c406f826909f219944cd4065802a155c03280d92452037a047c01501320532009c013002901fe8b380148073443c00ac01501ae040401c8033017a25cc0ca83b7002a035c21d8ed3033e051407a81b30ea20b1403f808f0b1e182203fc0390066005406b81f501e202fc7488112807301fc08980b70286005406b8039012603c40d584e5015e051408080f502c622440d940bf817a25cc0a280390356005406b8163016640b407a80c11f1a06cc0108470817b005408180d6815f005407d80d68127005406b80fb002a035c081814501ea04040bc407f802a3a4406b404f832a0004057910f01310006057800100fe03ac0ba804f01ee070c005809306fa02f40f1811f03de03a430e8269034a2b1426581dd21f605940308902817b00040fa81ed01d2495c06d407f815e0004027807f22c2070a03fc0af0016024c227807f020a02bc00081d7001602cc03f837d009e113c1c3834b017a07d46b7923101d218740db80df0d0a09a424b8665119e108c4cb40bd809e0e1c1a583e907c62b1430c80b3002e000410781e3011a03a48a784ed01b247e40f981cb017a09140db8411082e08bc06d84970402231a049c04f000203fc07c80f3038605d41ab8001002e075c027844f178a127c3448723036e1c3c39d80bf0126078a05fc3ab0166005c1ee80df0d22036478a81cb03e502be09080af221e052a057c3a70299024689b887a81030b64092831300dd002e00580c7012202045af4091818e21aa040c1f522c202041d780d303da031c0058b8116a22cec5ac8103098a03d407d815b01222e3c5a080af04d20c9405f40d3818e113c0d19161167607d45a8800b010207dc0488269075e0e14220861d21f60e1c0de80af07962e3c128866e818f034c0cb80d30346002c06385cb135d031e04080d300ce068a048c3291aa9020600580390102071409a81ed0222056c1049161022e07d415e81f70122084451a87430eae077c1d382c5030603d40da400b81a6031c09581a3039202bc11a81f902622e040058b6311fa0c8417341318262068c0fc81c9015e08d41d3837d064207545c38497037a2e3c34283410cca26b41c38f750e4a2b144d38b891372060429d892283ab35bc0d141c9839204c609882088393027c0d141678f4e1152095cb51074e2d3a063c0c701a703ec057910f0049031e069800b0306031c05781a302ce08d447e8b85064e04ac721907d12e2068c0058e4316fe07340c183af0792391c47e8227158a1c9489b8e8312422474292891882570e1c0d140d3874e068c8b081a304120ebc06380af02ce08d459d812b03e203941be861d020a2e34190826901a62e1c92781bd04522e3c1a0868d131d04ae06380af0346059c11a81fb01e6) (ReplayFast.packedGroup 6 0x1d148bb40478002000c56284ef229e0e240168137002a002c1d7834b1c8e0af483d83e3008e166c2a885cd0aa644dc8b090bf084608a402081f101e6000c408813f0b1a0194566849f034a314a032c0030b1a302c62282fd1805010600189f9007f202c43b8041106500b6000809f005900c60d69065228500b60008003007e0e2483d83af079617345628551229e00540b282bd09de002c1a58177008e42fc3bf80311956326c0168cd280630004001803f229e0ebc1c483cb0b9a2b1415e90bf0efe00540b2800b074e32b464e8cdb19aa00c466e403f870e000c00083af07960054562803f0002000c562834b0c3241ec1d783cb002a002c02d804702ee07e40f7818500ca0a545328a5714d6298c1818a5b05b206b40c8406580020ebc1e58ac50696186401180650742364c0008003075e0f2c83d84c90bad019600083af07962b1402d907b069618640fc817709da008c7e5810a80b70d2c000907b158a18641d783cb236e14ac22b83d71efe39bc02d80651ade1132032c00100062b1430c91b70a5603cc07081fb0fc206f42eb405b88f603742fb40478dc611744b2403f8302059200ac38b002900c60d28380805f15048a1402d834a1b0200ac0010052228c83d842300a9004e1f183670229003625b86ec80070004006809f00050036001910f002a049a001c001002a000c0fa81ed006200340098a7d03ee25cc0168247083600bc2e48eb10ea6041c03f813b074e0b1401f86f2805b07b451e4013800200340f68015046a040c0808973005a11b421586a30236011c03280130fdd011e00080150d4607b421582c50b923ac425281070cc600fe192808c805b00040818973020200342cd8015005a133c36b824708361a54039805b01520b1a016c001001a07b401f802d0b6e01cc12a8606805b00b40818973008e00ba016c10312e607b42de802d0e861d5c888403f8002040c4b9800d020207b42cd80150b923ac4083807f0cc602a42b887c71c421d5c01f921b0b7900fe3318325058e1f34162808c801b000400a80b900161ae441e8867007e040c08089731056003405985c520e24434436801d10c20db42ae403f8002219c0f6885f02b620f400a86b9102607dc4b9800d058a0eec2e48cb310a21df401b8da4806307d401f8031148d00fe00081f501f607b400a80b9001604ec07c80fb01ee00fc4b9405b802a1ac42e4869a809f264c458400383ea000c00a80fb01f225cc018813b0002000c07d80f912e600c40f680b9001603dc01fc3a70c2a101401f87ac806300040f680150172002c35c885f10ce00fc03d4003800207b400a8003006207d4056402d83da16f4016846c806307d4000804f000607b400a8031043e07dc4b989eb00e6016a032c00107be01cc2a540318002000c032823504c6005405c821b1d6200c4838405b82f6181c34a8e570a95013e000800300ca08d413180150172016c0e7821b1d6241c40fa8031844e013c018829d0a420c7412985911cce15242a7834c80b707b400a81f5015a0002001c26703ea000400181ed002a003402d842b07be1a8c039854b0fde106c08381fd0eba0fc41d381010809016e00081ed0106016c017c001005e087c05c800b02b60b140ef87590e46195c04780730f7a04044e7408f8b160404934402f8002005401740478002106c0fe80b90016011c1df861b074e1d0c4f3889702022022023c18d000100b600080b90016279c325818d043d003600081ed002a011c3f7810704c1000e00083b90426019411a8263021a04a40f6801504363ac483881f5005a041c007801d03ee25cc0018365067e0ac403f808f0d72217c41e8867001a20ac080809b10260f8c33284a310fe059a047c001002a019411a826303ea07dc4b981ed005a3ac4083807f0172002c04785bd0da610ac1d3861502021f3432b82690e4e1e04177408f80020ee41098065046a098c0868129043607d40fb8973002a07b40168eb1020e000c03f866306ca0ac419f831f011a0b1409d8001002a133c35189730172002c08088450dae02cc13481d90d02233a046c2ed0efa38843ab81df2436056c351407f91c616fc252869b02b63eea001c00100ca08d413181f503ee25cc01681ed002a02e4005800310a2238c2df84a50c82056c81389e6800700041dc821300ca08d4131810d02520a7410d81f503ee41c4007802d221a3ac400a800314063d7425584ad02ad000e00083e7077204040a88faf1cee12ac2c9847f1dd6183413983fb000601fa027c28720290056000801501e625cc02780eb03ea03d407788a90c3a1a14268825d011a1d4c4cb83a7000902364288867102620ac3328a4c810745bc000407f8ef61b2c03f86cf0d8e26ca03fc6cb136a1b544f240678d661ada027c0f5009d016e2db80730c0d013e02d85c9009d016e02d804f800203ac00a8469009d016e000801501d6019402d81ed046a098c05c9071044e086c758816f066a00747a5825303ee0afc0d082b3000225cc1138f4b0c7e0eec075800b01de110406e86ef07421a4c2b282791f560d9c033883d1056204c43380b304d2233c22988cc80cf0d3c270800b00ce1e6432585bd0de611b400b87030706020c51c406780160e9c3d68809080a18542ad80b314710196000822100e621a4445405b871a03cc02d9233049a21d202dc00101d6))) (q (q (ReplayFast.packedGroup 6 0x145400f85b300b6024441c900d07ca0f8c782834d06ce045403a813a81230a3c140828d004600f404688c080f320e40868025002e3dd446586310e26020c0ac92750a8e40341b3802107c61c846c6405d814202440128097023e026c03c805d107202fc80b80c8817f01e4012801f0b6613941d38155016a0c84155897281430094059805d00f203040488097023e026c73280830192411404c409b810a032482283a7013240b405a40919eea032404880bf008e009402d801f020625cc07a8321031e026c3b1810f20d5024603c805d0316011a00cc03f0d5e0054012801f003202cc06080bd0b4203a47ba814b0192020c080809880330054048801901423dd430040a1802a02442db80c1007e1abc012851518ca04ac0a54091803200fc3578015004a007c050801701ba02447ba814b11a22724012801f0642063c3b287f9010604842d840dd804a016c06e8f7511a10376012805b0142007c2d080dd06ce046c6c687110ed2042a08dc02500423dd41ba854681bb007c2d080a106960f8c06e87630217471c4e440dd8332007a050c025003e02f4048805b1eea0322048c2010b4208f43b187651ca61fe47a38e3e80330054012803f0122037400c86af0142046c021804b00420d9c08586068237005405085b7007e024406e86af004a1c2c729811b0296050c7d1812b8106181a08dce911479028600a8025007e024406e80190d5e007c0e0811b0e161d144f3905d0142234208dc0250086012c01083670b62042e1a6812b0216151404180a281bb009400f842b07be025c2d08201002e08f43b187651ca61fe47a28e3e8123009400f81a5074e10147488c18808f0e9c05a404586ea04aa01fc015026e009400f80dd02ca044c0fc8301007e031c0228141064e281201fc165003e00fc193811a807f04dc06e8025110a0e341a68047101600fc059855311761b140574047871a0d2c06e842308520244441825d0d8e223444e804682cb04dc06e8123020604a47ba8045803e031c44080451409032e0818a3c80db01ec014806c811f01b402b8271001500f601e80ca811b00f40474055807a0232005c0550015015e02b800a82c744fc005415f8722002a0aec38f0015056e1bc800a828f051c00540298052002a017c02f003d044e094811282ab06940534027834a009a03ec46700f903a60078154805b169c016400381d2000a0abca550169050e2f9801e8283120400f413f819a1f3a000c39b00010206040875080a7014c00f4005801e001209ec05b21dd048602d8e5e823f003c4dd405980b2007a071c0a901c5040643e801e81ff2afc00f40f79d1e007a02ac02900a9015e014805681df050400f40df836240f2064c00f112d030e007882a8183003c3e640bf801e1f1205ec00f0f7902d600787ac815f003c3d040ad801e1e6204dc00f0dad0266007858a812f003c1f8409387f2003a03cc00f11350176007879a80b706b400f4047871a06c41a5866d202e105c12b4041804a20f200fc01500b6005400f80fb015d007e00a805b07de005400f80b5001e02f4012834b06ce40b4049802101ea0d1c056401f802a007c00a80410186003c05e802518ca3a4404c404184c6005405f818a8063166c0a1886d0b3600ec051400f8202003a00fd02d0125003e007801f2056218200fc00f074e40ac294400f801e032408083a70181003e07f9035001e04044b9801f00ba03dc0208321020240241b380251f5e13840d680310e822374335919a801f03fc007402f90ce011c42f400f824a025c09280cd0202277407b90351f5e13b44b983f501de1d4480481850d7a0484017809b001e01e406f812682370e9c4004113827a04fa06fc3db020220e40b6804f0bf9016e06083a70191011e00c905d1c66369a020c83d020201da017c42d083a0aec04f8113023e1abc08b8311091203340a5402d835a00ba00acac5002a002c0168137008e037c1c3811b02ae016c1a5842301ba07e402040a780e6090a02dc04700b5019600c873900ca1cea000c0a70001020604080008007000c0bf4157837a0002015c02b00010556001817c8123000c0484109821200020a8c9f70001053642680008077000c01d414b80060faa0a3c00314f1051600182fa8287000c44f4085800602120a0c003147d04fe001815c827b000c52c4139a0de000209ac40d000104ce00191ec82633f3c000412f9fd60002095c9010001028e00180a2808b000c02241298006061a093c5d50001049628d80008247000c8d84121800623c208fc003061d0476001886e8237493c000411790060002089c0031db10396072800082234a2c000410da0a20002085cf9100010416872800081e32bfc00040e999ae0002073d1bd000103868d5800081bf000c79d40dd800644da06dce2f000103663f7800081af089c00040d58f660002069c7e10001033e0018e9c80db01b4000406980d20002038c071000103361dd80008193000c19b40c780061772061c003105103060018818817f000c40a40bd80061e5a05cc0030bb102de00185da816b000c39540af80061ca2056c0030cf902a61128000813f000c1a0409d80060cf204cc0030cf1025e00181fa8127000c28e408f80060742014c0290001023600181cc80df01bc000406b80d6000203fc3b5000101ee1d7800080e700643b1876500cb) (ReplayFast.packedGroup 6 0x552004c00703de004400080231012204c20284e5003e069c018814b016a002437980250166029a011c023002a007c190800b12e5008e00a801280430494003401380260014008803302960026075800701ae002409c80db01520b7c005813f1e59001600080eb028e007c007838d01f23dd41a5834d12e60f8c2708021016a1a7c202855b000a06940624021800e03ac00f800f074e06fc06186b90ac2069413480c480270054009401d874e030a00dc001004a02d440787410a52405c63288088027000450d4011802a0042004c00901c10046000801f0d5e001c0f781f101ca25cc34280f7016e0c8c0088033002600dc4da815303b62742009c0010d0a25cc0078813000a18743a9899c802300043578112801707c40034009802204c2000c00908c2002c00980010d5e130405b81030e4a033c028400b800e006c00980010d5e3dbc7dc892b227a07a400880688013006c00980010d5e00241f7865480131dc41b3801300021abc00a80b701ee007400f801b00160dd41c6810312e6002401188570b5a196c03184f9102e00b2004c001002603dc00f800b017a23442d8801700b6008400480fb1149008e00080130d5e02dc07b868d1169007600086af003a10f474381031061007600a801d003e004c00086af01ee02dc08189730646008c0158027013d00ae03389b70d6a26d2013c0ed12e6004c00086af016e03dc007811d0292036428985e50be20bcc49487a28047040c22d83a100fe03ec00080130d5e02dc04f80a51cf200e200ec62b0036004c000839f09b63a1c00e867501fa008c04a816b115a221c03e87be803b0e7c003856d1d0e0e7400980010d5e1c043408015003a182c05b8433014a053c04f401d800e15b41ce801b0026000435787010d02182c00a80b7014a027c08b809d029e0a1c1ad401b9d2210ec0d880071dfa0fbc750834f03de408a009c007002a033400086af01e215a4073812f02a210fc21e80130692031a000c01b002a0fbc00380fb1d220d3c37e801d0002052a00dc0150016007c1f78e910ee2001c1a78103205a0d9c4b9801b003a00c40f78c19005202640138096805302cc026401d800e054421d81ef00be15aa00dc00b020625cc748801f015e214432080b300b616cc0264019827a21b2009c0d50b2a1dbc069400b828e002a006c55300ad002e00380290126040c07080f503de003400f8041004a25cc23680ad099e09a400d861d00ea002c05880890e4e1d2c0b0864b02be0d3415280568017010400f8025114a1684005816302b6057c0e9817b0c9602e41b1400d81ea00a403d806d00d607940f081510156049a000c001025d001e00a8007001a04cc009812300ed00360098007002a3dd400c80cd003a03bc01580f901d603ec06d80d712e62774027816d0222003490580a2801b0034063402b802a004c0038019019a221c2de81f9010200ac14b8135029900ae0fc89731eea192c056817b074e1bcc3b8836702ba016c010801707de03d41a784cf030a060416288ff121e3cbc04380490e5d00760198889110e062c03b40199eea001c00a8019036200cc0418889110e16f4452864b02f60404014815d011e041200ccf750026005407f80b9000e007c0a586af0032007407c80fb12e61a143318323136a05240a9814505ae27444bf806f134a014c03082c50c29007600f80ad0b7a2294267853713910066357801f01e603ac2de88a50fe604a404f820112d644f41014013800e005400f87bf10be22cc061883d006603e407580fb026625cc35c881314e201d479790e90e6623743c080cd01b6044406b90ed13ba2144051800d850e00cc05d863f099a0b342c2869310b21132003c015003e009400387bf10be22cc0618017016600347ba8867034a0e347489017069a204c270855900ca0f7446e885110720212006c015004a001c06180b310be007c007886d00b6003446e85a702020134430837d01e600aa006c015004a001c436805b001a004c213804509c22184010836d005d004e00a8025000e003402a886d00b62b34061400d801a0094436805b018602cc00f88510076013410e400d819a0094436805b018602cc45987bf003e004c4b9804d0b3600c48578699107205644ee9275201a10940064013804a030c05988b30f7e040c07988130d72088c03a88571072056493a80132019001e00a8025003e00fc00c80a1000e030400e86010b66016c02680cb12e5007600a800711321b8401f80191cca0212003c015007e0064050805d003a001c41c8043071a3a44779834b03d639b2021c019007e0054050805d003a001c09180830085001e01280cd003e03bc0428c19009a25cc079800680870e9c0128405101214a4010812c800f007c01280ef183201344b98103000e009200ec015004a00fc00c805d0142033403c8085003a016c32d8043020603cc40482230e25010e00f897306420e9c77b880901ea1c4a00ec0ef004a007c0268973020603cc003c00706ce012c046870a800f03bc0128017003e0d2c1f1808d0e161ce43b18043047a007400381fd011601c438f81071c4238b40688157092e1a82026c0170642090c3b18765009a1fe4025804306ce001c1a583e30ed9023639683a702ad01e609b8025001e01e428a805b01220a6c1448299007a02345664091821a05640078137004a)) (q (ReplayFast.packedGroup 3 0x424089859b0b8230640148243012e03242728072801b00440058973000e004c0128005003e2144061800d021a07bc07186b910ce166c10c400d80260094061801711661efc002800701be2374041901700322182001c00d002e000c1d3801a800700440098025000a00cc007862d05360a24313888d000600f425b838d086d003600080468013000400980250166007405a400580220014010814a800b0044051800502be00341a640058012007400880a30b36007c0138007023200140f881a5107a00a44b94027874e002600880011002002404280590002008c1c68035016a007c7ba8005069a101437984e10166) (ReplayFast.packedGroup 1 0x2a004c0128005000e037c00680010106000a000c0010046007c0058973001a001401980070012004c01281ef025e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28934 : (runProg 6 (evenMask 217) (s28934,get4 s28934 0) p28934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h72 h98 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u78 := (R (R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72) u102 102)
  have u86 := (R (R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72) u102 102)
  have u14 := (R u78 Z671 78)
  have u22 := (R u86 Z1095 86)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4734 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1152,Z6006,Z1152,Z1152⟩,⟨Z2188,(R Z7212 u118 118),Z2188,Z2188⟩,⟨(R u57 Z2948 57),(R Z7843 u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z462,(R (R Z4855 u8 8) u72 72),Z462,Z462⟩,⟨(R u91 Z1378 91),(R Z6392 u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2421,Z7384,Z2421,Z2421⟩,(R Z3206 u118 118)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5341,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6664 u118 118),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2623,Z7542,Z2623,Z2623⟩,Z3323⟩,⟨⟨(R u86 Z922 86),Z5583,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u108 Z1852 108),(R Z6871 u118 118),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2832 u39 39) u53 53),(R Z7682 u118 118),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4772 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1188,Z6134,Z1188,Z1188⟩,⟨(R u108 Z2261 108),Z7259,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z531 27),(R (R Z4888 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),Z6472,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2450,Z7414,Z2450,Z2450⟩,Z3252⟩,⟨⟨Z760,Z5370,Z760,Z760⟩,⟨Z1620,Z6732,Z1620,Z1620⟩,⟨Z2653,Z7580,Z2653,Z2653⟩,Z3413⟩,⟨⟨Z989,Z5660,Z989,Z989⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z7074,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2863,(R Z7720 u118 118),Z2863,Z2863⟩,Z3708⟩⟩,⟨⟨⟨Z161,(R (R Z4797 u8 8) u72 72),Z161,Z161⟩,⟨(R Z1226 u8 8),Z6226,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2311 101),(R Z7290 u118 118),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u108 Z3098 108)⟩,⟨⟨(R u108 Z606 108),Z4948,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1429 91),(R Z6524 u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2472 108),Z7463,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3273⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5405,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1656,(R Z6776 u118 118),Z1656,Z1656⟩,⟨Z2672,(R Z7620 u118 118),Z2672,Z2672⟩,Z3475⟩,⟨⟨Z1032,Z5776,Z1032,Z1032⟩,⟨(R (R Z2036 u8 8) u39 39),Z7122,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2890,(R Z7784 u118 118),Z2890,Z2890⟩,Z3789⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4831 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6326,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u78 Z2371 78),(R Z7340 u118 118),(R u78 Z2371 78),(R u78 Z2371 78)⟩,Z3172⟩,⟨⟨(R u78 Z654 78),Z5245,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨Z1500,Z6608,Z1500,Z1500⟩,⟨Z2541,Z7495,Z2541,Z2541⟩,Z3301⟩,⟨⟨(R u65 Z868 65),Z5527,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R Z1814 u97 97),Z6831,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2698,(R Z7657 u118 118),Z2698,Z2698⟩,Z3545⟩,⟨⟨(R u86 Z1069 86),Z5863,(R u86 Z1069 86),(R u86 Z1069 86)⟩,⟨(R Z2112 u97 97),(R Z7160 u118 118),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2930 121),(R Z7812 u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4739 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1164,(R Z6018 u118 118),Z1164,Z1164⟩,⟨(R u108 Z2201 108),(R Z7224 u118 118),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2956 57),Z7848,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4861 u8 8) u72 72),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1382 91),Z6414,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2431,(R Z7389 u118 118),Z2431,Z2431⟩,(R Z3210 u118 118)⟩,⟨⟨Z725,Z5349,Z725,Z725⟩,⟨(R u27 Z1572 27),(R Z6680 u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2639,Z7552,Z2639,Z2639⟩,Z3351⟩,⟨⟨(R u27 Z941 27),Z5603,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1856 98),(R Z6878 u118 118),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2839,Z7697,Z2839,Z2839⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4780 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1194,Z6150,Z1194,Z1194⟩,⟨(R u108 Z2265 108),Z7267,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4892 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R Z6483 u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2460 u44 44),Z7426,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3260⟩,⟨⟨Z768,Z5376,Z768,Z768⟩,⟨Z1640,Z6737,Z1640,Z1640⟩,⟨Z2657,Z7587,Z2657,Z2657⟩,Z3433⟩,⟨⟨Z1003,Z5734,Z1003,Z1003⟩,⟨(R u101 Z1985 101),Z7084,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2867,Z7726,Z2867,Z2867⟩,Z3743⟩⟩,⟨⟨⟨Z165,(R (R Z4815 u8 8) u72 72),Z165,Z165⟩,⟨Z1232,Z6262,Z1232,Z1232⟩,⟨(R u101 Z2320 101),Z7301,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z611 108),Z4977,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1469,Z6570,Z1469,Z1469⟩,⟨(R u108 Z2478 108),Z7467,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3277⟩,⟨⟨(R u78 Z806 78),Z5411,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6790 u118 118),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2677,Z7625,Z2677,Z2677⟩,Z3493⟩,⟨⟨Z1036,Z5783,Z1036,Z1036⟩,⟨(R (R Z2059 u72 72) u102 102),Z7139,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2894,(R Z7791 u118 118),Z2894,Z2894⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4835 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1324,(R Z6339 u118 118),Z1324,Z1324⟩,⟨Z2388,(R Z7350 u118 118),Z2388,Z2388⟩,Z3177⟩,⟨⟨(R u78 Z698 78),Z5327,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1513,Z6616,Z1513,Z1513⟩,⟨(R u98 Z2570 98),(R Z7509 u118 118),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3309⟩,⟨⟨Z885,Z5537,Z885,Z885⟩,⟨Z1824,Z6838,Z1824,Z1824⟩,⟨(R u101 Z2742 101),Z7663,(R u101 Z2742 101),(R u101 Z2742 101)⟩,Z3550⟩,⟨⟨(R Z1094 u69 69),Z5871,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u108 (R u98 Z2145 98) 108),Z7165,(R u108 (R u98 Z2145 98) 108),(R u108 (R u98 Z2145 98) 108)⟩,⟨(R u121 Z2934 121),(R Z7816 u118 118),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4743 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1178,Z6102,Z1178,Z1178⟩,⟨(R u108 Z2250 108),(R Z7235 u118 118),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z484 u14 14),(R (R Z4866 u8 8) u72 72),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1387 91),(R Z6438 u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,(R Z7395 u118 118),Z2435,Z2435⟩,Z3234⟩,⟨⟨Z733,Z5356,Z733,Z733⟩,⟨(R u91 Z1586 91),(R Z6692 u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2645,Z7556,Z2645,Z2645⟩,Z3357⟩,⟨⟨(R u91 Z967 91),Z5613,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1860 98),Z7044,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2854,Z7704,Z2854,Z2854⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4787 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1198,Z6162,Z1198,Z1198⟩,⟨(R u108 Z2271 108),Z7271,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3073 u44 44)⟩,⟨⟨Z565,(R (R Z4898 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1421 91),Z6498,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2464,Z7438,Z2464,Z2464⟩,Z3265⟩,⟨⟨Z773,Z5380,Z773,Z773⟩,⟨Z1648,Z6744,Z1648,Z1648⟩,⟨Z2662,Z7606,Z2662,Z2662⟩,Z3446⟩,⟨⟨Z1016,Z5746,Z1016,Z1016⟩,⟨(R u101 Z1995 101),Z7099,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2871,(R Z7731 u118 118),Z2871,Z2871⟩,Z3754⟩⟩,⟨⟨⟨Z177,(R (R Z4821 u8 8) u72 72),Z177,Z177⟩,⟨(R u86 Z1242 86),Z6286,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u38 Z2343 38),(R Z7317 u118 118),(R u38 Z2343 38),(R u38 Z2343 38)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z5196,(R (R (R Z640 u5 5) u14 14) u45 45),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨Z1488,(R Z6589 u118 118),Z1488,Z1488⟩,⟨Z2485,Z7477,Z2485,Z2485⟩,Z3281⟩,⟨⟨(R u78 Z816 78),Z5415,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1765,(R Z6803 u118 118),Z1765,Z1765⟩,⟨Z2684,Z7632,Z2684,Z2684⟩,Z3512⟩,⟨⟨Z1040,Z5848,Z1040,Z1040⟩,⟨(R u57 Z2067 57),Z7146,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2904,Z7804,Z2904,Z2904⟩,Z3820⟩⟩,⟨⟨⟨(R Z352 u69 69),(R (R Z4845 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1331,Z6354,Z1331,Z1331⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z7367 u118 118),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3187⟩,⟨⟨(R u78 Z703 78),Z5333,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1536 78),Z6624,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u98 Z2583 98),(R Z7519 u118 118),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3313⟩,⟨⟨(R Z905 u22 22),Z5544,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1844 u34 34) u44 44),Z6857,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R (R Z2775 u22 22) u53 53),Z7673,(R (R Z2775 u22 22) u53 53),(R (R Z2775 u22 22) u53 53)⟩,Z3574⟩,⟨⟨(R u86 (R u70 Z1129 70) 86),Z5970,(R u86 (R u70 Z1129 70) 86),(R u86 (R u70 Z1129 70) 86)⟩,⟨(R u108 Z2155 108),Z7172,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2939 121),Z7835,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4749 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1183,Z6118,Z1183,Z1183⟩,⟨(R u108 Z2254 108),(R Z7245 u118 118),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u78 Z498 78),(R (R Z4882 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u91 Z1391 91),Z6458,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2443,Z7403,Z2443,Z2443⟩,Z3245⟩,⟨⟨Z755,Z5363,Z755,Z755⟩,⟨(R u91 Z1596 91),(R Z6704 u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2649,(R Z7564 u118 118),Z2649,Z2649⟩,Z3386⟩,⟨⟨(R u91 Z977 91),Z5643,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1864 108),Z7060,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2858,(R Z7709 u118 118),Z2858,Z2858⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4793 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1210,Z6204,Z1210,Z1210⟩,⟨(R u108 Z2275 108),Z7281,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3077 u44 44)⟩,⟨⟨Z596,(R (R Z4902 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1425 91),Z6512,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2468 108),Z7453,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3269⟩,⟨⟨Z783,Z5399,Z783,Z783⟩,⟨Z1652,Z6758,Z1652,Z1652⟩,⟨Z2666,Z7610,Z2666,Z2666⟩,Z3470⟩,⟨⟨Z1026,Z5750,Z1026,Z1026⟩,⟨(R u101 Z1999 101),Z7110,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2876,Z7772,Z2876,Z2876⟩,Z3760⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4826 u8 8) u72 72),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6306,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u78 Z2362 78),(R Z7329 u118 118),(R u78 Z2362 78),(R u78 Z2362 78)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u78 Z645 78),Z5206,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨Z1495,Z6594,Z1495,Z1495⟩,⟨(R u121 Z2523 121),(R Z7483 u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3288⟩,⟨⟨(R u1 Z833 1),Z5516,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6815 u118 118),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2691,(R Z7640 u118 118),Z2691,Z2691⟩,Z3521⟩,⟨⟨(R (R Z1063 u5 5) u22 22),Z5852,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R u121 Z2100 121),Z7150,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2908 u118 118),Z7808,(R Z2908 u118 118),(R Z2908 u118 118)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z4851 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z6372,Z1356,Z1356⟩,⟨Z2409,(R Z7374 u118 118),Z2409,Z2409⟩,Z3197⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z5337,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R u78 Z1542 78),Z6656,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2600,(R Z7536 u118 118),Z2600,Z2600⟩,Z3317⟩,⟨⟨(R Z909 u22 22),Z5569,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u98 Z1848 98),Z6861,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2827 u39 39) u53 53),Z7677,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩,Z3589⟩,⟨⟨(R u86 (R u70 Z1138 70) 86),Z5986,(R u86 (R u70 Z1138 70) 86),(R u86 (R u70 Z1138 70) 86)⟩,⟨(R u98 Z2161 98),Z7196,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2943 121),Z7839,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4735 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1156,Z6010,Z1156,Z1156⟩,⟨(R Z2193 u44 44),Z7214,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2949 57),Z7844,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z463,(R (R Z4856 u8 8) u72 72),Z463,Z463⟩,⟨(R u91 Z1379 91),Z6394,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2424,(R Z7385 u118 118),Z2424,Z2424⟩,Z3207⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z5345,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u27 Z1554 27),Z6666,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2626,(R Z7543 u118 118),Z2626,Z2626⟩,Z3325⟩,⟨⟨Z924,Z5584,Z924,Z924⟩,⟨(R u108 Z1853 108),Z6872,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2833,Z7683,Z2833,Z2833⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4773 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1189,Z6138,Z1189,Z1189⟩,⟨(R u108 Z2262 108),(R Z7262 u118 118),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z544 91),(R (R Z4889 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),Z6478,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2451,Z7415,Z2451,Z2451⟩,Z3257⟩,⟨⟨Z761,Z5371,Z761,Z761⟩,⟨Z1621,Z6734,Z1621,Z1621⟩,⟨Z2654,Z7582,Z2654,Z2654⟩,Z3415⟩,⟨⟨Z992,Z5662,Z992,Z992⟩,⟨(R u38 (R u37 Z1907 37) 38),Z7076,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2864,Z7721,Z2864,Z2864⟩,Z3716⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4798 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6238,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z2313 101),(R Z7291 u118 118),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3100⟩,⟨⟨Z608,Z4949,Z608,Z608⟩,⟨Z1446,Z6526,Z1446,Z1446⟩,⟨(R u108 Z2473 108),Z7464,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3274⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z5408,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1657,Z6784,Z1657,Z1657⟩,⟨Z2673,Z7621,Z2673,Z2673⟩,Z3488⟩,⟨⟨Z1033,Z5779,Z1033,Z1033⟩,⟨Z2043,(R Z7125 u118 118),Z2043,Z2043⟩,⟨Z2891,Z7785,Z2891,Z2891⟩,Z3799⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4832 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6328,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u78 Z2374 78),Z7341,(R u78 Z2374 78),(R u78 Z2374 78)⟩,Z3173⟩,⟨⟨Z656,Z5294,Z656,Z656⟩,⟨Z1501,Z6610,Z1501,Z1501⟩,⟨Z2548,Z7504,Z2548,Z2548⟩,Z3304⟩,⟨⟨(R u65 Z875 65),Z5529,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R Z1815 u97 97),Z6833,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2699,Z7658,Z2699,Z2699⟩,Z3546⟩,⟨⟨(R u86 Z1070 86),Z5865,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z2117,Z7161,Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z7813,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4740 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1167,(R Z6020 u118 118),Z1167,Z1167⟩,⟨(R u108 Z2203 108),Z7226,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2973 121),(R Z7849 u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4863 u8 8) u72 72),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1383 91),Z6418,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2432,Z7390,Z2432,Z2432⟩,Z3211⟩,⟨⟨Z726,Z5350,Z726,Z726⟩,⟨(R u91 Z1580 91),Z6682,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2641,Z7553,Z2641,Z2641⟩,Z3352⟩,⟨⟨(R u27 Z945 27),Z5605,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u98 Z1857 98),Z6879,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2840,Z7699,Z2840,Z2840⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4783 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1195,Z6154,Z1195,Z1195⟩,⟨(R u108 Z2266 108),Z7268,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4894 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),(R Z6484 u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2461 u44 44),Z7428,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3262⟩,⟨⟨Z770,Z5377,Z770,Z770⟩,⟨Z1641,Z6739,Z1641,Z1641⟩,⟨Z2658,Z7597,Z2658,Z2658⟩,Z3441⟩,⟨⟨Z1005,Z5735,Z1005,Z1005⟩,⟨(R u101 Z1986 101),Z7087,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2868,(R Z7727 u118 118),Z2868,Z2868⟩,Z3746⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4816 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1234,Z6264,Z1234,Z1234⟩,⟨(R u101 Z2322 101),(R Z7304 u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z612,Z4978,Z612,Z612⟩,⟨Z1470,Z6572,Z1470,Z1470⟩,⟨(R u108 Z2479 108),Z7474,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3278⟩,⟨⟨(R u78 Z807 78),Z5412,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z6795,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨Z2679,(R Z7627 u118 118),Z2679,Z2679⟩,Z3495⟩,⟨⟨Z1037,Z5788,Z1037,Z1037⟩,⟨(R (R Z2060 u72 72) u102 102),(R Z7142 u118 118),(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,⟨Z2895,(R Z7794 u118 118),Z2895,Z2895⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4836 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1327,(R Z6340 u118 118),Z1327,Z1327⟩,⟨Z2389,Z7352,Z2389,Z2389⟩,Z3178⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5328,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z6618 u118 118),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2571,Z7514,Z2571,Z2571⟩,Z3310⟩,⟨⟨Z897,Z5538,Z897,Z897⟩,⟨Z1825,Z6848,Z1825,Z1825⟩,⟨(R u101 Z2745 101),(R Z7664 u118 118),(R u101 Z2745 101),(R u101 Z2745 101)⟩,Z3564⟩,⟨⟨(R u86 Z1122 86),Z5872,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u108 Z2147 108),(R Z7167 u118 118),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2935 121),Z7817,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4744 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,Z6106,Z1180,Z1180⟩,⟨(R u108 Z2251 108),Z7236,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z485 u14 14),(R (R Z4876 u8 8) u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1388 91),(R Z6440 u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2437,(R Z7396 u118 118),Z2437,Z2437⟩,Z3239⟩,⟨⟨Z739,Z5359,Z739,Z739⟩,⟨(R u91 Z1590 91),Z6694,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2646,(R Z7558 u118 118),Z2646,Z2646⟩,Z3382⟩,⟨⟨(R u91 Z970 91),Z5623,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1861 108),Z7045,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2855,Z7706,Z2855,Z2855⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4788 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1199,Z6166,Z1199,Z1199⟩,⟨(R u108 Z2272 108),Z7278,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3074⟩,⟨⟨Z576,(R (R Z4899 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1422 91),Z6502,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2465,Z7440,Z2465,Z2465⟩,Z3266⟩,⟨⟨Z774,Z5386,Z774,Z774⟩,⟨Z1649,(R Z6745 u118 118),Z1649,Z1649⟩,⟨Z2663,Z7607,Z2663,Z2663⟩,Z3447⟩,⟨⟨Z1021,Z5747,Z1021,Z1021⟩,⟨(R u101 Z1996 101),Z7101,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2872,Z7732,Z2872,Z2872⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z4822 u8 8) u72 72),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R Z1252 u72 72),Z6288,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u38 Z2346 38),Z7319,(R u38 Z2346 38),(R u38 Z2346 38)⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z5197,(R (R (R Z642 u5 5) u14 14) u45 45),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨Z1489,(R Z6590 u118 118),Z1489,Z1489⟩,⟨(R (R Z2511 u33 33) u53 53),Z7478,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,Z3282⟩,⟨⟨(R u78 Z819 78),Z5417,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1773,Z6804,Z1773,Z1773⟩,⟨Z2686,Z7635,Z2686,Z2686⟩,Z3515⟩,⟨⟨Z1041,Z5849,Z1041,Z1041⟩,⟨(R (R Z2086 u33 33) u45 45),Z7147,(R (R Z2086 u33 33) u45 45),(R (R Z2086 u33 33) u45 45)⟩,⟨Z2905,(R Z7805 u118 118),Z2905,Z2905⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z4846 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z6358,Z1349,Z1349⟩,⟨(R (R Z2404 u39 39) u45 45),Z7371,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3188⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z5334,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u78 Z1538 78),Z6626,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u98 Z2587 98),Z7521,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3314⟩,⟨⟨(R Z906 u22 22),Z5550,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u98 Z1845 98),Z6858,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2806,Z7674,Z2806,Z2806⟩,Z3575⟩,⟨⟨(R u86 Z1132 86),Z5974,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u108 (R u98 Z2157 98) 108),Z7180,(R u108 (R u98 Z2157 98) 108),(R u108 (R u98 Z2157 98) 108)⟩,⟨(R u121 Z2940 121),Z7836,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4768 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,Z6122,Z1184,Z1184⟩,⟨(R u108 Z2256 108),Z7246,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z509 u66 66),(R (R Z4884 u8 8) u72 72),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1392 91),Z6462,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2444,Z7405,Z2444,Z2444⟩,Z3246⟩,⟨⟨Z757,Z5366,Z757,Z757⟩,⟨(R u91 Z1597 91),(R Z6706 u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2650,(R Z7565 u118 118),Z2650,Z2650⟩,Z3388⟩,⟨⟨(R u91 Z980 91),Z5645,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),Z7062,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2859,Z7710,Z2859,Z2859⟩,Z3696⟩⟩,⟨⟨⟨Z139,(R (R Z4794 u8 8) u72 72),Z139,Z139⟩,⟨(R (R Z1222 u8 8) u22 22),Z6210,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z2304 101),Z7282,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u108 Z598 108),(R (R Z4903 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1426 91),Z6514,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2469,Z7455,Z2469,Z2469⟩,Z3270⟩,⟨⟨Z784,Z5401,Z784,Z784⟩,⟨Z1653,(R Z6761 u118 118),Z1653,Z1653⟩,⟨Z2667,Z7611,Z2667,Z2667⟩,Z3471⟩,⟨⟨Z1027,Z5751,Z1027,Z1027⟩,⟨(R u101 Z2000 101),Z7112,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2877,(R Z7773 u118 118),Z2877,Z2877⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z4827 u8 8) u72 72),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6308,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u78 Z2365 78),Z7330,(R u78 Z2365 78),(R u78 Z2365 78)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u78 Z647 78),Z5231,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1496,Z6598,Z1496,Z1496⟩,⟨(R u121 Z2525 121),(R Z7486 u118 118),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3292⟩,⟨⟨(R u1 Z836 1),Z5518,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1799,Z6821,Z1799,Z1799⟩,⟨Z2692,Z7642,Z2692,Z2692⟩,Z3522⟩,⟨⟨(R (R (R Z1065 u5 5) u22 22) u53 53),Z5853,(R (R (R Z1065 u5 5) u22 22) u53 53),(R (R (R Z1065 u5 5) u22 22) u53 53)⟩,⟨(R u121 Z2102 121),Z7151,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2909 u118 118),(R Z7809 u118 118),(R Z2909 u118 118),(R Z2909 u118 118)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z4852 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1357,Z6378,Z1357,Z1357⟩,⟨Z2412,Z7375,Z2412,Z2412⟩,Z3200⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z5338,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6658,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2613,Z7538,Z2613,Z2613⟩,Z3319⟩,⟨⟨(R u86 Z910 86),Z5578,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u108 Z1849 108),Z6862,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2829 u39 39) u53 53),Z7678,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩,Z3593⟩,⟨⟨(R (R u86 Z1143 86) u118 118),Z5994,(R (R u86 Z1143 86) u118 118),(R (R u86 Z1143 86) u118 118)⟩,⟨(R u98 Z2163 98),(R Z7199 u118 118),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2944 121),(R Z7840 u118 118),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4737 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1158,Z6014,Z1158,Z1158⟩,⟨(R u108 Z2197 108),Z7219,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2950 57),(R Z7846 u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z469,(R (R Z4857 u8 8) u72 72),Z469,Z469⟩,⟨(R u91 Z1380 91),Z6398,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2429,Z7386,Z2429,Z2429⟩,(R Z3208 u118 118)⟩,⟨⟨(R u78 Z720 78),Z5347,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u27 Z1558 27),Z6668,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2630,Z7544,Z2630,Z2630⟩,Z3326⟩,⟨⟨(R u86 Z927 86),Z5596,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1854,Z6873,Z1854,Z1854⟩,⟨Z2834,(R Z7685 u118 118),Z2834,Z2834⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4776 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1190,Z6146,Z1190,Z1190⟩,⟨(R u108 Z2263 108),Z7264,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z546 91),(R (R Z4890 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1397 27),(R Z6481 u118 118),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2455,Z7417,Z2455,Z2455⟩,Z3258⟩,⟨⟨Z764,Z5372,Z764,Z764⟩,⟨Z1622,Z6735,Z1622,Z1622⟩,⟨Z2655,Z7584,Z2655,Z2655⟩,Z3417⟩,⟨⟨Z1001,Z5703,Z1001,Z1001⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z7079 u118 118),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2865,Z7722,Z2865,Z2865⟩,Z3724⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4813 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u86 Z1228 86),Z6246,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u101 Z2316 101),Z7292,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 Z609 108),Z4968,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1455,Z6530,Z1455,Z1455⟩,⟨Z2475,(R Z7465 u118 118),Z2475,Z2475⟩,Z3275⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z5409,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1658,Z6785,Z1658,Z1658⟩,⟨Z2674,Z7622,Z2674,Z2674⟩,Z3489⟩,⟨⟨Z1034,Z5780,Z1034,Z1034⟩,⟨Z2054,Z7127,Z2054,Z2054⟩,⟨Z2892,Z7786,Z2892,Z2892⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4833 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6336,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2376 u102 102),Z7345,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3174⟩,⟨⟨Z660,Z5303,Z660,Z660⟩,⟨Z1504,Z6612,Z1504,Z1504⟩,⟨Z2554,Z7506,Z2554,Z2554⟩,Z3305⟩,⟨⟨Z878,Z5530,Z878,Z878⟩,⟨(R Z1817 u97 97),Z6835,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u101 Z2738 101),Z7661,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3547⟩,⟨⟨(R u86 Z1072 86),Z5869,(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z2124,Z7162,Z2124,Z2124⟩,⟨(R u121 Z2932 121),Z7814,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4741 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1168,Z6022,Z1168,Z1168⟩,⟨(R u108 Z2205 108),Z7230,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2974 121),(R Z7850 u118 118),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4864 u8 8) u72 72),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1384 91),Z6420,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2433,(R Z7392 u118 118),Z2433,Z2433⟩,Z3219⟩,⟨⟨Z727,Z5352,Z727,Z727⟩,⟨(R u91 Z1584 91),Z6684,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2642,(R Z7554 u118 118),Z2642,Z2642⟩,Z3353⟩,⟨⟨(R u27 Z954 27),Z5606,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 (R u98 Z1858 98) 108),(R Z6881 u118 118),(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩,⟨Z2841,Z7701,Z2841,Z2841⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4785 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1196,(R Z6158 u118 118),Z1196,Z1196⟩,⟨(R u108 Z2267 108),(R Z7269 u118 118),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4895 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),Z6486,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2462 108),(R Z7431 u118 118),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3263⟩,⟨⟨Z771,Z5378,Z771,Z771⟩,⟨Z1642,Z6740,Z1642,Z1642⟩,⟨Z2660,(R Z7602 u118 118),Z2660,Z2660⟩,Z3443⟩,⟨⟨Z1008,Z5736,Z1008,Z1008⟩,⟨(R u101 Z1987 101),Z7089,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2869,Z7729,Z2869,Z2869⟩,Z3750⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4818 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 Z1238 86),Z6274,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2325,Z7312,Z2325,Z2325⟩,(R u121 Z3136 121)⟩,⟨⟨Z618,Z4982,Z618,Z618⟩,⟨Z1483,Z6578,Z1483,Z1483⟩,⟨(R u108 Z2480 108),Z7475,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3279⟩,⟨⟨Z810,Z5413,Z810,Z810⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z6798,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨Z2680,(R Z7630 u118 118),Z2680,Z2680⟩,Z3496⟩,⟨⟨Z1038,Z5843,Z1038,Z1038⟩,⟨(R (R Z2061 u72 72) u102 102),Z7143,(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,⟨Z2902,(R Z7795 u118 118),Z2902,Z2902⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4838 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1329,Z6342,Z1329,Z1329⟩,⟨Z2392,Z7362,Z2392,Z2392⟩,Z3180⟩,⟨⟨(R u78 Z701 78),Z5329,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1524 u14 14) u22 22),(R Z6620 u118 118),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R u98 Z2577 98),Z7516,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3311⟩,⟨⟨Z898,Z5539,Z898,Z898⟩,⟨Z1828,Z6850,Z1828,Z1828⟩,⟨(R u101 Z2746 101),Z7665,(R u101 Z2746 101),(R u101 Z2746 101)⟩,Z3568⟩,⟨⟨(R u86 (R u70 Z1124 70) 86),Z5958,(R u86 (R u70 Z1124 70) 86),(R u86 (R u70 Z1124 70) 86)⟩,⟨(R u98 Z2148 98),(R Z7170 u118 118),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2936 121),Z7833,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R Z4747 u8 8) u72 72),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1181,Z6110,Z1181,Z1181⟩,⟨(R u108 Z2252 108),Z7240,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u78 Z492 78),(R (R Z4879 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u91 Z1389 91),Z6442,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2438,Z7397,Z2438,Z2438⟩,Z3240⟩,⟨⟨Z742,Z5361,Z742,Z742⟩,⟨(R u91 Z1591 91),Z6698,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2647,Z7559,Z2647,Z2647⟩,Z3384⟩,⟨⟨(R u91 Z971 91),Z5633,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1862 108),Z7047,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2856,Z7707,Z2856,Z2856⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4789 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z6198,Z1201,Z1201⟩,⟨(R u108 Z2273 108),Z7279,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z577,(R (R Z4900 u8 8) u72 72),Z577,Z577⟩,⟨(R u91 Z1423 91),Z6504,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2466 108),(R Z7441 u118 118),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3267⟩,⟨⟨Z775,Z5393,Z775,Z775⟩,⟨Z1650,Z6746,Z1650,Z1650⟩,⟨Z2664,Z7608,Z2664,Z2664⟩,Z3449⟩,⟨⟨Z1022,Z5748,Z1022,Z1022⟩,⟨(R u101 Z1997 101),(R Z7104 u118 118),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2874,Z7770,Z2874,Z2874⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z4824 u8 8) u72 72),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1254,Z6294,Z1254,Z1254⟩,⟨(R (R Z2352 u14 14) u45 45),Z7324,(R (R Z2352 u14 14) u45 45),(R (R Z2352 u14 14) u45 45)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z5198,(R (R (R Z643 u5 5) u14 14) u45 45),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨Z1493,(R Z6591 u118 118),Z1493,Z1493⟩,⟨(R u121 Z2516 121),(R Z7480 u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3283⟩,⟨⟨(R Z828 u72 72),Z5509,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6810,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2688,Z7637,Z2688,Z2688⟩,Z3517⟩,⟨⟨Z1042,Z5850,Z1042,Z1042⟩,⟨(R u121 Z2093 121),Z7148,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2906 u118 118),Z7806,(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z4847 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1354,Z6366,Z1354,Z1354⟩,⟨(R (R Z2406 u39 39) u45 45),Z7372,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3194⟩,⟨⟨(R u78 (R u70 Z706 70) 78),Z5335,(R u78 (R u70 Z706 70) 78),(R u78 (R u70 Z706 70) 78)⟩,⟨(R u86 (R u78 Z1540 78) 86),Z6628,(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨(R Z2589 u118 118),Z7531,(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3315⟩,⟨⟨Z907,Z5567,Z907,Z907⟩,⟨(R u108 (R u98 Z1846 98) 108),Z6859,(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩,⟨Z2813,(R Z7675 u118 118),Z2813,Z2813⟩,Z3577⟩,⟨⟨(R u86 (R u70 Z1133 70) 86),Z5978,(R u86 (R u70 Z1133 70) 86),(R u86 (R u70 Z1133 70) 86)⟩,⟨(R u108 (R u98 Z2158 98) 108),(R Z7185 u118 118),(R u108 (R u98 Z2158 98) 108),(R u108 (R u98 Z2158 98) 108)⟩,⟨(R u121 Z2941 121),(R Z7837 u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4770 u8 8) u72 72),Z88,Z88⟩,⟨Z1186,Z6126,Z1186,Z1186⟩,⟨(R u108 Z2258 108),Z7247,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4885 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z6464,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2445,(R Z7408 u118 118),Z2445,Z2445⟩,Z3247⟩,⟨⟨Z758,Z5368,Z758,Z758⟩,⟨(R u91 Z1598 91),Z6710,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2651,Z7572,Z2651,Z2651⟩,Z3390⟩,⟨⟨(R u91 Z982 91),Z5648,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1896 101),(R Z7065 u118 118),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2860,Z7718,Z2860,Z2860⟩,Z3706⟩⟩,⟨⟨⟨Z141,(R (R Z4795 u8 8) u72 72),Z141,Z141⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z6222 u118 118),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z2307 101),(R Z7284 u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u108 Z3095 108)⟩,⟨⟨(R u108 Z600 108),Z4945,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1427 91),Z6518,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2470,(R Z7458 u118 118),Z2470,Z2470⟩,Z3271⟩,⟨⟨Z787,Z5403,Z787,Z787⟩,⟨Z1654,Z6771,Z1654,Z1654⟩,⟨Z2668,Z7618,Z2668,Z2668⟩,Z3472⟩,⟨⟨Z1028,Z5752,Z1028,Z1028⟩,⟨Z2011,(R Z7115 u118 118),Z2011,Z2011⟩,⟨Z2878,Z7774,Z2878,Z2878⟩,Z3763⟩⟩,⟨⟨⟨Z300,(R (R Z4828 u8 8) u72 72),Z300,Z300⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6318,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2367,Z7335,Z2367,Z2367⟩,Z3155⟩,⟨⟨(R u78 Z648 78),Z5235,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨Z1498,Z6605,Z1498,Z1498⟩,⟨(R u121 Z2529 121),(R Z7487 u118 118),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3295⟩,⟨⟨(R u1 Z840 1),Z5519,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1812 u97 97),Z6823,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2694,Z7652,Z2694,Z2694⟩,Z3524⟩,⟨⟨(R (R (R Z1066 u5 5) u22 22) u53 53),Z5854,(R (R (R Z1066 u5 5) u22 22) u53 53),(R (R (R Z1066 u5 5) u22 22) u53 53)⟩,⟨(R u121 Z2106 121),Z7158,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2911 u118 118),Z7810,(R Z2911 u118 118),(R Z2911 u118 118)⟩,Z3830⟩⟩,⟨⟨⟨Z455,(R (R Z4853 u8 8) u72 72),Z455,Z455⟩,⟨Z1358,(R Z6390 u118 118),Z1358,Z1358⟩,⟨Z2415,Z7376,Z2415,Z2415⟩,Z3203⟩,⟨⟨(R u78 Z713 78),Z5339,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u86 Z1544 86),Z6660,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2620,Z7540,Z2620,Z2620⟩,Z3320⟩,⟨⟨Z913,Z5579,Z913,Z913⟩,⟨Z1850,Z6869,Z1850,Z1850⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7679 u118 118),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩,Z3598⟩,⟨⟨Z1148,Z5998,Z1148,Z1148⟩,⟨Z2170,Z7207,Z2170,Z2170⟩,⟨(R u121 Z2945 121),(R Z7841 u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4738 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1163,Z6016,Z1163,Z1163⟩,⟨(R u108 Z2198 108),Z7221,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2953 57),(R Z7847 u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z475,(R (R Z4858 u8 8) u72 72),Z475,Z475⟩,⟨(R u91 Z1381 91),Z6402,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2430,Z7387,Z2430,Z2430⟩,(R Z3209 u118 118)⟩,⟨⟨Z724,Z5348,Z724,Z724⟩,⟨(R u27 Z1566 27),(R Z6678 u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2632,Z7545,Z2632,Z2632⟩,Z3341⟩,⟨⟨(R Z933 u66 66),Z5601,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u108 (R u98 Z1855 98) 108),(R Z6875 u118 118),(R u108 (R u98 Z1855 98) 108),(R u108 (R u98 Z1855 98) 108)⟩,⟨Z2837,(R Z7686 u118 118),Z2837,Z2837⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4777 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z6148,Z1193,Z1193⟩,⟨(R u108 Z2264 108),Z7266,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4891 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R Z6482 u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2458 u44 44),(R Z7420 u118 118),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3259⟩,⟨⟨Z765,Z5375,Z765,Z765⟩,⟨Z1626,Z6736,Z1626,Z1626⟩,⟨Z2656,(R Z7585 u118 118),Z2656,Z2656⟩,Z3418⟩,⟨⟨Z1002,Z5715,Z1002,Z1002⟩,⟨(R u38 (R u37 Z1913 37) 38),Z7082,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨Z2866,(R Z7724 u118 118),Z2866,Z2866⟩,Z3742⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4814 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u86 Z1231 86),Z6258,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u101 Z2317 101),Z7299,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z610 108),Z4972,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1456,Z6532,Z1456,Z1456⟩,⟨Z2476,Z7466,Z2476,Z2476⟩,Z3276⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z5410,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u98 Z1752 98),Z6787,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2675,(R Z7624 u118 118),Z2675,Z2675⟩,Z3491⟩,⟨⟨Z1035,Z5781,Z1035,Z1035⟩,⟨(R Z2058 u102 102),Z7137,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2893,(R Z7788 u118 118),Z2893,Z2893⟩,Z3810⟩⟩,⟨⟨⟨Z343,(R (R Z4834 u8 8) u72 72),Z343,Z343⟩,⟨Z1321,(R Z6338 u118 118),Z1321,Z1321⟩,⟨Z2382,Z7349,Z2382,Z2382⟩,Z3176⟩,⟨⟨(R Z670 u69 69),Z5309,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1507,Z6614,Z1507,Z1507⟩,⟨Z2559,Z7507,Z2559,Z2559⟩,Z3308⟩,⟨⟨Z883,Z5532,Z883,Z883⟩,⟨Z1818,(R Z6836 u118 118),Z1818,Z1818⟩,⟨(R u101 Z2740 101),Z7662,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3548⟩,⟨⟨Z1083,Z5870,Z1083,Z1083⟩,⟨(R (R Z2138 u34 34) u44 44),(R Z7164 u118 118),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u121 Z2933 121),(R Z7815 u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4742 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1177,Z6026,Z1177,Z1177⟩,⟨Z2222,Z7232,Z2222,Z2222⟩,⟨(R u121 Z2975 121),(R Z7852 u118 118),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z483,(R (R Z4865 u8 8) u72 72),Z483,Z483⟩,⟨(R u91 Z1385 91),Z6434,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2434,Z7393,Z2434,Z2434⟩,Z3225⟩,⟨⟨Z728,Z5354,Z728,Z728⟩,⟨(R u91 Z1585 91),(R Z6690 u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2644,Z7555,Z2644,Z2644⟩,Z3355⟩,⟨⟨(R u91 Z964 91),Z5607,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 (R u98 Z1859 98) 108),(R Z6882 u118 118),(R u108 (R u98 Z1859 98) 108),(R u108 (R u98 Z1859 98) 108)⟩,⟨Z2853,(R Z7702 u118 118),Z2853,Z2853⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4786 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1197,(R Z6160 u118 118),Z1197,Z1197⟩,⟨(R u108 Z2268 108),Z7270,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3052⟩,⟨⟨(R u91 Z558 91),(R (R Z4896 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),Z6488,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2463,Z7436,Z2463,Z2463⟩,Z3264⟩,⟨⟨Z772,Z5379,Z772,Z772⟩,⟨Z1647,Z6742,Z1647,Z1647⟩,⟨Z2661,Z7603,Z2661,Z2661⟩,Z3445⟩,⟨⟨Z1013,Z5737,Z1013,Z1013⟩,⟨(R u101 Z1988 101),(R Z7092 u118 118),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2870,(R Z7730 u118 118),Z2870,Z2870⟩,Z3752⟩⟩,⟨⟨⟨Z175,(R (R Z4819 u8 8) u72 72),Z175,Z175⟩,⟨(R u86 Z1240 86),(R Z6282 u118 118),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2329,Z7314,Z2329,Z2329⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4989,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1487,Z6586,Z1487,Z1487⟩,⟨Z2481,(R Z7476 u118 118),Z2481,Z2481⟩,Z3280⟩,⟨⟨(R u78 Z815 78),Z5414,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z6800,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨Z2683,(R Z7631 u118 118),Z2683,Z2683⟩,Z3510⟩,⟨⟨Z1039,Z5847,Z1039,Z1039⟩,⟨(R (R Z2063 u72 72) u102 102),Z7144,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨Z2903,Z7803,Z2903,Z2903⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4843 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1330,Z6350,Z1330,Z1330⟩,⟨Z2401,Z7364,Z2401,Z2401⟩,Z3181⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5330,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1526 u14 14) u22 22),Z6622,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u98 Z2581 98),Z7518,(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3312⟩,⟨⟨(R Z904 u22 22),Z5540,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1837,(R Z6853 u118 118),Z1837,Z1837⟩,⟨(R Z2748 u118 118),Z7666,(R Z2748 u118 118),(R Z2748 u118 118)⟩,Z3572⟩,⟨⟨(R u86 (R u70 Z1127 70) 86),Z5966,(R u86 (R u70 Z1127 70) 86),(R u86 (R u70 Z1127 70) 86)⟩,⟨(R u108 (R u98 Z2154 98) 108),(R Z7171 u118 118),(R u108 (R u98 Z2154 98) 108),(R u108 (R u98 Z2154 98) 108)⟩,⟨(R u121 Z2938 121),(R Z7834 u118 118),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4748 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1182,Z6114,Z1182,Z1182⟩,⟨(R u108 Z2253 108),Z7244,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z497 78),(R (R Z4881 u8 8) u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u91 Z1390 91),Z6450,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,Z7402,Z2439,Z2439⟩,Z3241⟩,⟨⟨Z752,Z5362,Z752,Z752⟩,⟨(R u91 Z1592 91),(R Z6702 u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2648,(R Z7561 u118 118),Z2648,Z2648⟩,Z3385⟩,⟨⟨(R u91 Z973 91),Z5636,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1863,(R Z7050 u118 118),Z1863,Z1863⟩,⟨Z2857,Z7708,Z2857,Z2857⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4792 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,Z6202,Z1206,Z1206⟩,⟨(R u108 Z2274 108),(R Z7280 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3076 u44 44)⟩,⟨⟨(R Z588 u44 44),(R (R Z4901 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1424 91),Z6510,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2467 108),Z7443,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3268⟩,⟨⟨Z777,Z5395,Z777,Z777⟩,⟨Z1651,Z6756,Z1651,Z1651⟩,⟨Z2665,(R Z7609 u118 118),Z2665,Z2665⟩,Z3469⟩,⟨⟨Z1025,Z5749,Z1025,Z1025⟩,⟨(R u101 Z1998 101),Z7109,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2875,Z7771,Z2875,Z2875⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z4825 u8 8) u72 72),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6304,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2356,Z7326,Z2356,Z2356⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z5204,(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨Z1494,(R Z6592 u118 118),Z1494,Z1494⟩,⟨(R u121 Z2519 121),Z7482,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3284⟩,⟨⟨Z830,Z5510,Z830,Z830⟩,⟨(R (R Z1788 u33 33) u39 39),Z6812,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2690,Z7639,Z2690,Z2690⟩,Z3519⟩,⟨⟨Z1053,Z5851,Z1053,Z1053⟩,⟨(R u121 Z2096 121),(R Z7149 u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2907 u118 118),Z7807,(R Z2907 u118 118),(R Z2907 u118 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z4849 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z6370,Z1355,Z1355⟩,⟨(R (R Z2408 u39 39) u45 45),Z7373,(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,Z3196⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5336,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u86 Z1541 86),Z6654,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2594,Z7533,Z2594,Z2594⟩,Z3316⟩,⟨⟨(R Z908 u22 22),Z5568,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u98 Z1847 98),(R Z6860 u118 118),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2824,Z7676,Z2824,Z2824⟩,Z3579⟩,⟨⟨(R u86 (R u70 Z1135 70) 86),Z5982,(R u86 (R u70 Z1135 70) 86),(R u86 (R u70 Z1135 70) 86)⟩,⟨(R u98 Z2160 98),Z7194,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2942 121),Z7838,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4771 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,Z6128,Z1187,Z1187⟩,⟨(R u108 Z2260 108),Z7257,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z528 27),(R (R Z4887 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1394,Z6470,Z1394,Z1394⟩,⟨Z2449,Z7412,Z2449,Z2449⟩,Z3251⟩,⟨⟨Z759,Z5369,Z759,Z759⟩,⟨Z1606,Z6731,Z1606,Z1606⟩,⟨Z2652,(R Z7575 u118 118),Z2652,Z2652⟩,Z3412⟩,⟨⟨Z985,Z5652,Z985,Z985⟩,⟨(R u101 Z1901 101),Z7073,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2861,Z7719,Z2861,Z2861⟩,Z3707⟩⟩,⟨⟨⟨Z149,(R (R Z4796 u8 8) u72 72),Z149,Z149⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z6224 u118 118),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z2310 101),(R Z7287 u118 118),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u108 Z604 108),Z4947,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1428 91),(R Z6522 u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2471,Z7462,Z2471,Z2471⟩,Z3272⟩,⟨⟨Z796,Z5404,Z796,Z796⟩,⟨Z1655,Z6773,Z1655,Z1655⟩,⟨Z2670,Z7619,Z2670,Z2670⟩,Z3473⟩,⟨⟨Z1029,Z5774,Z1029,Z1029⟩,⟨(R u38 Z2022 38),Z7120,(R u38 Z2022 38),(R u38 Z2022 38)⟩,⟨Z2879,Z7782,Z2879,Z2879⟩,Z3774⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4830 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6320,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u78 Z2368 78),Z7337,(R u78 Z2368 78),(R u78 Z2368 78)⟩,Z3158⟩,⟨⟨(R u78 Z650 78),Z5240,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨Z1499,Z6606,Z1499,Z1499⟩,⟨(R Z2537 u97 97),Z7493,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3299⟩,⟨⟨(R u65 Z866 65),Z5521,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1813 u97 97),(R Z6826 u118 118),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2697,Z7654,Z2697,Z2697⟩,Z3525⟩,⟨⟨(R (R (R Z1067 u5 5) u22 22) u53 53),Z5857,(R (R (R Z1067 u5 5) u22 22) u53 53),(R (R (R Z1067 u5 5) u22 22) u53 53)⟩,⟨(R u121 Z2109 121),Z7159,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2929 57),Z7811,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3835⟩⟩,⟨⟨⟨Z459,(R (R Z4854 u8 8) u72 72),Z459,Z459⟩,⟨(R u27 Z1377 27),(R Z6391 u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,Z7383,Z2418,Z2418⟩,(R Z3205 u118 118)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z5340,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u78 Z1545 78),(R Z6662 u118 118),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2621,Z7541,Z2621,Z2621⟩,Z3321⟩,⟨⟨(R u86 Z916 86),Z5582,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨Z1851,Z6870,Z1851,Z1851⟩,⟨(R Z2831 u39 39),Z7680,(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3602⟩,⟨⟨Z1151,Z6000,Z1151,Z1151⟩,⟨Z2181,Z7209,Z2181,Z2181⟩,⟨(R u57 Z2947 57),Z7842,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28934 ok28934)
