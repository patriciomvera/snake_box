import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s31417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309953) (lf 7248511008) (lf 57349)) (node (lf 57728185999397) (lf 9297996778346138517550) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 16576774176) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 891809487940616204) (lf 2056437) (lf 2056437))) (node (node (lf 900812294652502150) (lf 9372062965723380514840) (lf 8781695110963702595632) (lf 900812294652502150)) (node (lf 105015240155279) (lf 963880278936961096) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976533143) (lf 135805658841180) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926889492573) (lf 8781316789903305113614) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671546503) (lf 9150539909450900865052) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 1144050653250650224) (lf 1466535) (lf 1466535)) (node (lf 1144037465621446814) (lf 1044909887320227848) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3383707) (lf 1044913185855569934) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031887) (lf 7896161319033439420456) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021021) (lf 135805256138764) (lf 139100906021021) (lf 139100906021021)) (node (lf 57731139051561) (lf 738668406630367244) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293511) (lf 792718202718519322) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 7084306412609045069848) (lf 792723700545093668) (lf 1335443)) (node (lf 101716168319113) (lf 954862084565925940) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 98418102566960) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121131093) (lf 1153024867290284044) (lf 8121131093) (lf 8121131093))) (node (node (lf 95668115988614) (lf 9297915703657241051164) (lf 130849266434116) (lf 95668115988614)) (node (lf 3288703017) (lf 9371909876321398472788) (lf 3288703017) (lf 3288703017)) (node (lf 53332287332377) (lf 74771354189832) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457138711704186634616894) (lf 999877188910317582) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101165338640520) (lf 9298194926834138529820) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526453) (lf 806241099449761800) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 7305703361494888349704) (lf 15504023779) (lf 15504023779)) (node (lf 3408153) (lf 1152999578523238414) (lf 3408153) (lf 3408153))) (node (node (lf 6509830169) (lf 9298185926231953539112) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 78069889392654) (lf 1564735) (lf 1564735)) (node (lf 1117020816129425576) (lf 846758097832804364) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277149) (lf 90165859352608) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1105927) (lf 7379562404179991855128) (lf 846773492874969136) (lf 1105927)) (node (lf 102266259734690) (lf 9298276008120105762874) (lf 102266259734690) (lf 102266259734690)) (node (lf 745539) (lf 108863664209988) (lf 745539) (lf 745539)) (node (lf 9298276040562678857908) (lf 6174736396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161191059) (lf 783712104586002460) (lf 7248511064) (lf 14161191059)) (node (lf 105564995944616) (lf 9298276022413756923988) (lf 105564995944616) (lf 105564995944616)) (node (lf 6376087579) (lf 7305550239107557474312) (lf 6376087579) (lf 6376087579)) (node (lf 70927023808625) (lf 6936768483318561112078) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1286173) (lf 8412670147600688250910) (lf 1286173) (lf 1286173)) (node (lf 12819341499) (lf 74774777528328) (lf 12819341499) (lf 12819341499)) (node (lf 1099005867797004452) (lf 891787497708224520) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359023) (lf 738671707312914452) (lf 3359023) (lf 3359023))) (node (node (lf 88255274414894044227608580) (lf 8265006130714777223212) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 98416223518740) (lf 17114325151) (lf 17114325151)) (node (lf 13429788193594314408036) (lf 84668301131788) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342701) (lf 1153018270220419104) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1122313) (lf 9298113859841822457880) (lf 891809490490933296) (lf 1122313)) (node (lf 11068316686594672459788) (lf 9150593972437638709312) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 117661972979858) (lf 135802974339142) (lf 117661972979858) (lf 117661972979858)) (node (lf 136905641238713) (lf 1071984262045827084) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 99516071190661) (lf 8265006121918684200988) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 9298276029010826690656) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825498701911) (lf 6051225685288554807304) (lf 69825498701911) (lf 69825498701911)) (node (lf 116061638510497148122693696) (lf 891790796243107854) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 33537050976269) (lf 9297942731852075089960) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 103366105989132) (lf 35738221977645) (lf 35738221977645)) (node (lf 1908841) (lf 1044909887320686600) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 999880488385232916) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 9371900847131911159852) (lf 1368103) (lf 1368103)) (node (lf 141300197695665) (lf 135802302988320) (lf 141300197695665) (lf 141300197695665)) (node (lf 17047609518) (lf 7248019468) (lf 17047609518) (lf 17047609518)) (node (lf 3424633) (lf 130849266237472) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548869) (lf 1026937269984591883) (lf 122053039210528) (lf 548869)) (node (lf 89464347826477860678582308) (lf 9150539919346505515054) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 98531217785703672605851654) (lf 135805658841120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 1044931877552914444) (lf 2056439) (lf 2056439))) (node (node (lf 221195) (lf 8264852999531353325596) (lf 103361341521980) (lf 221195)) (node (lf 16040452263) (lf 9150611991234194735176) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553853078) (lf 135805256171624) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419772) (lf 6493947546356924235790) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 9371909845535072895004) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 16576774195) (lf 2023615) (lf 2023615)) (node (lf 70925010329693) (lf 6493992579054663139336) (lf 70925010329693) (lf 70925010329693)) (node (lf 3195149) (lf 999877188910809102) (lf 3195149) (lf 3195149))) (node (node (lf 122608365592719) (lf 954855487496159272) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557073053) (lf 135805658841100) (lf 106115557073053) (lf 106115557073053)) (node (lf 66527500509225) (lf 891790796242665484) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244363) (lf 846761398515499034) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 8412471985918548705304) (lf 8781442902787499622436) (lf 1409359877)) (node (lf 128105521225897) (lf 9298059835337991585850) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259986953) (lf 999897535378866224) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564565) (lf 122052099473420) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214715401) (lf 7084324429206577840156) (lf 127550597431364) (lf 2214715401)) (node (lf 4362477609) (lf 9150593983432754987092) (lf 4362477609) (lf 4362477609)) (node (lf 53332287234073) (lf 999873890375270408) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358756543) (lf 1152999578522615822) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85232590831888008332066826) (lf 9298275991627431346204) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 135798813392904) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 8560081958509419560968) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 738671705165398036) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 9298194933431208296488) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 98415820865550) (lf 8523341883) (lf 8523341883)) (node (lf 1117020815994978472) (lf 81370034634764) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211615) (lf 90167201529888) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4764917767) (lf 8412580072309605793816) (lf 9445579739234849751088) (lf 4764917767)) (node (lf 12483674274) (lf 8412616123096857378880) (lf 12483674274) (lf 12483674274)) (node (lf 6375989319) (lf 12013240388) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 130849266401292) (lf 974935) (lf 974935))) (node (node (lf 29139004497941) (lf 7084360458003596869660) (lf 127550597431388) (lf 29139004497941)) (node (lf 1482931) (lf 9150593984532266614870) (lf 1482931) (lf 1482931)) (node (lf 51133398294557) (lf 8559928836122088685576) (lf 51133398294557) (lf 51133398294557)) (node (lf 70927023743041) (lf 792711605917188110) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 51129505521691) (lf 9298194927933650157598) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325083) (lf 78073311641612) (lf 12819325083) (lf 12819325083)) (node (lf 61029942616135) (lf 1044909887320522760) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375413) (lf 792714904183635988) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 9298023798844391161900) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 135799619026964) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788193594314358828) (lf 84669643309068) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260783) (lf 103360267517984) (lf 3260783) (lf 3260783)))) (node (node (node (lf 79791760605869319544422404) (lf 9150548914451132366872) (lf 96764271722544) (lf 79791760605869319544422404)) (node (lf 103915728511141) (lf 1135012667536048192) (lf 103915728511141) (lf 103915728511141)) (node (lf 64327672078421) (lf 12013240408) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284664) (lf 1153052355081388044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7822122132367603810436) (lf 7822320292945868685340) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 9150621013826612281444) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 69825364418591) (lf 693629115311538184) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358969569) (lf 1044913185855406094) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 103914386186389) (lf 8486340035802906968104) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 108863664209932) (lf 68723839311901) (lf 68723839311901)) (node (lf 57731273498665) (lf 1044909887320719368) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473729) (lf 84666959003674) (lf 3473729) (lf 3473729))) (node (node (lf 11342766243) (lf 8486529189186280128556) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231151792) (lf 135802974158880) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 70926084202605) (lf 846766893925957644) (lf 70926084202605) (lf 70926084202605)) (node (lf 3219847) (lf 999907975236206624) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 1144037459110920259) (lf 1071984262045827104) (lf 286731)) (node (lf 92919941079177) (lf 9298194936729743179822) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023044231) (lf 98417297096740) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056419) (lf 103358656905228) (lf 2056419) (lf 2056419))) (node (node (lf 1171471) (lf 6420223628153316507676) (lf 108858899480644) (lf 1171471)) (node (lf 131403384938639) (lf 1117002666804641864) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106603545) (lf 140754065293420) (lf 48934106603545) (lf 48934106603545)) (node (lf 140754468946164) (lf 693632415188598798) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 48930482233353) (lf 9371954881531346681884) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653869361316282518) (lf 135798812934152) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329633) (lf 738665111585325064) (lf 70925010329633) (lf 70925010329633)) (node (lf 3326221) (lf 1152999578523107342) (lf 3326221) (lf 3326221))) (node (node (lf 18144022470681) (lf 8265105207707556298792) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971885) (lf 666610818162524174) (lf 139100905971885) (lf 139100905971885)) (node (lf 108807751488355205353373736) (lf 1044913185854963724) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162451) (lf 84669643653146) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483134469) (lf 7895981166252251250712) (lf 90166128050212) (lf 2483134469)) (node (lf 8560118009301034123428) (lf 9150539925943575281722) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57730333745161) (lf 98418102730800) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712114389) (lf 140746078846988) (lf 16712114389) (lf 16712114389))) (node (node (lf 3288440841) (lf 8412490002516081475612) (lf 1044943972181147718) (lf 3288440841)) (node (lf 91882494649641645491191848) (lf 9150611997831264501844) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 103971162662587912732344344) (lf 1152996279987568648) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445881521099733975230) (lf 7305649321597894688782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421711769747) (lf 756691606333358110) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622825) (lf 135798813556744) (lf 16711622825) (lf 16711622825)) (node (lf 57731139018789) (lf 846751501300236296) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326241) (lf 891794094777696276) (lf 3326241) (lf 3326241))) (node (node (lf 1859747) (lf 9372080988917983051816) (lf 1859747) (lf 1859747)) (node (lf 12953575599) (lf 98415821029390) (lf 12953575599) (lf 12953575599)) (node (lf 62129722712165) (lf 1071938082556772364) (lf 62129722712165) (lf 62129722712165)) (node (lf 3178857) (lf 96761587040288) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208302727) (lf 900803495874592792) (lf 999895880608284720) (lf 11208302727)) (node (lf 59926672416805) (lf 8265096213702441074752) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 127555362160708) (lf 6375989263) (lf 6375989263)) (node (lf 2023639) (lf 7248510988) (lf 2023639) (lf 2023639))) (node (node (lf 83418980840616371656237060) (lf 7379535384781250838556) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 1144031961552912470) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 666607513789169672) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889590849) (lf 8781442890692871716878) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 51129237069837) (lf 7822194198753371848744) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 135800021008396) (lf 35738222026805) (lf 35738222026805)) (node (lf 131407277777095) (lf 891787498916200456) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 846758099980615700) (lf 3424567) (lf 3424567))) (node (node (lf 125906229502117) (lf 900814490990870572) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288176160) (lf 135800021680154) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 69826572574767) (lf 96760244731916) (lf 69826572574767) (lf 69826572574767)) (node (lf 3482023) (lf 1071960072789655584) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92919001325701) (lf 9150593950447406153752) (lf 1044931877553274928) (lf 92919001325701)) (node (lf 11142112670088899641358) (lf 9372081002112122585152) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16376307922) (lf 12013371480) (lf 16376307922) (lf 16376307922)) (node (lf 8389615707) (lf 6936642382528994508814) (lf 8389615707) (lf 8389615707))) (node (node (lf 7822230220957885309060) (lf 900805694897848348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516153) (lf 1135032458745348196) (lf 516153) (lf 516153)) (node (lf 105785658228184424395685918) (lf 738665108095631368) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1157564759124410592) (lf 891790797451083790) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 12617752724) (lf 7822284270745919422504) (lf 12617752724) (lf 12617752724)) (node (lf 95509714830349899919622172) (lf 7986675724) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66527500755017) (lf 999873891315466248) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227973) (lf 1044919782924877850) (lf 3227973) (lf 3227973))) (node (node (lf 11745419427) (lf 9150620983040286703660) (lf 11745419427) (lf 11745419427)) (node (lf 581699) (lf 7986708512) (lf 581699) (lf 581699)) (node (lf 70926084186217) (lf 90166127788044) (lf 70926084186217) (lf 70926084186217)) (node (lf 3441021) (lf 1153030364848504864) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 7822122132363240767512) (lf 1153052355081388064) (lf 1204357)) (node (lf 128104447402121) (lf 9297996781644673400884) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575462789254) (lf 98418102403120) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859763) (lf 999902477677985804) (lf 1859763) (lf 1859763))) (node (node (lf 95668115988614) (lf 8412471988117571960860) (lf 7248478276) (lf 95668115988614)) (node (lf 3288719405) (lf 8265105231896812109908) (lf 3288719405) (lf 3288719405)) (node (lf 48934106505241) (lf 74768938270728) (lf 48934106505241) (lf 48934106505241)) (node (lf 140754468896956) (lf 78069889237006) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 828746454143238280) (lf 9298185919634883772444) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543145) (lf 135798813097992) (lf 4362543145) (lf 4362543145)) (node (lf 70925010280481) (lf 738665112927502344) (lf 70925010280481) (lf 70925010280481)) (node (lf 3227925) (lf 9445732842930482954254) (lf 3227925) (lf 3227925))) (node (node (lf 2214830105) (lf 9298167911833444024360) (lf 2214830105) (lf 2214830105)) (node (lf 9298023808194401697948) (lf 135799215751182) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136904835899593) (lf 693635708220506124) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277145) (lf 792723697592205344) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 9371720692151699734552) (lf 90167201988644) (lf 4630814725)) (node (lf 8560118009301034107016) (lf 9150611983537613340730) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15638012041) (lf 1153018270220443696) (lf 15638012041) (lf 15638012041)) (node (lf 16980549813) (lf 1044943972181000204) (lf 16980549813) (lf 16980549813))) (node (node (lf 1204243) (lf 9297933718055750565916) (lf 999907976175927366) (lf 1204243)) (node (lf 864788446912544936) (lf 9298194957620464107604) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376104027) (lf 6051171642093026263048) (lf 6376104027) (lf 6376104027)) (node (lf 70927023841401) (lf 8560027918612425900046) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 86871888846994) (lf 7822320294045380313118) (lf 86871888846994) (lf 86871888846994)) (node (lf 11584834534455804051482) (lf 1044933528968298504) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 134705812644005) (lf 8191201120230085984264) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326245) (lf 1044916484389994516) (lf 3326245) (lf 3326245))) (node (node (lf 55528894341157) (lf 9371756731943835041836) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 135799618404372) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930661) (lf 792718200033984524) (lf 68727060930661) (lf 68727060930661)) (node (lf 3195245) (lf 999895880608120864) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13355835527) (lf 8412670144302153367576) (lf 1153018270220582960) (lf 13355835527)) (node (lf 33538124849165) (lf 9150539929242110165056) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107619411) (lf 135805658841156) (lf 6107619411) (lf 6107619411)) (node (lf 113643749955258445950943320) (lf 122053039210508) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 117108525670547) (lf 9150422815860589019164) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 9298185957018279116896) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492372788973043740) (lf 666607517547266056) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926621089889) (lf 8191201123528620867598) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 51129505521685) (lf 6862972514117985091624) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860085) (lf 16576151564) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266394278) (lf 891787500258377736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 891794097328144404) (lf 3440955) (lf 3440955))) (node (node (lf 8412490009117514285188) (lf 8486457131592242069548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744817) (lf 98418102239264) (lf 141300197744817) (lf 141300197744817)) (node (lf 110621361578709332567638062) (lf 5905842188) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3539315) (lf 6174572576) (lf 3539315) (lf 3539315)))) (node (node (node (lf 756688309476966532) (lf 1026904285441196056) (lf 8560289146082511536176) (lf 756688309476966532)) (node (lf 11879702671) (lf 954873079682203720) (lf 11879702671) (lf 11879702671)) (node (lf 52232775721031) (lf 135804584968284) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980598971) (lf 666610816350584846) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 7896161312436369653788) (lf 10268893319) (lf 10268893319)) (node (lf 1515687) (lf 1135033558256975974) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 891787497707929608) (lf 140202699579551) (lf 140202699579551)) (node (lf 1157564758855778496) (lf 891790798793261070) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 52229017165839) (lf 8412616109902717845544) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472891) (lf 7986708492) (lf 139101174472891) (lf 139101174472891)) (node (lf 62129454227529) (lf 1071931485487726600) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 6493992588950267789338) (lf 3162439) (lf 3162439))) (node (node (lf 15503515783) (lf 1144008871808729132) (lf 15503515783) (lf 15503515783)) (node (lf 11953868501719538221060) (lf 127555362160672) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13577380161132323209264) (lf 1071946878649925644) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3408255) (lf 7248478240) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90117) (lf 900803493189845003) (lf 130849266434080) (lf 90117)) (node (lf 57727112224777) (lf 8412616113201252728878) (lf 57727112224777) (lf 57727112224777)) (node (lf 56630687899719) (lf 130849266098208) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007267) (lf 96762929217548) (lf 2007267) (lf 2007267))) (node (node (lf 900812294652502148) (lf 9372080980121890029592) (lf 9445777897618454413360) (lf 900812294652502148)) (node (lf 131404458762415) (lf 9298122893429356281928) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108007568553951430) (lf 1044957171353976926) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926889492541) (lf 9445399576558056931342) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429708439) (lf 9298113862040845713436) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 1144052852273938544) (lf 1466519) (lf 1466519)) (node (lf 139652943757470) (lf 74774038708232) (lf 139652943757470) (lf 139652943757470)) (node (lf 3211529) (lf 78072574050318) (lf 3211529) (lf 3211529))) (node (node (lf 122606218076303) (lf 8265096200508301541416) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138605) (lf 12013371404) (lf 106115557138605) (lf 106115557138605)) (node (lf 66528037642313) (lf 792711602964119564) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 792718202986954778) (lf 3342663) (lf 3342663)))) (node (node (node (lf 89070240841860) (lf 7822176175558769311768) (lf 8191147092427720228900) (lf 89070240841860)) (node (lf 128105521160357) (lf 7822284280641524072506) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 135801497911344) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121131061) (lf 108856349327372) (lf 8121131061) (lf 8121131061))) (node (node (lf 1006739465) (lf 9371702679952213475356) (lf 1044957166320730180) (lf 1006739465)) (node (lf 62125695672361) (lf 8412724220483030745172) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426865737) (lf 891787497707765768) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358985967) (lf 1044913185855111182) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 101165338624136) (lf 1116978477548830748) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416622761) (lf 792708309194244104) (lf 12416622761) (lf 12416622761)) (node (lf 15369789603) (lf 792708307113869320) (lf 15369789603) (lf 15369789603)) (node (lf 3162395) (lf 693635708623208468) (lf 3162395) (lf 3162395))) (node (node (lf 6510092321) (lf 9371972902526925963304) (lf 6510092321) (lf 6510092321)) (node (lf 4362592315) (lf 98415820701710) (lf 4362592315) (lf 4362592315)) (node (lf 1049465172316979368) (lf 81368424022028) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293533) (lf 90166127788064) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1006706695) (lf 7822284261949826400280) (lf 846773493143404592) (lf 1006706695)) (node (lf 11678351522) (lf 9372080998813587701818) (lf 11678351522) (lf 11678351522)) (node (lf 876611) (lf 135802974158916) (lf 876611) (lf 876611)) (node (lf 2023543) (lf 122052099637260) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 9150368772665060474908) (lf 130849266434136) (lf 14161240211)) (node (lf 434227) (lf 9372062998708729348180) (lf 434227) (lf 434227)) (node (lf 53332555817045) (lf 639585919782993928) (lf 53332555817045) (lf 53332555817045)) (node (lf 70927023808609) (lf 792711604306575374) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 18143888236565) (lf 954849989938020382) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107355) (lf 135798813720584) (lf 12685107355) (lf 12685107355)) (node (lf 134155788370084) (lf 74772696825864) (lf 134155788370084) (lf 134155788370084)) (node (lf 3408175) (lf 6936768486617095995412) (lf 3408175) (lf 3408175))) (node (node (lf 99517145063587) (lf 8412580083304722071596) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 98416223551508) (lf 1581121) (lf 1581121)) (node (lf 13429734148749317144620) (lf 84668569567244) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162479) (lf 103358656905248) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2751668233) (lf 9371900836136794882072) (lf 9445624775231123537968) (lf 2751668233)) (node (lf 11879686309) (lf 9298167925027583557696) (lf 11879686309) (lf 11879686309)) (node (lf 1744981) (lf 108863664521286) (lf 1744981) (lf 1744981)) (node (lf 141303956185273) (lf 1153049056546455564) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108257235077) (lf 864776897878818844) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460773) (lf 9372063005305799114848) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332690001951) (lf 6493947543058389352456) (lf 53332690001951) (lf 53332690001951)) (node (lf 116061638501487749844697152) (lf 78071231709198) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 51129237020685) (lf 9371729708147047514152) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 135802302988300) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129454243941) (lf 74774039166984) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 738675003700281370) (lf 3375425) (lf 3375425))) (node (node (lf 3154452519) (lf 9150548925446248644652) (lf 3154452519) (lf 3154452519)) (node (lf 869299194305118384) (lf 12013043744) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139654017630382) (lf 130849265942540) (lf 139654017630382) (lf 139654017630382)) (node (lf 3449251) (lf 140746078847008) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 90119) (lf 116555749425163) (lf 1071978764487606304) (lf 90119)) (node (lf 89464347826477860678582280) (lf 9298113871936450363438) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 98531217821732469624815622) (lf 140754065293344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023651) (lf 96764271394828) (lf 2023651) (lf 2023651))) (node (node (lf 3020005381) (lf 8412426952121298173980) (lf 8781695117560772362300) (lf 3020005381)) (node (lf 12819226767) (lf 9298185943824139583560) (lf 12819226767) (lf 12819226767)) (node (lf 9076798001593970114710) (lf 130853897093228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 693632412504244238) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143619751945) (lf 1008892085954936860) (lf 18143619751945) (lf 18143619751945)) (node (lf 1368215) (lf 74770213339144) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 6936714436824497684488) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244301) (lf 1044913185855602702) (lf 3244301) (lf 3244301))) (node (node (lf 855771350710796430) (lf 9150539916047970631720) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139101174472877) (lf 140749501890572) (lf 139101174472877) (lf 139101174472877)) (node (lf 108807751488355205487820872) (lf 78071231266828) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260747) (lf 8560136011600552755226) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 8486258962213521129496) (lf 9445525689442251440164) (lf 2483101701)) (node (lf 128104984289417) (lf 7896161328929044070458) (lf 128104984289417) (lf 128104984289417)) (node (lf 57730333745221) (lf 1112511165563125808) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564533) (lf 127550328700940) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288457225) (lf 7379472334386467536924) (lf 140746079174724) (lf 3288457225)) (node (lf 62126769446953) (lf 9298167936022699835476) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769369) (lf 1044909887320064008) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204578824415) (lf 6493992582353198022670) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 85232590957989897477251082) (lf 9372062967922403770396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 891811141637423112) (lf 12953526425) (lf 12953526425)) (node (lf 59930162520133) (lf 792708308456046600) (lf 59930162520133) (lf 59930162520133)) (node (lf 3293467) (lf 792714901499150356) (lf 3293467) (lf 3293467))) (node (node (lf 1351843) (lf 9371981909726180720680) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 135799216209934) (lf 8523341871) (lf 8523341871)) (node (lf 7449976939) (lf 999880487445102604) (lf 7449976939) (lf 7449976939)) (node (lf 3244383) (lf 1071946878649925664) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4765048839) (lf 7822320290746845429784) (lf 891809487940780080) (lf 4765048839)) (node (lf 1417261) (lf 9298059838636526469184) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 16576643140) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 140746079010828) (lf 2040055) (lf 2040055))) (node (node (lf 83418980732527781374738436) (lf 7822230220953321111580) (lf 140746079174748) (lf 83418980732527781374738436)) (node (lf 1532083) (lf 9371954913417183887446) (lf 1532083) (lf 1532083)) (node (lf 68725718605853) (lf 639585921125171208) (lf 68725718605853) (lf 68725718605853)) (node (lf 70927023611969) (lf 8191147080333092323342) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 15944730714125) (lf 1134993975838375966) (lf 15944730714125) (lf 15944730714125)) (node (lf 16845856923) (lf 135799215603724) (lf 16845856923) (lf 16845856923)) (node (lf 61029808365639) (lf 74774039003144) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391797) (lf 792714904452071444) (lf 3391797) (lf 3391797))) (node (node (lf 125906229436579) (lf 9371810775139363586092) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 98416625713178) (lf 70922862567457) (lf 70922862567457)) (node (lf 1957999) (lf 1071941381091704844) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 999902477677985824) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92919001325703) (lf 9371909843336049639448) (lf 1071953475720118320) (lf 92919001325703)) (node (lf 103365905588388) (lf 1144019866925006912) (lf 103365905588388) (lf 103365905588388)) (node (lf 51133264076821) (lf 16576643160) (lf 51133264076821) (lf 51133264076821)) (node (lf 1121531563521933496) (lf 666610812324053006) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7822230220957885309074) (lf 7896107269240841109532) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759972) (lf 9298194966416557129828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424664186958) (lf 693629115579973640) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358772929) (lf 78072573886478) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 103364630364308) (lf 837761897184313384) (lf 103364630364308) (lf 103364630364308)) (node (lf 68723570810925) (lf 135802974158860) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642343) (lf 74774039199752) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 891797393312579610) (lf 3547567) (lf 3547567))) (node (node (lf 11745435815) (lf 1026915280557473836) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231119024) (lf 12013207584) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129856946225) (lf 90164517175308) (lf 62129856946225) (lf 62129856946225)) (node (lf 3375485) (lf 1044943972181000224) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548883) (lf 6346382606463792283672) (lf 1153049056546455584) (lf 548883)) (node (lf 128104447402149) (lf 1135002771931398190) (lf 128104447402149) (lf 128104447402149)) (node (lf 126458200129735) (lf 98417297424420) (lf 126458200129735) (lf 126458200129735)) (node (lf 2056403) (lf 891816085010481164) (lf 2056403) (lf 2056403))) (node (node (lf 3154370575) (lf 6862945485923151052828) (lf 1153030364848504900) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 1135017065582559304) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526963769431) (lf 639585914816921608) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606975676) (lf 738668406630514702) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054252200188107210772) (lf 8486529180390187106332) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362543157) (lf 806222407751811080) (lf 4362543157) (lf 4362543157)) (node (lf 70925010313305) (lf 738665111853760520) (lf 70925010313305) (lf 70925010313305)) (node (lf 3162383) (lf 8560289127390813863950) (lf 3162383) (lf 3162383))) (node (node (lf 2214846493) (lf 9150548923247225389096) (lf 2214846493) (lf 2214846493)) (node (lf 139100905971869) (lf 78068748386318) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108608659657) (lf 78072573444108) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359063) (lf 84668570075162) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630618117) (lf 8264916047727113371672) (lf 90167201792036) (lf 4630618117)) (node (lf 8560081976655523119240) (lf 9298113878533520130106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15638012103) (lf 135801498075184) (lf 15638012103) (lf 15638012103)) (node (lf 16712114357) (lf 108857557303308) (lf 16712114357) (lf 16712114357))) (node (node (lf 3288604685) (lf 8486276978811053899804) (lf 1153030364848652358) (lf 3288604685)) (node (lf 106114751783085) (lf 9298185950421209350228) (lf 106114751783085) (lf 106114751783085)) (node (lf 103972048137830297584173080) (lf 5460875831733246869512) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 9445881518900173848766) (lf 738668410120208398) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 102815008792731) (lf 9150341752166807830558) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 98415418245128) (lf 16711622809) (lf 16711622809)) (node (lf 64328745918533) (lf 7305757404690416893960) (lf 64328745918533) (lf 64328745918533)) (node (lf 3195173) (lf 81369766297620) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 6862999537914772619308) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 135799216373774) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930667) (lf 1153002877057400844) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211625) (lf 891809487940616224) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355786375) (lf 9298059816646293913624) (lf 1044931877553078320) (lf 13355786375)) (node (lf 33538393350157) (lf 8412670166292385923136) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731087) (lf 12013371460) (lf 7449731087) (lf 7449731087)) (node (lf 2039929) (lf 130849266434060) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657363) (lf 7822257242551085383708) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538661720085) (lf 9372081014206750490710) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839492374438441861204) (lf 6051198663690790535176) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889525345) (lf 9445525677347623534606) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 51131384569883) (lf 8412490009113151242280) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026797) (lf 3422814220) (lf 35738222026797) (lf 35738222026797)) (node (lf 131407143526599) (lf 891787499184635912) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522871) (lf 81369766592532) (lf 3522871) (lf 3522871))) (node (node (lf 125906229436549) (lf 9150485875051465343020) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228420168508112928) (lf 98417296834592) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 69826438291503) (lf 103358119804940) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359091) (lf 1153024867290284064) (lf 3359091) (lf 3359091)))) (node (node (node (lf 110511187370117) (lf 9298167903037351002136) (lf 96764271755312) (lf 110511187370117)) (node (lf 11142328850567662002214) (lf 7896161336625625464904) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14295908500) (lf 16576774232) (lf 14295908500) (lf 14295908500)) (node (lf 8389615675) (lf 666610814739972110) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 9150485866255372320796) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 9298276031209849946212) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 792708304429383688) (lf 140202833862871) (lf 140202833862871)) (node (lf 1157564759124410560) (lf 891790797719519246) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1302559) (lf 7896071247040891846696) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 16576610316) (lf 106115557187765) (lf 106115557187765)) (node (lf 66527500754985) (lf 8781650052977196253192) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260741) (lf 84669643358234) (lf 3260741) (lf 3260741))) (node (node (lf 15503515811) (lf 9298194935630231552044) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 16576643104) (lf 680003) (lf 680003)) (node (lf 62129722695729) (lf 999889283538255884) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473789) (lf 6174736416) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 8264843990133075312664) (lf 6936768495413189017636) (lf 1335429)) (node (lf 101716705222821) (lf 9298023803242437673012) (lf 101716705222821) (lf 101716705222821)) (node (lf 126458200121478) (lf 135801497747504) (lf 126458200121478) (lf 126458200121478)) (node (lf 1728691) (lf 1044938474622779404) (lf 1728691) (lf 1728691))) (node (node (lf 10604372102) (lf 8486258964412544385052) (lf 130849266401348) (lf 10604372102)) (node (lf 62125695688749) (lf 8412679184486756958292) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426882073) (lf 738665108095467528) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 891790796242812942) (lf 2089087) (lf 2089087))) (node (node (lf 84122707067016) (lf 9371972895929856196636) (lf 84122707067016) (lf 84122707067016)) (node (lf 8120705081) (lf 806234502379896840) (lf 8120705081) (lf 8120705081)) (node (lf 17248821471) (lf 8781388844198808289288) (lf 17248821471) (lf 17248821471)) (node (lf 3277077) (lf 1044913186124136462) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 8486529186987256873000) (lf 4362346525) (lf 4362346525)) (node (lf 9298023808194401632412) (lf 806234502782550030) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136904835899561) (lf 81366008102924) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178845) (lf 846766893925957664) (lf 3178845) (lf 3178845)))) (node (node (node (lf 10000343173) (lf 7822230218754297856024) (lf 1044925280752042020) (lf 10000343173)) (node (lf 11745468579) (lf 1035930176393625658) (lf 11745468579) (lf 11745468579)) (node (lf 127556839325832) (lf 1153019922709741616) (lf 127556839325832) (lf 127556839325832)) (node (lf 16443547861) (lf 108858899480588) (lf 16443547861) (lf 16443547861))) (node (node (lf 1812111379) (lf 9371720694350722990108) (lf 1153030364848816198) (lf 1812111379)) (node (lf 97318457409704) (lf 1117009263874408532) (lf 97318457409704) (lf 97318457409704)) (node (lf 6241869907) (lf 6493893499862860808200) (lf 6241869907) (lf 6241869907)) (node (lf 70927023841393) (lf 738668411462385678) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 102265185861787) (lf 7896107270340352737310) (lf 102265185861787) (lf 102265185861787)) (node (lf 11585104751533025091634) (lf 1112516660436992008) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134155989721314) (lf 846751503984590856) (lf 134155989721314) (lf 134155989721314)) (node (lf 3375401) (lf 81371108474900) (lf 3375401) (lf 3375401))) (node (node (lf 88255274414894044227608610) (lf 7084387488397454164012) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 806241100255068180) (lf 17114325179) (lf 17114325179)) (node (lf 62129722662957) (lf 846761396367736844) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244397) (lf 1044931877552914464) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355901063) (lf 8486457120597125791768) (lf 891809489148756016) (lf 13355901063)) (node (lf 59927477723173) (lf 9298113881832055013440) (lf 59927477723173) (lf 59927477723173)) (node (lf 102157552558725185994768402) (lf 140749501890628) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 113643749955258445950943288) (lf 1071978764487606284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321931657349) (lf 9297996768450533867548) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 1117015860944175200) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839492374438441811996) (lf 666607517815701512) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926621089857) (lf 8560136005003482988558) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 33537319477261) (lf 7822203205952626606120) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 135800692178956) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076843046387410583718) (lf 9445624753240890982408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522875) (lf 81371108933652) (lf 3522875) (lf 3522875))) (node (node (lf 8412526037914533249156) (lf 954857686519414828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 96765009592352) (lf 106115557171377) (lf 106115557171377)) (node (lf 140203773452463) (lf 6174277644) (lf 140203773452463) (lf 140203773452463)) (node (lf 3252619) (lf 122052099473440) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900803497552822404) (lf 1035911484695953432) (lf 999895881548021808) (lf 900803497552822404)) (node (lf 16040468655) (lf 9150539933640156676168) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 127555362160732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114816699) (lf 8191020979543525720078) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429659287) (lf 8265096193911231774748) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 9298276032309361573990) (lf 1515671) (lf 1515671)) (node (lf 139653010940118) (lf 74772696530952) (lf 139653010940118) (lf 139653010940118)) (node (lf 1157563659344150720) (lf 9445624756539425865742) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 52228882915343) (lf 8486403086197690269736) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 16576643084) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454227497) (lf 666610811518697484) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211591) (lf 6936768489915630878746) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 9298276000423524368428) (lf 1384489) (lf 1384489)) (node (lf 11953940559313576148996) (lf 127551335628832) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 958547) (lf 1153011673150554124) (lf 958547) (lf 958547)) (node (lf 3441023) (lf 130849266401312) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 963853888912556043) (lf 140746079043616) (lf 155653)) (node (lf 57727649128457) (lf 9298059828740921819182) (lf 57727649128457) (lf 57727649128457)) (node (lf 98531217821735768226848834) (lf 130853897093152) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2007251) (lf 96763197653004) (lf 2007251) (lf 2007251))) (node (node (lf 106507) (lf 7379409283991684235292) (lf 1071953475720282160) (lf 106507)) (node (lf 131403519221903) (lf 8486529204579442917448) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108007568553951382) (lf 135804585082974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889361469) (lf 693632410088325134) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14429642887) (lf 9371900838335818137628) (lf 14429642887) (lf 14429642887)) (node (lf 1564839) (lf 9372081032898448162936) (lf 1564839) (lf 1564839)) (node (lf 1843297) (lf 1071931485487104008) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 1071934784022446094) (lf 3326217) (lf 3326217))) (node (node (lf 122608365592731) (lf 8412670153098246389800) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138589) (lf 16576774156) (lf 106115557138589) (lf 106115557138589)) (node (lf 66528037642281) (lf 846754799297871884) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 792718204060696602) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 7895963151853741735960) (lf 8560081973902582349860) (lf 1089541)) (node (lf 128104447385737) (lf 9298023806540972556346) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 98418102599728) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389566549) (lf 5906137100) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214715405) (lf 6420241642551826022428) (lf 122053039210564) (lf 2214715405)) (node (lf 4362477613) (lf 8486511196778003169364) (lf 4362477613) (lf 4362477613)) (node (lf 48933972287513) (lf 74772696367112) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304358887647) (lf 78072573591566) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269787) (lf 1134992876326748188) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1112485874110955528) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 792708307382304776) (lf 15504007331) (lf 15504007331)) (node (lf 3195163) (lf 6493947549655459119124) (lf 3195163) (lf 3195163))) (node (node (lf 87046201075363972919820312) (lf 1035920280788975656) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228341807) (lf 78073312083982) (lf 4228341807) (lf 4228341807)) (node (lf 9150634525732254580904) (lf 891794094777597964) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342685) (lf 999889283538255904) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4764803079) (lf 7896071238244798824472) (lf 8191201142220318539824) (lf 4764803079)) (node (lf 12483674284) (lf 7822320312737077985344) (lf 12483674284) (lf 12483674284)) (node (lf 876635) (lf 12013207620) (lf 876635) (lf 876635)) (node (lf 991351) (lf 127550328864780) (lf 991351) (lf 991351))) (node (node (lf 7748434236364146507923) (lf 9297942725255005323292) (lf 1153049056546455640) (lf 7748434236364146507923)) (node (lf 483379) (lf 9372081013107238862932) (lf 483379) (lf 483379)) (node (lf 68725987057755) (lf 639585920051429384) (lf 68725987057755) (lf 68725987057755)) (node (lf 70927023808577) (lf 7305703364793423233038) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18143888236557) (lf 9298113863140357341214) (lf 18143888236557) (lf 18143888236557)) (node (lf 16845873339) (lf 78068748238860) (lf 16845873339) (lf 16845873339)) (node (lf 134155989721252) (lf 74772965261320) (lf 134155989721252) (lf 134155989721252)) (node (lf 3440943) (lf 792714902841458708) (lf 3440943) (lf 3440943))) (node (node (lf 125905424130211) (lf 864785693971841068) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862583841) (lf 135799618895892) (lf 70922862583841) (lf 70922862583841)) (node (lf 13429788193594314407980) (lf 999883785980035084) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211631) (lf 891816085010481184) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4899151881) (lf 8265105198911463276568) (lf 96763197980720) (lf 4899151881)) (node (lf 12685025453) (lf 9371954901322555981888) (lf 12685025453) (lf 12685025453)) (node (lf 51133264076883) (lf 135802974470214) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315284712) (lf 130849266565132) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 117110136316053) (lf 9150449837458353291292) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460757) (lf 9372081019704308629600) (lf 134702859460757) (lf 134702859460757)) (node (lf 69825498701855) (lf 693629113969360904) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304359002361) (lf 78071500144654) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 51131384569877) (lf 7822257249148155150376) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 12013043724) (lf 68723839311925) (lf 68723839311925)) (node (lf 66527500755045) (lf 1071931485487562760) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 792718200034033690) (lf 3408193) (lf 3408193))) (node (node (lf 6912548903) (lf 9371909854331165917228) (lf 6912548903) (lf 6912548903)) (node (lf 9445602264933595545776) (lf 16576446496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139654017630382) (lf 140746078552076) (lf 139654017630382) (lf 139654017630382)) (node (lf 3473785) (lf 108857557303328) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155655) (lf 117655261069323) (lf 1153043558988234784) (lf 155655)) (node (lf 89464347826477860678565896) (lf 8412679163596036030510) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127008023060679) (lf 806241101328810020) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023635) (lf 1071953475719790604) (lf 2023635) (lf 2023635))) (node (node (lf 3020136461) (lf 9371657643955939688476) (lf 999907975236206660) (lf 3020136461)) (node (lf 16040583343) (lf 1035937872975020104) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 135805658841196) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224768189) (lf 693632413846421518) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 48930482233365) (lf 9150593952646429409308) (lf 48930482233365) (lf 48930482233365)) (node (lf 2023591) (lf 98415417589768) (lf 2023591) (lf 2023591)) (node (lf 70925010329689) (lf 738665110243147784) (lf 70925010329689) (lf 70925010329689)) (node (lf 3260685) (lf 78072574083086) (lf 3260685) (lf 3260685))) (node (node (lf 999903581552459926) (lf 9298113868637915480104) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139101174472861) (lf 140754065293324) (lf 139101174472861) (lf 139101174472861)) (node (lf 108807456308923179341512744) (lf 78071499702284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293515) (lf 84668301475866) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630585349) (lf 756688307798474776) (lf 846766897147379748) (lf 4630585349)) (node (lf 128105521160329) (lf 8412670162993851039802) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 1044933531652653104) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980582645) (lf 7248314380) (lf 16980582645) (lf 16980582645))) (node (node (lf 3288604687) (lf 7822194192156302082076) (lf 108857825886278) (lf 3288604687)) (node (lf 7583703081) (lf 9371954912317672259668) (lf 7583703081) (lf 7583703081)) (node (lf 66526426767385) (lf 74774038544392) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445881521099734106334) (lf 6936714440123032567822) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 85232590957988797898440714) (lf 9372080982320913285148) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711688377) (lf 1112497968739041288) (lf 16711688377) (lf 16711688377)) (node (lf 59930430971973) (lf 8781442887394336833544) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326235) (lf 846758097832902676) (lf 3326235) (lf 3326235))) (node (node (lf 15235063971) (lf 1116985074618597416) (lf 15235063971) (lf 15235063971)) (node (lf 8523341855) (lf 1044933529370951694) (lf 8523341855) (lf 8523341855)) (node (lf 7315742819) (lf 1044916484389896204) (lf 7315742819) (lf 7315742819)) (node (lf 3277151) (lf 1153011673150554144) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9597689991) (lf 7896107267041817853976) (lf 96762929381424) (lf 9597689991)) (node (lf 33538393350181) (lf 9371846814931498893376) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302181903) (lf 122057803939908) (lf 5302181903) (lf 5302181903)) (node (lf 2089207) (lf 122052099670028) (lf 2089207) (lf 2089207))) (node (node (lf 83418980840616371656237074) (lf 9297969746852769595420) (lf 1153052355081388124) (lf 83418980840616371656237074)) (node (lf 1466531) (lf 9150611998930776129622) (lf 1466531) (lf 1466531)) (node (lf 53332555767837) (lf 8781289765007005958152) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889590897) (lf 8560081961807954444302) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 51129237069845) (lf 9372080983420424912926) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029082) (lf 135799618306060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029808136231) (lf 1071931485487398920) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424565) (lf 8191147083631627206676) (lf 3424565) (lf 3424565))) (node (node (lf 125906229469349) (lf 7822320301741961707564) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 135800021057562) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826572574823) (lf 1153006175592333324) (lf 69826572574823) (lf 69826572574823)) (node (lf 3309935) (lf 1044938474622779424) (lf 3309935) (lf 3309935)))) (node (node (node (lf 110511187370119) (lf 8412724187497681911832) (lf 1153018270220746800) (lf 110511187370119)) (node (lf 1433647) (lf 9298276011418640646208) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 135804584968280) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315186360) (lf 6051198666989325418510) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7822230218758660702340) (lf 8412616103305648078876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 9371981942711529554020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105784551419033653416149022) (lf 8191047997842755108872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224751841) (lf 1071934784022282254) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10537353364) (lf 9150422822457658785832) (lf 10537353364) (lf 10537353364)) (node (lf 68723570810909) (lf 5905997836) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129454243913) (lf 1071931485487595528) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178821) (lf 84668301180954) (lf 3178821) (lf 3178821))) (node (node (lf 11342766215) (lf 9150611975841031946284) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620096901296) (lf 16576610336) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 62129856913457) (lf 891802890870751244) (lf 62129856913457) (lf 62129856913457)) (node (lf 3391869) (lf 108858899480608) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548899) (lf 6641530511643681980440) (lf 130849266565152) (lf 548899)) (node (lf 97318121824393) (lf 9298276001523035996206) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661167575174) (lf 846775148047990832) (lf 117661167575174) (lf 117661167575174)) (node (lf 2056371) (lf 103359999082508) (lf 2056371) (lf 2056371))) (node (node (lf 5301985295) (lf 7084306414808068325404) (lf 6174736452) (lf 5301985295)) (node (lf 1450033) (lf 9298276015816687157320) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 666607512983797768) (lf 53332287348761) (lf 53332287348761)) (node (lf 140754468946108) (lf 792711602964267022) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 84122774184073) (lf 1026906484464451612) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639449) (lf 1112467182413004808) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800609) (lf 8191093033839028895752) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211535) (lf 999877189850349582) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793625) (lf 1008898683024703528) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100905906333) (lf 98415820406798) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108608659625) (lf 1071934784021839884) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211609) (lf 84669643849754) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483200005) (lf 8412490000317058220056) (lf 891802893421166628) (lf 2483200005)) (node (lf 8560118005452542083208) (lf 9298122885732774887482) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490512009) (lf 1071955129416925232) (lf 13490512009) (lf 13490512009)) (node (lf 16980549861) (lf 108857825738764) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288604681) (lf 774704905331245084) (lf 1044943972181180486) (lf 3288604681)) (node (lf 106114751783081) (lf 1035944470044786772) (lf 106114751783081) (lf 106114751783081)) (node (lf 103972048137830297584074776) (lf 5682236760618164142088) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9408965512754617893054) (lf 738668410388643854) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 102815008776339) (lf 783713204097630238) (lf 102815008776339) (lf 102815008776339)) (node (lf 9150449853405299277976) (lf 135798813589512) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 59930162274341) (lf 846751502642413576) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227941) (lf 81370034733076) (lf 3227941) (lf 3227941))) (node (node (lf 29140078370853) (lf 7084360466799689891884) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 1071955127135223822) (lf 17114341567) (lf 17114341567)) (node (lf 59930565189677) (lf 84664543035404) (lf 59930565189677) (lf 59930565189677)) (node (lf 3309929) (lf 96762929217568) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10134610055) (lf 7896161310237346398232) (lf 96764271558704) (lf 10134610055)) (node (lf 59927477755949) (lf 8486457142587358347328) (lf 59927477755949) (lf 59927477755949)) (node (lf 1843401) (lf 16576774212) (lf 1843401) (lf 1843401)) (node (lf 70926621122649) (lf 140746079043596) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 99516071190675) (lf 8486340029205837201436) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 1026943867859796064) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839366271999406669852) (lf 6493920521460625080328) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889525313) (lf 846754801177296910) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 18143888187405) (lf 8486276985408123666472) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311931) (lf 12012748812) (lf 68723839311931) (lf 68723839311931)) (node (lf 131407143297191) (lf 8191246156226359771144) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 81370035027988) (lf 3359035) (lf 3359035))) (node (node (lf 6641602578041397330052) (lf 9298059827641410191404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 135800692178976) (lf 106115691421873) (lf 106115691421873)) (node (lf 110621361578709332567834702) (lf 4563664908) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3424627) (lf 108856349327392) (lf 3424627) (lf 3424627)))) (node (node (node (lf 110512261111941) (lf 9371954879332323426328) (lf 1071953475720151088) (lf 110512261111941)) (node (lf 11879702695) (lf 8265096218100487585864) (lf 11879702695) (lf 11879702695)) (node (lf 16376307860) (lf 135805658841176) (lf 16376307860) (lf 16376307860)) (node (lf 8523833403) (lf 7305577264003856629774) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893331) (lf 9298059818845317169180) (lf 10268893331) (lf 10268893331)) (node (lf 1515699) (lf 9372063007504822370404) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 846751500763136008) (lf 123710025162911) (lf 123710025162911)) (node (lf 9482770506747171569856) (lf 8191246159524894654478) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 18144022454287) (lf 9150449844055423057960) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187757) (lf 6174433292) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731273269289) (lf 9445732839631948070920) (lf 57731273269289) (lf 57731273269289)) (node (lf 3293509) (lf 1071941381091754010) (lf 3293509) (lf 3293509))) (node (node (lf 11745419399) (lf 1116987273641852972) (lf 11745419399) (lf 11745419399)) (node (lf 55531042054213) (lf 135804584968224) (lf 55531042054213) (lf 55531042054213)) (node (lf 70926084186161) (lf 1044925280483049484) (lf 70926084186161) (lf 70926084186161)) (node (lf 3359103) (lf 122052099637280) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204359) (lf 7379409281792660979736) (lf 792723698934480932) (lf 1204359)) (node (lf 97318121808009) (lf 7896107282434980642868) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 891811144321777712) (lf 1646665) (lf 1646665)) (node (lf 9224480056518695862450) (lf 103361341259788) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11678113926) (lf 756690506821730332) (lf 127550328897604) (lf 11678113926)) (node (lf 3288719401) (lf 963886876006727764) (lf 3288719401) (lf 3288719401)) (node (lf 53332287332425) (lf 792708304429219848) (lf 53332287332425) (lf 53332287332425)) (node (lf 70927023726687) (lf 78071231414286) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 101165338640532) (lf 1035913683719208988) (lf 101165338640532) (lf 101165338640532)) (node (lf 8120639529) (lf 1112479277041090568) (lf 8120639529) (lf 8120639529)) (node (lf 17181712606) (lf 6936768480020026228744) (lf 17181712606) (lf 17181712606)) (node (lf 3326229) (lf 9445777878926756741134) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 1026913081534218280) (lf 6509830173) (lf 6509830173)) (node (lf 9298010295745849426076) (lf 1112479277443743758) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136904835670185) (lf 738671705165299724) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195229) (lf 90164517175328) (lf 3195229) (lf 3195229)))) (node (node (node (lf 11074084997) (lf 8264952076524132401176) (lf 846773491532791856) (lf 11074084997)) (node (lf 12550791341) (lf 9298194943326812946490) (lf 12550791341) (lf 12550791341)) (node (lf 745551) (lf 1153018270221000752) (lf 745551) (lf 745551)) (node (lf 16443547829) (lf 1071965570347876364) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 7379481341585722294300) (lf 122052099670104) (lf 10134659219)) (node (lf 105564995961004) (lf 1135023662652325972) (lf 105564995961004) (lf 105564995961004)) (node (lf 8255152219) (lf 6936615357632695353352) (lf 8255152219) (lf 8255152219)) (node (lf 70927023841377) (lf 8781388847497343172622) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 102265051635858) (lf 8412616104405159706654) (lf 102265051635858) (lf 102265051635858)) (node (lf 94905178124558541550665754) (lf 74774038863880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099005867797004452) (lf 8781496930589865377800) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3457321) (lf 1071938082556870676) (lf 3457321) (lf 3457321))) (node (node (lf 88255274378863047984037892) (lf 7822257251347178405932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 98416223354900) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930605) (lf 84666958954508) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260781) (lf 96764271394848) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13356032135) (lf 954846691403137048) (lf 891809489417191472) (lf 13356032135)) (node (lf 59926403915789) (lf 9371900858127027437632) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 140754065293380) (lf 14430150867) (lf 14430150867)) (node (lf 113643749955258445950812216) (lf 1153043558988234764) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339658901) (lf 9371783744745506291740) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 1135030259722092640) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 8191020976244990836744) (lf 1826911) (lf 1826911)) (node (lf 70926620958785) (lf 846754802519474190) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 51129505521677) (lf 8412499016312405999656) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570860077) (lf 98418102239244) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266164902) (lf 74772965425160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277117) (lf 1044916484390486036) (lf 3277117) (lf 3277117))) (node (node (lf 8412526040113556504708) (lf 9150539918246993887276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 135801497583648) (lf 141300197728441) (lf 141300197728441)) (node (lf 17047609574) (lf 122052099178508) (lf 17047609574) (lf 17047609574)) (node (lf 3375481) (lf 127550328700960) (lf 3375481) (lf 3375481)))) (node (node (node (lf 900812293645844612) (lf 1116976278525575192) (lf 9445732861622180626480) (lf 900812293645844612)) (node (lf 97318524477583) (lf 9298113886230101524552) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631495) (lf 12013371484) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 8559955861018387841038) (lf 2072701) (lf 2072701))) (node (node (lf 10671546515) (lf 8412670146501176623132) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 9372081023002843512934) (lf 2023609) (lf 2023609)) (node (lf 123160269340830) (lf 74772964966408) (lf 123160269340830) (lf 123160269340830)) (node (lf 3318163) (lf 78071500308494) (lf 3318163) (lf 3318163))) (node (node (lf 87421577519247) (lf 900812291967615016) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021045) (lf 135804584968204) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500738633) (lf 693632409685573644) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227975) (lf 792718201376342042) (lf 3227975) (lf 3227975))) (node (node (lf 26940786647049) (lf 9372062976718496792620) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 135805256138784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 111830139851395718072385586) (lf 846773490995822604) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3473791) (lf 122052099670048) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 286725) (lf 900825483422728203) (lf 1044957166320730144) (lf 286725)) (node (lf 89462576903014139050622984) (lf 954858786031042606) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 98530627489893313900199942) (lf 130849870561312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007219) (lf 999895880608120844) (lf 2007219) (lf 2007219))) (node (node (lf 122891) (lf 7895918118056491204636) (lf 1153018270220910640) (lf 122891)) (node (lf 11745419407) (lf 1026930673720262728) (lf 11745419407) (lf 11745419407)) (node (lf 1108003719927611542) (lf 127555362193512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68726792364093) (lf 6051225688587089690638) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7895918115861830975622) (lf 8265105201110486532124) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 16576307212) (lf 1564823) (lf 1564823)) (node (lf 53332690051161) (lf 1152996279987732488) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178765) (lf 1152999578523074574) (lf 3178765) (lf 3178765))) (node (node (lf 122606218043535) (lf 8486457129393218813992) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472885) (lf 130853897093132) (lf 139101174472885) (lf 139101174472885)) (node (lf 62129453998121) (lf 78069889089548) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195211) (lf 9445525683944693301274) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 8264898033328603856920) (lf 792723701618835492) (lf 872488965)) (node (lf 101716705222793) (lf 7822320309438543102010) (lf 101716705222793) (lf 101716705222793)) (node (lf 48933166964745) (lf 135801497944112) (lf 48933166964745) (lf 48933166964745)) (node (lf 8389566517) (lf 6174572556) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288457229) (lf 6862963500321660567580) (lf 1153043558988234820) (lf 3288457229)) (node (lf 7583703085) (lf 1008922872280514644) (lf 7583703085) (lf 7583703085)) (node (lf 66526426865689) (lf 74772964802568) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358887615) (lf 1071934784021987342) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 32437673631771) (lf 1144000075715706908) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 98415418048520) (lf 16711622837) (lf 16711622837)) (node (lf 126459139874978) (lf 8191147077034557440008) (lf 126459139874978) (lf 126459139874978)) (node (lf 3244315) (lf 693635712649740308) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 9150620980841263448104) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 891811142040076302) (lf 4228341791) (lf 4228341791)) (node (lf 1117020816129196200) (lf 81369766199308) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162463) (lf 1044925280483049504) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4764852231) (lf 8265006119719660945432) (lf 846773494217146416) (lf 4764852231)) (node (lf 12483657890) (lf 7896107289032050409536) (lf 12483657890) (lf 12483657890)) (node (lf 12175328519692063621130) (lf 16576610372) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1040503) (lf 7248478220) (lf 1040503) (lf 1040503))) (node (node (lf 1220629) (lf 6862999529118679597084) (lf 122053039210588) (lf 1220629)) (node (lf 417827) (lf 8412724221582542372950) (lf 417827) (lf 417827)) (node (lf 68725718605909) (lf 8190993954647226564616) (lf 68725718605909) (lf 68725718605909)) (node (lf 70927023743073) (lf 792711605648752654) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 33537319477275) (lf 9150611968144450551838) (lf 33537319477275) (lf 33537319477275)) (node (lf 138001394393243) (lf 98415820259340) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892455) (lf 999873890375729160) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 7305703368091958116372) (lf 3211569) (lf 3211569))) (node (node (lf 99517413499043) (lf 9150449846254446313516) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221944865) (lf 98416223682580) (lf 35738221944865) (lf 35738221944865)) (node (lf 13429788191944845590572) (lf 1044919782924828684) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244399) (lf 103359999082528) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4899282953) (lf 963853890657894424) (lf 1044931877553242160) (lf 4899282953)) (node (lf 12684992677) (lf 1116998268758130752) (lf 12684992677) (lf 12684992677)) (node (lf 51133264076869) (lf 1112519963132674118) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445854497302812360888) (lf 140746079174668) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6641530511650192507012) (lf 9298023790048298139676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 1035953266137808996) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232909938719) (lf 7305604282303086018568) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304359002337) (lf 999877188910612494) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 51131384569869) (lf 8412553059507934543912) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 16576446476) (lf 68723839311917) (lf 68723839311917)) (node (lf 57731273498697) (lf 1152996279988191240) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440961) (lf 846761396367786010) (lf 3440961) (lf 3440961))) (node (node (lf 6912598055) (lf 9371954890327439704108) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231151800) (lf 108863664209952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129856946281) (lf 792723697592205324) (lf 62129856946281) (lf 62129856946281)) (node (lf 3187075) (lf 108857825738784) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286727) (lf 1135030259721961539) (lf 127550597431328) (lf 286727)) (node (lf 97318121824421) (lf 9150611976940543574062) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007083520135) (lf 1112485875990003748) (lf 127007083520135) (lf 127007083520135)) (node (lf 2023603) (lf 1153018270220419084) (lf 2023603) (lf 2023603))) (node (node (lf 9887652997285959254020) (lf 6346436651858344083484) (lf 1044943972181000260) (lf 9887652997285959254020)) (node (lf 16040452239) (lf 9150620998433449492552) (lf 16040452239) (lf 16040452239)) (node (lf 66526426882133) (lf 140749501890668) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719037) (lf 693632414114856974) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 48929945329673) (lf 9298167905236374257692) (lf 48929945329673) (lf 48929945329673)) (node (lf 2023575) (lf 74774776741896) (lf 2023575) (lf 2023575)) (node (lf 53332690018337) (lf 7305649318299359805448) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293453) (lf 1071934784022478862) (lf 3293453) (lf 3293453))) (node (node (lf 999903581552427150) (lf 9371900844932887904296) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103915996946589) (lf 666610813599121422) (lf 103915996946589) (lf 103915996946589)) (node (lf 108807751456828358694338600) (lf 999877188910170124) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342667) (lf 84668569911322) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 7822194189957278826520) (lf 90165859614756) (lf 1409392645)) (node (lf 6789194545579406164104) (lf 954865383100809274) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259970569) (lf 1112516663121346608) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712114405) (lf 130849266237452) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214699017) (lf 8264916049926136627228) (lf 999907975236354118) (lf 2214699017)) (node (lf 7583834161) (lf 1026937270790029396) (lf 7583834161) (lf 7583834161)) (node (lf 103972048137830297584173128) (lf 1071931485486940168) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9445881521099734106302) (lf 738668408778031118) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85232590957989897410068490) (lf 6420223629252828135454) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416524441) (lf 98415418212360) (lf 12416524441) (lf 12416524441)) (node (lf 59930430971941) (lf 9445525674049088651272) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277089) (lf 81368424120340) (lf 3277089) (lf 3277089))) (node (node (lf 1368227) (lf 1134999473396514856) (lf 1368227) (lf 1368227)) (node (lf 12953575611) (lf 1112516660839645198) (lf 12953575611) (lf 12953575611)) (node (lf 8255283307) (lf 81371108376588) (lf 8255283307) (lf 8255283307)) (node (lf 3318163) (lf 846773490995822624) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 8412616101106624823320) (lf 96763197816880) (lf 10134560903)) (node (lf 26941055082509) (lf 7896161332227578953792) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 135804584968260) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 127550328897548) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840616371454885892) (lf 7084387479601361141788) (lf 1153052355081388140) (lf 83418980840616371454885892)) (node (lf 1466515) (lf 1117010363386036310) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 9445372551661757775880) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889590881) (lf 792711606990929934) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 33537051025421) (lf 7379472340983537303592) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 98416625664012) (lf 1548349) (lf 1548349)) (node (lf 128108608643271) (lf 1152996279988027400) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522869) (lf 9445525680646158417940) (lf 3522869) (lf 3522869))) (node (node (lf 125905424130181) (lf 8412616112101741101100) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 135800021352474) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129856897071) (lf 90162369658892) (lf 62129856897071) (lf 62129856897071)) (node (lf 3457393) (lf 103361341259808) (lf 3457393) (lf 3457393)))) (node (node (node (lf 110512261111943) (lf 1008889886931681304) (lf 999895880608481328) (lf 110512261111943)) (node (lf 61026184060943) (lf 9372062987713613070400) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132995510293) (lf 127555362160728) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523849851) (lf 6493920524759159963662) (lf 8523849851) (lf 8523849851))) (node (node (lf 7822230220957683957892) (lf 8486403079600620503068) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 1117018059967430756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105785658228184424664121374) (lf 693629116653715464) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141303956119745) (lf 1152999578522910734) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 12617752730) (lf 9297996775047603634216) (lf 12617752730) (lf 12617752730)) (node (lf 68723570745373) (lf 12013207564) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129454243881) (lf 8560289124092278980616) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195205) (lf 84668569616410) (lf 3195205) (lf 3195205))) (node (node (lf 15503532199) (lf 1035922479812231212) (lf 15503532199) (lf 15503532199)) (node (lf 565315) (lf 12013240352) (lf 565315) (lf 565315)) (node (lf 70926084202545) (lf 90165859352588) (lf 70926084202545) (lf 70926084202545)) (node (lf 3416479) (lf 1071965570347876384) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 7084252369413516525592) (lf 140746079174688) (lf 1106053)) (node (lf 128104984289447) (lf 7084387492795500675124) (lf 128104984289447) (lf 128104984289447)) (node (lf 126457260597382) (lf 1112492473865175088) (lf 126457260597382) (lf 126457260597382)) (node (lf 1859795) (lf 103360267517964) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044522893318) (lf 7822176177757792567324) (lf 127550328864836) (lf 81605370723245044522893318)) (node (lf 26941189365801) (lf 9372081006510169096264) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426882121) (lf 693629111150673928) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105000128700) (lf 846754799298019342) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 101715094446217) (lf 9150611967044938924060) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639541) (lf 98415417753608) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313249) (lf 8560027915313891016712) (lf 70925010313249) (lf 70925010313249)) (node (lf 3457297) (lf 8781650056275731136526) (lf 3457297) (lf 3457297))) (node (node (lf 4362346527) (lf 9150593959243499175976) (lf 4362346527) (lf 4362346527)) (node (lf 9298023808194401697964) (lf 78073311789070) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136904835915945) (lf 1152999578522468364) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227993) (lf 1071941381092245530) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630683653) (lf 9150359763266782461976) (lf 90167201955876) (lf 4630683653)) (node (lf 8560118009301034123400) (lf 8486529196882861523002) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 1112519961656279088) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980549845) (lf 999907975236206604) (lf 16980549845) (lf 16980549845))) (node (node (lf 1225005489071439880) (lf 9150359765465805717532) (lf 108858899660870) (lf 1225005489071439880)) (node (lf 106114751766697) (lf 9150621005030519259220) (lf 106114751766697) (lf 106114751766697)) (node (lf 103972048137830297449857048) (lf 639585916024897544) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2105473) (lf 8191093037137563779086) (lf 2105473) (lf 2105473))) (node (node (lf 837756402579759250) (lf 9297942726354516951070) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 1112511162878771208) (lf 1531963) (lf 1531963)) (node (lf 128108474425509) (lf 846751502910849032) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309861) (lf 999880487445200916) (lf 3309861) (lf 3309861))) (node (node (lf 55528357437477) (lf 9297969755648862617644) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325103) (lf 98416223059988) (lf 12819325103) (lf 12819325103)) (node (lf 68726792478765) (lf 738675003700232204) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178861) (lf 96763197653024) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208351879) (lf 8265096191712208519192) (lf 1071953475719954480) (lf 11208351879)) (node (lf 59926672416781) (lf 954868681635692608) (lf 59926672416781) (lf 59926672416781)) (node (lf 1835208) (lf 130853897093188) (lf 1835208) (lf 1835208)) (node (lf 70926621024345) (lf 1044957166320730124) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 117108257235091) (lf 837755300114546716) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 9150612004428334268512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12839492374438441861148) (lf 666607516205088776) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889394241) (lf 846754801445732366) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 33537319477269) (lf 774711502401011752) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504365) (lf 7986216972) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394310) (lf 8560181037701221892104) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 81371108769812) (lf 3391803) (lf 3391803))) (node (node (lf 8412526040113757855906) (lf 7896161321232462676012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744829) (lf 96760446189600) (lf 141300197744829) (lf 141300197744829)) (node (lf 110620845065368920025317422) (lf 108856349032460) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473779) (lf 5906137120) (lf 3473779) (lf 3473779)))) (node (node (node (lf 110512261243017) (lf 8486529178191163850776) (lf 1153018270220779568) (lf 110512261243017)) (node (lf 12819243183) (lf 8412670170690432434248) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 140754065293400) (lf 1761367) (lf 1761367)) (node (lf 17114833147) (lf 666610816082149390) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671562903) (lf 9371846795140289593372) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 1117019159479058534) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 74771354353672) (lf 140202833862815) (lf 140202833862815)) (node (lf 1157564759124213952) (lf 8560181040999756775438) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 52229017165851) (lf 7822320299542938452008) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187741) (lf 12013240332) (lf 106115557187741) (lf 106115557187741)) (node (lf 66528037642341) (lf 1044909887589253128) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 1153006175592382490) (lf 3342661) (lf 3342661))) (node (node (lf 15503581351) (lf 1135001672419770412) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910847266882) (lf 127550328561696) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 111225898279995991999184944) (lf 90167201529868) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3383707) (lf 127550328864800) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 6346436649659320827928) (lf 792723700276658212) (lf 1335431)) (node (lf 128104984289445) (lf 900818889037381684) (lf 128104984289445) (lf 128104984289445)) (node (lf 48933166964805) (lf 1112497971423395888) (lf 48933166964805) (lf 48933166964805)) (node (lf 8389599349) (lf 1071960072789655564) (lf 8389599349) (lf 8389599349))) (node (node (lf 11678236815) (lf 9150341751067296202780) (lf 7248511044) (lf 11678236815)) (node (lf 7583703087) (lf 9150548947436481200212) (lf 7583703087) (lf 7583703087)) (node (lf 66526963769429) (lf 846751500762972168) (lf 66526963769429) (lf 66526963769429)) (node (lf 115457138711704186634747966) (lf 78071499849742) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 828746454143238280) (lf 9150620974244193681436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639513) (lf 792708304630841352) (lf 8120639513) (lf 8120639513)) (node (lf 7181492323) (lf 792708305771692040) (lf 7181492323) (lf 7181492323)) (node (lf 3375385) (lf 1071934784022609934) (lf 3375385) (lf 3375385))) (node (node (lf 4362346521) (lf 9150611973642008690728) (lf 4362346521) (lf 4362346521)) (node (lf 9298023808193998979228) (lf 806241099852414990) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1117020816129425608) (lf 792714901499052044) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244381) (lf 891802890870751264) (lf 3244381) (lf 3244381)))) (node (node (node (lf 11074183301) (lf 7822257240352062128152) (lf 7305757426680649449520) (lf 11074183301)) (node (lf 12550791331) (lf 1135009369001164858) (lf 12550791331) (lf 12550791331)) (node (lf 876623) (lf 1153057306105086000) (lf 876623) (lf 876623)) (node (lf 16443416757) (lf 1153030364848504844) (lf 16443416757) (lf 16443416757))) (node (node (lf 10403094675) (lf 7822203199355556839452) (lf 127550328897624) (lf 10403094675)) (node (lf 105564995961000) (lf 1144030862041284692) (lf 105564995961000) (lf 105564995961000)) (node (lf 6241869851) (lf 639585918440816648) (lf 6241869851) (lf 6241869851)) (node (lf 70927023841345) (lf 9445471634152094990350) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 102265185853586) (lf 8486403080700132130846) (lf 102265185853586) (lf 102265185853586)) (node (lf 11585104750433446281242) (lf 98415418376200) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 127558718603428) (lf 9445579717244617195528) (lf 127558718603428) (lf 127558718603428)) (node (lf 3375405) (lf 1153002877057499156) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414894044026257412) (lf 9297996777246626889772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 135799618699284) (lf 17114325167) (lf 17114325167)) (node (lf 68726792429613) (lf 891797393312530444) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309933) (lf 1071953475719790624) (lf 3309933) (lf 3309933)))) (node (node (node (lf 7305658333200028598407) (lf 9150539907251877609496) (lf 8560181059691454447664) (lf 7305658333200028598407)) (node (lf 59927477723149) (lf 1008911877164236864) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 135802974306374) (lf 14430134419) (lf 14430134419)) (node (lf 141303956283577) (lf 127550597431308) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 117108525703317) (lf 7822284264148849655836) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 1144037459111051360) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690034719) (lf 693629111553441800) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926084087873) (lf 9445579720543152078862) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 51131384602653) (lf 9150368779262130241576) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860061) (lf 135801497583628) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870067985174806694) (lf 999873890375893000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309885) (lf 81371108966420) (lf 3309885) (lf 3309885))) (node (node (lf 8412526040113757855876) (lf 9298113870836938735660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728433) (lf 103366105989152) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040902830) (lf 127550328406028) (lf 16040902830) (lf 16040902830)) (node (lf 3408249) (lf 7248314400) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7379454317793297612932) (lf 1143997876692451352) (lf 1044931877821808688) (lf 7379454317793297612932)) (node (lf 131403519221927) (lf 9371900862525073948744) (lf 131403519221927) (lf 131403519221927)) (node (lf 118211661586583) (lf 16576774236) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019293) (lf 666610817424326670) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429642899) (lf 954848890426392604) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 1135043453861691504) (lf 1564851) (lf 1564851)) (node (lf 139653010940062) (lf 999873890375434248) (lf 139653010940062) (lf 139653010940062)) (node (lf 3547567) (lf 999877188910776334) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076311) (lf 9150485872852442087464) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399599773) (lf 127555362160652) (lf 103916399599773) (lf 103916399599773)) (node (lf 66527500738601) (lf 78067473170444) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260743) (lf 7305703371390492999706) (lf 3260743) (lf 3260743))) (node (node (lf 57727649128485) (lf 9372080991117006307372) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940565910645915652) (lf 12013371424) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2023669) (lf 96761587040268) (lf 2023669) (lf 2023669)) (node (lf 3539327) (lf 127550328897568) (lf 3539327) (lf 3539327)))))))
set_option maxRecDepth 524288 in
private def p31417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ca89fc45f22ed44c6326913e8ccf0cc433351238c9a44c2889c64b22254456325912290d3192c434510d8c9e445211cc64f0471435e217910c8d6b193435a46af8c9a1aba335c64b0cd5199632586648d67193435940c5859e0312176c2c905d9156e327855a8abf193c2af45578c9e155a315c62b21ad436632790d88ab3193c2ac455d8c9e157286ac65121a9120e32884828917194424544858ca21212244c651091125ce30791968b37166c4b9521180b243ea3e4c5d909de1f243d6c7cb0f594596042814b01764594047520f84c644f2906c03d241706ac011520988f2111c20387870fd21dea903c27d06211f363d787cca40b1a742ec5203807e0762900c04f00a20c428ffc5ab0bb147f61fd91fba24a170a382ce110a5a386a041c7610e0902060408017010547e613d8242a3ef1a1c26b41df84460c420ebc1df0036075a148c057052202728fac17d062147ce1168310a3e30ccc37c475385e61dac3a951b98dee46e437c47258fd21c928f7c28f0bc147b62d485a70a42157a8f5c18323d53e267b38dd31b76052470b4f679ece05140ae8f889ecf3f240a88f668e131fa438450df8596437a3d0c7a10f961dca8f5d1cf027147a619b8248a3cf1a1c2e251e585160c421a6c2cb07720d328f1d1e302b6051c0af8dc2a3c7478c0b381531b69478e6ed814f1edd265e3258996a3c318442ad85e4a3bf145c26b51dd8162340a8edc2cb069947661478242a3af06ac12344878ca2121a8eac6630621474e00f81d8a3a304fc8e7c01d0135470614791c0a39b0b4407351cb8a2a13528bdc0f722f547260c19134a38f0c1c1f151c581ee44b238cc7db0e311c8e39187e70ed9470e0d581da8e631d8439851618ca245828e0c249003e02828dfc51309a546f60d88248a377180c3088696a37318b434b51b7835607528dac0a71bad46ce19583e2a363142426b51af851e46b6026809ca3571ef41b8875d8f961d72388c7610e2146a6147809ca34f1a8c2f0472f8f961cba3cec7e90f39469688384d6a3470a3c89e51a182be135a8cfc04d01354676328864d0a05466e328864d09f5466614381af0485465e18086190ab146562a885dea32700b4298820323231ed41fd518f8dfa1dd28c6c28501391ca63e58728a31706ac13551899d3e060c7b7468d8d1a1a3c30e51878a5e40ba8c2c5c523071efc3d15181859e0b34011517fa1ca17128bed0e1082d45ee03e807b065e04723dfc7af0f7d45e61978120a2ef03fc242514b8c9a0eec8a546b18c9a1ac28bac331046d45ce33786470d76174434f51718592037419282eca2df37440a88fb68f1f1e3c22346698c9619a288ec64b223919b6325866c8f731fa43dc50ff8c9643fa8b6c33321fd45ae0ae8f82867b0b14093833ca2d30b1419e47f58fee1fd23b7c7e90edd459e0528fc0a2cb04a48b1d0e70e0d44762ce911ca2c31174243515f8e221d843bb474d8fc61d323aac7f70ea945760a88cde8e9f454416b46678c96166c33346ff8dfe1d3a16bc2c305ad1ab632686770d59456e0518e84a2b34554105473d8fa21cf28abc7670fc31f8c3f051558e7a1f443f2515385920c8417651518e961f7a8a7c14d1b691f4e3258633064e199a380c7010fa617f28a6c2f905ee1abc30885588e971fbc3a5514b8cf61ac23e7c7d10f9d45260ae8f22a28f185418851458c7a0bba8a1c151028a3cd2175c2c907060baa8a0c2c905d50bbe16482ee86770b1419d47938fee1e4a89fc6770d5d44f60d58242a277032c38dc7730d331f2c38d42e985920ba234ac6990c021a524bac65101f6117424249738c9618bc43449718c6e1a5a2a2c64f03e614942ac453f92ea25cc247897087db14fc30185448247119c2368e788237048c17d811a87d30fb417b83e8a273299456f86db15c544de5338aff0d7e2c0289ac0bf027144ce31d853aa2631bac1da86b0a25f0cbc11b512d86560482895c3e107b20c42894cd89015e3a6a893d10d0a5a1ed63ba858d0dfb1bf43da51258f761dc63ed8770a2470cb43365121896e1e563b787e90f29447e325911d866219b223ac52d0be22bba239c4730c0a11d288dc6010c2611c288cc6a50bc108e60f7855c846708cc17c823890d30cc4335486590ca217c434848d10e1265e199866c9327127c4c98997091a262a24fc49f1322123c4c1449f8926127c4c04865a22e21942478856a22f124c24f885490d72204435848f10c544560fb85210ab1444e31786648e8f1c243f48746a223026c04e807d00f6040c1de832f21c1443e13d85dea21b0fbc296802d07f5442e29685c2a2131c34883c7cb0f4144161f7853500720fea881c7750e6f1ebc39b51018d0e171a87fc62d0cd143f601c81ff0a6206f287dc279013943e600f801b21ef08ac03e50f580fa01ec879c32f04611de63f38778a1e317ac2e150b3884642ca877c21d00f943b62a88416a1d7089403e50e3878219dc87150e98e0e1c4e3f38712a1cf1f9c39150e58f7e1ebc38747358fb61cd2871c64d09ee1b9c35840db81a6036c01150e18c9e07bc18850df877619ec1a641cf870205c20e2c1c5039e008a86ec32b0239436e86d8af70af6269a86dc5630ad226b22b3c5630ace2a4286cc1ef0ab1435e18982c303720d8416a50d581f61212869c229042e0c42868c31306a20f3a32cc6450cb1) (ReplayFast.packedGroup 6 0x2a6654c849509222aa254cca9f09422b221ffc4a707fe126c54c52db807e03ac07482c925b5160698f85810b0e15e44cf4581a63e26b42c08aeea63f160c2c4857d133901fe900807ea63b4c7498f8a870afe2a4298fc57b0b0a2a2298ec97d12fe15dc4bc531b9c0e11e4701531984ae17ac2e2531782e613f298ac151097e04a2989d10909a94c463b79258a61f011c2044101820203dc03d530b8282039a879c07b00fa07ac87950259f4e4c2c81280b31be94c3688384daa6173e9c6fa80af014a345c9548eb8a6131e443b65307865e08d28bfd17f011d4c1623c9303808e101a918c4bf24614c062359220a5471e8426c472d8e5a1e92434c44908f24a8a3c9c3f90f42135208fc2f9023d1e2e08b874b85b6039a390c045080d1c7e016842d24bd17ee05f83430279167639e878a88f71674434411383ee1562079c0f3062a044c38f87210f261d2c23d85fb05ad4bfe011918103e20c4297ec33302414bee21b805321d919de33b86e70d214be633a9168a5ef0ebc8ed52f580b20272979c66f0d3d4bc6099834ca5df19dc35851b1897246c296ec3f125b94bb625c84eaa5d70f0435a52e98ea21edc2e252bba57644d2973c0552255455e32d9157079d4b9623b9232a5c7111c88384d2a5c3192c2d052dfa44212e495a47398e721f0296ed0d10b564b2a8fec3ef0a5a17cc8fe52db817a0c4239ac73503791e168938784a4cb499427652d988ce107c96352d78cf2476a96ac2510b564b3c9585103a20606f2969c02d08ce10b48e587a107f14b469038187830e026a967c7bf0f094b3601c853507f54b2e3be8788a58f4b1c1fc47d580a61f52964c46f24b24b1e3d09248a58b1a0428b84daa5870c5c32d52c181764a1601b9284a57f1e443cd52bd830648321ddc67b07761aba95dc3b90279496601b9258a573060c8cf52b78f861a2295ad107088d45ee8bd807aa56711e454051cb88ce472a958c53521e14abe0b99134a55b1c4404752ab82061222878c5ab21e14aa602690fa8f2b0fe43ca84b0a3e708648f952a7897e4a4428590e724314a9622787508fab10543ea8416a5470514260817709da1ea43d587250efa04a40068406a40f026c903809ca543118430e529f864a0bb2942c46d250a1c6c1fc5271a4e2023a94ec71d0f49479614391e4a537061c0c48310a40f0ef49035299807a0134877529788be121a924c50b2491072e0e58022a52b07ec2d4529385ee0632948c177098204a2947c05500ae0c42868c44b21a147d60c091f4a51b045c900528b835e0c42944c0b901954a1e00f81daa4ff11ac93f528588da49fa941c05d06214a0605d80caa4ff043406545cf8b56173c2e151438356450a0d8c1b10a4d49f61928120a4f7142426952038c66480a93cc47924e549de073863f01d149d61919140a4e7112c2a48404a4e3457c19c526f81ce03a431f9140a4db151c2ef526b8efa1e7a934c479080d499e1478248a4cb1e1c3d4523f889648fa901c3270cd103c690182ec81d703c400c80eaa4c7087c15d526188de032a92fc46d07f14976210925b8a620ce292cc46f07f1495e37d86f924ab19dc35a5253877619ec35a52518a421562927c45d090949360d88246a4971ca4223524989721352910c4b92441491e2039245a4860fe291fc531084248fa921c7790ed94906298842f067148fe19c85490eda1de4204523d876e476a91dc4ed24731eb43bf5229a45248c291bc053044a01e291ac05300f548ce35284faa46302ec0a68128a45f0c44916c0fd0202008a915c6810bea17222dac46f006e16dc2da84d90f424532914c7232299489e30b8542a44b154420952238eda12fc3a852218a0e135290fc0530045487634085f50b89486e3cb879ea4331e6c26a5217a40201e290ac27b057d484e13d85e08ecb1d5c3b2520d84f2027a8f0c4b90f1d465e23383f8a32706a401147ff84da483a3adc75b0ffd46460b1802f011d462e0d381bca2cb171422284d6a29b11bc1fd514384c60762893c7cd0bad445e87384bf0252004c3a85111897e02ec09650d18a921022400c7cd0f011fde01e821d00f11fbe86982be8fdb09e415f47e98492462c1224215842a089c18847e780b2026a3f1c21f05811f6e029920c8fb30fbc8c847d781ee04823eac04d22211f4630491e08f9710bc8c9478d805e4592350c42f224d19760a591428c9319348a643ff8956445a1fcc3ef07f10ff61f783fc87f70fbc1ff43f787de0fda19cc3ef07f50b16162833888f7192423d46458c8a197232dc6450cb5191e32386a08d3f191c34f433f858a0cfa097c089025d04b6044812c82570224095440587e21012205c3f1081510261f884088acf15942b34129811204a216ac2c305a9025e0438096880f0fc4203476b87464342047c085011d1d6e3b5875a8ec31f8c3c642f38fc60bca39cc7610e711cb63b0872c8e3b1d8438e47878fd21e1a399c7e90e651c5e3e887168f871fbc3f647578fde1d5a3a0c7f70e811ebe3d788008ebf1ebc3af47998f961e623cbc7db0f2d1df63ed877c88b71f9c22d47518fce1d423d3c7e70f851e463f387a68bfb1f642fe478d8faa17f23c5c7d70bf9116e3c8845a888f1e2c22347898f12111a3c3c787088d1e163c684468ea31e1422342f38ea20bca8bbc3ef085e14b401691fca2db192c8b651738756)) (q (ReplayFast.packedGroup 6 0x13402c843a8cbb0a0404f83b30579074e32e81d302aa058c7b741d38cba452479341cb83a6072a7b3d1e31ecd50c60b893ff02dd50be0198151285a4424047418780aa061aa16c4bf02a2135aa15c057240d50a6140809ea84f193c328805908355096a12816702c63cb2a12cfc902c23cd2a11cfd102ce400a22ec45d08e150860b0846d19db023c8af83f898d312fc25c8cec97874964391923097832f0c237846717812f0e5e1846d18d1507e6688cfd283b49648af9190a8373ffc0b18f38a833193c20d541788961c82a0ac4c10ea1504e02293eea8230b24165839ca81f0b3c165813ca81b03f407b8ac8a8173e8c0a88f62a813060c04d5407855e22d2957c169255d501605f8169007e0b840775403848e48f41215347807e0b849a354018cae12da9ffc0bf027d4ff631e9140a7f718043088540a7f319440818310a77b0e5c099839ea5c3193c9705205889e48129b5c0f702394d9e17081d688ff03fc23f51038072440a914c25f26d5445e01b92288633022488b42ab85560c629b1c44926c504b60a5812ca47f00e491f52a782924a9a960c143258116d622285b4a1ef10e487b5303889a4c0a8a8c31722a14cde36693bca60b1134982532b805a4d9a92ec431266d25ee12b932a8b0f161c4bd43ff82120ffa3c5c03b0f15490601c925c88b700ac92043f387e6116a8a6c03722994fde21c90f8a6db00f49b6530f889a4c3a323c3a90c8d4fd6133935aa5fb03ec97e52f987524be2888c14d222147ee8fd8338a7730e1c9dc53f38dda45b289fc651227d199e317866681e303c40eb53f1883a115a9f7c42121a14fb6029843521dd4fae90185a0a7d303dc0c753e786420faa9eac43908ad4ed61128080a70712e4276537586864f1223fc0fb08fe4e0a964c467083e4d72958c63d0a75412613d93688b2b00f49da42c78a42165486c42c3807e4dd20dfc2c7058600c40df4fd384a24ac276fc15925913886132834104ee090269fce211fa63b7c7108fd327aa34fc8d680b304f2412276fc0a51dbd4f962878479089213b2877c03d21dd4f8e23692cca1d700f487553e18abe168a9efc3330cd14f762a487d8a7b712fc8e553d5a7aa3f4a9ecc46724414f5e06a8022a7ab02bc71053d3813a027c15d82bd00aa0ecc86947018972135a345c7010fd61a2a940c14325014f463188664a79f0fc425c84490ea14f3627b86b0885310a496e5103a2060ce2981c42326054f2e22e8482a54b12e495253c9885243429e3c5ab0bce170a8edc7d123b50406026919f020246b29ddc3a90cea0cec3ad869ea2a34eec8a892c2a78b02fc09b519380ba464a934c44924d14f0e07d811ca78309ec9074f89a3c63e2231fc63f01ca4a7a8abc31d0cb50c6618c85850c461b6c8ab53bf8c6211ea9dec61f0b0a196a9ddc62305a94ee6190863922814ede32b8e5e82d703740b553b5843a07629d9c62d0cc94ec63fa92f2a75f0efc35953ada40607729d5c0a51ff54ea61df92ee8c8f19d432353a7864618f40e682eea1db10cc87653a58c660c9c33553a3864e18cc8a04f939f263db40a88ff29f2705140ae8f92a2f71dc43c44101877a01ec03e810122f6045c0f58310a74300ec08e539f83ee0a4a9cec38907d14e6e01e82d9044207529ccc31123ca0d0412045fb82d217ea9cbc05900454e5616c822303a94dde1e49376a72701643f3841502e611dc27642e9864a0ba29c8c01902794e3e029807ca71b0d24120538b808e43429c4c46b09614e1e14292f4a70b09640475383a4ee11c407451d3802e474a9c0c01f0a8a105a9bfc44b26b14df601e9142a6f710d49bcc053082d4dde3428370a6eb0b840ea537384ce44f29b8c05921d94dbe0b491c8a6db08440d481d48f93026c04e817304da1f229b5c6870b5645fa9b4c34304894d9e2169196a6cb01348bd919ea6c7109c02284792476101a9b0c4bf029204a29afc15f0a1612e48fb535d80660fe298bc477262d4d6e0d58343048d4d660228408a6af06ac120535587f21e8426953538eea1efc2e0535182ba4b4a230c45d02061212061c0c308c14c4e989808ea69f1e7c9a6c77107ed4d2e1ed821b05814a0e02d9282a693195c2158a7aa68f06ac0ee5345a38609aa9a1c5190a1a40229a0c05908294cfe19583e6a67b0c1c17b8120a50f005c943533b8042076a99cd28700f14c862269302a63711e420f8a72a2c703d40624eb98c6e1a424e9c3c10d65038e0718eaf1d7214b475d40e381c614c429a8f1a81c73bac2978ee881af038c06b802292ff1214432497ba64225fc2b5897a937727444e7857713a504b605d802f025a458c04749b7a05a382a4dad31b1c0126ce4d989c9136e0d444df49b3936626ec1ac89b493670d541b289b2939b29e453e85bd13994cde2168427211d4cd607c80f500450a36900802285130a241468310a66707fc4ce53318a6a14bc715532fa2be023a996c0ff00451f2e1f787ca982330446fe532b84be097480d502da05a411c12c9026a05b094c127902c849b09346fb4df59bea14d472f5329877a0ee412446ff8dfe17f298ec047089a025a2c0c58126394c9e12b825104aa37a2961c62325854c962b9891ca6471d543f553218b0a15bc54745878ada160c2c389a6a63f193c32685dc9823096c6f34ac9807e039a54fc52d0a5e3042432c86507fe) (ReplayFast.packedGroup 6 0x14d4019910f04f6151c9ac843f089252ac75091191d521a0474f5543a20a14d4a738e9eaa0702bc051954d00663a7caa78e93043e540c047870b0ee24cac74e5503aa9e3a4c01f8b95173205040b381511d2e3a14134954305c202fc09c934b077a5034a81554f806644143bb8711011e059c0a88e970bf63a12aa6c25d04be3a4ca3e8e96aa97531c0ed55498a0a115aa63c2c9298d551e13d8248a1d3057475a468b80aa434a0d6c03f05c243a41618021035a44cc077467186e60ddc073445980661ddc388808f0eda1de404283ef0b565164a7394a1282e52ac33884590c4e0db4345554584c60aeaa9fd53f23f1550e13482baaa83092c12f87e307be32f2a43c5ff0c121934a43553f850a09248f782650cf60d32a85c263057953862ff860b0c96150c2cf54df8b5614b42f391faa2bf53842168423215d42fe12590b584f20aea264c681006602141f785ab0bd2542c8bf87b70f761d443b884c907f142ce29a94aaa15b537c21684232159359e13c920e9ab742cc6b3841f1ab542ce21690b2a16346448af914c9aaf355c21584212159355e85f841f216935468588d57085610846a84d57a162358420f8d56a16310bc2168423216154f62288750aa5b113ca96553b8d02542aa9cc26523f154de27985dcaa6b1dcc34c80d08b4b150c2d25533888e54c688384d88833014c20c552f85920c42a96c6810b5602141f7850909724a9497187b707ea549aa95c7bf2a4d153e30986908a6f14dc2a781b0a8fb087ca2e537d843a4df2911d47d06712cee911925896732cec59c83108b6b1a040b185b4aa53042406855278b5617a42e055258b56179c2e055238c9a178aa8ac26504f647e415c81a72a29548632b89ecaa3f14d429690248b6b16d42e0551d84ba097c756551b85b60c42a8ccd1108ce344aa8bc6070cd253c2a8ac1fb28f550860199420aa27098c12346838bd216ac34155119d663ad4a7b8eb08d071a0c0b0917eaa1f0b74941550da20a497c736550b8bd21712738d50b1ce2507476b550b82c2059c73c55098a6a51662f49458a6cf058404750e984d24d9a04bc08f21d2025aa83c60b0a75541613d94f28b2316ac2f385910b82194c33e86faa2ef16ac2f39176aa07464c18855018b56114c2e354ff88f24e0a2e3c0850eea1db43bb87bf0ea21c442e384cb011d53f629483fa8b47168ca7dc547261d53e60b9931c886f10dc9c754f780664b240b3932ea453059c91454f5a9e218d42d454f384ca0af2a78c5a90b4e14862908542a9df154488754ed8a8e443aa74c21f29d153ae0fa92fea9d3098c16054e780661ddc388808f0eda02141f785ab2942132ca5554e582ba477aa71cfe708464d64147926ca9c3357c20f8d54a9bf357420f8d52a3bf1a048ef54dd9e66119c79a54dba00a4a9480654d980760402a6bd42700b200ec8c08100a87b0b84a1e4c61a84e3182a6ac50f09d91c062858700a9a714a49a3510b8b56179c88554d18a5a00cc2f3842127b9523e05e948ea99f058c340917ea99b0134875539186864e4237fc1ad00450b5637f82d4a99715fc48a54c983ee157281ac24f2069531e1908310a20714c48815117897e445aa62c46725464caaa0ac44f282952fe99584bf297d497e01b925ea987043c0a680caa983030423854bfa9421db23c2c5ab0f091cb6a5c872d246152f68c185c8a97705cc3f354b9897e11bc0a684d4a96f0b7407554b588ee140aa59c2550d0e1722a58c2db066952be343815309ad52b61cf823d073152ae19c91250b8d52a605e8022a94f011493454a58b564a92a51c725252152862d5844b0ea1527e2d5844b0f0d52762369280a93712fc969549984aa1a1c974549788f2449aa4ad25908de0564986d30d0ee5524e0bb84c109dd5246237846d1fe5523e05f818ca91b0e1c07551aba3ca090a1e4c3c92355522e1e6869d0dc117162d585c4a2cb0954343815f22c952260d5826705b20772a43c6970de51796326864f051e1792a42c5ab0bd651ca14bc44b052d520e25c93e4825f008405c812ea903060c3f35463822e518a893c10d28dd0a5e2a4852d0bd616ac19c91fb0fb21dd414b9126a8ff00148739360a8fb1dd43df85c8a8f714d488154798c2e14eaa3bc5350a5a3e9aa3ad1550cb551ce01c853504a247eaa38c2c9059a076a424c1a303422122a37c03708da1e5292dc03924b551b616482cd0c0e186429d81daa8d70c140c6546984420844188546782d204f2276c47909d9519607b8310a8c70b74564545d83565172a30c00128bf1de486851e3804602f48f240fd81fa478aa2ec2670585516e13391a2a8b316ac8fd54578292472aa2ac4f90de9510601e82212881514e01081d4a68f099c9a35451851e513e0c1809ea3cf09548f351e983064742097d1e9025d512e25f944aa5d316ac2f592e8a35709542fa868323561712a26c69b23dd512e0a484d4a5ab0fbc96a54498f364d7aa21c1ab288548669e784b90a1605642379218a88f0b640ea41df8426077aa22c0390a6a3f4c39c81bca8870d0c1338240a8830b740ea543f8f7e171a276c177098213b28c2d35f0d0e4612a1dc159287550f605f8169159150ee2379248a4cb12e42859264a82b0224a0a543987720632a1bc53504a2170aa1ac28f25e950ce994818ca3c70ee409a818ca293013401e91809e4f))) (q (q (ReplayFast.packedGroup 6 0xfbc65b8cf5278234142d584530f1233f425f93f519bd132606484c916352cce0ae815519b52c7601983390eee02943888cc502ba023a32ec15b02ba34da2c8c0a51979132626481bf043e03240198591011e1c2c3b8833907f214a48a1803f0cba0294659846d19851976668846d19f516460df821f019219740ad85908cbb33f4a0f816728ba33d2264c0c90992197458dcb1b1a0119761259263037d132626480c90cba2c6e0528cc88cbb06fc0d5825f0496032410f80a5197a550466282c3199e1a046598517292916460ae815519b6517469b44c984da097c12581bf019202141f78cb71a0233d410f93c103560b0c6828cd10b56114c04682c107be341c2f4950319f2011c67e92590eea1db43e687130ef24a948ff931d080e33fc34d8173296906fe0648033037e13242c8852d06721ddc388865d04ba537c047815b02ba09e404e801f1ada54e469b465d8066164429683390eee1c443b68779099206fc0648b1b0cba023a58dc24b04f2484404e8d0f003e010486891f91a35164626481bf019200cc2c88b1d220a1ddc388808f02b605746b48279013a007c02a8b3516662c6c69b4b1d819206fc2c880c9099200cc32e808f0e161dc4a8c83f89637099471090d3057519760ad814502aa342c67085fb19a51646125825d1a2e2c7458d827927a513260df80c9006633c412e91050eee1c4404784c929be33f40b3859119e913260648d0100660324678825d220a1ddc388808f0eea1cdc29a8b17163206fc13c809f013a007c02a932921a647320dfc033037e14b419c87770e2219742648bb7011d19760df80c9196e0324019852d067233c412e94df1a0a09ec3bb8711011e1db43bc85610bbe151c9878cf90aaa197467a816719f91976132951507b608d415d41bf8cba13240648033176e023c3858771220a06fa5dbc0c902ba0294662465d899203246808cb719e214d4882876d0ef216d468294ef221e53ec67c45b580660fbca808cfc8993032412e8cf1037f029465c40c9815e032486b81bf0992197401994df0eee1c440478279013a007c13185910b691976125825f176e09e404e801f00ae01549e08fd1180a302432e4bb784be092c86b876d0ef2504c13c92f5013a3f145f38be9003e015c02a865da732086c1ed82b8899302bc06481bf0122435c3bb80830e221db43bc87750e6e14b401984c929be023c13c92110b22027c04e801d002e010432e8167029e508ca718fe7231211247fe465d82823e6c10181c100d20b4408480e7284916d68fc94228b2309e4132809d003e015c02a91f9180a30249cc83db0579132686b876d0ef2092c12e8279242202747cf801f282647e47d541bf8992028c05781bf1d262e545cc90d70eda1de487380332782098c0d58ea70482537ca09833704be44a474b94431d0a0bac73591111d3d0bae0d58e2128ba083c17544c9814602bc0df8e93172a2e6486b876d0ef21dd437e87bf0a5a00cc04283ef2782098c13a82771d4e16aca6f85e72826097c8948e9705d639ac74f85b5254a3aa4750843f87be146c16081fb0b210bae0d5803f28ba086c1889283295106fe05180af21ae1ddc388803304ba080ca6f808f28f63a9c0d391f904ca52aa064c0af0146032475181bf04f23ffc17593c120210bae04e8017003e015c02a82eb25ea3fac5fe8bf908961324809912b2a150bae5fe8bf90496097c7e693990436511a0dfc033204a51dc12e91050eea1ddc39b8711011e050413c809f013a007400b805505d6506a064c0af006610fc32e80c9043e06fc04f809d05760afc00e8017003e015c02a826907662edc29481d106721ddc388808f028250948e280e6976f4b84aa5468ba84a4cba0dfc279087d0326057843f0cba00cc0df868b0a6a44143ba87770e6e1c44041808f028209e404f809d003a005c02b8041239a07ec11481c100d20b4408480c901ce2ee45db91f503a5473604e8055002e007404f814105760afc17581d3284a0dd409e42eb85d607ec8bc91cd03810bae15d82bf238a039c93b832105d51a2e057803317a62f547d582850522463404f80551f461a2c3bb8711011e502c0b3818123ea3e6c86990b587b60afa345c0af216906fe1f780af087e197401980850b5606fc3458535220a51643b687770e22023c0e98141284a47aca6d8bf187be09e4a79468b815e1166794941d1f4506fe057843f242216ac1f7865d00661a2c29a910528b21dd43b687770e6e1de438881bf011e4814a73937f200a2fc45f78bf30a96116413c81c1013a07ec02b8055282f44ac15f5205828202147f392a502a23fa48e48f6a8d1702bc01983ef1f3e3e8c34590b5a6563e82345c5ab010a1db43bb94a1254a1c4425f8fa5011e3d8c0a091c88cbb092c12e865d043e42d232ec65d17a62f5413c809d0d160aea21fc0a3015e10fc7359205283a3a7a902c0a3015e10fc7358b951732092c12e825f011a3a4c74b821f278206ac9a582bb05823a9c710826d04ea0f7c2d583111d5217a4a818e9b0896550c3ba876d0f9a1de42ec9205282e1a6c75084770a0605cc0bf8e9f06323a12aa1d25f1d39540e0d5843311e20ddca89443f814602bc019954d2a063a6c21f8e93043e550c047870b0ee23a7c9648e9caa875174a55ce9702ce3a7a21fc0a3015e5534a818e9b2a863a9c882876d0ef2) (ReplayFast.packedGroup 6 0x168c01985a90a521a2c19c4b1d8ce20aec16083b122564cfa2d1c5a3019209fc01e822b086e10e49fb845721ee2ce40408051022e47b44e686ef29d1273690186690c5e076a4e1c26304ee0aea4a9c311037e0afc1da85e08b474f0413f4591845610da264d3ed1f8909fe06492a904fe16440378033163a03240378591099209fc97d80a5138511663bc85a284ff1644037803308b213242c880c9045601bc019803b04fe44143bb92150e22023c0a084391672020403e8117003a3d9ca07813d075e4802264c59112a62e744e680a509912e760378033163b441405287770e22023c4eac15d13a3056c76b49cd819200ec4a98591045601bc05284371387544475649538b2201bc019895308b31164345910488b3164422c49538b220324115806f00660fbc01d827f220a14d43b98777086e1e64388808f028210e487b84571672020400e80510a0a04248f68653274603bc23184b71d3a3feca808ff284ff032401d8591045601bc7cd85b51f3e3e84a7b8fa2837f09fc0df459181924aa412e806f04be3e6c175c0a52a3901be06492a900dd03d613482e280df03d4037826905c6032207ac06f04d2032410e945d0b2101be4a980a512a601bc07a82eb0066038c19c87770e22023c0aa815d1cf1254e01982eb01ea51dc19c87770e22023c3b6877900de0fb40648265139e254c4e689eb2836537c2f889c3283a052c801951507be41247bb49c39e7a3cfc1ef951492a7099401982eb01ea51dc19c87770e22023c0378ea31cd6537c0a58ea720923a1241ac169226911d632b847480df01bc052826500de03d41f682eb019200cc0718339139e1ddc388808f02ba06640cd8f0b106a270c03b83df222a27ac4a9858513d901be07a80c905d600cca3b83390eea1db43bb87370ef21c44037808e8473146c22b406f82820fb4a3b803b04ca273c21a89d1139a27ac4ea81fb00ee01bc0de81c12302069c16891f91c42008c0758239017a4efc4f4821513da15ac5fe49d584ca0b0458e83df17fa17c460549cd939a3e9a4e8c3ed28ee09944e78ea31d262e64a6f8b1d1d4e07ec8c591f8899300cc7368155011e1c2c75987712a1903d606484390456020422b84c9173a032421c822b167202049fb82eb0066099471089d505760b044e8827507b616e419c87770e22023c0a09411062203d407b813903a52e760648439045602049fb803b022e16d487b8b9b80a208ac59c826523f2388416091ed24020f7c30386689673193c32585a695170f7c16047e3861e0bf408e467185920b340ea443f87be1f8a175c0c92552032412582eb087e19762b082e3843a5174171443f85d615841f680330a5a0ce43b687790eea1bf412e80c90cba0294064825d05d614b401983390eea1bf43b687790ac20fb432e843f049639b40aa8a8b11da2ce43388ebc967341240b646718ac20fb42968670951710d47588eb325824a14743800d21a2412475e465d84963a4c4e68b3903f619749bd85470b1a179c2f885bd08ae3eac7d68a8b0dce484a59cc9cd12f22ce47cf930f0ade2a1a59cc5b5003647e47d586718bce2a1a21fc43f014a19c258ec03b05722c7400e806d00a2013c3c5952f01cd2c7601d9181163919c621f82eb0ac20fb4019852d06721dcc883825d21d219c447681691d0e3ad425f91cb1d6519c612e8b9b173a032401d803305d614b419c876d0ef2092c21a8eb116722c740fd807729a23af48fc827b057a09140108670963b00ec15c8b1d00f12ce600f804123f2434475e4b1d822e045418881af163709d412142b984ee0f5415c443f85d615841f680c9006614b419c876d0ef20974749808d139a23b47d18fa1139a00ec21f84671f3e29dc02980df00f5273621a865d887e3e7a2dac435271d10fe2268047081243442a3910f1f550bae12580c905d610fc2c882e3843a00f49be81ab1c424e6c0ea82c905c614ec3058617242e480401193f522c5164610e803d087243dc9a58081009e047221fc25d204a0bac064825d049610e411593f705760b0404083db07be10fc04680a51cda0f7c75f8b9b173a0f6c1ea91f904ea3af418885e901ee03d475988f125820ddc09f8e8689934fcca7a443f819208ac125825d1e523e84264846d08e62732175c0c905d60324125825d087e409401d825d049608ac87b82c107aa0f6c0528b9d17364802264d0ff29e910fe01d82eb1f4e2f545e9822b27ee43dc1608e2107b64802175c21d28b906fe1418310819300cc06485b5099214b419c87770e220bac0df865d011d06fe1758033099214b419c876d0ef206fc064825f278234f421f921104f234cc58d809c887f097c17585b501921642175c1bf087e16d4264852d05d6032458e42eb85d606fc21fc26904f244f2175c1bf04d200cc264852d06721dd437e87bf0b6a032417593c1014a32cc6628ccd1dbe54946638681087e333a264c1bf0192132413c82630356027c04e824100ae01541dc8b150436087c59c45b5837e03240198bb70a5a0ce43b687790b6a484413c93c119f202746828b1b808243422dac033176e14b419c81bf019232dc58d85b5278234125dbc1bf01921324680821f162b09e4aa242eb9636097c0648591163606fca2e81fb014a13240df80c9162a2c4c9e082eb199a53446604b1b84be00cc264852d06721dc40df80c9010a)) (q (ReplayFast.packedGroup 6 0x18248a342e391e223bc2b588f284ff304c4e88e9e812b02540ae814519d505862c38a91151a15cc4be40f58c1a01bc17180f504fe05840528ff9014a01bc7e7856128423cec146806f014a00cc7d4925b0eee1c4475e808e8fef158c987427f82c201bc07a8edd05c618342b080331d4a056c047870b0ee20ce4294937d01c503d613f860d0ac203d40b0427f85c61834037803304fe1fdc92d87770e22023c0529001099250742fd8f3a8fef01bc0528fa88cbb11b42338f5e84ff1834171806f00663aec13f925a85c70b8c32e81610fee0294743824b19b53a1e0378eac93ab53b498747f782c21974171824b0c1a01bc0198edd04b23aec0d593c126fa00f410e8f1f0a52075419c863d0eda4a7c3bc87f70082014c8688ef88cbb0b8c125860d00de275432e80a518023cec5ff900124b211bc3b987991d0e00f410e934b05820f541ef9217202e3fe40848edb8a265002743c06f0ac20fb47d485311e76400492c876d0ef211bc2398a77086a3a1a32ec06f13aa0b8c125860d0ac239fc752865d07da038c786846f1db60f7c79085611e0611cc88a865715613b6e73f8f0308e6043453b885900ee0b025e9c6570a3244824eacbd313a939c6237846d218123b610e91d303ae1fdc1689528843709b415e420f8436083c18842e3849618342b0806f1ce223b405180a51a060b8c1464ed784ee4e3275ecebd02b6059c8004ebd9f9e05748444ead9f9e09647d448ed8c1a15841f68e7100de2f4c052808d1f5240047fc925b0eda1de4298846711da3a1e7f6844d008e48fc20494ed202923b601d8053086a01ec47680df14ed39c6125860d0ac201bc786808d1d4a02bc6658e8727da3be478192c90ee6441c8e584bf1d220a340b48e709d0f01bc752808d1e1a183475d925b04b21dcc76e91071d0e472c7814e87897e17ec7484e71843a06b2670c053086a1052306c60d00de338478d4d3786160be408e4d1b9e2e4bec77a4d17a5fe07d41884bb1821e11b4425460d8c1a01bc0b08bb11a2e029479d941d2001345e21c822b0102042459c806f0066092c16082bb06560ec4052808d17fe3cec90090f721de00647d4825904ea3f3c1888ff901ee497c23687730d32032c05d8d171ee52ece35f88de976301bc0198e7f1d4a05545d8808f0e161dc492f8f02976301bc21c822b01023a945d98bb104960aec160832b0762480487b90ef00323aec13a825906223b7407b8f0325823a4468bc343027d304e0ae81671d2d2b2e23c850d0d3a2b2a306c1610c1a304c0378ce1814a403a609c06f1826334e0528ff8982708ac01d806f006610e42da8457010214140848c1308ce0fe43b68773014a1de43cc8fed261e12dc2a386530b4d304e03780a520011836306806f0066304c1fc827f8eee1c44047827f1d49304e0378f0308ce3c325e9c0a3014a340a58ec1af0491275666580af1d4918363068259069e01bc4ea8f1b20760a340518d7693ab183412c834f049601bc0b0803b045610e487b82bb05822ce40408051009e0ec41958b1d182648020b0c9d502c1292634284da8c1b2924306806f014a3b725dbd31f12a52926524860d049601bc5db80a51e352ede115843927ee0b0459c82c307aa0f6c1ef95170d152e6e8e2839e949318344eac0a513a9280e0a28f9493ab01bc0578cca8c1b092c30689d51f9a2f845ef822b08720aec16083b10d1527563068cf501463a5a306c06f02c2403c01d824b045610e49fb90f7086e0b041ed8b9a899340040a88f7282c313240378160899301bc752436382ea4d82175c115242d09fe0ae8f0c82c3028c68140c98c1a11c204ad15d19f901be03792a9019101be175806f00662edc29683390eee1c440478095014a275204ac03305d62edc29683390eee1c4404794df00de52ac04a836304fe05849e08f3c86c703245db806f05d614b401983390eee1c4404794ab19c2025213fcbb700de0324175852d00660ce43bb8711011e52ac04a81b304fe132204ac03305d614b419c87770e22023c037942500660bac29683390eee1c44047876d0ef2537c0378095261e151c8879422812b00cc06482eb0a5a0ce43ba87370eee1c44047827f07da00ec03794df012a059c7f385b5086a07ec4e782b714920d8c0e08fa2812b0ce43b687910ef23f4413d92130bbe1a6c2a3930f1f8a014c21a8457082a280c282847709e6025404984f11f952ede5db80a505d62edc037827f19a62f4c73e94211e01334e0648cd300de338613f828c99a72edc175827f00de00cc5e9815b011e1c2c3b8951f06712ede175827f00de3f346698bb704fe0324037828d84c60a32669cfcd006651dc19c87770e22023c0b38ffe85d70324954825f04ba092c064827f00de00cc26482eb19a6336e10e803d26fa06ac0ea863d22a60b02669c0c900de09fc019825d04be1324175824b051b087401e867126fa06ac0ea94410c7a14ec30586112806090c05f827705192f4e0528eda89933a5c7e68f9b0a5a13249e08339008e3f44a2f876c976f3ce4a108ff68d1700ec03e928d0101168e01d805300f2008c08a8117251509fe03780c9006608ac13f803d0b4610e487b808125322ce4028804f163a092c5ce85a90d1614a419c8777014a1c44738808e973b0ccc08e468b80de0324115827f007a10e40408b3921ee01440278b1d0496) (ReplayFast.packedGroup 6 0x420c69793511c1d420e8419063019e3d3c61d8c3f2a3a3b4c0528e0ea107420c707508789724b9ca24508388923f0405780a51a5e3b4c8cf905902e641b49849076a05749ac98040cf819e416261ec85d1046161442f4c39a4860ff20a5c0bb006e052c89d935c8cff107c982431584ba37d2067ce0f006e3f040aa907708de033c83e92c7287612e4052841d20da1e7c9698ed30856043486487190ee234bc026908301a2453487581b92055033e83b8e0f1f820c54836842d0856107c697908320c60c5420e8053082a30f461c80a521d63b4c81590870fce4ae412e84f5019e3e1a18ac0a5015e3b4c697919f257205cc5e18f8685ab3f040578d2e825b043494040cf817612fc2378163005e46446fa812d0f1a1c1c385870d0a6614d429581730e32441c27e80cb019e136423b8359062a19fc1f982d4a2d3452c1244a198ce61a2499191688e9f0b2419183108b270efc92a43d38b2649421e8c3d305e20f421b5c36b06ba285a1b0c6230e9e4b0a1a9c35306ce0d8450c5137a83e44dca118a6aaa270be41858120aa234aa476a54d783fa511e10290249ea305740aa8f50a83f1a6ca23534b8d8a507a92dc42124b50ae613282b8a53310d4a6b4a9984d24d2a1ffc3ff15311f5694c87d4a57702fc95d538d87524e3216fc22305bd3dde0198f76a99b06aca8954a78872533299bc63108b94b7618e9336a52f040ca8840ff81fe4a5a3e4c44f0f9145f6941917ca08f112c96e4fcf884203d270ec427294d34ee7e78d3b208e02cc70e551d886a5362a8cc17528ff145423384bf23961e4ca3f879aa41702fc95d920a9dbb11249844d3b9dba546469d4edda5523b7470e80a51f9d54667e780af1c394e262839388aa2f10cc22b54a18a3634e298cc79127254b9e1f894a0869306141a493fea59f089421b4291a31a0a449734fcb8b564b3c8784ed9879a34fa70cc5ab263134e670c8fcb014a3b6405780b31a715456081813ea08b070c93a4d39a08a4aa469c551189ea493a824c2652091131e29685ab07de1ee43b78787098e5492a86d0b91eb2432485b503584ae40d2a85d50b2a1a297436a8ac4aa1b1aec3648a5aaa172af452b86bf157d540e13391d6aa0327840468904949b511ca318a4c90a3126c42854fb82ce4222a79c657157553b613282c0a9d3094ca7b54e7890e185c2ad5321a716200640094dca62f4c7498b9320a9c717cc55754dd8bce15242d5844b0bad536e7238e251c8a14b42f983ed266637baa68d1330c76185c23854b59de2108478054aba66237aaa54c019003a01f2816c97b2059525e12782572071524629a90b0a8f7519c713846b1b45519e23684671b51518ea11913728b3508ca2c5447a8c644dca119446a8c71b0436486bb14d9517e30b90d4a8b31b5458254238db61b14a1154478d821ae453450c58d9a4312a11c6d11605507e35c86c314c5506e826906508de3d22862c583094643129f2c3030c36121280ec6c10d92271a75ec9c513ee1afc4fc4df580663af24f4c9e91be93af675e808e93db097412b901c93d314b42988df6939f27a44e7857113d94c2623c850725924c249c15239a4d248e49f25413a86204eaa08c23d013d502e2d585eb23cd500e0c184fe8a4b07cc292855aa3c706ac8f153dda552183291dc45108f248ec99053d383e6008a9e1c32b2785482e23980bf28c603249e4803d240211cc05f920a819317fc06453c98c36181c23853bf924e248c361890aa72f4e5c9df8a610d922b8a9dfc6c70dbe29ba9cbc6db0db21b0453240f9807e0b840ee40f781ee03e404d411f8616047a9c7c09d077a026a7aecf5d2836377a7aed38f1c9e05547ae538f82b205746d6538d8cea0cea9c2c45f01fe03129b0c6310cd14cbe1318670a55b016420b4c35986a4a345cf529f840607fc5905299859a0b3c9cb528d859a0b2c933521f8d6a1bc2473c2cd0596091a467c44509b11d9e16682cb2a8d1d8e1ef83968ce30874338474d859a0b3c01d921e8c4f239c1ac88ce85af189c33987670ec61d343aa82d722d2031c092816ca51703a419280ee868f02fc1a39466a253057c8945279885a01ba931c1591c4d0b7e16f853903ad492e294803f2495496ea6f910b0002517c3db4f8f828a3e3a925c21f22854816a9a83f89d7b3af438551ff830613f221fc269087d47e602293c8a39b09e413283430481462e3bf87ad09d546260c193fea2c702fca334429808a112c214515da55a1f028a9d0d72486504a8a3c6812a4d44f6925923084130c7410451298d0e136a890c51b1bc943be25c9362a1d317a434e887e8eb31d648b44869800249a239cc42510d1170e39c85c2a193058c8c89109260142260189384a0770c643cd4fa7884a49e27cbc00f21a13e5607d84889eef00c40178f40898f131c1fb47c78f8a1f1c3b7877d067200048684bc797922f1c1884f678a6243227afcf5f1c7210ac7194f5f8842107c7224b518bce1f625a7cb51169e0c42568c69d15a119c601e86709e7314c49ee4f1f88f2499275ec77107f53aee1bb817102713ab62879496828f386c0a38dde90d3143c4344a0382ba280a743c15d281532360a28f969917322c646831099d72ffc600831099b75244a6e4c1381ee06324e8c4f509090dde09f813906ee0dfc16045a58c96193c2ff860b0b4923ce132824291df)))) (q (q (q (ReplayFast.packedGroup 6 0x51c7158fdd015e02946a481011dd1051e159813705da18f431f82e901ba035431986390bfe03c419282c902424aa40c593c5028e0b541d882b7029d0b5610a868a856f0a541d083b507b20b5448b891511fa431448c42b385660bb20a7d2a9117a22149ee82b6828f053c0a38dc6829f053c7c5815b1ee1053e0a781451f990bb6176933f064a45041ae89c28ad7249449486c11259159e9df85670da61aec488456792521b64487435d864a0d748a042d587ea240445f88ff120a234c36082d485db0c948a082ed043a0482176c325026e0bb459c8bfd02424aa4207cbaf014a2e021add2a902410bb619282c907b20bb4345927c856f024c6c841378ac24e9409b41618aea05842c385710b1226920e8c1d103d2226c2b5889c83d3161499241d1913e248c2b7891e83170ecc0c541cb91a215c446a41c78c9a0ed4a634137856e04dc0e582bb03a20c9427481c70b0207a40fc8ec105da04dc159c2e70469081e18e820722aa19120f4c64f064a531c1d981e91d8204720f4c06d081e027c02f41cb83960adc078832505660ec42bc84e90c7a0bb48b880d503d207d4a6385670b0a15cc51d89ef06b624722b3c5670ad6226c4aa835b12d1159e44e896b06b6255a0e5c2b70ace15e40e584e88af30ec432781f7298d072e09b8567056e158419282c90c7a0bb406a85790aea072c2bec06d024115e632781bf221915d60b0858715ee15d44d64567826e03c42b39356831704f40c54567856e04dc2b083250592071c0e8858109d2193c11a84e51d82103c4a9855c856f04dc07882b686b702341ad8b62856f0ad415b81c304810dbe2b38579151e15dc546435d843a49f211ac3250239079e0378d3a836f0bb430280c4826f0c948a086030bfe0ba406e80d527724e8c9fe856101e20b241b794c722560ecc1da83b1026e22241258235036e46942ac41b7836e079c51b891315d22bac576835b0d7234fa0f3c35d0ae6259c44c895d1342268c339835b03ce174c3a1435d94722bd44cf8917141e2bcc339835b0ba607943a141b786ba34fc0db85690aca227c4b68933011a049c6dd41b7836e15fc4d486b9135506de48f89a7011a06dc6f44235864a450430182e901ba4e8c9fe8561046a223403b857d0adb241c2b68ae70b062ba22b6c5710ada2bba483ca89150a15ac543457d8ffa159c2bc82e3032624fa2bcc5790afa2bda444c3b5064a450430193a327fa158444482b7046a01dc4dd888d139e159c2be89f0911b484c86c4889876a0c948a0860327464ff42b084e9242615621b7c32505d2035407093a327fa37f427284e886bb22241ae836f112615fc46c488991120d6c450857f1251222651e856912dd13960f984e489d3266c86d8aef18762ba2078c3af064a03c48a085ff09d20ba2443c4390d1513a6a6381af064a0b2409092011d8113960fc8ec089c7015c04e41ed82be096c3438f4e81e30c941d783e30356098c0788b1b11dd03c619283af07c606ac13181ed05ce138c07881cd09ca2c540c744e5875e4cfc274851b09c913a619283af07c606ac13181ed09c60b247609201238913961d7832507c6193432581ab04c607b4173933f0d2e1bc2078c3e304c603c49be917889c7138c19283af07c606ac1318b1a89c70c941d794c711de17fc97b82ed22e244d2270c4e109c6241c274891089c71394271890889c3222444384e1111909f602b827d01313dee33c92f69e87103424345958d0e0594237890283db0c9417681190c7a16520f4c1cb27f9047e19282c90622085408f81ed03d23b0607093d69bfb07b48c34d1d8eaa4e323a1c3a5053209cc19d87570e85305e20f93d924d649a260ac02908d6530a4bdcfaf208625ec9378ec092f737f4961897b1a3a37f40ae8c17182a0404a6c903d007a3d0c80d846f062a34ea68ed255207e34724bdcdfd12f612fc7bd92b9258525ee6fe903d006634ec0ae904108ce145496991cb0f2634743d2841d0e2225ea961c0af1a394ade2898681285946c634091b0a4df02946fe5255815e37f281fc435207d25ee0ae8c17182a023c052897b1d8200f4080503fa07e410481e841d1a7211e422490431bfa141c25c8467261200cc3ca879303223eba276c50f09d9469613d8244a30f07a401143158a6a0c52003c2d3000d459e019816724e14576019915d221542f6217806ea1671f9c04d80550911070631192c303774adc3ef40078382001c0dd509d85ee4cf49375097a12e4084a238d12a12f425c83881fd1ad1425e0ff82031a49420e29a852f213941f69829243220913b62608177084a112427692390f520034a515077a30e425a836c7fd1fb9418ea9887bca0b351dc3fe900e9f83119c9a784da9f0f145c28c851121793d3e8828ed30ee611148d24ed3807242ca4a6c94b126e17444a64d2f8dde147261fc6170c0611c261dc56f133d266e4cd8c3b133a15944d24c3b8afe15cc5734a47891e128c523499b8b0a15ac2bb899a8ffb17e47d485311fbd17e6296852f1f39104689f80230822041424442d58cea174434f85f90f9e1ff2067d077019e459c76940cf9a5e418c70780cf1e9e30ec61f951d05a934be8b38ed31c1e495482c908320fa41b49648773220e3f0405791cb1a5e12fc95c8f86a2cf459c707525582ba3f02928c5e10bba07dc2ad5083a0da41dc25c8fc120b2) (ReplayFast.packedGroup 6 0x4b7445c42f18fd61fd4164832501ba0d3c1c38373070a0e0c13e86450d6e0f5c37581cb05e2228449690e1075219d434f85cd12410bc63f5875505920c9406e834f070e0dcc1c2838304fa191435b83d70dd6072c26787eb0fea0b2419280dd069e0e1c1b98385070609f432286b707ae1bac0e590e1074e0bc448f892b0752173497942f18ce61fac3aa87f10fc2187c171865b05e20cea171c58305c5072e45388d711b6237446988d90b7a19bc1ae86890fe21f8496e889321c20e9c46881cb05d1133e9c688a2874b0e9419d42738546161418e840f0fba1f943a0873d04e628042bc8a3d03ca133a139c2a30ba2078c1d582728aeb03741c3834f075219d40b592f90c8e1a7c09284dd028e25344a585790b9a2522207c0dd070e0c9431082ed22ae15cc57c83f5911a04721b7c6750eaa1fd40b592f90c8e0dbc4a243a780ee04821b7c12509ba051a159c0dd07ae0f7c1c18373035e22f4a63427d81320dbc13e4241910a37fa11ac5751c4d06a61da86b0826f0ec409b92fe832700dc8a6846f2a69062e4848dd524c6368a0a1c1d31222370c6d481431bb5053e70786811c1502663228098824f00f40d44099846a0374170840f024e02646f08dd50a6a373a04cc40f01ba08d41708099024e064c19282c908ae062c1eb86ef1112531c090814f0d1607bc0fa418b864a03741c38373070a0e0c04c840f046a0b8448a81270326062c16480d522c6480c15983d505aa531c12083a70afa27a21d3cca10152361a159c3eb076a0ec41598deb1b7a38b47188dff0292094434088b885670e9c15981491b9214d46db42b38566222c45583f51159222e48982990b7e230c35c8e66874f382c29a8de683170c9406e8373070a038406a83b30316531c02b83a683272e145ad853516cd049e06e8385122a08d4070809905c203542078373064a0b2413e81211122062c9e281931baa37646da846711fa25040938a2c8327064c48c8dbd1b0e05240ba888a923324642338dc0832723f40c989409233052447e888b08ce05d46c54915813208d407080dd01aa103c1c28373064a0b2448a8b7b1bb6458c6e1827d02423904080818b1b1a05d449e89410946251a48ac23501ba0b842078e511c4e14d46f849138532282c50288c5126e0fd40c98dd4922324448a78d9a922305640a48d98921324247aa81551fb124260ae81631e5d132650184c8881f0c94207811c920f02cc7ee48f782c60c5223ac25d2921103e23a840f013203741c28373064a0b2407080d505c249f4448818b11ee147448383d5233a0b52483c09901c249f4164832501ba103c170889111ee0fac1d880dd07060dcc12248f787be0f5c44485a30b0243840fa4891a552013444883d7111243cc04e4891a5520fac18481008ffb108c0374629823e3edc0578d248c4b18944848fb68c4b02940598ec88afb434c2d444758132115a207c09904fb18cc32580dd064a0b249d2866907ae047409094c704321a2a04cc0dd07060dcc19280990c9618cc33483d711ed0906120827c86b70d6c67e80a31d3d0d6e05280af198909062c3818a823f047c05a80b3194d047e6ed80b119f902661ad809901ba0e0c1b98325024215f408e807700e610e421a80d504820f5495482bb0af213a4207811e84830fac1d8938f0482149427483a18b46382214fc21107d5026614a835b01ba0e0c1c28373070e0d3c192811d02420fac170807700da0e841d983b50762026423a829e8adb525c483447585320a844b1895b125e22444b0895d12b2257c31486b90b7e15b214fc439053e11d4056819301c622c223ac6251bca536c6ef8de108ea3752312c625014e1ff474e95211d5124260538e9e86b70c94090807700da0d6a483ce5104a237c247bd4c7035f06bc12348bd97e6309c0598b7a9137303c0598bd486b703741eb83df064a047444d888d09d2038406a80230e860d6a446c64f1119226e2d092e1111b1394a6348898b5243842cf48859c06107c7004743985e2ff40598b80881f103c5fe4211876209120d4c2110351191619280e5023918fe170811c8b47168c312c0a701663a8a2d1cfbb014a3b322c4cbf316f602bc59a4587861a50aa2bacf8f1fb115b60938a1889c3327470482031bcd0e9e182830d067b4bfc04e41c3816602b46c6416b874e0cf2078c561064a08c4897807100d6070c01140dd82d6037407887e8899f082c266c06102410dbe2cc93a486bb1884312892885db16148ab42e989461962159c90511ee0fd448d429f856624c414f892e85670a74156893483eb0dbc2b641b7836e13342678ab2836f2a8c2688ad882d7037419283b107c5051e1d9818c826f0ec40fa94c681bb051c06e83250af90376078832509c20c94090823501e205ac06e81b7064a051c16485ff240e062c1ae86390c661814159841d026e01dc2ba90d505da071c895856705d115d627e84ff090e0ed42d141b7864a03540db44e1a99a45021aec455028d0d6e0d794c685db09d458e42e989c2140472e860d214d0ade2b586cd0d72249a0b5c16b01bb03c4192823501aa03749e2835b0315047e19294c7023e53ac15d41a983520762159c14101e20c947c4813d01aa04720a7c9e91c55051e176863d05660ba407080dd01aa18cc2ff82c9028e16a4869822b2139051e159813705da0ba407085ff0592)) (q (ReplayFast.packedGroup 6 0x846022926918521b9427d41e983d23082103c51b040d0796181861b01ba30b4219848708aa0792105cbd9015e2d72103cc291c3a07a63bd876f265630920f2cc2105ea0c0c9e4812110c903760d986190c0e158429e80dd0a62306206ecc31060206cc17a822f253e26742f38b2101ba30d20f0c0af19d507465bf80a517f107360598bea838f00cca6f40f18a164e0a070c7b70f4e537206ec0a316b90356a8f8a9f18a101ae035927c813318a408f8e0480d70374192863f01ba01ac078827d070e026402881c70de102661928099228a035407080f10c7a008c2918457026f10e42a0406b864a037431f83250132451406a80e100d609f406e838306e60b2414f83d5026e07342d38b39298e48049e941cd887204de06e80990c7a04dc2918540826f0e0c1b9824680d7026431e80dd07060dcc19281cd274e035403580710046084429183eb04561502078c0990c7a03741c18373064a03c409b81cd274e0e9c07080d524fa01ac108802307d6148c87c853c83973d7c7154137864a047404c80dd064a0b8409b8121028f10e41f6413781ba0b8407880990c7a0c940e5813707d60ec429081468397182c59c853c826f037406a832507aa0384a63813709ca051e13e809901ba0dcc19285a7023a18f417091bd0a79046635d892a81e3191413e80dd07060dcc35b83df0dd60acc0788147023213440e881cb0c9e07844a889e113ba26f44ec92dd075217349d887dc83c313441b9834f0b7a07a461941cb83a20acc078811909a2051c37580dd07ae0f7c35b864504fa0e0c1b9834f298e078493e806103ca16f40f482070396259451892dd063a16148ac41cb8416187c56181cb25f22adc3ab85790ff245cc504420b8ce61a2450c87f107521f8456192dd131d081e0a481511ba107a6151829b131e25944ad8579277617344c341e592a227844ee89bd25ba0c742c2866f0c3e0ea43ee87e50fbe1fd439e87c30d3e082c2f5868883a30c940908099274e0354070832501ba0f5c16490e1056603c408c84d1028e0f7c322838303a227646fe82a7011a2d7ca6341d181ba0e141c18099274e03540708325074e0f5c16490e1056603c408c81470dd61adc322827d06e60d3c0e88dfd298d07462688651083205ac0e881cb1456289c5188403092e317a0e8cac31542540453f8403092e38ca0e5c3a90b9a4be43ad92f282d705240a88b588233051c37580dd07ae1adc3228373070e0d3c19282c9023228cc562816b131a438455c81af8b9a4eea0b5c0dd069e0e1c32286b701e204641b98a330dd62b141b7873b04fa2b041c189df028e0f5c19282a3063a16140908061041607840f294c70c9e2ae208cc1470dd603741eb86b704fa0e0c1b98387064a04644df8a41148605ac139896e82d703741c38373023209f452083d707be026419282c921c207349d383a7147a038406a8a291bfa128ca63822f0ca210640e88a348233051c37580dd07ae0f7c35b827d07060e1c192816b13fe2c1431081af298e19443278ad315fa123c08c82e103960e9c1178a97083207462018c5e839726c41518c22823309f406e8387160a0e0c4ff8099064a45149d38119036626c403082a303ca081a0d7c0dd07060dcc0d7416b828e03c415986eb01ba0f5c1ef86b7069e0ea433a816b0fba072c34f87f90eae4be40a4815103a22d64a638325061a047406a80e10dd60c9409b85e31bc5074606e83d7064a0fd20e5c27d01ba0e1c2e885cd0396103c50a857915f5072e06e8383070e0c940e58a11135207aca6389f3054e02345af41cb859215e4870896082d71d543fa8574828f03c415986eb0d6e191413e80dd06e60e1c1a781d103961f743aa87f5028e13445818575147d051e55f8a2f0cea4be4323816b024a13740a3894283a32bfc2688aba839703c415986eb01ba0f5c35b864506e60e1c1a783250592072c0e881e90af20b8c2688989156a0e9c0f58a79298e15c43288659092e2a72171c1cb0d6e2af44d78af9074e2a4c25185710cb107a617184d1135e284c5818a3f21c207a457c42e39312281c55f8a2f21c22ad40f4c5d32775074606e83870c8a072c07882b307ae1adc192811d22ae15cc0e884d1111a2ad20e8c0dd07ae1adc3228387081e2af20e5c6210c3e2af2078c6eb01ba0f5c35b864504fa0e0c1c28373070e0d3c19282c90396074449380f111824eec2e983f5123903c606e834f070a1adc1ef83d705920c941c38373070609f432286eb039607444918927124a34743ee861f11fe02642bc81e9113a4e9c1d381eb01aa23c407882e883d307a48ab41d185920c9406e834f070e0dcc1c2838304fa191435b83d70dd6072c0e888b7115a22e445d861f0ce60ea417187dd0fea1a7c8b985cd114a15e445942e3916e0bb444790e1074e22ac17182e883a30744164832501ba0d3c1c38373070a0e0c13e86450d6e0f5c37581cb05e224a4481892d06ba0e943ee85f7114243841d382e305d223d21d2c67507521d543fa83a50d3e23142e6857912410bc633985bd0d120d7430f890083a30b2419280dd069e0e1c1b98385070609f432286b707ae1bac0e587f10fd61fcc3f087550f9e0bc40fd84cf0bee19cc96e83a5118615e40e8857c8bef03741eb86b70c8a09f41c283871252103c481457d85464b742de891f125617342fb44cf916e) (ReplayFast.packedGroup 6 0x2922344d09f210640c233ac08907de52fa338c045021e01a2334c0a71bc119666f08647814e3ef22d1c5a31bbd17462e880a701663a622e8cfb1014a3b0a2e6c5d10b99191625f815304b652f426b463f849223cc86f91da8c7b10b4306463383d60aca318c52d0856488a314c0b319c5188656d8add0da2297a30ac41f24bd183e4008fa68bef07fc79c44138ca2193c20945d395c62b943688a64831f0bec17b818e8ba317444e486b9138d174636286bf13f517364ff89cb0da227f21b0c3af076209220edc3210652076a18bc31706c116f631b84708b3311142e0458389721a0493d457d860a0bdc11b45798972113c971436f89720dba2bac10d096d15c605d8c148a8338547e380af014a544469a453d841e0afa117c32903d608ba1c4c38907cd148e0938de08a434bec7f644e5a2221c8c8a641278496093c12b82531a763ea40d584e50a4200f4093939b17fe30040538ea5235a0ba48cf452184ae4772272c2571fbe14a412b8bff049e3ea4600824b00660a8415380b1014e340c752803d294e468c080900f202a107421a87d90a923fb2268d45d017a51a2251c3452a050f565cc942717d10e9e215925e874b36d41d283a71eca095c7b943a5874a3dc47b484a3074e3d9426883d519bd13462688e851ee63da41d28f71235a0a3c7ba94df24b600dc7b592991e4513461d38f65014e36d2267d38f0319105e70e926b2441017602e8555082d0e961d28cdf074e0f547b244198d0e4cac233930c874b0e947b18db5074e3d9405394a71d09103e01e92ce874b0e947b943d5816236d21d2cdb5074e3d941d280b119bd0e961d38f65074a0f547ba85eb0b5651cc7b443d5874e3d9405391af1d090e9620e83d51eea4bec7b583a51ed10f567b483a71eca2f345e58fd30f761dc496680a71d0a5364791846d1ed90ea699a811c874f3da47b98db5074e0f547b543a787523d8c7b98f690a6a103c6da825d074e337c02990f700763dbc8588f22874f3dcc1d38db4881f0ea47b98f691ee20fb4207841919bd103e7b9840f1eea179c1d48f630a6a10d42518a86881f3dcc7b4840f1ee236d403784a388563db220cd0bd1b69103e21992fb26e2337c8ad8db4874f0e9c7b44403831a0f042f043f5884201ba1eac3a500dd0ea66da8f731ed201bc1d483a51ed50ea67b98db51ed24fb466f83a7a4f23db21d2c41f1ed90e1e0198151097e1e4a1c2c32f0fad0dbe043953c86bb0d7415682a911c50d7644e82af11290c9e447806310250bfe01f91e285db0cb4377936085d30ef491742b3877a5192151c63127bd0a6e01d807a84fb18cc19382ee820b0414996406ba66a01aa139c38125ad0786222850708ce134a0dbc1e1036e2e0a0f0c1b701aa0c0417f82f50606078459f421188464d62103ca9b09362ac20ebc6c110cd06de06e81d700de2ddc5aa80d5161a181c17a861b060606dc22a812116de11c408884670a2a215a0dbc0dd03ae01bc5bb80d5161a2d5430382f50c360c0c0908b6f08e206da0ebc0d5040e075c586842316d1081e06a8207083a09cc10887e7268213d422b421181aa0842139c41d01aa4f949a08210840f2c342168b6e83cb16ac229878e83af075c211820683af2cac20f8b2e83a3087c0eb40d5853607942e580dd2552186430382a304e615044b9937b03a20acc06a85e704fa2b9c2a48ba685672e0c7e78c6284fb179c573854904fa2da20e8d2a903a22eb2139c27305474cbc06e429b81ba4cbc62981e50b961864303854304e6035462889730bce4dec5738549188109ce30c86070a8603740f285cb05ea0c0c21c822b04e64e8404042738c320c0421c822b0b6a4f820f2c1e501ba1d9c62b41e583ca0acc06e92a90c0e0c0417f82f50c360c0c238827308ae146c6458c7118fa19a4647846717064d2407a8c87083e4bec631427381ba07945c1841d255203d20f2c2b301ba186c30384712552185418082ff05ea183c18182cb05920b3c0f293ed0ce2087401e82ed049609a421c869708ae020428d811d267e19a407782bf23da169c0a0943104da176c0b9827305d200cc04787070e260a6c98e82a285d32dbc20f8b6884e703d45268b8a83cb037415986190c0e150c17480d52552186c238835d04e6107407a81e484e7181c17a866b0c320c04139855b0e9a2f045578ab10b0629da1aecb7f18f62fe48128c6f02ba0bc6233831485d3181c17a84390456115c2d4851b0cd10b8e921867e85670acc17482e316d10bb606e821d007a51b2174c2e901ba4aa43b380a517690ba61598be705c7014c21a93e508290ace06e82b30ece3012159c2b3170e1d9c06e42b3814a0a8e06e92a917462ea414fc41f01e90a6e5d3827d814a2f9a139c6190c0e05840fa821d0a79084610880a501462c5a108cb95015e2c4a105c4b92471081e0578be683cb1d9c5c340dd84162c8406e8c0d17b245245ae80a5173d03760f280dd009a3064473824b18622d7429a9181184a00ec8588bba83cb081c18082ff05260792103cbd90b9630d40528b5c83d3507ca318a7083cb0b34165824881bb308406e81b316421864303861b183210b461284711862150c233853514ed06de23381111095037606e8c2d1642181c17a861b060610742198c1d1832308424381e50b3219a410381e927923094233821116ba30c418a8535036d))) (q (q (ReplayFast.packedGroup 6 0x21f624b887c938f12e4283868709a526ce088850f0961167e4ba80e6863b167c18e85a8933b2a0443384ad159d041601081048c7327dc35c89f486fb18e41be490d82d2242a472d2111945238e1f4894114bd13c63d684f08d27058c8c8910909a919e64fa86c5138916169cb85850cf21b743658b008cf316149cb8a6b0d86299a1bec67906fa1a4a368c253133915d628a857482c315840b0467b8bca19ea0ddc6d10375238604488e0820b006408247dfa51a1f7a338c4270ce1161e180858686f30de47bd48e187de2cea3efc5e50fbd19c6014867083cb021c0f245878616161a15bc653056d233682c906c8dff547c83b448b92d2190422fc6ff2541041622f81050915232671c860d211d1b6666d8fd68da71b4c36c46db8db6232449186dd11c5232636f88e48db7243448586db11c122de00c9452915f22ec45b86c3115d017602e89c6918f4e1401146d98db21b7c53646218c42231c57086db14c5231e36a86d30d9a29821aac351118e23341aa88c8922f00cc67645d38ba64d2c57086bf14c12266328941887830f041de85e08b0b4e5c89c8adb0d8a297a1b3c89906ce1614a654367924615ec48b435786a626cc1b38a1b06ae28920f4d41f03d244dc45e86cd14dd0d4e1e183531365273e05f803f241603ba4e3d3f925061052272c33709c9270e0ac89ac937f535c7dd49bd87824bba4ddc4772449133e267809a936f12fc4d8c42b13450bae1758310935f00ec4c349ada29a1e8426a48c58a2a23124d5c46f006e1e4a268c4d1195511a60b3908922124882232c46908ca1d824d4cc930c1a32fa4d3c4bf02a24c4a175c03b05d5269699592431c39268e28a889e91cb1b64472417b82f205ea4d0c1050911267e8f9868a933b059c9bb499b868605c24c7d02b2609263622484790a0e4e0a355c3cd0a2e297a268c4d103fe326a351c6ab0d4614724c3c0bf0045227e2338792913b05bc0774899913a22642bb889e92e751ec7208e2508de369a4b7c6a50a3613fa268d4d709c10a2612f825712f506b613481ac820f0b8401f81ab04ce540c3eb937326da0d0414482e92402134499a8105020d25b6233852d07ed1f4635587d092d712fca57496980324cea4b3d3110ef525960a484bf23bd15d6235857492c73bf49548d5c842f3ad49548d128143085c11480a084b3097412c8d3a92c30b4c69d495f9d8e119c7644501a62a05cc280495d8a8e1772428c8511521256e78592a91ad1256613d911892ab001419c4953a96e4b6a4a8c6871a7d253610e828da8ba0a324a5c34323d1166634385990d3d25260858da6928f3acc9548d10928b0c1445249419282033c1e5897a92873bac95490548d3f1a1c8d0412d82be1a7a01ac035025925061e38ed8924b09a454543618d2a24921a2c28306c20afa122c345048924fe95d83a48b8705441d24443804202f48d54015802a110c2e181bc89ab11bc26a45f7807217da49bc229216919ee142809f231a007c994824900aa434c909953f057e19ec0c18291035124d63cf8719019924ce12e825b1ba524c6327952281434a6c050492f804e00b46ea492d82ce47da495c173030648c41d247239a864aa477145e38e46178a322c6870c890346a0d80d1209e11b47a540d188ce11ac7a240cd81a20014066458188ee33820fcc1f303f2008a0b0c161221a16021bdc3f109724822070c0e1278d0bce179814522d50bce8b783a484030804179424384920dec121420d8b0a0832494cb4d1dbe2df2493ce710cba3d6a490c2fb238d247e7fc810b1eb524762f985eb2115196e285850f1c8106ee30f831b0376196a48dd2cd224a50da48cc2550a45245682690690a6a407a489c5310a6a41fa47ac03324e1093669d902d049a26da478c093247508de17d830b046d239e0538c988ce7018421d433b8ce60e8c1aa833a91bb38b446dc0af1fbd23661d18355079d235e70886871c4d231625c81792475230e20f806e9183107c756473b82ba1cea1b5c28709c50d9e1b3836a917b1b24a2c48b988925352341c02f0d052236086888c91670cac9b543598a82410216bc35905ad22ae01b9204914f00bca6748a5967247b2451c1492a3122860a4947e912b056493f4893885a2ec2341c25f0d0522463259486911b00dca4e488b87e2527a444c251288922160548de082f705ec1d243e789ea06321b9c321075e0dcc1f3481387824f32400c3812a051fe60598e2a8c4f0f04898455f815e3f8a18ec1ef0abd037e06f8472841b0c7410643658b56547c8fd43518c4e0d441b288da8c7f09ec31f47f581d6530407347f382de03aa3f8c04727dd1f3e25c850926a91e9e0b1815d1771055e3e787a702b6057c0ab8da88fd73b343068ee88fcb02c40518ec88b4f08ac2d347e1860a1a9c2ac47df851e0282319c32f0c651f760db8be28faf06ac133939a8f9f50943d38d9b02ca376a3e1cd9f02b238123d3c7a71ea21cec70b47a7a84a374a106d47504191e3e3af83708f13419c78092a91ac11d6e9a687888eaf0cac1d882b3062203ec28142b587660ec404f422f856a08ba3a4c10313a109ce09983b904e50b163a4875505891d362bb81b922a1028694780a087cb2b5c436849b158d0e0e190838307c91d0632781f706211cf62ee81f70bc11cee0ac815f1b411c8e90985448dcb1494011469f8a2e) (ReplayFast.packedGroup 6 0x151c5978dd10bda0ff2597d37b0a8e37546ef87b5007616d46f081fb16a1171e1f780310b56097429a85c6965710ac2168d28802b17b40ff8453010e09442978fcb0013002400a4af182c64c024cec681133a14bc9d98af08df3460c8a345938df2164c37d47b9994232a41f7846716551c5638a877b262d17260238af3247e1dec71687b90a5e179c2e44b2b89721d6a590c5e7155d2c6e23c877f0f324e2258ac047247e2c02589d17b25992b5e88484da95872b0c56b8b03014e3ef412e893a9607029c7d847d38fa64f440754b01883e183257ec0a3014e33ca57cc0a319ed27ee4fd8d1895af029c7cc4a1f885603d24e6c25f011d1c6e9f1871b111924ee2f3803908560d92146c42b258109c66ed8271036a2ddc7208d8d16f6376c2e5828d043e389c0548ca7007a4fb49fb843921ee198471a93b508ae01440278e4d08f2107c7ca851d225622940bc893b057e198c1744661843e00f49f693f7087243dc9da845700a2146c45289cd0cc24f7a146cd8d1bb62bec71381b5043a4fb41468ad6836b376c0da8271838638120dacdf11c8236346ed8e5115f206d413884330152329c115897d99c21644040837381f6121401d8605173a53c2138ce4d1c8238d44f88e26836b39442298afb27ee10e411584570a36389c72a81b5083e38d4670937b0b2211dc2a3803b04e236a20dace550bd200e4a84897d049606d41608a1f06e6091a57ccaf915f702a46534af99be23944727852f0bce0a547208af91c6a10d471383ed08562a1a57ccb7516f210940f18e2695731464a004a6b836e2d923ecd3a50b3646da3a2d3350241072e55c842503950ec612582ba80d70a5406a821d007a098c0d58a6b236e0b0415d860b064201ac1d892168bab02a465243ab9956179c65642718bd2146429a85ab021a11b49f187750ee61efc3e687992a4e175435c84b2840311b448d41e38a6200e42a4844b0b56179c3e3827129ba48fc3ec85d50e8a0eac0f1804904012bdea2f90d895eb38e46f68e23157238ec709803904b6537a3c0ce2b084a1e047184af3884a4e2a569c41f13d2397c6d78ad31bed0bae4d78ed7240109d60d582632882483c13b827505d5246e2f5891a95df2bb467d8fe508463f5a576caed19f210b47ea4aed883e109c67b4aeb81563742574c051009e2e744524ae795ca329471284231c652b965728427085a388a572cca3083e3282571ce2d083e38ea570cdeb083e37b2313c62709f92b66655842d1c5510c6218842b085e3292218ce250862328255ccf5f1c451ed621a93ed1571189e31384fa85331f1c92d829929b90ff629881ff0f6a0ff256bcd571b1a393c6d48e411c6a51ec01b924527152b4e9c5803908da30e2138c7c729ba112c2f385490b5617541d5923f008e012c13847c78a5a1f1a568c43b08ad1e066c38e2b2716152432b87810dfa162c294937d29552b3ea138b6a958f4e044d74ac3814e3eea0d6c16903592b0625c89c282cb096c237816514c12aee88283f7157637c246bc03d03560a1c3eb82e88b93235c2e48e1092db380c4b68e08832b11bc0ca45c984b61722258c46709612aee2338dee939f05a44e74ab993d20fb454f8a8a956f14d451e4ab59b0609546c247fba64e3042232c4650ff52ace0538fb48c3b029c7db434182824aec7c442c784ca0d048d242c388d60b4c086861c81f303e416382c28f0b12fc3c24ab183560dac133948927312a8620692328297043c0a54a9fa8ce369c2378e4083c3021c0f0463fa65218fa0f3c1e7193d2a3e086882e951b18346554a8b88e629da542c03f130d0b7e0d584a304ce0b7c9cc4a7fa7823432503c25f140d27ee12f8d0a805300ac0148f408c7318e435d86c113f529ae8a192b1236d283e185946a941744fca8a84848f8b283c505810f1e5514061f884bf010a16ac223872911161f143bd8549208e49cc2ea800d08ee1a6c28049df9666058c668491f923e04444ef49518d02254249ad44b253a4a0230ec159126a44a216fc2df0c3929969e08eae94c74e044c34195817600dc25f8149135a453488b81952275273e17089ce94c31a1c52fc535259a297c3ba8445287d297e95192cc8767107c8cb43af875e0ecc9ff48cf8d0e1c3c38687bf220e233c8f345c78b8e4b32129c25304ae34ea526c4bf1b89032e06594b88bef10842fb4a49a76e391a521c9972406447c8899338933b195c2978aee90fb267424c887c948314bc9154a3f88f22b4251ed353229928ee0b186812322229c38684452a6128e688d8eb8946f547c1f68af0868f1a541a38690946b0a240e34a33a5f6397a518d51f2955231e20a9381118d032e25480ca945b0fbc2339532945700dc21591fc945310949904a27807a48da512c42b143714b447a4a198062093c04743b5876a487a50ac23b004516ce0008c1683c3078402385b29427119c9aa4a11885625b2507c11114173ed4691810b1e91281e0179366940b4bec7044a03a0e24bec83a4a01a84e310a4fbc25104ae37aa48dc5ab12350b8e17186148cff119c33f841f248927d6147919493e706ac91649f1883e41f24e3c467259a1e844e343b58df60ed437845b38b660dea0f0c047010e112420f867f06f649ac0f049efa5f6393a4e8c5f313a1277e0878f3a93b34aac85944d1a9ae13422cfd13f0b3e03ba4e8c52f2665)) (q (ReplayFast.packedGroup 6 0x45442ba41b58a6a451a049c6450372024404b81b50a2a119c04981bb193632b422985ab259a25f43b98c97220e44a43c041bb852a06dc2e58439045600ec22b85911672151403e4093837202440da8467012e145432283ef08e6024c64d8c950236043442b8cad02b2043422980870b56033496f8cb10a3632a2049c22b087202040848457012206d423380970a2a15840dd85d91b5e024c0ac8ae319c203ec9e18b9d058216a4294826512c2064a2ecc22b087252a4040845708a616ac29a92cd14c625f43ba877309721efc8839147225207041698377116653b2169cdc50a3637320e0d4a11a7d06ee04881b508e6119c04b83ef08a6021c6ce8df702b216ac96f8df30a3637ec2f48681157a45b4a7a409382b2043401c84670a2a114c1fc89ab292a22ac3ba8773088a12f416987cd0e5e1e642ba81bb03821ae436681a501261762322c1b90122025c0da85150c8a0fdc64d83b11146325c65681ed0f0317ec64f43f78122025c0da851508ce0fdc8128e5f14c64b3425f87731b8e441c89485fb1c350fde4f483ed007602440da8467012e172c21588a307ee1db43bc8af30f0210d49bd85b514ee30fc86c47819b7e17ec57a46458122025c0da85150372119c2398645192a32ac1d8811b021a0e9c76f88570ee632a43cc851b1db632c2322c5c91cbe2b4c21587b51c75172604881b508e6025c28a83ed08ce27a455183ef08a6021c2d585c91eba40946d692df021a395c066851b1cc517264f483ed08e62c8210ac4672a3e1a1c3548fc1085640920dcc21503720a546508a6b16ce09d610e8274842b06e414a85cb042a32845358b67007610e411590f70b22115c2a2c051114a0bb634594a900760ae413b93a3057e0bb41d7889c84370fc404381791e3d08560dc8933194237ac04880970a2a00ec7158b67052a29ac2e58e2d0436388c0298ce126f61f1c2da8545090208544c38e211b7a1914708421b9c5638b42f380910b9228a43c0826507be086a4bec14902ea40eca2546458a5e179c32242b985721a2a0dcc1b91942172c01e821d27da01ac49fc43921ee2ba49da41b99266328404880971b46043428a8deb28f611cc71682c3019a384471883df037208aca7641b99c5a37ac1f68e2b26622c82066c1590b5617a434092c50f461e7c3df87192a7617040dc80cc9267024413848e19a2e551243ec42b083e417a3e9c43927691f1e21a805319c24dec2da8af700f51f1622980870b561a1c516475b84963b4a38ed40b0d0e418a376c0370195122ea38848a87fb00e41fe429788420a5a1a0c34102ad1aa612d8a608cff00f4521467b80c21f12323c41d10f9187622494fe87b314441ec45f7932e1f4a2c3c4210f8d1406946867a805300b4014445f85f2161a221d18108bd0dee224837a87b317bca4543bd859e110a0f2c5ed0bed032e2d5846707de114c04384bf11c2053405d81e50ea21c743cd80ca876f119c1f7875b0ea214b43b6932b15190ec62188ad886e71314553417b8bce140202fd33500bd04fe43280ff01d9025e58983b1126619fc30e8453012e191c5814097876224cc589861d08a619fc2b08097127e2b0a04bc933076210e411585a50102025c67083730b21025e1d889330872115c28e822b010252a414a87dd162619fc018861d08a6172c35486ed00761a2c87b83d900820afc160826d077a0edc125813f074a05ec0a880968ddb34dc452827d0dda1bbc15f82c1047a092c132817121923cb40ab83548cff18747d28f9d1f5200cc33f8f9f07de158404385ab014e4a947cc879b0c7a4f6467881631d0e014c9fb89af1e5118767d185610c3a2cec38a822b086625f2589c3b104e2373c6ee84b91baa119c6f08a6387de114c04385ab162524ee7dc867f1f651aa67ed8b151fd10ec649986a907611c567ec863d19f91aa622986a90e2a2c0c30e8647966a191a38ac6a90ac2114c49d871514c62b0e7ef863d1a05298e229893f966a2be238ac2950fba158421c822b08ae1694040851b127e3f7c80b846716023fb46708591090213cc01d84730e2924fe018825d166a16ac7f185e90d02229c8bf8f2f0282054449f868a92771aa42b08fd9167618f42198cfd0456338422b859101021204279851b007640142398cdb0e2b4f0c2e7cb9d0b9d1aa62b08fa31f3a3ea423380a71f3218f40378b0119e210747cf822b19c216d422b8081090213cc01d851b08e64f0c5ce8fad0b9f53d4a8543b1926609c46e78dd5127632646f0932b0eda1dd43df876f0156374421683ef16aa2d6422980870b5614d43a89147097e37941d2851b0762545c6eb43b18a361de4981930f08ee13ec27e87150d5205fc13685cf21a60ec249dcdcf1baa09c423389331bc210e429a92cd0eea1efc22b9147224124ce499893b1586298c5a6cfdd0c7a3402531c0a3143e33da49dc93314c624ea59dcfd9162a3f9a531c453158623345978a631fba403c59ac4670b8d298e01885cb143e3f7c12e93c70f6e1f043bc871115e646440478fd51e5e054421a80530076298c1d24b2f9ffe287c7ec493ba04a3e7421580f5158524ce1388dcf1bbe3754233842b00720fe43b687770ef2020c5798dd7165e3264021820300d2043c6cd8ddf1b9e14c4215846707de114c0438de10b5624ec3ad8933097e17ec1d24b2f9bbe3754298803926f6) (ReplayFast.packedGroup 6 0x38bc21c822b25f6212c22b88e914f252a4711817102da231475d8e2902fe4dac45984f704722e7454c8a451c6253d445e43a98be226721c2c0a5075106b6a1e8835070a06b21fbc51b24650ea60548ca085273b6c90d92c483831a1c34081c084df2314651423d9a722314709413b8a521162027c21d087243ac9da8051009e045c5db40cd887208ac87c85a5068a1a2a049c4070efe1e6425a406b819a024c6ed80a700d603340498fb681973f547cf8f3102ca3f1204bc8e719e5024e0668091012e0fdc2a6806b08a6172c043809304de239c09d83a502da050c25f84730b92119c45f8293047a0ea40658267115a049c29186ed1b350ea61f789192932191211ec03d086a014c51388c682770334049866907ee033404880970a9a024c473803d035611cc03585c908ce185409d80cb0fae0ea413780a71bae28a43e98dde8277119c13783f7019a0d3c48c817102ae22fc456823d027619166f094f71fd904ee137940b0f6e029c09d871329f2375a30ac03d04de06ac2e5809126f63384208861527ea032a30ac34f123205c40ab88ad117e08f49cf8185282517265818dd48197029c6e9409380d603341fb8f2b1ba23ef40178093074a032c7d8409380d603347de85ab1ba20fdc795846b02c6024404b854d19e6114c0438fb108e60fbc96f8fb9012616569fa897a81273cac2358dd102c600bc7de834f140e097ca7b942101261c2c7d984a90e324a243ed44cb886a014c56343f7819a024404b83f70a9a114c04384cb07de16541d284bf0b92378464c85ab29321d446e9876d28ba28441128dde8b93029c1fb459587de114c04380bf27ea029c6f08c9916b22d546e987db123252646eb84b924b637746ef8349044a221a265c0cd07ee029c6ea43f7819a01ac6e88091012e15346798453010e3ef42d583f7074a0bcc25f8fb107de119c01987c50ea225ec3b694fd268d0fde05f93f50fb60a244bd8fb329ee3ec219fc15d0f8509861f792b52395033605680cc843710e411c40cd8caa18540358453012202941388e0b0a2a119c2d5821b12fa381c1fb84731b3e1f0c0868093019a06cc1a7806b1b72382c2d5809104e2119c22985cb010e510c13383430526215c417883f0a3609840a7873f145a1d5425e833e819b029403583f71b3e043432a8e0b0b56086c7038615012209c42338de70b92033421c864487ef01ac0528453012209c428a861508ce382c2d5897d1b72195410d8e070b2a379c1fb853514c64b3435c843904721dd4265952b019d165623385151c16273c4bd868722521e7c3b88a111c1210e411c840f07d2250434a82411495024e0b8897b11f6024c2ca46b98d521a0e2fd897a84371854048827107de01ac229808702f2086c93285811c0119562a6806b014a3272322c239019d1856056806b0b3b02946ff42939a6e0a4c18382f7023916660bc94828a9b01ac05480ab8156028c6e840938a361a52035c06b014a024a2a5c1b7164d0b6616c88b68a8b42b46a243b782ba08d2122c26504890eae87293c685db10e422b822b052a035401d868b05da16d44a242599a6e0202104c25913f5024e03580a3012601ac0488097041200fc14a87dd068233dc58c8d031a02183410f947d15da16648a18cf50a52097c04a8df508ce33f21a0c21d0c8a2532104c06b0146024c0358091012e114c04385cb04120fbc0198cdb01ea2c041a093ed15861c546688d010b56277c06592df074a33fc9f695170a364fd4683868319e90d0657685d91fd5082667b85d91fb9024e0358091012e287c7ef8cf727da3f543ff8a2880d701ac04988848373146c718409380d602a4035809104e216ac0498453010e37541f7932b08ce1dd43b687bf0ea24a9425f8ddd074a0d0410f93f50412375c048827108a6021c6ea83ef0b5601ac995876d0ea212fc1d2846716b20a54535859903710d066ea8ddf0bce14b4a929147098a379428d8ad529a22a9a104c09104e2114c0438dd507de16ac035932b0eda1d4425f83a5254a377425d84bd0eee020c3b987990ef21c4c233842d125e2d6414a8a6b22a61c846ef821f041204240878d9b287a0d046e9420980d6114c9ac854b0a9a2d5c5a981b300860a5403483ab0a0a146c25b8de50caa167410443ab8ffe4c5a1a0c0bf007e042424a841902820d0409c8ac902fe0b7447041b980c2046c6cd847302e2055c087881880bf017c4c3409380d60244054809680d71854049806b1622024413885450a2a06e42338295036e114c65685ab12fa325c1d5821f076e2b942ccc03f04c606ac8db89871dae543a1dbc093075601ac04882710a8a06e46568615043e00fc28a947d2286327c294815f0d0e3f021d5c06b08a6024413885450a2a06e42338cad0b5625f464b8615010e0eac1d88cab076e14b450887b90eea1dcc3df9107228e16642e08cb1193e132c28d890c8c2b01ac65681b9012209c423385450a2a01ac08d8473192a043442b815907de114c04385ab25be32a428d8cb10bd22172035c6150126087414a81b9036e01ac322c439167209d230ac0930b9601ac2ecd3ed043a00f449f406b80d6024a2a2c1b901260a540db8b591932151413a8d9a8a8b024c64c93ed1bae06e42e582e30c2a37743b686610ef22bcc6ef41bb82b2043401b851508ce107c1d9949511561dcc34086870f32))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c42e042ed965e376a171ccdb08d63cba14fcfd91bb60a7c7f342d3814e3efa149c42508563f52137cce108224dea01ac0ad0069090621a9234847b08f40a4815d1b9508f66468e528397146c0e58456844f1a1c0af846714bd079e14a828904aa327a0e5c6a50a362a842ee4107aa060b2c08341c1914238aa0dcc0bf02d2503c3c5803b26f63384327855508fe4aec18841ada4ee11720bcc6a50e7a146c352911910ae13fc159875723e1053e5e983a68277194c378412d8a321882049c479012503c60868111192900d6052806b01e238340788035014a381470585150152119c64e814f114604b46dc813b12da1dcc883912912f64fd470288a31b7214540bc413b9c0a02a464e814f114636e4705812d08ce145421c92fb1c0205e44e7822512f6057c34391291f8204ec3cd41799c16379c0f68682829f09042158a04825b367c01b810d08ce145476f94950f2a381c0a7847707ed03c601a81b7014a01ac0968e5301e239440dc81ad00760334727852d038238d49f6843526f6014c10a85b507da01ec7268227022a05e487083c11279070672880f1037206b40668e4f278214b40e08aba837f09ec4798525221d06e620f842b13de38d20d6cda9021a519c23992c124be370c3b687730ef21e640d68e4f0f6a2ae471a8e55008e49a425a8e4c835b024421c822b25f6212c22b94a91c6a3aec98783c127d213dc4ae412d814a00d4078806b025a39940d6803b037e228c6e581b91cb6231471e8591099506fe20f842b1c7a164473041b9971239942338515037239845088773220e44a42fd8e1e8373198417641ad80d614546d881ad1cb612e417189c31c7a14d49f68df8835b36c40d6841d083e10ac71e8e6127da338411595171bf252a427a871b1d76372a0d6c515292a496433e86870d021dcc70f8e690f32146c1ef86fb0ca615d2096c035014a06dc0d6846701e203340dc8e5f085604b472c8179118a38ec9f6843519c20fb44f4845714ee4a5c49e412d819a397c21588a31b922e1401d84670a2a12d410a8e671c7629240df8d3b02be04b41e586850f461e6c7e087af0ef21fdc37141bf817e00ec0b4883525761e2c0bf9201037e1b942ef41b981e2033401d81b9047a107421581cb1cae4fb49bd80530b6a079c03d8227138e045487082c71c3508f60dc80f1019a00ec233851504de0b4c1498a110ee6441c894823d06ef0f7ca8242d3a7da10d467080532a3e0fb453b897500f509be233851d08ae10d41498a110ee6441c1378e370b0638fa149c0911cae231446441b981e2033401d84b5042a3d7c0dc4215886a338420985b508ae12042798227037e17820dcc4670a2a06e410a8a110ee61e648839129052634fa10ac5151c36057c9e082148373228c23381b914221dcc3cc910704de38fc149cedb03324b12137ca1103831db43bc89d4837317ec6e341ad806a029407881ad037236bc72c8159006e0b8c25c89b1146638ea0dcc1ad014a00d407881b9083a107c21584570a3a0a4c20e8457085614540e08f5f045609ec90982bf234e448a0e0d3ed25f6547c5608e56837306e46d588c51b4a4bec3da41b99146145476f94951b8a1a1c8248d38835b029401a80f1035a36bc0dc8ae3085628ca0dcc515224e496423b876d0ee633843bc87991c764c3c2ba85470ca606e452484b51ccd06e621c85a6835b137401a847308ce14540d681710e7623ec28d81c10d2a240a0d6c0a5006a03c40d6841d083e10ac22b851b037209bc149cda525f636b2137c42b08ce056401b92c50f3e1c643b893e3229a14a40f3826911d9079e57092fb204906e671f92fb1cc506b626e803508e6119c28a80a5114641244888d9902da525447d868105a503c657d80a900d6021c6568caf01e232a422881ad037253bc1d88cab1146284464b8773220e17ec9af81e683732b9413741ad8972119c28a83ef023611cc64a810d02b2270c42e85b125bd03c6054806b195e32b4233851501e20a4c1d88cab1146284464b87730372441c64d9129035a079a149c0a900d632bc14982c38866154491285dd09e6545a149c0a900d632bc28a8ae51146325c0dc93c1193506e665681ed2092079a078c4670a2a046c2398c95021a215c42e851b196217c43408cab292a107457292250aa254da01ac59d014a389c0528e2d070a0354052803480bb11ac0ac810d052500d60358b671c5e017420e8035007603340e593ed26f6338402985b508b2154c14d8227096a04540df917d08221f842f14035883a14540c5947b006a06e40e58e2919c205e4228924908ee1e6c3c880f0806b51ec0c5806b1c5e4bec71180351c52166495f9248806b08aca54808128f611cc0c58457047238c4962879f0e324f046d185151bd60b0c01a8e111b7a0ddc0bf84f71166173a02ec06b1c5e2d9c28a8407007603342a684b51c5205e44628e2327da10d42da83ed2956089c49e83c100b915367158e310be2195c22c867f1522115456d44599bd60fb422c44b58d4a146c27f84570e7a48cc21a85dd0206539a22cce2b075238c2066c04f0199101e28a8da3031611cca3d8407037238a44c78e2327da10d41f694ab14ed06e6a3d8473031606e410e84590a3624940b888fa88b338ac718867f0be253ca0dcce2b07da52ac5578aa30be206e2203cda3021a51ec239818b00d6) (ReplayFast.packedGroup 6 0x27321bfc37f23d205b21a3c159111a4a749ed426582ce0b520dfc25704ba407a0bfc25704ba34220bcc2652349029e0bf8347014e0d1c01a840702f206dc22c4179868e00d420381b7068e06fc0bc809101ea484c98f841d08a2025c353847f8a3a115a22cc347037e05e410a8451806a114210ac03b0429114605280a319f50d1e1e081b7068e00d4226c5d51bb10d1e01a8e03037e014c44c843502f200ec10a80970506115c2f086a70a3906fe0df8035068e3f94559803517d63f5c0bc80911f9e03d47fb8423019a33ea1a3c0a5037f06fc01a8e46837f06fc0bc80351c4a37645b780a9015a329470180cd1c8a3d7c25a852d1c96390422683471b81113601a8e451c9617c472086811c4a4f048248695146d06fe1e580351c8e00d40bc8dd91c86389414a8a6b015232940668f5f1c82142c9e08def03da06fc2a043b7a3be11141c24235846a0edc2e143fd82ba170a126c7fb04990d8e26884e0868f25943cd879f21ce1dc44aa8362858f18d41a34245a42609ec16382450d610fde1f791e08753049c7da437787520fe21a2c25708a105e60bc80a302f20bb605480351bb105e61a28179006a0bb21a2c3f702f305e40bfc0351fae029401a8e2482f305e40bf803508b905fe0bc834502fe00d45594345814a05e20bfc035014a3fe47f98cdb02c60c549e08fa082f30d141e580351bb200d46d380351c8238cc7238a9f02b205e47af92591dbe1dcc7219107096a4b147254179806a391c720829501aa08ac9ea8439010252a42828179088a270c29a93c11bdd05e60848505089a00d47208a9f16e611cc043921912fa390c6e081791d76392c0bf84f711662e74a8582c10d2a09a4a7a4371878e1a1c1b8435b8a6a06520bac087097e05d489e434588b20d141ad40ab9a3e34346a583ed015635221adc0351a850d1622c8345006a358a1a2c37708b20d1422c837707fa024423f825d0a6a42c41ad447f814a33c223accd91a2211d46ae445986ee1164234c035014a3f5a22cc3fd06ee116401a8cd288b34bec01a845908bb02947994459aa3e116412e8035216202947f94459806a02947d0437787fa0fdc01a8e25006a391c01a8da707964bec01a84732a3e0fb47228def1c822a7c0b28aaf1c2a17c41bb8e4a88a317d451d43fd87fa4f04209c0a7006a101e0528fb487fb4f041e543f7806a32921e5c0351c060f0601a80ad1bb10ea63d092c4868b029466842ed814a33ea16ac467122d0b4e29881ff1309054e25f815329890a7e222806a8537058c2358ad723210a4e302854e8483094452041e1843a0aea083d4fb01f7442449640cb8c0a489a055c23313a101ae34091be8087287c31e4035808600d40358fe1006a01ac0218de3015600d403580430122032c682863d05a5032e01a806b0086400c055901501220b4c2339011160208ac7f78437081e00ec7d588f71e7902ae01a806b0086378c7f0803500d6010c0488a1f05a5010e01a80431baa00d4055804315f102ae02180350b92010c01a827b242602ac7ee93f727aa08ac21c9539068a020415f86eb267d02ae02180351baa3f7c9e08f9d04ba443c909827b1fb22f8c5f285610bf20fb41d489590d4e3f6c28384b921923cbc01d80971faa149423c8411141a0a4c4784097807610d4670824101f60b52021c0cb006a010c22c803501220f041e5910f29de151c576860d1932375c995844d24864d62021c0cb006a010c0558096808710ac2b080cb006a02449e0921307ee287c176910f1b9e233434d8a111932151c01c87750eda1ddc02182030f961bf43c8808300d2163c2f8849b095637944ac8ddd08a24bb2065c0350122041c065829b053e07842d1843925f60ff40538467006a373c6eb8535259a09444f887751bba1efc11c922b1bc90ff623380351ba23e647d98535062a097420f854d2162160a14fc0350cb1078608380350122032c14f81e1083e0ff497d91b487fb00d40538dde83c3041c01a809101960a7c01e81ab0536168c21c92fb014e119c01a8413006a375c2268ddd13420784959429f807a06ac14d8467006a37447dd803308724bec22e8fb3259208e43b980cf220e144c34092b709b60e940b38594853700d47db80a71bb5032e06584071bc1032e14f84670ece484c9e0829b01ea2c0420e84570d460ff42798ce11fd603349fb953901950ff613d93c12246541415f822b204a401c2348fcc85371d9c9e08ddf1b9e03349fb8d9b2a7205946e94107806a02442b0842b053611fc23385210b3214b450885f30eea1db43df87370ef252cc0538dd3020e373c1f6825121fa0ff491581a70a8e3794293937b24a2375c35293051bb9041e5ac810727ea540c6cd84e50749166601a86688a43024401a829b08fe119c21585611ba23ef49ae852d0ee6441c2a685211f320c540b1858385e617ec7954521806600d40d5803d27ea148422e454d8512459c4bd4521874a4adc25a80ce88bb09bc22e447f8c4a376a14dc42b0ac200d404893c124260bb450f910f1b9e27a41f684671bc2151c882876d0ef24c3c6eb8053086a33843da829b08ae29dc279897488bb00d449d445995fa00d45758c98882708e46f286810bea2a4c51c8a78880f2c04290900e87533f741d48fe2853f0a7c97d82ec87ef37847ef8a1f15850f2e38a8dda87832d346ef43858d02)) (q (ReplayFast.packedGroup 6 0x171e00a8ea28b8b00546c045c3802a3a4a2d8c0151d7d16be00a8eb08b5b005478145a7802a3c822d2c0151e35168e00a8cce8b3b00546614599802a3b922cac0151d6d163e00a8f068b0700545cb4559802a2eaa2a7c015172514ce00a8ba08a5700545a244d9802a2d1a26bc0151751131601984bb011d130e47a84bb8166049a121c2db23ca090a173c60512d20b9c062446588ca20c44f184a713ad1196232882f09362772232c491091e20da1b8c46b1269095612a815f06e21d7c3ae87a30f7a4592229c5e5251a47d43ef433b86761d9446c444d803a005c0734413830650448c443cb810a023c22484790a0e12e4383870d0f224f3c883861d09d616b42d792212362135c1d6846525e50dce1429118842f191c4288a80820300542d592e70ea20fbc770409181220dbc10b9073002a3b2482791ad04da035421c843520e2131c82e40d5802a3b24613904f01aa0404a6c803d1e9603447029021062a05547db4217802a0dbc95489631dca0dcc215841f1e163bcc20785911e1a085c6c6803b04ba14d473c81231bea055474f4373802a0dbc9548ee501ea36321b7cd6b06de02446928d45215a01bc653436f802a331404892111a49047e02c938f0fce117c2199341020612149fc912b21a61814309866305821bcca7882690d2d0246048811e869311e48c5926885db2ddc0598bee81230244728820181664002048c0150122080474f8439294e2fbc5f98fd91f46536466d891a8403005404882011d3d0a6621581c6840302448d6826d1ffe376c7ec852d04ae457407081c702823f9c20e92990faa055c9c881428387108414c4091802a02cc04884391b1a2ddc5bd94a729b237c46d48e2704023902048c0b3038602442d58e4f05da4a647138da914563902176ce351c9e496c71340a78cc616a2048c56d229246b48cf8e5116f6095446b8e16808f171489283f8800f096c0034035a2a6375a00ac047006a00540488271014e392210ec6f9258905d6210841327dd02b6234912521ad02a671785491c55029665791471961021e40886ad101d005602380351bb2175401a80471c4a00d402380151c8a10e46ec80871c86029c7248e470b562dcc5b783ef015a0dbc701879b04564d7ca1d8e150572369a00ac035008e021c72184b9014e392472385ab05da32940528def002a380c7128a630ab22a7c719803b0a9d0296023803505da32940538e491c8e021c72184b90b5606ac01e826f1c6615647124087806a011c7128035008e08746f78047006a05d46d38e47014a0dcc7018dd916e62dbc04384bf098637042fd83491c2a07b420e80a9194a025c345822b1ebd021e02380351c8e029c72483ef08a616ac04387510f6e1db40da91051c960f0620e823886e7011c1e0421d806a011c0ba8da71bb22dbc0568e030682175209ec4bf256a2592052c035008e05d46d38dd9014e392472385ab014a392c2f48681027a0f2c96287a30f7e06d423485c11bde492c722413d806a011c0ba8da7014e392472385ab1bb2114c0528e4b0a2e25f46e080bf0282057c09e83431c29029601a804702ea369c6ec80a502be052410e40a5806a011c0ba8da7014e392472380a51bde298c35484bf043b38542fd8dc0814b0f2c01a804702ea369c1f780a71c92114c72385ab010e087470a86872a6612fc6e0844d008e00d45b980a4843b011c01a8dd90152249410e8ca482eb0fbc02380351bb2029c72484531c8e16ac04380c702b211bc23981750ea2298c3b6879b1bde453426c86870b7e16e470a89db015a09a47014175806a011c1b98e451bb2029c7248e4702ea17a4725851b27aa17520bac035008e0dcc72280c708e60fbc6ec80a71c92391c2d5845302ea11bc01b815916da2dc425d8e4b0d024b141bb8a3d0f46107429485350f7e37bca9d824b015a380c25ec1d1043e480c2d444bb897a12ec23780c70a362a9c47f84c502e228f455e834f070214cc295838d145e1d8452b83a30eb10dce063847308de0fbc0238035014e39242298e470b56021c2f3852d147a4534340876d1c961d4428d83728797011c1e542ed808e0bb22acc3f108a6021c96587f08a8303a407580bd2a35131e2c394dc88d314b4a92445d88de246a228c5352299104e263877a85d706dc6244047808e1142131d0d3282d029614a80d504c606aca2082ea808f00d402380a72755011e23480a508ba104c2ac8125052a0354023803517da3ccc7fb82751f423e4c2728ff888bb1564023803508ba104c9ea8505045610e459c812500660a5406a80351f2602947f982b90a8211647fc4559814a011c01a8f3308260a5406a803517da0e9413a85fb1f4215047f994fb0e1e1efc2908ff88a9f014c87b87c68a4f3e4c27245218a6a1482279d0d50c2e34dc2ac4047814a00d47fc80351fae00d40238fa104ba14d48588ff2808f011c22893ed0825028e017816324c1011e051804686c305c41b04047814a00d467d8413014a00d4293854f1fca011c7fb8ff309e63f5a2a7c453014e029406380350bb23f5c7d08ff319b6171c7fc454d88de4c348a64527814e029401a8ffa8a4316ac12f910089e74fbc210896689cb00c41d544e182ce03ea1d5c25d0a5e0eac047414b885a052a268d40b23061a7a255d1292306502a22cc9cd221225aa203c10f084e2c6c70e40fb81f6) (ReplayFast.packedGroup 6 0x259c49687c70a2a119c02481110e7e4b943ca429f84e20184568427192ce24b43aa800f2a2e1f5486b8773220e1f1c28a846704df44a4a25825b917a4fd446342418f8e1f5449687550f9a1d9c2968a1108ce1dd43b987bf220e0a7c1c242278f4228420f6c4490125078e302947883731f2c05a8966809704444b3400f8ece1d542e2804b12ce003c45187c7083e24b428a80490e7e00e41d9877508ce1dcc883944b03721f5c3bb80830f321efc14a852b12d616ac0f181ed036a1f5445e87cd0a360f7c9ea87d3008a044425b80690ca607ec37d82c10cfa1d6a0dcc8c70eaa07b482488bc835b44940da41938f8e012413841918e7e01243e3404b80961f544b387cb0b8a003c45187c7083e1d5429a80b504a244143e9877508721efc0c8873f009224b20c8c92d2456063e11c87cc8097259c3e5892d001e228c2e29241016a1f4c3ba87bf03ca1f5c2b087c700921cfc25a875504821f32007c5c500961f4c3b3892d03221f540078754805705a4075400f88b61ddc04187750f7e14c4101842f12ce00ac05a87cb031e231c0c99103278e003c0d387d700d254e40d081ed1179064e4b380b50f9614c422d87750f7e092c12d88bd209217ec1a187d712d2451c056810b02b2064c3e6867d05a21d8a0c7c18f0f8d0646496876700961f4c2e2875503221f3434089670a2e1f1c29a8967085a3f040f69495029222f44d0896883231714025875512ce24b43b387d30f8e145421983ef00564cac216846702221db40f68795016a22f423b82390f960f7c912873f0fae4b1ca52819b100d012e3b385c5009606443ea853112d210d41f687c7085611b4545419192d2338421a93790aa21f5c3e382710ece06441158755010205949e194ed117906464b4846b0fae06b43e5404b84de259c2e284d9009606443e3892d118e132c10a81b90eaa1d9c4c782271179012e3ea873f0ece338423b87c7125a10ac025426f8f8e1714496803b00a610d49bc90f70aa21f2c3eb876708ce06b648d87548323259c3e385c5125a1f543b3818f897e052401c89b081d344d407488bd017e00fc02488a3232612e426e84d912ce063c0af92d30fa6338495d93f881d300fc02488a30a0e12e426e943d05c2167c67087d3005a10b4509867d26ea47141cc83b927d1012e4b38edf12d2119c25c850701ca231c05f80491146012c3b98799220e26cc25892490fa604240a08ce1007606b4074404b88ce012445184dd26560fe43e98025007209bc0d585c48093119c28384b90a5625ac20f8479020a002c1fc800112ce49a491c877f03221e64258400b88f2112420f84670a0e12e43b687730ef21e443cc910724d2101430e84eb095e12c4269800b001a012402583ad0cde187c18f93cf07e61d4c28f85fc820b12e42d9879280ff01fc4ce87d281cb052495380050f2501fe4b38edf12d2137497d88a30ac21f1c28e84670d6e01fc0828467263611e476f84490a0a042406f80e50f2a23ac50e800102be0c5c0494105a5f6228c3e384791dbe25a4233807f007612e4426807b0082305c0c8923880ff00ec26e84d90f8a1224955810527963e5424182fb060e24e4076807f0c0a05dc1129275134317ec463499d88ce00b44d28111114626ec3ca490b8aa2228a355c6810a2e17d4355890b071a2b724cbc0b311cd18fe12b828911c217ec462453d883a5072220c27908be484487d8501013e007c31f4291883a245a094c285231a027c1488055030214f2009c013088204a200ac0151a35263e00a8ab492fb00545324975802a26a24b1c01512c5257e00a895e928700544a14947802a251a4adc01512b51c8e00a87228f1300543c447eb802a1faa1eac01507a925b600a94b484ff005413f40e3802a038a091c015024525ae00a8b4892d300546bd4967802a35fa4b0c0151d19257600a8cca92b300546664955802a3c324a6c0151d1d251600a8ef8927f0054775493d802a3b3a49dc0151d4924d600a8ec89267005465d492f802a3b1a496c0151b19249600a8ba4922300545d1490d802a3a0a481c0151cfd23de00a8e7891e3005473d48e7802a39aa470c0151cdd236600a8b8e91af00545c848c9802a3a2a463c0151af9231600a8e88917f005465a48bd802a3612451c0151b11227600a8e7491330054660488d802a3bc2443c0151de5221600a8eaa90a300546624837802a32f241ac0151d5d20c600a8cb890230054759480f802a39b205bc015016d1ffe00a8cb68fef005475447f1802a3a523efc0151d391f6e00a8e988faf00546ca47d5802a36423e9c01519251f3600a8d968f9700546c147c7802a362a3e2c01516951ee600a8e908f6b005477e478b802a3c2a3c0c0151e211d9e00a8d868ec30054739475d802a39f23acc0151d011d5e00a8e768eab00546c9473f802a363a39ec0151e2d1cee00a8ed08e430054753471b802a3c1238ac0151e1d1c4e00a8ed48dfb005474b46f9802a3a7a378c0151dc51bb600a8eee8dd7005477646b9802a32fa356c0151d851aa600a8efe8d4f005477a46a3802a3b2a34fc0151d411a1600a8f128d070054663467f802a3b9a334c0151e11196600a8f148cab005478c4647802a3b12322c0151dc1185600a8ef68be3005474d45e5802a3bea2f1c0151965177e00a8f008bab005466445cf802a3c722e4c0151dd1))) (q (q (ReplayFast.packedGroup 6 0x52ec6a04189831250a2009cce5097e53946a540059942351c2278ce5010e351c0bb84bf028a02246a181d10f521eb4384879d0e4a1c049488013000a111c04785b71a9507466a38ce5097e141435c88b91a8211549c941938166021e0c98d051932021c67e41b9830625ba0c9c7ff051e064c67f91191a0e33f48d4809f002e007c0b98183049247641d28441066e092c6818cf3193212fc3ff818716322c5c0da812b0e561ca43df875f0e1a48ac3688a190a5233d45588cf083271ffc1479435013e33e40b98cf7193233f476e8cfa8323002c96440879a0606e4683808703260642074c6af031203a20dcc1b919fe07442838cfa83a333fc0e88cf3024e12e4227808503be1a1c67a8cf707de4b543498fcb19e2534c66841df83a233cc09384b9089e021497483ef19ed021e67f81d119e6049c25c844f010a172c35b86810d3a1424974851d010d074625c844f0b561ffc0428cf707de01bc3c3841d0f52115c2828cfb27262bb20dcc1b9032333cc0c8806f19ed06e609387ff036a33ec67b84670782245a0dac14107fa47244ef41938bd216ac3ff8127114e33440c991c923124dbc0a08337079233d20c9c1270b5648743de9107074a4adc67d4191883a064411c8d06832333dc0198cfd0b561ffc2f48681245233d40c884bf074a4dbc668846f068a2adc6798d6719e1064667e8cf7006617a49148cf50d022c643ff8b170322016467d851308ce134c3d187bf1c3206d46798cf115324b420c8caed19f504ee20f813a831f1bac07193c70b910616030811a827711241a44139a5d61ad4074c3bf013d03960488d6c80ff11b4421405f82b24b4a02dc4ed1189013e28a841880971a8c48d8594809302d437c4047811212fc130400f8ece011c3e587c70096228c02487d70eaa24b420f800f0faa284414b94610ed9003e02787d30872003c112892d0f8e012c451841f08ce01243eb8755008e1f2c2f5896714f21454255847328ba22f2027c1b9008f1f1c024892d0eaa003c023804f0ece119c02d87d50cc21f4c9958773220e259c28a9129087e22f202dc76700921f5c02588a308961d542d5800f0bce15248a9925b0b0e175c3e9824b04da0782027c04b1146012402787d6808f01243eb804b1146011c027c73f03261d9a023c755125a1f3434080490fae17a43e3804b114616ac007804f0fa6017c120821f0ece00b49958467008e1dd43b6824b0f7e1de42e0937f0a52151c9f581d0809f012400786610481012e3b3875500921f5c496800f00961f543e3846714221dd43b987bf220e11a4885867d0d0e092c45e804f05c2259c28a944b118e132c0b4943d173644d2027c92d0f8e25a402788c7068e259a027c75500961f5402487d7125a1f1c50887750f7e11a434388bd2216092c9ad800e8097016c23b8433009e1f1c03f87d301ca012c39f407f881e003a025c18f125a00b4233851300961e5202dc433009e01243eb892d0eaa003c26c87c519c210543e9801d00b600b403f87cd0bd21a04072873f0f8e119c9958513008e1dd43b9935504961efc88384bf2a4e136c4638529028204e48e9818503bd01fe67087d3009e01fc39f80e5925a12e401683ef0eaa01243eb85ab001e1f1c233932b0a0e1db49aa94150d0e096a03fc4330471013e3b387c700be1f4c027800e80bf10b43b3404f8856103c3ea40498ece017c02787c70a361cfc2828967125a012445180e50faa10cc137807e81cb24b402f804f0f8e119c28d873f097214144b38755001e14b4508842b13861dcc0728969220e231c9ec814101d1013e3e387670eaa24b43e6868100be14144b3800f09b21f140c8826f292a25a401f82112406013c149869521fe18b49f982f905ee088c238854101da0e5445b404f8422017c28287670eaa24b43e6868112ce0644137949512d2119c09d800f09b22a4c53e85f505461f2c429804f02221f4a108c05f0a0a1d9c3aa892d0f9a1a044b3819104de52544b4800f0a3a119c09d821104e229f454985f50d821f2c54b821f09ee16a429485391f8211c40a08149018204e446342718322017c28e85050ece1d5449687cd0d02259c137949512d20b0c451846702760a4c13887d3005a0444995804526aa1ddc25f8083118e01a4163929484e3017c28287670eaa24b43e6868112ce0644137949512d2119c09d800f09b2089406685a90f9614e42fa847114f109be216841f0fa64bec4514211832224b43b384670276003c13782110c6e18d453d85a9085a08943e9426f8322017c28e892d0ece04ec3aa87cd0d022a5420f82c3114508460c8892d0ece119c09d805f0cee1a4488d8a7b0bba107c485419182761d9c3aa892d0f9a1a0402f850512ce1f54296865708563f04a4a8141029225a42fb88c715120b1c54a413b88aa017e3b38967125a1d54007805f0faa1f1c28a8a1108ce1dcc883826e80bf017c9ea87d280bf259c3aa892d27e209c4451805f0cfa1a043e687c70a2a119c995804902221dcc39f87990d4a04ec25b405f84e2228c4968191001e4fc44968967062e1f3428b949512d200fc14f82711146011401680610eaa1f1c233932b0222284c1bb876d0ee61ddc3ca843d097e057c3bc8799010611dc10884fd118e22f425b80690a8e50f432980b503f61684a89805f238a1f2c0e482c0862f09c445193f1005a) (ReplayFast.packedGroup 6 0x22c00791eb129609140b842558116021c28d8cb1036a003c64b808912ca12fc3cd92e7194610cc0bc42458026022c64e800f036a021c9b79189193e0cdc12a41c3836a004c0458c9d195e32ac1228ca303860012122c08b19563294007808729021f9c0028431192e05cc4508ca6811700140da824504ae004c691808b19aa24cc14480871296041c1a38d24811706d412282570026097468481ab01ba2c9449982890496021c9b7945d012a041c69284bf0116061c1b59399044634a469189b10009091604380b3010e004c122841d000a348c69282d582ba0b52122c239036a021c00980050546064c0678d2502ba023c3869107258a119c12241cb8a36072c5684381802602cc4994245810e02cc0098d2284131a341c08395249907461eb83dd062247948cc8375163906d6043801303a234aa009c013195a257459f8b43048a35dc0028d6b041235c40c38189036a434c6b1846707be42fc48b43df802625741048d711ac6001420e841f08ae0f7c6ac4209802608246b54245802635ac009895d048a35c404383e71ab21f9ca408d6302e633bc002842b11410f9e1f3877b0ede004c6568d63259200121f3c013048a35c4043895d1ac610941f38285013e05cc0c18cef114200121f3c0131ac610944ae8d7921a2010487d4245802608265a08b3d195a08246ac80050322358a104c01324222572009c209242209140098ca712b60f9c6a94013802600121e4c01f089a04cc9334013879209140098ca91aaa35bc1f3c3f500090f2612283c9161e2c2c6558ca519460bc60058a10848b08240098295000a152c12282f1010a01bc043841d023e457c2a283e702ba12e42d5844f04c22fc41a4411f88ae509c9c387e72682047c3a4861302710f9e104800505e201bc20e84570a0a021c151854502ba12e407d83e70a0235921f3c00505e2021c03782450a8a057423388c3062a34cc21f8d0e85e308240098ca9194e329425c82f1195e0a149c3918d010e027c6518ae7008205cc91c42f1841200146538245194a119c0098ca916162c3c1788687193e10fc64d92cd00162392178c5ab000a329c23380131952141c25c83ef041215e40018a1324222b92122c209000a004c1228ca91962329c25c850905e232bc2d5869d0bd21f240208059194604ec65242f18a020822122c005002601bc20e847e841308242ea800f07ce0012104c85100261a0c00782090ac200144ba82f10b4654b4122895885e30014043800f02ba082421f859d05e220c2104c00f106e004c34182a3010e056c4e6870d220e4d7c42840138412003c009851b000a4fc407a40138412004c42843e7943e1672009c013041225642d185e90b56003c04386810a2e0f9c125825f04ba20dc41883f30b8214a400280f508d2107425e85d487e7021c007815d0f7a441c26d942d020e17ec2f1846b0b390f9e340800f02ba17a42d582a322fd0f7ea4081788413021c1ef800500de107422b85050472004c072827921f648446b3809f003e356c0c188f30d02041c104942e87bf2c4458683df1962146c22b80a1830e117c05043df8026039465785ab010e09e4908809f1946060c1f8844b020e04f6044813c8027004c002827b0b3a003c4618a1f113246542ea43c99aa201ba1e0c42b1f810efe0ae8086877317b42988549084216343d987b10e661de47cb90fc875b003c0438159192a05040a491c9192d0e66019815d13450d266ae8d63069234d203fc10d00fd0e16a1a843a869316741a48d23242232940b3825f000a0a8c037808f1aa21c3c28087bf1aca14846b389468693064c652431f840608147cc43198fbe02cc4974317815e1fc2163c0af0fb5028e2548719014505ee225817a858716942d68a1f127d0a8e019802700090a7e225802d0846491a138c0d120fe0c54704426f85520ab452b425b8a0e227a120d00d0482195495480cf1cba02cc80642419aea02bc72e421f815e003a108c191001d07860598d2c83bf02cc00741d1816632b2083cc97020e001445f80b319c633bc037845702f2339c20f8ce882f301643f39341271e040c1f3410799de001420e8c9700de18a2055c0b31a4d00160438d4b194202ac0028d4d04ae09740f040ab9a8a32840ef8d470a160744672814502ee130408380051a9a1ae48f7945b0d363434018808f0e0e439c3c8812b09de0cdc22481791a8227d405541d1820e00146a6904903a1041e6988ca11a96351404381df1a8e12e40028d4d0a16041c05981e194fe347a0efc6b9000a353400981d19a3e021c0598ca080270a3ca278440800b328400281931a3d001635c800503a2115c22f8b29164e004c0c380a1a256062490882790876028415f41d18d7248446a0844b07e21ae42e58013000a074467280891a9e352c2d58087027a02420e8d1e90776500a002c6b900264af400240138d72004c0e880911a8e021c2858ca102ba12e40428d4b089e1ae42e5888b210e4b9c3d48d310f3653943808d4f0cfa0f7c37b869b24a6524c2778ce502e647420e8c0911942021c0ae8d47097202146a5800503a23504445908725ce1ea4698879b1a864c04a4192af19ad074690886b8800b00140484013a4223502002cca1010e001428d8d4f19ca051435c80130f3607442258d410fce13d422a934083a31ae467284bf0112352c2d592e70632)) (q (ReplayFast.packedGroup 6 0x1be447b8599110e0434091813703261224334847910a904de61e878a801b01440f780fb01ae34dc040843503ee0c2c00688d911ce1d743b088d7113a1454091821111e2064c0bf851b187a0ffc554898301fe3d0c2bf86e50c0a185c551803d026d05fe473830505f2243432b885f1412262c14e819f0332238452c890107120aea006c435083a34dc06b80fb03de07dc2a382f908d605fc92c876d0ee61de43cc800d0b8e17c42a7858304221a7c0e1819303c21fdc289865708aa2aa20f0c4350be2171c20e851b07fe11dc93991190e41064e0fb82f9032619b20e1c5c71db61fdc61e81938cd6180c88c8556801b107492c8773220e1e6434c876d0ef200dc2358515021a056444a857509aa0034329843d081230f430a417f88d61f6c2e4810d1046217461e857b0cd618bc42c41778856079a09dc46b0ec1035e0f781f300a211cc01d80d700f1012e39e804b0cb103ee0f7843901f504ae048871481f70c14180830d0616267c12c409580c2004a045c0af0df1004e04a8003001e022c00980fb217a0c5a04ac0130006003c05780950fe1041e37e83fd0bf6239a07dc003058e003a078c51b0b1d02ae05787de814b02c43f840958fbe18f43ed408b8006003c057893a8027004c0074087815e000a009c0b10007000c00989330326003a004d38f06790016157885c8007029407d809516222c3465380090282021c64a80030116326c0028ca5002632746568467123604ec657408b8356099ca2e82e1007e088c10980eb266a4e62001c095010e32546568ca7011632a45858b0f01f60294655800507de3294508876d0016328ca1a8caf0b56000ca0a9405192d021e0048095194e05640434009812a32b40098c9d011632a40558caf0b5617ac227800881cb089c9ec4009811632a46538ca5014a00141f7846710164b7a001ccad0026327464d8251011632a422785eb097232ac1b1852f001243c47e587bb0022000c39a40ab812a3294043828f194e022c65480fb014a50d4083809f19464aac64a80f1023611e42358854812b070c00280ab02fe05dc0728d130a6a025447a94350a8902560bb80e5051e03ec0528141010e02545998343025505de1df81c3015605fc00282a30116023c386910702ee34549ec8d1082ef07840e182a3015605fc047870f0f7e00147e9831502ee119c23a41e183860a8c055817f011e1c2c3b88707000a0fbc042808b0026349c68494a508a205dc66a417f802605fa0bbc0fb0116004c0c981071a5904ae05f926723822c7400d928b0302114a083c28f2352027c00f80550bf650ca055c0fb28b60e040728267000a070c00980ab020e119c043811b025609840f0412b814a022c0098d2719ba095c54741078116357c6b28cd908de0982055c0fb28b60394052940504a6540c19b8267035600fc9ca808b18d20b841c0808701561d14083817701da04ac1de87250f520912129c0fb007e0b84052940528ba4dcc009857d046e02940458287225e03b40c691ce83cf12e412d40fb81f600120e1c013052d03ee07d836f0116004c0e18cad1952327464f85ab03ce17ac8c28086838703ec1b785cb010a094c01981c304aa0e04047425587de022c009870f0e0e1efca528d27281634e20e1c03304a603ec1b7808b1ae234ec0b3808f0e1a441c9ec834881f7004c1c28005002603ec12a824b0386468c3fd42558026021c14787e9066e022c12a8ca9193a329c64f868726be0f1c0af878f0f45095612a808681f7022c0728d731a7a32bc25c8167054603ec283834884a7004c12982891a5502ae043808b002602aa1c2ccad052f064c69541b98aba532427140a5800a06e414b80a5032632ba052c1b901ca029465683bf011602946b8844f0372039425c8cad00662d0459e895d08c6358c28392210322227c3cd8d59083a4c62052c3850b56118c14b891b0372039404583b11952326c25c871d193e021c0458ca9089e0fbc28580a507590ec60c98296870b06e4072829708c6246c1c28c9b010e057c0a48c9f075b4fd464b438583720e061df80e4852f06e4231808b0026349c64e8d2b1a5a039400283bf04c312e422785ab010a0fbc01983f7294a54cc388876d011e16fc1fd42458116509c5968b3711722cc20dcc245010e06e400282558166070c04580131a4e2c8c58f8d231a4a064416a8d21083a4dc45954245810e0e040dc41c38026092c0e1895d1a56468c1278d188387092c009825704ba24cc8d18d08837300140098c9d195a06e42f98cab194e04ec65241b9995a003c6538ca5187e04ec65583b1226614b41c28a868277022c654850709722c2c587800f13ea47bc651869b00160ecc000813a82eb112c14b8001000605d20dac4770a8e102a052c089097e4ad4a25408b836a004c04c808b010e06e428d8cb10d0232742fa83cd194a14541d680a5001e001423384db0f461ebca2686e08373004c04c80a5011632940078087038606e43528239192e13fc20e800502e622820e1c08b194a021c00980990a2a0eb464e81b5196217d435588e2814b070c0da80130116327465785eb0b5632940438099075a14541228c9704aa022425f84d1193e0f5c0528cb10472001421982610896328a052c08b195e004c64e81b5010e1adc4b287a30f7e0294a9d852904a24d1c64d43d782da046c078881a848b) (ReplayFast.packedGroup 6 0xe8449e89b1144a12fc31f4015801e0054001804b0115005602580610256005437c88f70f6a166402e878b085604ec25a878080bb012c02dc5990f6a0184095856125f6003c4438b010c49012e009805b002a012c473805d0fee070c3ed846f0b8e1f7c28983a70ee6441c0a384da80bb12d43ed85c7127614b48a687750f7e070c00780ff0201016e0258015043e000c0a2847300b61d5c28a813700ba12d428d8759154e179c481405d81f6016e10f800300b6107400a8473028a012c05c8515026e01b402e817729290176376805d127d01b628a8095096a146c0368aa7127e179c37540b9812a1bc4237803701e2163c25a800f01fe02e2078c3770b59016e00a8145012a115c282851b01f6016c37880f10b5a14b4340854c80b7087c001801508ae146c07d804b00b6078449f41458096177c007804b043e000c00a80b30fd6107422b851b00b61692080c93b0fe205fc39040b9925e0514007406d874e1dcc3cc842b08d614540869285224e15d453a8857017211dc21a807300da01dc24f86e50ae62a9202dc0fb08d6070c025805b0fb61bb42e48515021a4b1402e86570f3e10943cb86450b0212ca02dc04b01f605dc0e181010a261534071852d0a6a171c0dd861527da016c00741018b9e1fdc0808515078105de0e1814702ee078434085cf020210ac007806f0986033a0f0c5a50b4e064e215813a82ef07bc49f414792761a043fb41018b9e169c29686ec81f7012c3ae88e7120624343b0852d0d02145c04a83c10ead02560ae800e809703ec00780130872012c2b08015020224ec4a1893d04564f549ee85ad012a52a420f8ebb128a13d4670410181f6077c49d40fb8096004c0e1800f002a10e4080812308de0c5407d8561028e16c401e82250b1e06ec21b85e4828f005410d8012824708e4376410181f6012c007802f002610e403085170d0202cc08086ad04561c8c04094a9021a036c14d88c904963aec45982c08203003c07d86810096070c23792c50f3e1e943b88711229a281c8c885bb0d6e0d842398abd11fe0e341c981cf02da295c5108a2f024a0f14162862a81f7003c009804b0ac21f6c23780fb25f617c408087f7068a1fc458087de8203086c00a40fb8026005402581c3001e1f6c23783150b8610e42ec87f1028e08e43fb40958b5a0d1c3dc404b8eae00544738561012a000c09b8761001e0574025841f113a4bec07d88e10cc2203c18a890281f7265c007404b91ce183407d4015801e04040f08193002a000c05788e7265602bc3b9910702c64c0434f401583c2064c0808123002a23c446c88d70322227402592fb0eb2239c0ae82611205012e00a81930202078447884b90eba10ac1cc88e6802b04040f0819308e6048c00a804b02ee1a14215941d04ae19620bbc163006643240f3825708561692025c1630066012c1d081770d45012e0b18033009612e42839221219226b43cf824b0a521c6447680e28097287c342401582c607e420f80150096084435393ed0cb20c542ca4211a7aa1414115843902c612e486489ad049614a41608d2f0b51012e0b186470d464bec39d82611279005614a80b3002a049c8644015883e005435385cb081e012a0fcc4390ac2058c01981e7283a183435182a1049e25dc112859483c3064c08088f70cd207840fc878b0422000c97d888711821be2108c101001e07e40c9863d0fc9081e07a893483f3064c080842b001e03d43124101820216620e1c163001d04060c9867f0ec212e40fc86eb0026113c007808502c64324980879b127e095c12e810103861ab20fcc1930cfe24fc3b0800f2192095c12e897d0d59064e3da81930de21d5c00783190b5a003c2378163062a4f0440841f381620c5a0f7c6810dd9064e0c981e1812a04aa0c9c6a903261d5a0e1d3ed1069064e378871b0b5a11bc007816304c105fe12b90f0829f09ec8b49212828f02cc1a288e6802b107c21580150d09051638d85ad0bbe095c8ae413b88da04340a740ff852a018401b80f5058603fc3c48b0108da185418a93ed204903fe215871b12da0eac9f6881081f702cc47040db8a2a0dc2027c15f009d035e01384e080b702cc1d04051840e129c2488acc801b04ec006800f007601440f989af01ae03ec0f7830506020c3434585b501b6016c37c83a50b06153c2f8841d07fa0644233869f070e064c0fc890101fe124c47c405b81f601440f9800d135e04ec00781ef007616d4186830506021a2c20e817f03ee077c0a2814700b60aec12582d50385016e323805b0d45051e1fe81c2828b0034028800f03e626bc0a383fd028a25320a3c0fb001a0c34182830103de1a2c01d85b50326077c02881f3135e04ec007841d02fe01e401981f7028e0b544d1824b097e0aec462414783ee0184312812b2232051a0e1c94d110e1ce4334417f8b8e02cc3f540db83e607bc028800d0076036c03c413b801e003402881ef0fb600ec2da864503e626bc182830d06021a2c20e88c901f61724030814509da19fc0bf813b0a361bac49f817b012105fe07d800d061a0c1418081ef0d1600ec2da80510fb617240f989af119219140a284ed0cfe064c03c85d1028f07bc0fb830505f20afc99f82bb04d20e240a38366827717240fb85550c8a4464276867e826f048c09d8598801b07bc07d80d71a6e020421a830b001a)))) (q (q (q (ReplayFast.packedGroup 6 0x24e00694270ca207e4216869d18ce0114224847903ae024a103c87f10d622043668eb9110507e6006865118aa280462c85e908f2219a0f9c00d2552000c14a830305ea06dc3ee81bb18ae04846298c4d18b6044487441ef801a3c9c22b41e1801a4aa404b851d08ae074c21d41df96f624a45b341d3a42200320c0c00d0502060404f41c3815e3f620dec02d134a079c709815f1bad06ee0db8c44823f3fe404b8ff71fae047c0378dd8823f003414a87dd255210745778457023e14720d3c1771e650686344951f1ece40e20c7c31f137d04367f0806f2029042e7ea806f1fd90176006810d01c647ac0a1802f08e601740bf810b1c8202bc059896320c905fe71280af01661c8c826410b82ee05fc237810a82ff00340bb92a9233e05340b9841d178637040598f8082ef00346d380af0166000c9548f488217000c08d810b10310536006803d26c9017608680e3005e3fcc7eb80f5001a3ccc8f583a5029a37640bb805d001a3764954936500960a420bbc00d1bb247ac01e805d80060174095410d801a00bc07191eb021a3ccc7f98ff91f420e947eb80f5029a0c546ec410d801a00bc07191eb02fe000c954810d016605da0bfc00d005e038c8f580af02ef38947238da71bde39041ad8dc0829702bc7254147815e39020a2c0af12e504ee0578e46826f2dcc5b7831081c7038c0b6412b824602d40588dd882473ed40578e02821b00bc8328f49209a034480f906902b20c547014107855e2622080c0b312e503fe147800c81f71234412402f805e51ec00680ff01f6146c0c380e302da050c01784730146046c08e90dd06660cbc954919f11be240444b84f70552241436280ce81ff003407d851b01c605b40a1802f00a6000c954919f09ee13d4239947b11f2126424d88e9120210e488e911527660d74a8580ce81f700340c380e302da050c01780ff01f6014c001919f02e611cca3d88fb034212a41d28d9b1bb62f0c6ea40ff801a046c08e90dd065e4aa4239947b11f6237c44b81a30552374207dc0e302da050c01780a281b737441028dde814711cca3d881880a704440878d9a805f038c006802f00a60e9405180032552467c0b98fd91e5e3ec425f81270f19028e01780530146043c79740a3805e014c7ec802f01e2074c0b68061023611cc40c402f810e003407180a300a64aa407d802f021a036c0598f7c81f7003495480b31e89028e05180d5801a02ee9548086814702cc8278053801a11cc029800325524ae40e9816d014602ec04880d501663d2a06ac00d25724aa40598f8325820a3420e841f1406035483040bb801a467c0b9818725724aa4233851511f602cc28d84f709ea033c4828ce101760d1c0868f7f1032107c86e8bb3292902ee7928f47083e2282051c00d00a6000c95c81d3233e4aa40198cdb074a03ec0518f2b024e245c4d3841d2a91028e006817312561cb45e180bb01461c9a07dc091001e400a029c061015e03ec04c8f35012e014c1d240fb885a02bc058803319b60fe43b9869901f63cac93c8f3a81f715c407183a481eb336c7ec80f185c61b62071c00d23d2266c8f540cd830e121a05cc111129102aea28800c814b00340c191ff0a06146c0744097a57a003204ad4090019022e6ed84671bb101b6a40800c80bb00347fc806f083a108c7f2805b82f2115a029c46d0295012e1d48dd8809340b412640439f7e37447de8a351f75003e7f98ddb001a003c8d78002801f4004030927901310036007800d0f69004e2be912f12a5003e006859912aa004c001842d001e012449a400f80de003a009c013001a016c3c54013801a1be4006801308561662009c00d03be004c103800e802b10d400140138b320036007800d008616b400985610096014c00a888d07ea1bc200ac71b0ac200549f684cb0a4e2042029c55909ae005437880f5083a25b422b809726f6085414185530a3a1f842f0404b808602ac00140138026010c00685ad09ae177c2ac801527aa08ac21c87df04ea141415c868b02ba204438982770062116415f83af12c1010e00680530096010c3ed8087122200341a0801480870034029804b052a00540db80430682000a029c015127e0b0c07a8043083e000c4a2803b0b21012e02587db010e20d4018815d04ba023c38787370f7e1c1c488800d010a0054029864507e201b402e80cd0dd65294a9d81230cfd01b60068835006209740ae808f0e1e1efc39b80530c8a1c348838533124a1724071818f09ca0edc1e586ed096a19fa029c015007620d4488859126f633842da80e3031e07ec0de8215034e1042025c00d002a119c50f80431186000c01d804b02ba0c542d785912049012e00a803b0b8e16442f8400d809601b4045800d014a000a006c7df001a005406387db0fe2170c2f8846729d2041c18a400d802a00ec029937b086a1f6c3f887df0b860034233891b0e424bec87a408b809601b404587db0fe21f7c23380b10006025402980b904fe1bf42628a25119e171c2f590ed0e4102e63ef87db0162000c04a80b907fa289420785c68173273c00a40958fbe1f6c23380b1000600542f8841f29d2245c37e89cf07f9022e12b87f080db012c49d405d8872021a025c5d102ba005402580b3125e257c49e8315110a07cc0018225081e5174323897b051253da025c0b30066057400a80c7125e) (ReplayFast.packedGroup 6 0x51c09d8007255236fc71f8e39023e38d2094c1291b7d053e0068055028e04ec00392a91b7a389c715811f1c61051e006845f25520a140e59387231a1f4404f81ef1026178209dc00d000e4aa40018dcb1bc6394c72484bf047a4b4c7174055801a015400392a9000639346e28ddd1c86052425f92d31c51015626e80548253375c7198e351142388a02ac00d000e09e487d809f003e0154a1c8248806b377c6f180351ba904860068007050a463404f80550805047e25f80890d02000c21480ad1c45043e17d9292821b1f9c006410ba3d2003206bd2f50019035631086d301aa1b5c3678a6681ab1b4c53486dd15fd028e00692a90ffa000a04bc61123760ed2015c2db0055024e0548e22805302bc80040078052001c723800d000e00a405d8ff8800f0034014809302fa060422f92a9000609e4003811f015e0a540dd8e4516e6098a003c00d00520a5487d801f239a0d6490880972552000c2b081ef0a0a035406b80071c66028c85740d79fea3764051c4b901ad001e00692a90006117c0be8093005209e414a90fb003e47341ac80d50376025c0c080af16e6390c895935f057e1e8c3cd81fb22f2083c3a787370ef237bc8fc852f1c92001c051817681ab00349548003028e3fca051c00d050a027c1e4918c81070034954912d22f20afa034c08300d220ac2bd8876810721ec416856910f101a62b1856f105100a60069211005101461aa836906da0d7c50b4029801a00a4049817d0302117c954800300a21074216842724ba280462090d323aa2292028c00d00a2024c0be92a922f204841f087ec80a300340148093012e05f40c0845f2552000c028805f00d204ec057800d2552000c14a8a6b1cb2396c5be8e4d1c52454c8958311009e075c1148663296234e2034c00d012e00a402f92a9000601a406a8e531c7a26947174069801a4aa400180970052017c057800d012e024c014805100be143c9548003022227640be818108be0a5453580a3008a11e470e81e1100a1dec3c186530ede020c03488dd1c4e16ac1bd4069801a4aa4001802d265601a42c48e5103f644ac1889105066a0b746f840a3801a4aa40018e351c4617ec0de405f821a028c02f810b1bad028e00692a9000640247ed92791bb9017e00692a90006011470e877b0ede017c46e8dd51fb216ac042837a80bf003495480032656400493c8dda80a3003404b92a900060144088810f1e6e3cc479a89a51e5d01460068097012604a4954805108762764014817d0302117c00180a3029e198c11483e100be11cc19a82d1032e495c28281ed214a3d8480490c7124e056445541ed88f24d8c42a84b90cba427a02fd0b71fda42e47ac90910972017a0cbc47303da065c2738479216e3fb47ac805f2121065e8528f612012065c03f41ed88e6211442a819701e9053e5e3831118fe32142038c648147003404b80932552014421d817d0302117c0514129801a4aa40018295036e31041758bbd080e3132051c00d08e64aa40018295025229aca3d814503be44ac18890d31086198c16083350336028c1c78170828b376c6ee8dd7080e366a094c00d2552000c93c8909015e03d40858fdb082e3f62028c00d08e64aa400180510252212c0a280f48253003495480030222043c02992791e5d0146239891f11ba249c4254029801a024c04b817d0302117c9548003231a4e1c142804113b2027c4988173029e44ac09483110fde485415e83ed03de10ec92e81fb260e0cc43a7824b0a0a085c1e484730052178434d90e303da07cc02885b92a1a38ea028c051109d04ee09d90b883e711cc0f981f90e061dbc1038111015e51ec425420781ea0fe47ed41f980d219c40888f3683e7112470e847909e21dfa0a7c00d2552000c14a81b70fba31041758c4d0a1e43ba049c00d012e024c8c6801f029d07b64298a9509362a0a0f0c04503d9075e00692a90006428c93c8e56829702bc7f240938302025c35981e10ac2024c0a5800d012e05f4954851d02420ccc1958584827700349548003211a49e471b4093801a04ec0eb809703021acc0f092a9000607e4049851d2686545c4ec81f3201202bc72c41f38d3a2b2c43a81111fd9024e04b813b03ae024c0c086b303e507e604b813b03ae024c0c086b303c207e40f9c00d2552000c28e8457083a0434088851903e621d436086c910e20cb4423410d821a378a0fcc00d0452025c95480030bd207cc28e81f90a1a144c7fe41f38222146428e886e827700340eb81e1012608a42b080972552000c08f8f870a3a115c20e813b03e617a40fcc86f00c626520f9ce4900de426a0ebc1e10ac2052e0eb800d2552000c0a5811e83af003404b81e104824aa400181f9040e10cc0f9800d2552000c0eb800d2552000c93c89a51ca9081e04b847e83e7003495481f3000507e600690cb219e42ac25c932b0a0e2694227876d21761e44219939283e7424c93c8e3e83af3f8c0578e308127003404b81810d6607cc0be845f2552000c188809318ba324463b92791719024e006817d08be025c0c086b303e60c44049865119d62fb41ea8bf5181217a451f4093812605f6006805502fa026a049c00d012e060435981f308be23bc188809318e631b463a85e90a221a7428e8ade8127003432586510302025c35992a90006044428c820701263214627927916f9)) (q (ReplayFast.packedGroup 6 0x320dfc007037d0cfe003833e8797001c43e43c9a86a00321e2cacf00190f0600387fa85bf0b7c00643bf800e19ea1ded26700190ede267800c8513001c14443b1a35e00321d7c00712810eb6a2d800c8753476400642f3800e0bca1d3c92b00190e860038914873b001c489439b800e248211bc007046d0e6600387c28707001c1c142b5856a00321c4c00711350d8e003836281bb001c06e4099800e02621c2c0070e850dae1b5800c8703001c84b437b800e25ea1b9c0072365033e00380ce86e3001c4f640d1800e034207bc0f700190dbe956800c86db4e3c00642ff85fe00320c3c18700190da694d800c86c35364006435fa68200321adcc6100190d6694c800c86ab509c0064349a35200321a2d1f500190d0695c800c867b4dc40064335a7320032197c00727390c7e9c9800c8633001c9a24317800e26d2187d1c900190c368f2800c861747ac0064305a33e003217cc00722e90bae003908485c7001c5eb42d1800e2f72163c00717b50b160038e0a8587001c83942c1800e415215fc00720c10af6003907e8577001c7de42b9800e41a215bc00720f50a8e0038fba853b001c83c429b800e41ba14bc0071f710a560038dfe8523001c840428f800e4132146c0071f610a2e0038b5e850f001c61b4285800e30ca141c007185d0a060038c2a84ff001c613427b800e308a13cc007183509de003907484eb001c702426b800e3d2a134c0071f6d098e003905084b7001c8274259800e3d1212ac0071e55094e0038f48849b001c7a64249800e3efa122c00720ad08f6003906a8467001c7be4231800e3e12115c0071ef108a60038f80844f001c6dc4223850e003210fc00707c5086e00383e8842f001c1f54215800e414a109c00720e10846003826a841f0a2c0064207800e41720fdc00720b507e60038fb283e7001c7a341ef800e412a0f6c007183d07ae0038230809b013400641e1800e08ca0edc0071bcd075e003901e83a7001c81341cb800e408a0e1c007205107060038f98837b001c607409f813e003204dc09b0019027604e800c8307060c00641bb800e381a0dcc0071c1906de0038d9e832f001c700418f800e37420c4c0071c0505de0038e0880b30164006413d9042019c42040fb81f604f40bb8982819b003406689d88303001c7da40db800e036a0bbc4911321057e12593bd0091053e006844d01ce523c04d414b800e000c08d867b00d105160588144828f06e400640fb81f6209a09ec4a1092a260209bc0070ada4174838906f20ea41cc307906481f703ec4114049800e0122096c33305650026004800c80af003402b81eb013904ae0038e0512f6057c6e841238cb6376c2838dd880a7014c090c0070255047e1878309031904666ec8f3302c63fca029c0b100a502e602980b91bb102ee2e980bb0d9e1b0c36e8a70817702ec36586d7160902ee53686bd14dd028e003818e80df001c1cd93e70739017e00387c31ba1016e0038fb1024e375202ac0070246000a014c9fd13fe1b3c4f34027800e3fdc72280b320cd005e25a81ca800f003400b8027000e4aa4014806f083a115c0bc805b15dd00a6006920d001a016c14a87dd0146001c02a8fe100520dcc0874055801a016c7eb92a90006028c05d842708022f9414a87dd08be172c02f8187253608e48958054817700349088fd48147003400b80272552000c05181d3023202ec2af4119801a005c95481c3000502ee00680172552000c0428007015e0e947ea80bb097e11043cd92e71fc102ee00b8007074a4adc7eb40a3801a484400680172552000c93c80a30295009e0068027002e4aa446d80028053003422f8285013e24c494d8120804f00340138017255200a40014027801a005c9548003015e003422f8007002e0ff414a81b72552000c01383a51ff2300425f842d08ce079ca62889f122e402433e85050a26092c0c38189202e33ac895813c80b7003405d8017801a005c0038dc900b64aa40018e51097e38b49958773220e515c6f040478292011a050c2b70ad6046449140839bb626946ea405b802e391a02ac00d255209e490882bf045210ea00bc00d25520a5402a8a6b00b6115c8cd80a1001a01540c38295023e29ac0c4805b2336434c22f8311028e001c9548003002e00bc09b808302ee1a040c0851313322b740a780630bd20f6c0968de28303189c1498486825b21cc199812c82ef003400392a90006373471f8e690cea38c20a7c16f1f121a544a8890e8107376c0888082826f003422f8311050a1fbc49b933f026d020e72a85191ca617a44378333065604b4898858480b7003408f80550a36005c13c800d005e016c14a8a6b0312061c22f8007013e020c0b9813725362d3c5bd8b5911422d9a09bc00d013a117c00382fd045224dc15f816f298e113200bc00d023e051c02d829514d601540c4818708be001c95480031bb22dcc7198dc11c4a39047258137011212fc4b2802d0f361e7c97387711c920ce48828285231a1fbc2948def002e007c0ed4147801a001c21981792a2d016e00680072552107402d8ae6823f0034908811e827b0b0419886fa8277377c6e38e450382393a08fc00d00aa4aa408f843b0471047e02a8147027616ac003811f07e2112c0a78ddf1b8e393c09e8e62829f003408f8055028e04ec954800322a6053a08fc00d00aa) (ReplayFast.packedGroup 6 0xa03ec07d000501e603c8002810302040014115822a000a08bc11700050826110800280ef01dc0014207845a000a102c2190005080e112800280eb01d4001407180e2000a039c073000507ee21c8002807700ec001403d807a000a026c04d000507de943848a820b107c08241ef8592090a0f6c37f02e1074e0ff83b8825f03fc097401d817e0072096c64b0259074605a800a80a319f4028419585da03720c6c9f7000105e648e837a81f703ec350415b879600020aac2890781052e29182ba825702c4005407b809a01ea03ec04d00f901e6026807882370d5463240b7801602da089c183074903ee102800a815f016420d40a386aa310a04cc35518bd025e1aa81ec810f11f424082de80d3063c6f082511b9d010e127903680570ca410b401387320cfc0aa826a8017002c02c8001005a018400980430056025402e8067086607841f68087081a025c27493a525fa4cdc075806902820264088812081330aec0e082490756063a043c00b0056016404a8067086610740868173010e0a8c057813a810f002c1aa80d7021a037402c841b03ee021c09680010056025403384330086044c61f806108aa004c0f0841d02e6026407d82030702028c450822a8133021c329800b00b2106c2a380430026000411e82b90bce04aa043c0dd00c2002c1aa810d00b20db40158187012a0174021806708aa035c20d81f70e8210cc27d8649022630fc04c80870df502668e294c703a21fca043c00b00b2106c1b680dd01ae00ac0c3874100860254033843300c2115427d8649022630fc30886030c2e004c1f681e100ba0d5434b8209012e0d9c090808706c6264a04bc00b0056016404a806708660652033c00d08ad00ae0218013001601641b680d7021a0d5403080dd00ce040c2428461031a181430980cb25d6025c2198457061a1474053866322f208bc04c802b0d2e046a04bc103090a032c30b86130c0a118423b817303c2044c04b814b09d24e9497e866b065a00ac075837b0d2e4bc41088356812f00041f782a3057a0a44013829d0426547c2d58467089e202493240678086004c00580d7021a0d5402c806101ba0d7c20d843303ee044c0f086030c2230fc975845500ce025c06786650d2202ec09091c510c9025e30892eb0c06056c2c983b5012e47141c6948c82b719ac096832d021e00ac8dc412b885e1584a8f90d7231e162a08dc6f303dd03e60b18254817b547c1ce81d280ab04ac1bd816702b609a2009c013001606ac219835f06de043402a84f5082200fc04cc00b021a10cc1af84f50206493c0308001077e046c068884b085a048202ac0132a2e002a009c01300870f24005401380160d5406b8223021a037404c836900b202540c381ab00c200040fc805d007e03e416e837b1f1205bc02a80430222004c0ea91c3049614a447a80bc80270b748bc83290026205488d8971069a0d4207cc09900ba00fc005818701ae088c02c836d06aa018406e8267268e51748bc94d10fb21504133835501ae088c08680dd06d206ac02c80e3268e517407c81e30652106c3a484f910021bd405d80ce813306ac00580d7044602640bc41f9885e10b40134179801601641b680d7021a0d5403080dd031a043c11b82ff00cd02660058059000200b40308a8508e60efc08d80d100ce05e404c812110be065421681f310961e5423b885d083615dc1e9885880cf01840008473077e046c068882301320484033932b0ee61e640f984b70ca630f40ca41f38a0e145414b419582ee02bc15140bd832a09d200ec01d017a0eda0f7c1e9019d002e0f78001032e09d400581bb134a0622005c1ef031e09d4000800b015607ca005c1ef00160b120f9c18907c2526c113400b83de06e40c78275001600040f982270bf60dec027818883e707bc0cb8275000219d40c4400b801607cc129826b00022694017824c83df002c0f780af04a907be0f780af057602bc030809902420004016932b08ce26943bb82970e22021c0478315051207042fd83ad074a19d412441ef815e07e2043c141061e0bca005c00b010e031c02e829a810f021c0058206810f00040168423008a1124043846d08f2491a0a6c9d3275e027a043c189015e0602005c0010016108c21681fa8017031c02e800b052e02bc0dd400b800249643b99107287607e416382e300160602000c25b010e0a3400081ef051e00bc1ac814d000500060438001042a060c1198089097e098c12292e70581098e1468295015e09661d88002842b0c14001828d029b02bc14a4087851a098c14a808700021e441828173051e520c0f78359086a09640a682c106e24322105c4330679000614a828f0f3609e406e82c10002098c017828d015e000c1a0835905f20d8411981ef042a10744b280cf002e146c0bd824480030b0414a8085051e1e6c383827901ba2bc412c828d015e05740018701060a0d641b0817303de10741f8820b08f2112400092650b6e023a0cac177044e0b1414a81b90a5a0f9c0ca81b687cf0a548bb925b00060d640cb43e3840e084c13b80e105850f8617982750292089a17cc43906c105e602b82f8809703fc7244007800e012a021c0070085004e0038012801b05e4006413982720032074c0e900190f7e4a5800c83a307440064271800e09c21edc9d900190f5e209800c8487090c006437f86fe))) (q (q (ReplayFast.packedGroup 6 0x18c08581e101ee2e72095c0650c9601d435b80570662042c026809b068a44740f0816d028622d436488a880cb407433c40638102002c0328063055204f2032c81f00ca253a08dc3a9003e0d2208cc349003e0ef2086c38d0435042e035800a820f00040c68e2d049e40ca035c0b100d504163fc800081f72fb409080b304f503be0f889871a6d02f605e8000815f02bc42483e481c709740e040dd807a27ca06bc04d07da071401e8078818b30045ac8bed17ca0b446048bfd04ae0a6205cc12700d102be09081bf01660ae2056c0b31c61021e01e80da810700ec03c407d840a081c188406b816a003e0078dd480b30ad410b404580ea0db49fc809a80570ad4015403588ce00d401b8dab020a369201ac1e7149a227a016c0c51909004604890c2801f003c6ee80111bae020c090401180163784008820b01fe377c2f9926d01f500466f0800f1bba0fbc0058de30bd616ac0168dcf03fa50dc44487b7002252946ed402d9bc600b46ef843306de0d7c6f085ab001e377422781ab024211dc6ee83ef085a104401f8d9b030a02e438f8893100651bc3b684610ea2137c40e402d9bc216ac00585eb00b2003c6ee83ef085e45dc07d90d700d2151c3b68773035602bca0a879908ee04841d28a851b3602e49c48dda801f00b4005812b024210b40078de3008a377c2f680351bc201a41b24035825604840078045006a035c086800b1bc6377c2f6804116b2061c03a830d1bc2376c05680fb005e19f43408547268e51746f280af0b360ca428d9454806b00d46f040458256003c6f1807d074a0484216804116b2002c03a8de11bb6521433a8dcf1bae10cc1af836b0a6e021a007c12b00fa0e94090842d001e4cac25f84670eda1dcc3bc910701ba082c6eb80451bc201ac6f2851b0d4a17740da84fa81bb04ac090807d001e4cac3b9910708ce0e9425f80171bca01ac6f0407d87be010203ac0750216041c08c407581de05049e480dd0c32181c17a8107009a460404d803b007a038c9f2804702e206549b5834f0a8601f428e80750102046c0e6804a82370c0417a81eb0d6e046c37786e90b2e051453c8a9d093221720a2c0dd05960abc52a8a5d035e288a08dc619059a0b2c1de831c80eb4f94023804d2302009430c860706020bd420e81fb00ea19ac2ad84e9004e320c0f38c5080fb4f94023804d23021864303830105ea186c181845703f601d4335855b12fe01f208cc04d00764602085cbc1189231142358bbc81df4f2417a830305920b3c077805d0215041e08380dc82170374181940f076e0134083c0b502562d52077c0eb01de133401d40f9822e036e1048078819b0af44db8230818b190c5848191023502ae0268117001102a625f88a1029205cc969804d013502968058ffb1fde378c8018c03180e0642045c257009501f6274802680a7055c239805d00a6004c0cd819d033202d40598015024225cc1ed807d10ae210c1ee851c80a7017408c808b00a63d740fd84330289014e04580f5023201740c5847300a5022e02f80f904d1014e2b0808b030a02c406d80531045022e2b0801507b601f403c803d20b20fb454d82d31f4a11e47cf407d86660cac036c26f020e14fa028c04d06da026c10c815700a200f4030807d2386078c036823b01fe008c062818308aa1b6c92b835d019d01b68db805188e6012410888ad111e22a415480d0809f23d44838000808f00541af4041808e010402680948083011c085804701560254036834b0082029423b81d11baa378c6eb808b053d011e0b78f89008e0484017804f009a026c0b98051019a0d2405440cd807601348c081e111a20f1420f8b668153048420e801503f604a409d814711aa02a42a48e531bc622846e54051809a00ec8c0821921be48f4304861303c2115400a80cd09f5013e09081d102a6376a023c047073604840278197056a087c194832102de3e240178051007e0124108832680a303ac07387f50c760b9c18c8049064d013e026802f00760db41b9821f065201e2023c04702420144026821503f2013c01742158692372a027c04d0076460404d81730692378c5c4804f1c5d080e20e81e083f30134088c3491ca501460b78f89024201440fc82751c2e376c1e38111102d07e609081d102a7374c1d28dd502a61a1c6f0405182de0cdc09081f9030e133419281d11ba60e946ea805102a507e60fc8274808f011c13a809103f302d46ed419786561332023c0471bc2011c16280b5008e0484017804d0076026c8c081731c5a2e146e4804f83c210744504047824200bc7c485ab03f20374000818f044e0a2c1bd8047009e112c0f08015032d07e60fc8dd3074a375425f84670e3907e62d581f91c222d8c5b08dbb008e12fc22592d31c2600540f041f98a2a134425584bf08ce36f2090c1210097012c6f78e471c8238940c48b6f16e6013401e82190136018401381ab01fe088c1748e49041205d403e80151c65018601e820303f601f2025ce471c4a06245b78b7300c204840fd821903c225cc48d804a80c3391c71285350366062401383ed03fe085472480ff043207e40308979079219ca10cc04d013908560c48e47004e17cc1288e25007206cc5b78b7322ee0d9448d841d03c22a7a109c04d0076285404e41e1809a00ec04d809d00f701f4319800280c301840f0400380f6) (ReplayFast.packedGroup 6 0x18c014824b02361adc02c814d0216001c35b802b0a3a02ea02cc063005200e4024801f06d6092c00386b7030e0284095810b011a02741b6802b00d201bc1cf83e1047e0b6c0f7856d02d62d3a015c05900560cac04140c19b9209446db40a18256018c01480390092092c08d80070d6e0db403783bb0216037c0504063805200e4024801f02da017403180658256026a031c6b70052092c08d814d000e00e40878059073e09f4032401f805200e4024834304960dac9b4820f0d6e046c1ef814d000e01bc0b48247005200e400386b7003e006c04d80630182016419580f2818300a4003803902be09f407e406382fa00ac0af83230e9e17fc177405b81a600e601c80c100c600a412580070d6e06ac02d81d9005607a2060c0630052092c35b803903564eb2031c0390052092c06091b700c61adc0d5805b240603f600381e88183018c35b8029049606ac02d80070cce07a2031c6b7007200ac35b8029049646dc190805880b7046c1dd82468073042c01e4007800e00a4125803900b606ac1b58075001e2d640268219007a026c011804b05d2475c07c802f01f9016e35b80750052092c1b580390356018c003805b0002002c145804d0432018401e8189013605dc174819301f206da031c30706120bdc19a869480b70f3401c81ab06d6001c014824b00ea1adc153812b0216026c01e802323ae0df407e813504e607740ea805d06f218d433382090182012c3fa847114ae299c9fc8077148d001e085802900b600a4125800700c6046c06a40638052001c059812704d1001e019804d013600e401e8219005219f403a8063024e0b4403d8007083a119c28983870f9e044c14b4063809a00e401e8061043219f403a86b70a2e02cc080877300c603e404f935d08ce09ec17f409f883a07841aa815b04f5018e35b803900c24ecc068847300ba4d7404f851d083a2ab455480630d8a2942080c15d009a026c0b9872f220e50b426d846308de119c0758109034a0ebc1149405034d03ae026809b007a01d403c808700ae09ec1a2822881c7038c0a5405b800202cc02d40398052092c08d80d301d6048401c81b903b609d423382c5035a4b3201cc0eb0242034c014824b023619f403a86b700920a4c08680690ada16f428c8467007237dc6fc810109b608743d1879f13d21ebc3b883d9265637cc0fd81e1005d04060ac81491b3a17ec6db4039879a04841b580290496046c03a8039016a09440268e65013617bc0b98101028205640a48daf1b9200ec05f928b06890406233851909b61e8c3cf87a50f5e1dc439886e307f212b40d240eb805203ac021c1bf00860ae2075c0290496046c06980eb0d6e0a4c2de810d0cfa01d425d800b009a086406a809b08ce144c26d879f0ee24d7420e81e100f600bc00d851d11f6073c12340fb816602e2075c08d00510356048827681a7041c014406380b200ac195808080a7313c6258b67177e4324623402980a600a435b806301aa1a5408586b70a3a034c07580bb81be02ea06ac0750d6e061c06a816f1f12042c02e82190076037c108869501f20c3432680a081ab0c2c1eb81ec80c7014c014806301f6042c35b804d0432026c1b680df020213dc06a80ff2261040635b80df020207a206fc03b00ea192c06f811983f60782080c03b0d6e0e541c881010b0a01d4086845503c104362ff86090d210406316916d0fe903ee031801d0216084a069c04d04320db4069406380c61adc02e814d22960462079c10b00f1027e9d489bd013d018e35b806301d211cc0798a5d14a21b1c52b40f388e603cc36586df157d03ce55686c9154d03ae23986b700ba147407480eb01e62ab435f8aaa81e71b2c36b8ac481d7297452d86bd14a103a6068810101e9019635b80bb00c7017428e405380521adc197821b00b200ac1c5832d0656018c074851d0ace01940858053010103a602e86b70056016419580658216020a031c0590656086c1ba82b507060cbc031805d01d6446c08c80e880c7086c1ba8119029900a635b8063025602741b6810b00ca0164015832d0656020403c808703f6005401d805d08e6014c28e83db08ca009c0798029035205349fd85db09d103ce977810d11750196085812b06da026c04e80750d6e019432680d300ba13dc01d81e103f6037c06a811b2261037e3368333066201e2069c6b70a3a4ea4358860108ae051c06a40c7823e07840a1406580c61adc0a980631396031c45d819b0256026c04a813d1f12034c33e806501bd034e35b85cd24060e7a063c063139604ac04d86b7030a137402e8187012a05bc09e89e709ea279406389ff0daa27e2063c34f021600ec063812b06da02741c989b901a620e40018079033e03cc88e849b13f9037e0c5826881a700ec03a93f3022e037c06989fd1a2e278424780fa83170004089942f031d04f64e581a3027a09a42898180830b018c35b815382a614744f341539396068c09e82690a120a5a09ec9cb00cb0abc4fc406380ca18e403186b700b200ac195810b027a01e40a2c03b00b904f603186b700b20cac086802b00ca1a6c085808100f200ec28e8053115d04ae085804c80cb018c35b832d00b1018e35b80650256018c09e862d028a255c4e282a90016051e0fd8664828b018c36386c908aa270209ec69b1d7a1aec36489c880c704ac032864b00ea)) (q (ReplayFast.packedGroup 6 0x27c000803b0432013404d802100460074020801701aa00a402c80488137000413f828504f60a2c12f826480430084002804f007600fc050808301360294073409b800a013c01080a1010608640f8803f011a013404d836d007601d40b7813302fa0d143a780db01da084488d897106a502ae010814f014b49dc82240a180760454055408d809e086407f803f0786006c4488d3b000a013c039800b02f20284108808c8143013c0028219013b01d402c408d9a760dec1f6815513d602cc3824073912201ba01fc00b03a200fc002807300de07ec32794e080e7013404d80050076086401f801b00ea0f0c1b583ed00e617fc34782e5295a027401080d905d2197c046409d807601340118213047e0e5a039c03f00360fb4026800500760d3c03a83c300e60bec17e811705b6078404187f508f605a41db851b0df60e54003800b0346067c41e8871106621bc3a6886c80e700fc1f6821901fe0dac026809b000a00ec03a804503d619ac023807929920acc2748384807f001403a803f268e013c026821900c203e417f85ff2a0d00a60ae809f00c60b5415c401b800e002c00283af0056033c03a8029016a078420e85fb003501be03a81188057001c06780b31719003e003800e8037001c7188e55024202a46e640058016074400287e300350016003800b01d211cc0cf819b00de013404d802b103205c40b68133024a20fc0028393071e09f4430882f10be0a9418d833a800b001c005819f107e0e8c1a7819b103220ec189807310c20b5c00283ce80e7001c1a7800b033e068c42b819b10320e54373882f10c60a9497c87650ed5006e00580e908e6066c02e804d01360db410c8075078603dc6098d37023a04b431983250036240444b805111960d3c1a188d307460aac47f401b81ee047419280750432013404d86331a6e04b402e836d182611cc037802b078605c40998131013a006c03980a101fe002c0748473033601bc02e821900560f0c37981610272184c3008a0b29e20414812802700da09c2050c395048d0276026809b043201d403d8023002a07ec29283db07da030c11d93bd03621a32046c68f0c8101be02e804d01360db410c802b00ea002c1e181b300c200f4239819b033e03a4037807b002a0f6c04680f7182603bc08e812d00ee0c940508171026604c404e80230c021a3c0fb81c9072d0286003800b0336240444b88cb0552188c10688fe813b017403a803d009a026c10c807b002a0f6c23981710262128c221408d807a013404d807501b601e440c8057068a05b2037c0e908e6193c2ff860b0c960e143f1853b10be216c2b288588057002c0158029009e01ae02e80071caa2e346d9804d0136086403a824128763b7c3cf841d0ee201ec01e8dfb08a2399a027c1d1001500ae00380cf015a002a014c0070016003e05980ce8017002c00780290162002e014802b024e013404d80750016013c7ec8be51fbe016c0f08f2f23221c1c87383a71fb643247eb405b824e086413681fb002a3f747eb8fd501fe3f8430780e11fb614a42fc9347005d013e0158219009a013c20e81fb002a016c07f804a80b700cc01481270016016c03183fd012a01ac037802680d700cc014812700d601bea6f80ff014901ae8038bfb17ee06447f540639436245c233802680b750747fc8f3b08ce17ec2648916809f001c0158029024e01d40279017180240040f08f3b02c646443868239220e3fe49809008809f00ac0148127009a026c10c8075009e015401e806100f62ff432785ff0c16192c29d81f480ab001c03a8fad1f462f540f08f2902c646443868239220e3e849808fa4809f00ac01983ef0052049c0428219009a01d429a80ff009642c402790f10f6e1f04a528711011e0ff404a8bf503c23cda027c0751812078479e404b8122400a015c04d0136086403a802916b2376c6ea804b00f607846f0803d1b36373c237891b0055012e6ea8219005207ec00a8ddf1bae378401ccddb02ea00ae07f8de28053001c005834f07a21da438b80b6801700a41bd800b00020aec0c7805504be00ac0e08061054628940c0402b85760dec0c7825f00aa09a4168800b000205940278254805301ac014804d123200ac01c81670692012c0278c0117ca302401985eb2451013e01d804d0692026c10c807500f610740fd8059119a23d40278fdf1fc213947ce40598076013407c82fe809701341a483c3005200ac01c816702e2012c1088061018a013404d80dd043201d4186820906b9012e014802b02e200e40b38919280d00e6026803680570134015803781220d24801402b9bc200ac03a8b5916a62d5c6ea8d9b03c207ec00a80410096377c6eb82f11bb900ae48c8dd51bc205940158dcf0be601846ef402b9baa1a1c0b28dcf00c2377c6ea804b006e18c2014c10b1a76374c026809b04323f0c7e48be117be09647e88029083a078403d81571e5a00f423783151f3500a66e981271f8652140e38f9b00c23f3200fc1ab04ce0cd2003c01f00b600a4125811b0072018c0038141021600ec01580d500b2023403780e2811b06fc15c406f806600e4014807508ce01a412e8377037a080a034c075050a0464066405981aa00a401c80690096076c0dc82c508ce14d410e402b809a026c10c8029007201d405c856d0166012c06080a9083a107c1e2807a800f) (q (ReplayFast.packedGroup 6 0x8440b788b0802b02cc002400f80ca03cc095810b00ea03f400d83ed001e00540878a0f182607ac02280810106011c20e8473028605b400b80ff026e119c47e8897054202f200bc00511ea245c23381a0802b001c07e810b000a007400d800f002e0174076841d002a007c0128467034200841f140258216001448b83fd05e60086059804a803f01d400380050216007400d805d01da005420e803b002e061c28d8033001e012406c83dd022e0b6c0418331027e118c8b0935d0eee1c4400f84c90296131403480d4803f00141f6951f04ba095c05781c0803b0194003810b000a006c08f801700ba0314059838900020a1406a825d0051006e032800f0036007c012801d01462f3c212811f000e00140518c4b0a36005c0bd8c58803f003c00d801f004200961c2801d803a003a010c00500ca042c08080f300ea00cc01e842b0a5a289419c814107fa050c7c482f30eda03e417080b323fa439ca06804b074a2fcc222812f019d007e002807504ae03fc00e800105060a1c04b80fd098d006e002800f0036007462a8c7f17a23224142842b0152049a00ec0750216019406e809d01b200bc087401b803a42a4644801b05790076002800f003a315463f842b05aa300200ec07502160194002803d001e01ec20e801d00020b0c16a82ba803b040403a810b000a006c84f8f91097e1e3404e8f568037019403a810b000a00f403d841d001e132448b84670401003e0028027001e006c15c80b31ff1006e00280650256042c01e801b04960a24045836b0356037413d801f0046082416c401b800a01d40858065007a006c2968f9311ea1074210809900f5006e03a810b000a040484a8c471f1a12fc3c6809d1ea5003e07e8005004e006400d86ff001e000484a902f1f1a17cc01881ff02a2026c3a3808e8037006481b90990a62003a00cc0430009003e002810b1f2623d46fa841d0842026407680e8801b0214002c10b000a0514095810b020203f40078005012a003400d841d002a07ec094813b0032024c1f880011c5a38bc6de85f3089602243c240198256001400d8121083a00340078095003a00646f080a91b9100760958121083a003c0028095031e02a4113401b800e01d408580650a36466c03d40198256042c0808075001e001404a841d002a07ec0948121027600e40ba80a91b95003608580070a36115c0fd8016800b0014095800d0692396a006c07500ca042c0028b7d1cb238a40dd800f001a01ec076803d1b5611746f9400d8216001472c8e290376003c00a81fb1c6e05d472b4005820201d400780051c5a000425c8121001a0f6c7118479131a1ea407f8e2f111617ac406400d80ca01d4079810b000e2d9c023801506de040c230848500f603b407386050c2e00f44b98543001a081c33194f0801b38b40008e2b1462538a002c12b00ea042c08080f3001e0014006803b003a048401181f1003200540fd801b0142020c01081291c7238ec0be80e50e9e4c2a010c101131a1ea43d5876f0efa21a41d9401b801e190c5c283c5160e0bc45c0401980ea042c032800f0242119c03d8651078a032498d400d800a003c25c81230216019403a8121153e003400a802107b607ec239801b0032038c69b88b300fe030403683168033042c007802b00f20064012803d01ae227c4f4898500be0ab4557402b80ca042c02b80df010e0ca41f689e90185008600781430069006e0ef8b58801b001c032810b025611cc05a8a750dde22cc53d80811096015c194849b008a29ca002c0750216019420e800500c200f47af835500f5001603a80650216006c1b580ff083a04840918473153e10ac20f83c500f600840408005028605b400688fa800b0194079810b02fa037c03e83291b5a00146ef400d883e006c20e800f001a36fc6eb83471b49008603280750216001c239841d116603dc03f8071023a033424b80c107b643541b780cb014e13ca00dc10b083a03b4090841f0789003e095810b01220442003c0750216001c007809d00560132007c01b0042003c02c400780360084003803f0166016201fc10b0036001c01e80b300ea042c032801b01fe023401f8007009a049c058853d00f5006e00d804101a5006e03a810b0042013c00d809c8083042c035803e804301d408580ff007e0084020803b00e601ac06940738216010401d8073011b042c04880b880e7001c01f800f014a02c4237891b0175010603a80650216001c03d804d0166006a010c075021607ec00a80ff007e001c046802100e60794020408d821607ec00a803f000e093c007809f011a074c052403f807e001c05980b6820305cc03240fd84da01d2079c12b06d901d60858218805301d4014401f80ea007a063c075018d01f603a807c80f701d403d40ed80ea078203fc07502590016002807e81cf01d43a040e380ea18ca070c0750565033e03a8d16800f001c06740df80ea0d1206cc0750619034e0038de4819b001452c40c3800a294a060c005149d02ee00390168173001c86640b7800e3f8a05ac005148902c60038f3e815b00140d240a5800e406204fc0072025026e00282b0811b001c7f84073800e38fa02cc0071f59013e0038dfa809b001c6054041800e39a201fc0071c6100860038e628037001c5c6400b8f220c7a002c00b000a006c01f804f078601cc04683c700ea) (ReplayFast.packedGroup 5 0x216002401e8001000a000c06d400580ea007c06c400380ea04ac00380650216007c0008009007a03bc0708325001622cc03f807b00ee06ac8db802304ce04c4028400180160034000800300290006002800104ae3152001c005001e042c00e800b0f4e0034004803d0fc6000c20e80330022095c07581e705010046002801d005a31ca006c10b003a0014004803d00161f8c001841d00c2014c00a87a7283a018c5e4400b8256001c00481ab150900260028101003a002c0a0800d00220574009800907aa2fb476e8bf48027001403a800b0022058c0ae800d01e209547948f3b123603fc79e4011821604ac0058141002200dc00280b30025005600e8c6b06b631e45f988c117890046085809100124c7c6404009800e007c095810b01e6007401d8987017e028400480830e9602aa006c01702160014484800102ba059c7ef8be50021002e005800d002a05fc7eb4015803a042c0028107000200547ef8be51f3a3f6c01884b90a0e43242708f2f00233f0c02d80ec801b0014005801b0001002e002800b098a1c2c38687710e5e0034008802100320802010c00501663e8a00cc0050202042c8828315083a107c24e84a506b602b407680f48023042c095834900210036002801900161314383802101660074006807507de3fd47fc94a501fe3fea010c005003a13143869107002a119c9ec8df5201214d47d24019800a03ec005c00500ea042c00e80330042006407f80d503e6119c012814b056e0bac96c81e709724f6422782bf083a002c3cd402580ea042c00e800501fe035412e81cb04c2070a010c10b02560084048834904ed0086002801d0066023c38691070042119c9ec8df5039614d415b4021800a042c019808f0e161dc415c83a103ae09ec22888f504a61074076401f82fa001a00ec00703060192007c125000f001c079806502160014007806103f6019c11c83db023e304c063806f08e605b400e801f01a223a440c88f9093200641d08df4803f001c032810b000a0074007806103f608e408f806f1eee031c03384c50e161dc400f80190ada0ecc81a401f81e60194003810b000a003c0fd8239018e0074262870b0ee2304c030811f00de3ddc0b6847308ae141403383db016603a41d2805526ba37d440c88f9134e14d424c90c0803b0194003810b000a003c0fd823900c2047c0378f7708ae14140008107016603a47ec89a70749005e085812b01220d24850400f800a003c0008017003702cc7ec401782020014085800f046a006c0838001003a0fb400a8fdf074a233425f801700b61e340768f2e802f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31417 : (runProg 6 (evenMask 217) (s31417,get4 s31417 0) p31417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h80 h85 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3891,(R (R (R Z7476 u80 80) u110 110) u118 118),(R u1 Z3 1)⟩,⟨Z1004,Z5530,Z1004,Z1004⟩,⟨Z1765,(R (R Z6340 u80 80) u118 118),Z1765,Z1765⟩,⟨(R u121 Z2931 121),(R Z6973 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z192 u72 72),Z5055,Z7683,(R Z192 u72 72)⟩,⟨Z1182,(R Z5764 u120 120),Z1182,Z1182⟩,⟨Z2214,(R Z6668 u110 110),Z2214,Z2214⟩,⟨Z3172,Z7051,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z555 91),Z5162,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),(R Z5870 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2433 u103 103),(R Z6789 u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3341,(R Z7154 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z764,Z5382,Z764,Z764⟩,⟨Z1536,(R Z6088 u70 70),Z1536,Z1536⟩,⟨Z2663,(R Z6887 u70 70),Z2663,Z2663⟩,⟨Z3649,(R Z7336 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4941,(R Z7506 u110 110),(R u65 Z31 65)⟩,⟨Z1029,(R Z5621 u120 120),Z1029,Z1029⟩,⟨Z1821,(R Z6466 u108 108),Z1821,Z1821⟩,⟨(R u57 Z2949 57),(R Z6991 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5086,(R (R Z7757 u98 98) u110 110),(R (R Z352 u69 69) u103 103)⟩,⟨(R u8 Z1213 8),Z5795,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2236,(R (R Z6721 u70 70) u98 98),Z2236,Z2236⟩,⟨Z3234,(R Z7077 u80 80),Z3234,Z3234⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5185,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1421 91),Z5982,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2516 121),Z6820,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3433,(R Z7171 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u8 Z795 8),Z5406,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1553,(R Z6129 u98 98),Z1553,Z1553⟩,⟨(R Z2695 u120 120),(R Z6906 u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3746,(R (R Z7404 u80 80) u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z88,Z5002,(R Z7636 u108 108),Z88⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5705,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1882 37),(R Z6534 u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2998,(R (R (R Z7016 u70 70) u108 108) u110 110),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z441 65),(R Z5111 u120 120),(R (R (R Z7820 u108 108) u110 110) u118 118),(R u65 Z441 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5814,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z2291 37),Z6739,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3269,Z7107,Z3269,Z3269⟩⟩,⟨⟨Z671,Z5279,Z671,Z671⟩,⟨(R u85 Z1475 85),(R Z6019 u118 118),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2591 u98 98),(R Z6839 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3536,(R Z7205 u98 98),Z3536,Z3536⟩⟩,⟨⟨Z909,Z5457,Z909,Z909⟩,⟨(R u91 Z1598 91),(R Z6206 u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2774 u38 38),(R (R Z6925 u70 70) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3817,(R Z7433 u80 80),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z141,Z5027,(R Z7657 u118 118),Z141⟩,⟨(R Z1116 u21 21),Z5735,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z6580 u110 110),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z3093,(R Z7032 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z499,Z5141,Z499,Z499⟩,⟨Z1350,Z5850,Z1350,Z1350⟩,⟨Z2388,Z6765,Z2388,Z2388⟩,⟨Z3288,(R Z7128 u98 98),Z3288,Z3288⟩⟩,⟨⟨Z688,Z5338,Z688,Z688⟩,⟨Z1511,(R Z6058 u70 70),Z1511,Z1511⟩,⟨Z2647,(R Z6865 u108 108),Z2647,Z2647⟩,⟨Z3613,(R Z7284 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z936,Z5480,Z936,Z936⟩,⟨Z1650,(R Z6308 u80 80),Z1650,Z1650⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z6943 u70 70) u80 80) u118 118),(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,⟨Z3860,(R (R Z7451 u80 80) u98 98),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4597,(R (R Z7480 u80 80) u118 118),(R u1 Z7 1)⟩,⟨Z1011,Z5556,Z1011,Z1011⟩,⟨Z1788,(R Z6344 u80 80),Z1788,Z1788⟩,⟨(R u121 Z2935 121),(R Z6978 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5066,(R (R Z7720 u110 110) u118 118),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1187 85),Z5776,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2221 u108 108),(R Z6692 u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3180,Z7056,Z3180,Z3180⟩⟩,⟨⟨Z565,Z5171,Z565,Z565⟩,⟨(R u91 Z1389 91),(R Z5942 u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2438,Z6794,Z2438,Z2438⟩,⟨Z3373,(R Z7158 u110 110),Z3373,Z3373⟩⟩,⟨⟨Z770,(R Z5386 u120 120),Z770,Z770⟩,⟨Z1540,(R Z6096 u70 70),Z1540,Z1540⟩,⟨Z2667,(R Z6892 u70 70),Z2667,Z2667⟩,⟨Z3665,(R Z7347 u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4946,Z7510,(R u1 Z37 1)⟩,⟨Z1033,Z5670,Z1033,Z1033⟩,⟨Z1828,Z6474,Z1828,Z1828⟩,⟨(R u57 Z2954 57),(R (R Z6996 u70 70) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u8 Z358 8),Z5091,(R (R Z7763 u98 98) u118 118),(R u8 Z358 8)⟩,⟨(R u8 Z1218 8),Z5799,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2241,(R Z6726 u70 70),Z2241,Z2241⟩,⟨Z3247,(R Z7081 u80 80),Z3247,Z3247⟩⟩,⟨⟨Z640,Z5190,Z640,Z640⟩,⟨(R u91 Z1425 91),(R Z5992 u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2541,Z6825,Z2541,Z2541⟩,⟨Z3446,(R Z7188 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z859 65),Z5410,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),(R Z6142 u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2699 u120 120),(R (R Z6911 u70 70) u110 110),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3752,(R (R Z7408 u80 80) u118 118),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5006,Z7642,(R u1 Z103 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5711,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z1969 37),(R (R Z6546 u98 98) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7020 u70 70) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z471,Z5116,(R (R Z7837 u110 110) u118 118),Z471⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5820,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2336,Z6744,Z2336,Z2336⟩,⟨Z3273,(R Z7112 u110 110),Z3273,Z3273⟩⟩,⟨⟨Z675,Z5305,Z675,Z675⟩,⟨(R u85 Z1487 85),(R Z6031 u70 70),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2600,(R Z6844 u98 98),Z2600,Z2600⟩,⟨Z3563,(R Z7231 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z916,Z5462,Z916,Z916⟩,⟨Z1621,(R Z6224 u118 118),Z1621,Z1621⟩,⟨(R Z2779 u38 38),(R (R Z6929 u70 70) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3822,(R (R Z7438 u80 80) u110 110),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z165,Z5033,(R (R Z7670 u108 108) u118 118),Z165⟩,⟨Z1132,(R Z5748 u120 120),Z1132,Z1132⟩,⟨Z2129,(R (R Z6630 u108 108) u110 110),Z2129,Z2129⟩,⟨(R Z3101 u108 108),(R Z7036 u70 70),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z507,Z5148,Z507,Z507⟩,⟨Z1354,Z5854,Z1354,Z1354⟩,⟨Z2401,(R Z6772 u108 108),Z2401,Z2401⟩,⟨Z3296,(R Z7133 u98 98),Z3296,Z3296⟩⟩,⟨⟨Z703,Z5358,Z703,Z703⟩,⟨Z1516,(R Z6066 u70 70),Z1516,Z1516⟩,⟨Z2651,(R Z6870 u110 110),Z2651,Z2651⟩,⟨Z3617,(R (R Z7297 u80 80) u98 98),Z3617,Z3617⟩⟩,⟨⟨(R u91 Z964 91),Z5494,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1656 u80 80),(R Z6316 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2861,(R Z6948 u70 70),Z2861,Z2861⟩,⟨Z3868,(R Z7456 u80 80),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4671,(R Z7484 u80 80),(R u1 Z13 1)⟩,⟨Z1018,Z5579,Z1018,Z1018⟩,⟨Z1811,(R Z6362 u98 98),Z1811,Z1811⟩,⟨(R u121 Z2939 121),(R (R Z6982 u70 70) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z300,Z5074,(R (R Z7738 u98 98) u118 118),Z300⟩,⟨Z1193,(R Z5783 u120 120),Z1193,Z1193⟩,⟨Z2227,(R Z6708 u118 118),Z2227,Z2227⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7065 u118 118),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z583,Z5177,Z583,Z583⟩,⟨(R u91 Z1393 91),(R Z5956 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2445,(R Z6799 u108 108),Z2445,Z2445⟩,⟨Z3380,(R Z7162 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z778,Z5390,Z778,Z778⟩,⟨Z1544,Z6103,Z1544,Z1544⟩,⟨Z2673,(R Z6897 u70 70),Z2673,Z2673⟩,⟨Z3697,(R (R Z7359 u98 98) u118 118),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4958,(R (R Z7525 u98 98) u110 110),(R u1 Z41 1)⟩,⟨Z1037,Z5677,Z1037,Z1037⟩,⟨Z1838,(R Z6482 u118 118),Z1838,Z1838⟩,⟨(R u121 Z2975 121),(R (R Z7000 u70 70) u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u8 Z365 8),Z5096,(R Z7778 u108 108),(R u8 Z365 8)⟩,⟨Z1223,Z5804,Z1223,Z1223⟩,⟨Z2245,(R Z6730 u70 70),Z2245,Z2245⟩,⟨Z3260,Z7086,Z3260,Z3260⟩⟩,⟨⟨Z645,(R Z5204 u120 120),Z645,Z645⟩,⟨(R u91 Z1429 91),(R Z6004 u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2557,(R Z6829 u98 98),Z2557,Z2557⟩,⟨Z3475,(R Z7193 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5417,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1584 91),(R Z6158 u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2754,(R Z6915 u70 70),Z2754,Z2754⟩,⟨Z3793,(R (R Z7424 u80 80) u98 98),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5017 u120 120),(R Z7647 u98 98),(R u65 Z117 65)⟩,⟨Z1108,Z5718,Z1108,Z1108⟩,⟨(R u37 Z1973 37),(R Z6554 u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7024 u70 70) u110 110) u118 118),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z485,Z5128,Z485,Z485⟩,⟨Z1307,(R Z5834 u120 120),Z1307,Z1307⟩,⟨Z2348,(R Z6749 u80 80),Z2348,Z2348⟩,⟨Z3277,Z7116,Z3277,Z3277⟩⟩,⟨⟨Z680,Z5318,Z680,Z680⟩,⟨Z1501,(R Z6040 u70 70),Z1501,Z1501⟩,⟨Z2626,(R Z6849 u108 108),Z2626,Z2626⟩,⟨Z3575,(R Z7242 u110 110),Z3575,Z3575⟩⟩,⟨⟨Z927,(R Z5469 u120 120),Z927,Z927⟩,⟨Z1630,(R Z6284 u118 118),Z1630,Z1630⟩,⟨Z2815,(R (R Z6934 u70 70) u80 80),Z2815,Z2815⟩,⟨Z3830,(R Z7442 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z181,Z5039,(R Z7674 u110 110),Z181⟩,⟨(R Z1169 u21 21),Z5752,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R Z6642 u108 108) u118 118),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z3111 57),Z7042,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z511,(R Z5153 u120 120),Z511,Z511⟩,⟨(R u27 Z1363 27),(R Z5858 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2407,(R Z6779 u80 80),Z2407,Z2407⟩,⟨(R Z3311 u120 120),(R Z7138 u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z5364,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1524,(R (R Z6075 u70 70) u108 108),Z1524,Z1524⟩,⟨Z2655,(R Z6875 u118 118),Z2655,Z2655⟩,⟨Z3635,(R Z7303 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u91 Z973 91),Z5500,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6327 u80 80) u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2870,(R (R Z6953 u70 70) u110 110),Z2870,Z2870⟩,⟨Z3876,(R Z7460 u80 80),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4912,(R Z7488 u80 80),(R u65 Z21 65)⟩,⟨Z1025,Z5596,Z1025,Z1025⟩,⟨(R Z1815 u97 97),(R Z6454 u98 98),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u121 Z2943 121),(R Z6987 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5082,(R (R (R Z7751 u98 98) u108 108) u118 118),(R (R Z347 u69 69) u72 72)⟩,⟨(R u8 Z1204 8),Z5789,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2232,(R (R Z6716 u70 70) u80 80),Z2232,Z2232⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7072 u80 80) u98 98),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R Z612 u80 80),Z5181,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1399 27),(R Z5972 u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2454,(R Z6803 u118 118),Z2454,Z2454⟩,⟨Z3415,Z7166,Z3415,Z3415⟩⟩,⟨⟨(R u8 Z788 8),Z5401,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1549,(R Z6112 u80 80),Z1549,Z1549⟩,⟨Z2687,(R Z6901 u70 70),Z2687,Z2687⟩,⟨Z3729,(R Z7399 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4965,(R (R Z7554 u110 110) u118 118),(R u1 Z45 1)⟩,⟨Z1041,Z5695,Z1041,Z1041⟩,⟨(R u104 Z1863 104),Z6489,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2979 121),(R Z7005 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z406,Z5100,(R Z7788 u118 118),Z406⟩,⟨(R Z1248 u72 72),Z5809,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2278 37),Z6734,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3265,Z7091,Z3265,Z3265⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5268,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1468 u21 21),Z6014,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2582,Z6834,Z2582,Z2582⟩,⟨Z3496,(R Z7198 u80 80),Z3496,Z3496⟩⟩,⟨⟨Z901,Z5442,Z901,Z901⟩,⟨(R u91 Z1591 91),(R Z6176 u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2764,(R Z6920 u70 70),Z2764,Z2764⟩,⟨Z3811,(R Z7429 u80 80),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5023,(R Z7651 u98 98),(R u65 Z127 65)⟩,⟨Z1112,Z5722,Z1112,Z1112⟩,⟨(R u57 Z2076 57),(R Z6564 u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z3073,(R (R Z7028 u70 70) u118 118),Z3073,Z3073⟩⟩,⟨⟨Z492,Z5135,Z492,Z492⟩,⟨Z1344,Z5841,Z1344,Z1344⟩,⟨(R Z2354 u38 38),(R Z6757 u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3281,Z7123,Z3281,Z3281⟩⟩,⟨⟨Z684,Z5328,Z684,Z684⟩,⟨Z1507,(R (R Z6044 u70 70) u80 80),Z1507,Z1507⟩,⟨Z2642,(R Z6853 u118 118),Z2642,Z2642⟩,⟨Z3593,(R Z7262 u118 118),Z3593,Z3593⟩⟩,⟨⟨Z932,Z5476,Z932,Z932⟩,⟨Z1641,(R Z6302 u80 80),Z1641,Z1641⟩,⟨Z2830,(R (R (R Z6939 u70 70) u80 80) u108 108),Z2830,Z2830⟩,⟨Z3841,(R (R (R Z7447 u80 80) u98 98) u110 110),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5043 u120 120),Z7678,(R Z188 u72 72)⟩,⟨(R u85 Z1177 85),(R Z5757 u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2175,(R Z6656 u110 110),Z2175,Z2175⟩,⟨(R u121 Z3138 121),(R Z7047 u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z546 91),Z5157,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1380 91),(R Z5864 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,(R Z6784 u80 80),Z2427,Z2427⟩,⟨(R Z3315 u120 120),(R Z7142 u118 118),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z733,Z5376,Z733,Z733⟩,⟨Z1530,(R (R Z6079 u70 70) u110 110),Z1530,Z1530⟩,⟨Z2659,(R Z6881 u118 118),Z2659,Z2659⟩,⟨Z3642,Z7308,Z3642,Z3642⟩⟩,⟨⟨(R u91 Z982 91),(R Z5505 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u38 38),(R Z6334 u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2884 u40 40),(R Z6957 u70 70),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3882,(R (R (R Z7471 u80 80) u108 108) u118 118),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4081,(R (R Z7477 u80 80) u110 110),(R u1 Z4 1)⟩,⟨Z1005,Z5545,Z1005,Z1005⟩,⟨Z1773,(R Z6341 u80 80),Z1773,Z1773⟩,⟨(R u121 Z2932 121),(R (R Z6975 u70 70) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z193 u72 72),Z5056,Z7684,(R Z193 u72 72)⟩,⟨Z1183,Z5766,Z1183,Z1183⟩,⟨(R Z2217 u108 108),Z6674,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3173,Z7052,Z3173,Z3173⟩⟩,⟨⟨(R u91 Z557 91),Z5163,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),(R Z5871 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z6790 u80 80) u118 118),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3352,(R (R Z7155 u108 108) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z765,Z5383,Z765,Z765⟩,⟨Z1537,(R (R Z6090 u70 70) u118 118),Z1537,Z1537⟩,⟨Z2664,(R Z6889 u70 70),Z2664,Z2664⟩,⟨Z3651,(R Z7337 u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4943,Z7507,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1030,Z5654,Z1030,Z1030⟩,⟨Z1822,(R Z6468 u108 108),Z1822,Z1822⟩,⟨(R u57 Z2950 57),(R (R Z6992 u70 70) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u8 Z354 8),Z5087,(R Z7759 u98 98),(R u8 Z354 8)⟩,⟨Z1214,Z5796,Z1214,Z1214⟩,⟨Z2237,(R Z6722 u70 70),Z2237,Z2237⟩,⟨Z3239,(R Z7078 u80 80),Z3239,Z3239⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5187 u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1422 91),Z5983,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2523 121),(R Z6822 u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3441,(R Z7173 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u8 Z797 8),Z5407,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1554 27),(R Z6130 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2696 u120 120),(R (R Z6907 u70 70) u98 98),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3747,(R (R Z7405 u80 80) u110 110),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5003,(R Z7637 u110 110),(R u1 Z89 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5707,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 Z1883 37),(R Z6536 u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2999,(R (R Z7017 u70 70) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z450 65),Z5112,(R (R Z7821 u108 108) u110 110),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5815,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2330,(R Z6741 u108 108),Z2330,Z2330⟩,⟨Z3270,(R Z7108 u98 98),Z3270,Z3270⟩⟩,⟨⟨Z672,(R Z5281 u120 120),Z672,Z672⟩,⟨(R u85 Z1481 85),(R Z6020 u118 118),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z6841 u98 98) u108 108),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,⟨Z3538,Z7227,Z3538,Z3538⟩⟩,⟨⟨Z911,Z5458,Z911,Z911⟩,⟨Z1606,(R Z6210 u110 110),Z1606,Z1606⟩,⟨(R Z2776 u38 38),(R (R Z6926 u70 70) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3818,(R (R Z7434 u80 80) u98 98),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5028,Z7659,(R u8 Z158 8)⟩,⟨(R u85 Z1122 85),Z5736,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2117,(R Z6590 u118 118),Z2117,Z2117⟩,⟨Z3096,(R Z7033 u70 70),Z3096,Z3096⟩⟩,⟨⟨Z500,(R Z5144 u120 120),Z500,Z500⟩,⟨Z1351,Z5851,Z1351,Z1351⟩,⟨Z2389,Z6767,Z2389,Z2389⟩,⟨Z3290,(R (R Z7130 u98 98) u108 108),Z3290,Z3290⟩⟩,⟨⟨Z689,Z5339,Z689,Z689⟩,⟨Z1512,(R Z6060 u70 70),Z1512,Z1512⟩,⟨Z2648,(R (R Z6866 u108 108) u118 118),Z2648,Z2648⟩,⟨Z3614,(R Z7293 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u27 Z941 27),Z5485,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1653 u80 80),(R (R Z6310 u80 80) u98 98),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6944 u70 70) u80 80),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨Z3861,(R (R Z7452 u80 80) u98 98),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4605 u120 120),(R Z7481 u80 80),(R u1 Z8 1)⟩,⟨Z1014,Z5557,Z1014,Z1014⟩,⟨Z1789,(R Z6348 u80 80),Z1789,Z1789⟩,⟨(R u121 Z2936 121),(R (R Z6979 u70 70) u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z259 8),Z5067,Z7728,(R u8 Z259 8)⟩,⟨(R u85 Z1188 85),Z5777,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2222,(R Z6702 u118 118),Z2222,Z2222⟩,⟨Z3181,(R Z7058 u98 98),Z3181,Z3181⟩⟩,⟨⟨Z576,(R Z5174 u120 120),Z576,Z576⟩,⟨(R u91 Z1390 91),(R Z5953 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,Z6795,Z2439,Z2439⟩,⟨Z3375,(R Z7159 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R Z771 u80 80),Z5387,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1541,(R Z6098 u70 70),Z1541,Z1541⟩,⟨Z2668,(R (R Z6894 u70 70) u108 108),Z2668,Z2668⟩,⟨Z3666,Z7349,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4947,Z7511,(R u1 Z38 1)⟩,⟨Z1034,Z5672,Z1034,Z1034⟩,⟨Z1832,Z6476,Z1832,Z1832⟩,⟨(R u57 Z2955 57),(R (R Z6997 u70 70) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u8 Z359 8),Z5092,(R (R Z7767 u98 98) u118 118),(R u8 Z359 8)⟩,⟨Z1219,Z5800,Z1219,Z1219⟩,⟨Z2242,(R Z6727 u70 70),Z2242,Z2242⟩,⟨Z3251,Z7083,Z3251,Z3251⟩⟩,⟨⟨Z642,Z5191,Z642,Z642⟩,⟨(R u91 Z1426 91),Z5994,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2547,(R Z6826 u118 118),Z2547,Z2547⟩,⟨Z3447,(R Z7190 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5411,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1571 27),(R Z6144 u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2703 37),(R Z6912 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3753,(R Z7409 u80 80),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5012,(R Z7643 u98 98),(R u1 Z104 1)⟩,⟨Z1095,Z5715,Z1095,Z1095⟩,⟨(R u37 Z1970 37),(R (R Z6548 u98 98) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7021 u70 70) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z481,Z5118,(R (R Z7841 u110 110) u118 118),Z481⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5822,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2339,(R Z6745 u118 118),Z2339,Z2339⟩,⟨Z3274,Z7113,Z3274,Z3274⟩⟩,⟨⟨Z676,(R Z5308 u120 120),Z676,Z676⟩,⟨(R u85 Z1493 85),(R Z6032 u70 70),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2606,(R (R Z6845 u98 98) u118 118),Z2606,Z2606⟩,⟨Z3564,(R Z7232 u110 110),Z3564,Z3564⟩⟩,⟨⟨Z918,Z5463,Z918,Z918⟩,⟨Z1622,(R Z6234 u80 80),Z1622,Z1622⟩,⟨Z2806,(R Z6930 u70 70),Z2806,Z2806⟩,⟨Z3823,(R Z7439 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z175,Z5035,(R Z7671 u108 108),Z175⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z5749 u120 120),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z2130,(R (R Z6632 u108 108) u110 110),Z2130,Z2130⟩,⟨(R Z3102 u108 108),(R Z7038 u80 80),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z508,Z5149,Z508,Z508⟩,⟨Z1355,Z5855,Z1355,Z1355⟩,⟨Z2403,(R Z6773 u110 110),Z2403,Z2403⟩,⟨Z3300,(R (R Z7134 u98 98) u118 118),Z3300,Z3300⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R Z5359 u120 120),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨Z1518,(R Z6068 u70 70),Z1518,Z1518⟩,⟨Z2652,(R (R Z6871 u110 110) u118 118),Z2652,Z2652⟩,⟨Z3620,(R Z7298 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u91 Z967 91),(R Z5495 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1657 u80 80),(R (R Z6322 u80 80) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2863,(R (R Z6949 u70 70) u98 98),Z2863,Z2863⟩,⟨Z3873,(R Z7457 u80 80),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4906,(R Z7485 u80 80),(R u1 Z16 1)⟩,⟨Z1019,(R Z5582 u120 120),Z1019,Z1019⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6390 u118 118),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2940 121),(R Z6983 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z308 8),Z5076,(R Z7740 u98 98),(R u8 Z308 8)⟩,⟨Z1199,(R Z5784 u120 120),Z1199,Z1199⟩,⟨Z2229,(R Z6713 u70 70),Z2229,Z2229⟩,⟨(R Z3207 u110 110),(R Z7068 u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z588,Z5178,Z588,Z588⟩,⟨(R u27 Z1395 27),Z5958,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2447,(R Z6800 u110 110),Z2447,Z2447⟩,⟨Z3382,Z7163,Z3382,Z3382⟩⟩,⟨⟨(R u8 Z779 8),Z5394,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1545,(R Z6109 u80 80),Z1545,Z1545⟩,⟨Z2676,(R (R Z6898 u70 70) u118 118),Z2676,Z2676⟩,⟨Z3716,(R (R Z7377 u108 108) u110 110),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4959,(R (R Z7528 u98 98) u118 118),(R u1 Z42 1)⟩,⟨Z1038,Z5678,Z1038,Z1038⟩,⟨(R u104 Z1850 104),(R Z6484 u118 118),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2976 121),(R (R Z7002 u70 70) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z367 8),Z5097,(R Z7781 u108 108),(R u8 Z367 8)⟩,⟨Z1229,Z5805,Z1229,Z1229⟩,⟨Z2246,Z6731,Z2246,Z2246⟩,⟨Z3262,(R Z7088 u108 108),Z3262,Z3262⟩⟩,⟨⟨Z647,Z5205,Z647,Z647⟩,⟨(R u91 Z1430 91),(R Z6006 u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2558,Z6830,Z2558,Z2558⟩,⟨Z3489,(R (R Z7195 u80 80) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z883,Z5431,Z883,Z883⟩,⟨(R u91 Z1585 91),(R Z6160 u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2755,(R Z6916 u70 70),Z2755,Z2755⟩,⟨Z3794,(R Z7425 u80 80),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5019,(R Z7648 u98 98),(R u65 Z118 65)⟩,⟨Z1109,Z5719,Z1109,Z1109⟩,⟨(R u37 Z1974 37),(R (R Z6558 u98 98) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3052,(R (R Z7025 u70 70) u110 110),Z3052,Z3052⟩⟩,⟨⟨Z486,Z5129,Z486,Z486⟩,⟨Z1324,Z5837,Z1324,Z1324⟩,⟨(R Z2350 u38 38),Z6750,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3278,Z7117,Z3278,Z3278⟩⟩,⟨⟨Z681,Z5321,Z681,Z681⟩,⟨Z1502,(R (R Z6041 u70 70) u80 80),Z1502,Z1502⟩,⟨Z2632,(R Z6850 u110 110),Z2632,Z2632⟩,⟨Z3579,(R (R Z7250 u98 98) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z929,Z5470,Z929,Z929⟩,⟨Z1632,(R Z6294 u80 80),Z1632,Z1632⟩,⟨Z2824,(R (R Z6935 u70 70) u80 80),Z2824,Z2824⟩,⟨Z3833,(R Z7443 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z182,Z5040,(R (R Z7675 u110 110) u118 118),Z182⟩,⟨(R Z1170 u21 21),Z5753,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R Z6644 u108 108) u118 118),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z3112 57),(R Z7043 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z522 27),Z5154,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),Z5860,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,(R Z6781 u80 80),Z2414,Z2414⟩,⟨(R Z3312 u120 120),(R Z7139 u110 110),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z724,Z5365,Z724,Z724⟩,⟨Z1527,(R (R Z6076 u70 70) u108 108),Z1527,Z1527⟩,⟨Z2656,Z6876,Z2656,Z2656⟩,⟨Z3637,(R (R Z7304 u80 80) u118 118),Z3637,Z3637⟩⟩,⟨⟨(R u91 Z977 91),Z5501,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6328 u80 80) u110 110),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2872,(R Z6954 u70 70),Z2872,Z2872⟩,⟨Z3877,(R (R (R Z7468 u80 80) u108 108) u110 110),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4914,Z7501,(R u65 Z22 65)⟩,⟨Z1026,Z5606,Z1026,Z1026⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6456 u98 98),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u121 Z2944 121),(R Z6988 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5083,(R (R Z7752 u98 98) u108 108),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1205,Z5790,Z1205,Z1205⟩,⟨Z2233,(R Z6717 u70 70),Z2233,Z2233⟩,⟨Z3211,(R Z7073 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5182,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u27 Z1401 27),Z5974,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2469 104),Z6804,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3417,(R Z7167 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u8 Z791 8),Z5403,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1550,Z6114,Z1550,Z1550⟩,⟨Z2688,(R (R Z6902 u70 70) u80 80),Z2688,Z2688⟩,⟨Z3742,(R Z7400 u80 80),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4982,(R Z7561 u118 118),(R u65 Z63 65)⟩,⟨(R u85 Z1069 85),(R Z5698 u120 120),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6490,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z7006 u70 70) u118 118),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z411 1),Z5101,(R Z7795 u118 118),(R u1 Z411 1)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5811 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z2281 37),Z6736,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3266,(R Z7092 u118 118),Z3266,Z3266⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5269,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1469 u21 21),Z6016,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2588 u98 98) u118 118),(R Z6836 u118 118),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,⟨Z3508,(R (R Z7199 u80 80) u118 118),Z3508,Z3508⟩⟩,⟨⟨Z905,Z5443,Z905,Z905⟩,⟨(R u91 Z1592 91),Z6186,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2766,(R Z6921 u70 70),Z2766,Z2766⟩,⟨Z3813,(R Z7430 u80 80),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5024,(R Z7653 u108 108),(R u65 Z129 65)⟩,⟨Z1113,Z5723,Z1113,Z1113⟩,⟨Z2086,(R Z6566 u98 98),Z2086,Z2086⟩,⟨Z3074,(R Z7029 u70 70),Z3074,Z3074⟩⟩,⟨⟨Z496,Z5136,Z496,Z496⟩,⟨Z1345,(R Z5847 u120 120),Z1345,Z1345⟩,⟨(R Z2355 u38 38),(R Z6758 u110 110),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3282,Z7124,Z3282,Z3282⟩⟩,⟨⟨Z685,Z5331,Z685,Z685⟩,⟨Z1508,(R Z6048 u70 70),Z1508,Z1508⟩,⟨Z2644,Z6855,Z2644,Z2644⟩,⟨Z3596,(R (R Z7275 u108 108) u118 118),Z3596,Z3596⟩⟩,⟨⟨Z933,(R Z5477 u120 120),Z933,Z933⟩,⟨Z1643,(R Z6303 u80 80),Z1643,Z1643⟩,⟨Z2850,(R (R (R Z6940 u70 70) u80 80) u110 110),Z2850,Z2850⟩,⟨Z3854,(R (R Z7448 u80 80) u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5047 u120 120),(R Z7679 u118 118),(R Z189 u72 72)⟩,⟨(R u85 Z1178 85),Z5758,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2193,(R Z6658 u110 110),Z2193,Z2193⟩,⟨(R u121 Z3144 121),Z7048,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z548 91),Z5158,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),Z5866,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R Z6786 u80 80) u108 108),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨(R Z3316 u120 120),Z7144,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z739,Z5377,Z739,Z739⟩,⟨Z1531,(R (R Z6080 u70 70) u110 110),Z1531,Z1531⟩,⟨Z2660,(R Z6884 u70 70),Z2660,Z2660⟩,⟨Z3644,Z7332,Z3644,Z3644⟩⟩,⟨⟨Z989,Z5506,Z989,Z989⟩,⟨(R Z1735 u38 38),(R Z6335 u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2917 57),(R Z6958 u70 70),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3883,(R (R Z7472 u80 80) u108 108),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4089,(R (R Z7478 u80 80) u110 110),(R u1 Z5 1)⟩,⟨Z1008,Z5549,Z1008,Z1008⟩,⟨Z1786,(R Z6342 u80 80),Z1786,Z1786⟩,⟨(R u121 Z2933 121),(R (R Z6976 u70 70) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5063,(R Z7685 u118 118),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1184,Z5774,Z1184,Z1184⟩,⟨(R Z2219 u108 108),(R Z6680 u118 118),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3174,(R Z7053 u80 80),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z558 91),Z5164,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1387 91),Z5872,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,(R Z6791 u80 80),Z2435,Z2435⟩,⟨Z3359,(R Z7156 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z766,Z5384,Z766,Z766⟩,⟨Z1538,(R (R Z6092 u70 70) u118 118),Z1538,Z1538⟩,⟨Z2665,(R Z6890 u70 70),Z2665,Z2665⟩,⟨Z3661,(R Z7340 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z4944,Z7508,Z35⟩,⟨Z1031,Z5661,Z1031,Z1031⟩,⟨Z1826,(R Z6470 u110 110),Z1826,Z1826⟩,⟨(R u57 Z2952 57),(R (R (R Z6994 u70 70) u98 98) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u8 Z355 8),Z5088,(R (R Z7760 u98 98) u118 118),(R u8 Z355 8)⟩,⟨(R u8 Z1215 8),Z5797,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2238,(R (R Z6724 u70 70) u108 108),Z2238,Z2238⟩,⟨Z3245,(R (R Z7079 u80 80) u118 118),Z3245,Z3245⟩⟩,⟨⟨Z618,(R Z5188 u120 120),Z618,Z618⟩,⟨(R u91 Z1423 91),Z5984,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2529 121),(R Z6823 u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3443,Z7176,Z3443,Z3443⟩⟩,⟨⟨Z800,(R Z5408 u120 120),Z800,Z800⟩,⟨(R u27 Z1564 27),(R Z6131 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2697,(R Z6908 u70 70),Z2697,Z2697⟩,⟨Z3749,(R Z7406 u80 80),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5004,Z7638,(R u1 Z92 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5708,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u37 Z1885 37),(R (R Z6542 u98 98) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7018 u70 70) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z455,Z5113,(R Z7829 u108 108),Z455⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5816,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2332,(R Z6742 u110 110),Z2332,Z2332⟩,⟨Z3271,Z7109,Z3271,Z3271⟩⟩,⟨⟨Z673,Z5283,Z673,Z673⟩,⟨(R u85 Z1482 85),(R Z6029 u70 70),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z6842 u98 98) u110 110),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3539,(R Z7228 u98 98),Z3539,Z3539⟩⟩,⟨⟨Z913,(R Z5460 u120 120),Z913,Z913⟩,⟨Z1616,(R Z6212 u110 110),Z1616,Z1616⟩,⟨(R Z2777 u38 38),(R Z6927 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3820,(R Z7435 u80 80),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5029,(R (R Z7667 u108 108) u110 110),(R u8 Z159 8)⟩,⟨(R u85 Z1123 85),Z5737,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2118,(R Z6592 u118 118),Z2118,Z2118⟩,⟨(R Z3099 u108 108),(R (R Z7034 u70 70) u118 118),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z501,Z5145,Z501,Z501⟩,⟨Z1352,Z5852,Z1352,Z1352⟩,⟨Z2392,(R Z6769 u98 98),Z2392,Z2392⟩,⟨Z3291,(R (R Z7131 u98 98) u110 110),Z3291,Z3291⟩⟩,⟨⟨Z690,Z5354,Z690,Z690⟩,⟨Z1513,(R (R Z6062 u70 70) u98 98),Z1513,Z1513⟩,⟨Z2649,(R Z6867 u108 108),Z2649,Z2649⟩,⟨Z3615,(R Z7295 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u27 Z945 27),Z5487,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1654,(R (R Z6312 u80 80) u98 98),Z1654,Z1654⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z6945 u70 70) u80 80),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,⟨Z3862,(R (R Z7454 u80 80) u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4633 u120 120),(R Z7482 u80 80),(R u1 Z9 1)⟩,⟨Z1015,Z5560,Z1015,Z1015⟩,⟨Z1799,Z6354,Z1799,Z1799⟩,⟨(R u121 Z2937 121),(R Z6980 u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z261 8),Z5072,(R Z7736 u98 98),(R u8 Z261 8)⟩,⟨(R u85 Z1189 85),(R Z5779 u120 120),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2224,(R Z6704 u118 118),Z2224,Z2224⟩,⟨Z3188,(R Z7061 u108 108),Z3188,Z3188⟩⟩,⟨⟨Z578,Z5175,Z578,Z578⟩,⟨(R u91 Z1391 91),(R Z5954 u70 70),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2441,(R Z6796 u98 98),Z2441,Z2441⟩,⟨Z3376,(R (R Z7160 u110 110) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R Z773 u80 80),Z5388,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1542,(R Z6100 u70 70),Z1542,Z1542⟩,⟨Z2670,(R (R Z6895 u70 70) u110 110),Z2670,Z2670⟩,⟨Z3668,(R (R Z7355 u98 98) u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4948 u120 120),(R Z7519 u118 118),(R u1 Z39 1)⟩,⟨Z1035,Z5674,Z1035,Z1035⟩,⟨Z1833,Z6478,Z1833,Z1833⟩,⟨(R u121 Z2973 121),(R (R (R Z6998 u70 70) u98 98) u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u8 Z361 8),Z5093,(R (R Z7776 u108 108) u110 110),(R u8 Z361 8)⟩,⟨(R u8 Z1220 8),Z5801,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2243,(R (R Z6728 u70 70) u118 118),Z2243,Z2243⟩,⟨Z3258,Z7084,Z3258,Z3258⟩⟩,⟨⟨Z643,Z5192,Z643,Z643⟩,⟨(R u91 Z1427 91),Z5996,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2553,Z6827,Z2553,Z2553⟩,⟨Z3449,(R Z7191 u80 80),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z866 65),(R Z5412 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1572 27),Z6154,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2706 37),(R Z6913 u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3754,(R Z7410 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5013,(R (R Z7645 u98 98) u108 108),(R u65 Z115 65)⟩,⟨Z1106,Z5716,Z1106,Z1106⟩,⟨(R u37 Z1971 37),(R Z6550 u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7022 u70 70) u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z482,Z5125,(R Z7842 u110 110),Z482⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5825,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2342,Z6746,Z2342,Z2342⟩,⟨Z3275,Z7114,Z3275,Z3275⟩⟩,⟨⟨Z678,Z5312,Z678,Z678⟩,⟨Z1496,(R Z6036 u70 70),Z1496,Z1496⟩,⟨Z2613,(R Z6846 u98 98),Z2613,Z2613⟩,⟨Z3566,Z7233,Z3566,Z3566⟩⟩,⟨⟨Z924,Z5464,Z924,Z924⟩,⟨Z1626,(R Z6236 u80 80),Z1626,Z1626⟩,⟨Z2811,(R Z6931 u70 70),Z2811,Z2811⟩,⟨Z3824,(R Z7440 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z176,Z5036,(R Z7672 u108 108),Z176⟩,⟨Z1148,Z5750,Z1148,Z1148⟩,⟨Z2132,(R Z6636 u108 108),Z2132,Z2132⟩,⟨(R Z3103 u108 108),Z7039,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z509,Z5151,Z509,Z509⟩,⟨Z1356,Z5856,Z1356,Z1356⟩,⟨Z2404,Z6774,Z2404,Z2404⟩,⟨Z3302,(R Z7135 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),Z5360,(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨Z1519,(R (R Z6073 u70 70) u108 108),Z1519,Z1519⟩,⟨Z2653,(R Z6872 u110 110),Z2653,Z2653⟩,⟨Z3632,(R (R Z7300 u80 80) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u91 Z970 91),Z5496,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1658 u80 80),(R (R Z6324 u80 80) u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2866,(R Z6950 u70 70),Z2866,Z2866⟩,⟨Z3874,(R (R Z7458 u80 80) u118 118),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4908,(R (R Z7486 u80 80) u118 118),(R u1 Z17 1)⟩,⟨Z1021,Z5584,Z1021,Z1021⟩,⟨(R (R Z1813 u97 97) u103 103),Z6450,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2941 121),(R (R Z6985 u70 70) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u8 Z310 8),Z5077,(R (R (R Z7748 u98 98) u108 108) u110 110),(R u8 Z310 8)⟩,⟨Z1201,Z5786,Z1201,Z1201⟩,⟨Z2230,(R Z6714 u70 70),Z2230,Z2230⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7070 u80 80),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z593,(R Z5179 u120 120),Z593,Z593⟩,⟨(R u27 Z1397 27),Z5960,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2448,Z6801,Z2448,Z2448⟩,⟨Z3384,(R Z7164 u118 118),Z3384,Z3384⟩⟩,⟨⟨Z784,(R Z5399 u120 120),Z784,Z784⟩,⟨Z1546,(R Z6110 u80 80),Z1546,Z1546⟩,⟨Z2677,(R Z6899 u70 70),Z2677,Z2677⟩,⟨Z3726,(R (R Z7385 u110 110) u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4960,(R Z7536 u118 118),(R u1 Z43 1)⟩,⟨Z1039,Z5685,Z1039,Z1039⟩,⟨(R u104 Z1851 104),Z6486,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2977 121),(R (R Z7003 u70 70) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u8 Z370 8),(R Z5098 u120 120),(R Z7783 u110 110),(R u8 Z370 8)⟩,⟨Z1232,(R Z5807 u120 120),Z1232,Z1232⟩,⟨Z2248,Z6732,Z2248,Z2248⟩,⟨Z3263,(R Z7089 u110 110),Z3263,Z3263⟩⟩,⟨⟨Z656,(R Z5231 u120 120),Z656,Z656⟩,⟨Z1446,(R Z6008 u110 110),Z1446,Z1446⟩,⟨Z2560,(R Z6832 u108 108),Z2560,Z2560⟩,⟨Z3491,(R (R Z7196 u80 80) u110 110),Z3491,Z3491⟩⟩,⟨⟨Z894,Z5432,Z894,Z894⟩,⟨(R u91 Z1586 91),Z6162,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2760,(R (R Z6917 u70 70) u80 80),Z2760,Z2760⟩,⟨Z3799,(R (R Z7427 u80 80) u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5021,(R (R Z7649 u98 98) u118 118),(R u65 Z125 65)⟩,⟨Z1110,Z5720,Z1110,Z1110⟩,⟨(R u104 (R u102 Z2048 102) 104),(R (R Z6560 u98 98) u118 118),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨Z3064,(R (R Z7026 u70 70) u110 110),Z3064,Z3064⟩⟩,⟨⟨Z488,Z5133,Z488,Z488⟩,⟨Z1329,(R Z5839 u120 120),Z1329,Z1329⟩,⟨(R Z2351 u38 38),Z6752,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3279,(R Z7121 u108 108),Z3279,Z3279⟩⟩,⟨⟨Z682,Z5322,Z682,Z682⟩,⟨Z1504,(R (R Z6042 u70 70) u80 80),Z1504,Z1504⟩,⟨Z2639,Z6851,Z2639,Z2639⟩,⟨Z3589,(R (R Z7251 u98 98) u110 110),Z3589,Z3589⟩⟩,⟨⟨Z930,Z5471,Z930,Z930⟩,⟨Z1634,(R Z6296 u80 80),Z1634,Z1634⟩,⟨Z2827,(R (R (R Z6936 u70 70) u80 80) u98 98),Z2827,Z2827⟩,⟨Z3837,(R (R Z7444 u80 80) u98 98),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z183,Z5041,(R Z7676 u110 110),Z183⟩,⟨(R u85 Z1175 85),Z5754,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),(R Z6648 u108 108),(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z3118 57),Z7044,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z541 91),Z5155,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1378 91),Z5861,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,(R Z6782 u80 80),Z2415,Z2415⟩,⟨Z3313,Z7140,Z3313,Z3313⟩⟩,⟨⟨Z726,Z5370,Z726,Z726⟩,⟨Z1528,(R (R Z6077 u70 70) u110 110),Z1528,Z1528⟩,⟨Z2657,Z6877,Z2657,Z2657⟩,⟨Z3639,(R Z7305 u80 80),Z3639,Z3639⟩⟩,⟨⟨(R u91 Z979 91),(R Z5503 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1726,(R Z6332 u80 80),Z1726,Z1726⟩,⟨Z2874,(R Z6955 u70 70),Z2874,Z2874⟩,⟨Z3880,(R (R Z7469 u80 80) u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4927,(R Z7502 u98 98),(R u65 Z25 65)⟩,⟨Z1027,Z5609,Z1027,Z1027⟩,⟨Z1818,Z6458,Z1818,Z1818⟩,⟨(R u121 Z2945 121),(R (R Z6989 u70 70) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R Z5084 u120 120),(R (R Z7755 u98 98) u110 110),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u8 Z1207 8),(R Z5792 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2234,(R Z6719 u70 70),Z2234,Z2234⟩,⟨Z3219,(R (R Z7075 u80 80) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5183 u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u27 Z1403 27),Z5976,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u110 110),Z6818,(R (R (R Z2484 u80 80) u108 108) u110 110),(R (R (R Z2484 u80 80) u108 108) u110 110)⟩,⟨Z3420,Z7169,Z3420,Z3420⟩⟩,⟨⟨(R u8 Z792 8),(R Z5404 u120 120),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1551,Z6116,Z1551,Z1551⟩,⟨Z2693,(R Z6903 u70 70),Z2693,Z2693⟩,⟨Z3743,(R (R Z7401 u80 80) u98 98),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4984,(R Z7633 u98 98),(R u65 Z64 65)⟩,⟨(R u85 Z1070 85),Z5700,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1879 37),Z6491,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2981 121),(R Z7007 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z434 65),Z5105,(R (R Z7818 u108 108) u110 110),(R u65 Z434 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5812 u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z2284 37),Z6737,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3267,Z7093,Z3267,Z3267⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5271,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1470,(R Z6017 u118 118),Z1470,Z1470⟩,⟨(R Z2589 u118 118),Z6837,(R Z2589 u118 118),(R Z2589 u118 118)⟩,⟨Z3512,(R Z7200 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z906,Z5445,Z906,Z906⟩,⟨(R u91 Z1596 91),(R Z6194 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2768,(R (R Z6922 u70 70) u98 98),Z2768,Z2768⟩,⟨Z3814,(R (R Z7431 u80 80) u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5025 u120 120),(R Z7654 u110 110),(R u65 Z130 65)⟩,⟨Z1114,Z5724,Z1114,Z1114⟩,⟨(R u121 Z2093 121),(R Z6568 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3075,(R Z7030 u70 70),Z3075,Z3075⟩⟩,⟨⟨Z497,Z5137,Z497,Z497⟩,⟨Z1347,(R Z5848 u120 120),Z1347,Z1347⟩,⟨Z2382,Z6759,Z2382,Z2382⟩,⟨Z3283,(R Z7125 u118 118),Z3283,Z3283⟩⟩,⟨⟨Z686,Z5334,Z686,Z686⟩,⟨Z1509,(R Z6054 u70 70),Z1509,Z1509⟩,⟨Z2645,(R (R Z6863 u108 108) u110 110),Z2645,Z2645⟩,⟨Z3602,(R Z7279 u110 110),Z3602,Z3602⟩⟩,⟨⟨Z934,Z5478,Z934,Z934⟩,⟨Z1645,(R Z6304 u80 80),Z1645,Z1645⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R Z6941 u70 70) u80 80),(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩,⟨Z3858,(R (R Z7449 u80 80) u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5051 u120 120),Z7681,(R Z190 u72 72)⟩,⟨Z1180,Z5759,Z1180,Z1180⟩,⟨Z2207,(R (R Z6662 u110 110) u118 118),Z2207,Z2207⟩,⟨Z3158,Z7049,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z550 91),Z5159,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z5868,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z6787 u80 80) u110 110),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3326,(R (R Z7152 u108 108) u110 110),Z3326,Z3326⟩⟩,⟨⟨Z761,(R Z5378 u120 120),Z761,Z761⟩,⟨Z1533,(R Z6084 u70 70),Z1533,Z1533⟩,⟨Z2661,(R Z6885 u70 70),Z2661,Z2661⟩,⟨Z3645,(R Z7333 u98 98),Z3645,Z3645⟩⟩,⟨⟨Z1001,Z5507,Z1001,Z1001⟩,⟨Z1736,(R Z6336 u80 80),Z1736,Z1736⟩,⟨(R u57 Z2929 57),(R Z6971 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3884,(R (R Z7474 u80 80) u110 110),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4513,(R Z7479 u80 80),(R u1 Z6 1)⟩,⟨Z1010,(R Z5555 u120 120),Z1010,Z1010⟩,⟨Z1787,(R Z6343 u80 80),Z1787,Z1787⟩,⟨(R u121 Z2934 121),(R Z6977 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5065,(R Z7686 u118 118),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1186 85),(R Z5775 u120 120),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2220 u108 108),(R Z6690 u118 118),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3178,Z7054,Z3178,Z3178⟩⟩,⟨⟨Z560,Z5165,Z560,Z560⟩,⟨(R u91 Z1388 91),(R Z5878 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2436,(R Z6792 u80 80),Z2436,Z2436⟩,⟨Z3372,(R Z7157 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z768,Z5385,Z768,Z768⟩,⟨Z1539,(R Z6094 u70 70),Z1539,Z1539⟩,⟨Z2666,(R (R Z6891 u70 70) u98 98),Z2666,Z2666⟩,⟨Z3663,Z7342,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4945,(R Z7509 u118 118),(R u1 Z36 1)⟩,⟨Z1032,Z5663,Z1032,Z1032⟩,⟨Z1827,(R Z6472 u110 110),Z1827,Z1827⟩,⟨(R u57 Z2953 57),(R (R (R Z6995 u70 70) u98 98) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z356 8),Z5090,(R Z7762 u98 98),(R u8 Z356 8)⟩,⟨(R u8 Z1217 8),(R Z5798 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2239,(R (R Z6725 u70 70) u110 110),Z2239,Z2239⟩,⟨Z3246,(R Z7080 u80 80),Z3246,Z3246⟩⟩,⟨⟨Z621,(R Z5189 u120 120),Z621,Z621⟩,⟨(R u91 Z1424 91),(R Z5990 u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6824,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3445,(R Z7182 u110 110),Z3445,Z3445⟩⟩,⟨⟨Z830,Z5409,Z830,Z830⟩,⟨(R u27 Z1565 27),Z6134,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2698 u120 120),(R (R Z6910 u70 70) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3750,(R Z7407 u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5005,(R Z7640 u118 118),(R u1 Z101 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5709,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6544 u98 98) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7019 u70 70) u108 108) u118 118),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z459,Z5115,(R (R Z7834 u110 110) u118 118),Z459⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5817,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2335,Z6743,Z2335,Z2335⟩,⟨Z3272,(R Z7111 u108 108),Z3272,Z3272⟩⟩,⟨⟨Z674,Z5300,Z674,Z674⟩,⟨Z1483,(R Z6030 u70 70),Z1483,Z1483⟩,⟨Z2594,(R Z6843 u98 98),Z2594,Z2594⟩,⟨Z3546,Z7229,Z3546,Z3546⟩⟩,⟨⟨Z914,Z5461,Z914,Z914⟩,⟨Z1620,(R Z6222 u118 118),Z1620,Z1620⟩,⟨(R Z2778 u38 38),(R Z6928 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3821,(R (R Z7437 u80 80) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5032 u120 120),(R Z7669 u108 108),(R u8 Z160 8)⟩,⟨(R u85 Z1126 85),(R Z5747 u120 120),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2128,Z6596,Z2128,Z2128⟩,⟨Z3100,(R (R Z7035 u70 70) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z506,Z5146,Z506,Z506⟩,⟨Z1353,(R Z5853 u120 120),Z1353,Z1353⟩,⟨Z2395,Z6770,Z2395,Z2395⟩,⟨Z3293,(R Z7132 u98 98),Z3293,Z3293⟩⟩,⟨⟨Z691,Z5357,Z691,Z691⟩,⟨Z1515,(R (R Z6064 u70 70) u98 98),Z1515,Z1515⟩,⟨Z2650,(R Z6868 u108 108),Z2650,Z2650⟩,⟨Z3616,(R Z7296 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u27 Z954 27),Z5493,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1655 u80 80),(R Z6314 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2860,(R Z6947 u70 70),Z2860,Z2860⟩,⟨Z3866,(R (R Z7455 u80 80) u110 110),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4667,(R (R Z7483 u80 80) u118 118),(R u1 Z10 1)⟩,⟨Z1016,Z5574,Z1016,Z1016⟩,⟨Z1801,Z6356,Z1801,Z1801⟩,⟨(R u121 Z2938 121),(R Z6981 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z272 u38 38),Z5073,(R Z7737 u98 98),(R Z272 u38 38)⟩,⟨(R u85 Z1190 85),Z5780,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2226,(R Z6706 u118 118),Z2226,Z2226⟩,⟨Z3197,(R Z7062 u110 110),Z3197,Z3197⟩⟩,⟨⟨Z580,Z5176,Z580,Z580⟩,⟨(R u91 Z1392 91),(R Z5955 u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2442,Z6797,Z2442,Z2442⟩,⟨Z3378,(R Z7161 u110 110),Z3378,Z3378⟩⟩,⟨⟨(R Z775 u80 80),Z5389,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1543,Z6101,Z1543,Z1543⟩,⟨Z2671,(R Z6896 u70 70),Z2671,Z2671⟩,⟨Z3670,(R (R Z7356 u98 98) u110 110),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4957,(R (R Z7524 u98 98) u108 108),(R u1 Z40 1)⟩,⟨Z1036,(R Z5676 u120 120),Z1036,Z1036⟩,⟨Z1834,Z6480,Z1834,Z1834⟩,⟨(R u121 Z2974 121),(R (R Z6999 u70 70) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u8 Z364 8),Z5095,(R Z7777 u108 108),(R u8 Z364 8)⟩,⟨(R u8 Z1221 8),(R Z5803 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2244,(R Z6729 u70 70),Z2244,Z2244⟩,⟨Z3259,(R Z7085 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z644,Z5194,Z644,Z644⟩,⟨(R u91 Z1428 91),(R Z6002 u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2554,Z6828,Z2554,Z2554⟩,⟨Z3472,(R (R Z7192 u80 80) u98 98),Z3472,Z3472⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5413 u120 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1580 91),Z6156,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2708 37),(R (R Z6914 u70 70) u118 118),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3756,(R Z7423 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5015,(R (R Z7646 u98 98) u110 110),(R u65 Z116 65)⟩,⟨Z1107,Z5717,Z1107,Z1107⟩,⟨(R u37 Z1972 37),(R Z6552 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7023 u70 70) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z484,Z5127,(R Z7852 u118 118),Z484⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5832 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,Z6747,Z2345,Z2345⟩,⟨Z3276,(R Z7115 u118 118),Z3276,Z3276⟩⟩,⟨⟨Z679,Z5317,Z679,Z679⟩,⟨Z1500,(R Z6038 u70 70),Z1500,Z1500⟩,⟨Z2623,(R Z6847 u98 98),Z2623,Z2623⟩,⟨Z3570,Z7237,Z3570,Z3570⟩⟩,⟨⟨Z925,Z5467,Z925,Z925⟩,⟨Z1628,(R Z6256 u98 98),Z1628,Z1628⟩,⟨Z2813,(R (R Z6932 u70 70) u80 80),Z2813,Z2813⟩,⟨Z3829,(R (R Z7441 u80 80) u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z177,(R Z5038 u120 120),(R Z7673 u110 110),Z177⟩,⟨Z1158,Z5751,Z1158,Z1158⟩,⟨Z2135,(R Z6638 u108 108),Z2135,Z2135⟩,⟨(R u57 Z3106 57),Z7041,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z510,Z5152,Z510,Z510⟩,⟨Z1357,(R Z5857 u120 120),Z1357,Z1357⟩,⟨Z2406,(R Z6776 u118 118),Z2406,Z2406⟩,⟨Z3309,(R Z7136 u98 98),Z3309,Z3309⟩⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z5361,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1520,(R (R Z6074 u70 70) u108 108),Z1520,Z1520⟩,⟨Z2654,Z6874,Z2654,Z2654⟩,⟨Z3633,(R (R Z7301 u80 80) u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u91 Z971 91),(R Z5499 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6326 u80 80) u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2868,(R (R Z6952 u70 70) u108 108),Z2868,Z2868⟩,⟨Z3875,(R Z7459 u80 80),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4910,(R (R Z7487 u80 80) u118 118),(R u65 Z19 65)⟩,⟨Z1022,Z5587,Z1022,Z1022⟩,⟨(R (R Z1814 u97 97) u103 103),Z6452,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 Z2942 121),(R (R Z6986 u70 70) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z326,Z5079,(R (R Z7750 u98 98) u108 108),Z326⟩,⟨Z1202,Z5788,Z1202,Z1202⟩,⟨Z2231,(R Z6715 u70 70),Z2231,Z2231⟩,⟨(R (R Z3209 u110 110) u118 118),(R Z7071 u80 80),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z605,Z5180,Z605,Z605⟩,⟨(R u27 Z1398 27),(R Z5970 u80 80),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2451,Z6802,Z2451,Z2451⟩,⟨Z3395,Z7165,Z3395,Z3395⟩⟩,⟨⟨(R u8 Z785 8),Z5400,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1548,(R Z6111 u80 80),Z1548,Z1548⟩,⟨Z2682,(R Z6900 u70 70),Z2682,Z2682⟩,⟨Z3727,(R Z7386 u110 110),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4963,(R (R Z7549 u108 108) u118 118),(R u1 Z44 1)⟩,⟨Z1040,Z5693,Z1040,Z1040⟩,⟨Z1854,Z6488,Z1854,Z1854⟩,⟨(R u121 Z2978 121),(R Z7004 u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R u8 Z378 8) u40 40),Z5099,(R (R Z7784 u110 110) u118 118),(R (R u8 Z378 8) u40 40)⟩,⟨Z1238,Z5808,Z1238,Z1238⟩,⟨Z2249,(R Z6733 u80 80),Z2249,Z2249⟩,⟨Z3264,Z7090,Z3264,Z3264⟩⟩,⟨⟨(R Z665 u69 69),Z5233,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1447,Z6012,Z1447,Z1447⟩,⟨Z2571,(R Z6833 u110 110),Z2571,Z2571⟩,⟨Z3495,(R Z7197 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z896,Z5441,Z896,Z896⟩,⟨(R u91 Z1590 91),(R Z6174 u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2762,(R Z6918 u70 70),Z2762,Z2762⟩,⟨Z3810,(R (R Z7428 u80 80) u110 110),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5022,(R Z7650 u98 98),(R u65 Z126 65)⟩,⟨Z1111,(R Z5721 u120 120),Z1111,Z1111⟩,⟨(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R Z6562 u98 98),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120)⟩,⟨Z3069,(R Z7027 u70 70),Z3069,Z3069⟩⟩,⟨⟨Z489,(R Z5134 u120 120),Z489,Z489⟩,⟨Z1330,Z5840,Z1330,Z1330⟩,⟨(R Z2353 u38 38),(R Z6754 u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3280,(R Z7122 u110 110),Z3280,Z3280⟩⟩,⟨⟨Z683,(R Z5323 u120 120),Z683,Z683⟩,⟨Z1505,(R (R Z6043 u70 70) u80 80),Z1505,Z1505⟩,⟨Z2641,Z6852,Z2641,Z2641⟩,⟨Z3591,(R (R Z7254 u98 98) u118 118),Z3591,Z3591⟩⟩,⟨⟨Z931,Z5473,Z931,Z931⟩,⟨Z1636,(R Z6301 u80 80),Z1636,Z1636⟩,⟨Z2829,(R (R Z6937 u70 70) u80 80),Z2829,Z2829⟩,⟨Z3839,(R (R (R Z7446 u80 80) u98 98) u108 108),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z187,Z5042,(R Z7677 u110 110),Z187⟩,⟨(R u85 Z1176 85),Z5755,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2170,(R Z6652 u108 108),Z2170,Z2170⟩,⟨(R u121 Z3132 121),(R Z7046 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z544 91),Z5156,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),(R Z5863 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,(R (R Z6783 u80 80) u98 98),Z2418,Z2418⟩,⟨(R Z3314 u120 120),Z7141,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z728,Z5373,Z728,Z728⟩,⟨Z1529,(R (R Z6078 u70 70) u110 110),Z1529,Z1529⟩,⟨Z2658,(R Z6878 u118 118),Z2658,Z2658⟩,⟨Z3641,(R Z7306 u80 80),Z3641,Z3641⟩⟩,⟨⟨(R u91 Z980 91),(R Z5504 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1733 u38 38),(R Z6333 u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2881,(R (R Z6956 u70 70) u118 118),Z2881,Z2881⟩,⟨Z3881,(R (R Z7470 u80 80) u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4937,(R Z7505 u108 108),(R u65 Z26 65)⟩,⟨Z1028,(R Z5613 u120 120),Z1028,Z1028⟩,⟨Z1820,Z6460,Z1820,Z1820⟩,⟨(R u57 Z2947 57),(R Z6990 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5085,(R (R (R Z7756 u98 98) u110 110) u118 118),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u8 Z1211 8),Z5793,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2235,(R Z6720 u70 70),Z2235,Z2235⟩,⟨Z3233,(R (R Z7076 u80 80) u110 110),Z3233,Z3233⟩⟩,⟨⟨(R Z615 u108 108),Z5184,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1404 27),Z5981,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2499 57),(R Z6819 u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3432,(R Z7170 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u8 Z794 8),Z5405,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1552,Z6122,Z1552,Z1552⟩,⟨(R Z2694 u120 120),(R Z6905 u70 70),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3745,(R Z7402 u80 80),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4993,Z7634,(R u65 Z69 65)⟩,⟨(R u85 Z1079 85),(R Z5703 u120 120),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1880 37),Z6492,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2982 121),(R Z7008 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z437 65),Z5106,(R (R Z7819 u108 108) u110 110),(R u65 Z437 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5813 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z2285 37),(R Z6738 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3268,Z7094,Z3268,Z3268⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5272,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1472 u21 21),(R Z6018 u118 118),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R (R Z2590 u98 98) u118 118),Z6838,(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,⟨Z3527,(R Z7201 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z908,Z5452,Z908,Z908⟩,⟨(R u91 Z1597 91),(R Z6196 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2771,(R Z6923 u70 70),Z2771,Z2771⟩,⟨Z3816,(R Z7432 u80 80),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z139,Z5026,Z7656,Z139⟩,⟨Z1115,(R Z5734 u120 120),Z1115,Z1115⟩,⟨(R u121 Z2106 121),(R Z6576 u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3091,(R (R Z7031 u70 70) u118 118),Z3091,Z3091⟩⟩,⟨⟨Z498,Z5139,Z498,Z498⟩,⟨Z1348,(R Z5849 u120 120),Z1348,Z1348⟩,⟨Z2386,(R Z6764 u80 80),Z2386,Z2386⟩,⟨Z3284,Z7127,Z3284,Z3284⟩⟩,⟨⟨Z687,Z5337,Z687,Z687⟩,⟨Z1510,(R Z6056 u70 70),Z1510,Z1510⟩,⟨Z2646,(R Z6864 u108 108),Z2646,Z2646⟩,⟨Z3603,(R (R Z7280 u110 110) u118 118),Z3603,Z3603⟩⟩,⟨⟨Z935,Z5479,Z935,Z935⟩,⟨Z1647,(R Z6306 u80 80),Z1647,Z1647⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R Z6942 u70 70) u80 80),(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨Z3859,(R (R (R Z7450 u80 80) u98 98) u118 118),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z191,(R Z5053 u120 120),(R Z7682 u118 118),Z191⟩,⟨Z1181,Z5760,Z1181,Z1181⟩,⟨Z2211,(R (R Z6664 u110 110) u118 118),Z2211,Z2211⟩,⟨Z3166,(R Z7050 u118 118),Z3166,Z3166⟩⟩,⟨⟨(R u91 Z554 91),(R Z5161 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),(R Z5869 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6788 u80 80),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3339,(R Z7153 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z763,Z5379,Z763,Z763⟩,⟨Z1534,(R Z6086 u70 70),Z1534,Z1534⟩,⟨Z2662,(R (R Z6886 u70 70) u80 80),Z2662,Z2662⟩,⟨Z3647,Z7334,Z3647,Z3647⟩⟩,⟨⟨Z1002,Z5508,Z1002,Z1002⟩,⟨(R Z1737 u38 38),(R (R Z6338 u80 80) u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2930 121),(R (R Z6972 u70 70) u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3886,(R (R Z7475 u80 80) u110 110),Z3886,Z3886⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31417 ok31417)
