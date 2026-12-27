import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s36862 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16040911023) (lf 1022407285701640218) (lf 90117)) (node (lf 1319065) (lf 3318163) (lf 7305793436785970806798) (lf 1319065)) (node (lf 12953559227) (lf 7084387488397454164012) (lf 12953559227) (lf 12953559227)) (node (lf 117112149942421) (lf 9372081002112122585152) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 1646745) (lf 8121032793) (lf 1022438072698765348) (lf 1646745)) (node (lf 12416589993) (lf 1144008871808172039) (lf 7674593214670058078230) (lf 12416589993)) (node (lf 106115691389089) (lf 864786793483468846) (lf 106115691389089) (lf 106115691389089)) (node (lf 104576584825608357357895706) (lf 9298140914424935563348) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 7674638256168252850316) (lf 3260681) (lf 1022424880169648188) (lf 7674638256168252850316)) (node (lf 8781505959783715651750) (lf 927847085280706624) (lf 8191327234213792120864) (lf 8781505959783715651750)) (node (lf 7047028807) (lf 9371900851529957670964) (lf 7047028807) (lf 7047028807)) (node (lf 761945) (lf 138001863434308) (lf 761945) (lf 761945))) (node (node (lf 1269899) (lf 3424565) (lf 6051198665889813790732) (lf 1269899)) (node (lf 134702591025301) (lf 1026940570868416602) (lf 7674692312553558081592) (lf 134702591025301)) (node (lf 44535523139599) (lf 918836586081779770) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129454227497) (lf 1022438071222370318) (lf 62129454227497) (lf 62129454227497)))) (node (node (node (lf 1335431) (lf 111830139851395718072385586) (lf 990876587061379098) (lf 1335431)) (node (lf 55528894308389) (lf 3309929) (lf 7231844334202947633172) (lf 55528894308389)) (node (lf 16980091061) (lf 9371810775139363586092) (lf 16980091061) (lf 16980091061)) (node (lf 52232775721043) (lf 8412697194487219961932) (lf 52232775721043) (lf 52232775721043))) (node (node (lf 13624369291) (lf 8389369917) (lf 972868785621631014) (lf 13624369291)) (node (lf 11745452171) (lf 1144009971924451374) (lf 7674566195271317061658) (lf 11745452171)) (node (lf 14161584323) (lf 981880383795314734) (lf 14161584323) (lf 14161584323)) (node (lf 68725718605901) (lf 981902374564741206) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 46732801155093) (lf 3195157) (lf 1022431477373730878) (lf 46732801155093)) (node (lf 91880723694654925561987088) (lf 1144019867529101376) (lf 7969840206738331500580) (lf 91880723694654925561987088)) (node (lf 15638143177) (lf 1135006070466347060) (lf 15638143177) (lf 15638143177)) (node (lf 1859779) (lf 1022408384273760268) (lf 1859779) (lf 1859779))) (node (node (lf 12684845197) (lf 3473723) (lf 8560036924712169029644) (lf 12684845197)) (node (lf 93696104730988573316399126) (lf 1144039658738401380) (lf 7231979464182001549372) (lf 93696104730988573316399126)) (node (lf 122609439662223) (lf 1026922977675739194) (lf 122609439662223) (lf 122609439662223)) (node (lf 909411) (lf 828743701940862996) (lf 909411) (lf 909411)))) (node (node (node (lf 1613957) (lf 8121131109) (lf 1022421579755667488) (lf 1613957)) (node (lf 8412526040113757855876) (lf 3252619) (lf 6936804515414115024916) (lf 8412526040113757855876)) (node (lf 12953575611) (lf 9371900847131911159852) (lf 12953575611) (lf 12953575611)) (node (lf 122609976631447) (lf 1144026463994839116) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 1171471) (lf 8523849841) (lf 891809489886953520) (lf 1171471)) (node (lf 103915728511117) (lf 105562042269750) (lf 6789194540624220913696) (lf 103915728511117)) (node (lf 117111747289283) (lf 98964100005940) (lf 117111747289283) (lf 117111747289283)) (node (lf 1826911) (lf 9298194960918998990938) (lf 1826911) (lf 1826911))) (node (node (lf 10256777044238889312262) (lf 3211553) (lf 1022431477910601798) (lf 10256777044238889312262)) (node (lf 3959857203) (lf 113258758275150) (lf 7674701309857208188966) (lf 3959857203)) (node (lf 8043708269824413548682) (lf 112158239719478) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9003074085041039229124) (lf 990868890479984652) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 990895282853200012) (lf 3293509) (lf 8560226075896518934540) (lf 990895282853200012)) (node (lf 105565532881048) (lf 138547391594608) (lf 8191291225207982391364) (lf 105565532881048)) (node (lf 114912791199944) (lf 918839884616663104) (lf 114912791199944) (lf 114912791199944)) (node (lf 1663147) (lf 1022439171136667668) (lf 1663147) (lf 1663147)))) (node (node (node (lf 335897) (lf 8523817079) (lf 792723701014855716) (lf 335897)) (node (lf 3288670247) (lf 810742499852582956) (lf 7969930269934786052116) (lf 3288670247)) (node (lf 35738356162593) (lf 9372080991117006307372) (lf 35738356162593) (lf 35738356162593)) (node (lf 103972048106303450790821912) (lf 9298185947122674466894) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 2214731789) (lf 991297) (lf 1022424879901212728) (lf 2214731789)) (node (lf 34637770711055) (lf 139647037456438) (lf 8560136014899087638560) (lf 34637770711055)) (node (lf 98531217785703672605851654) (lf 864790092555223092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202699579599) (lf 1135033558256975974) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 12416393367) (lf 3309863) (lf 1022438076188426328) (lf 12416393367)) (node (lf 64324987297813) (lf 116557293224020) (lf 7674701315354766327856) (lf 64324987297813)) (node (lf 112713566560397) (lf 1144040757645852726) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805324288167) (lf 1022408384407977998) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12819062927) (lf 3178833) (lf 8560009904213916385294) (lf 12819062927)) (node (lf 9224218816401005428890) (lf 783720900679024684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14430134467) (lf 981890279399964736) (lf 14430134467) (lf 14430134467)) (node (lf 16980484301) (lf 1022420479572934678) (lf 16980484301) (lf 16980484301))))) (node (node (node (node (lf 548871) (lf 7584210993) (lf 1022413882771505178) (lf 548871)) (node (lf 12953329817) (lf 3424613) (lf 8560181040999756775438) (lf 12953329817)) (node (lf 139100906021045) (lf 9297996777246626889772) (lf 139100906021045) (lf 139100906021045)) (node (lf 134704738771141) (lf 9371873843126332932172) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 1006739467) (lf 113643491687329514818043960) (lf 1130531060825522212) (lf 1006739467)) (node (lf 1400875) (lf 864786794892754990) (lf 7674674279463350894614) (lf 1400875)) (node (lf 106115557105825) (lf 7600977388355065577518) (lf 106115557105825) (lf 106115557105825)) (node (lf 122610245066907) (lf 9371972926716181774420) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 3422724115) (lf 3195149) (lf 1022431477239513148) (lf 3422724115)) (node (lf 8781505959233624260750) (lf 1026926277083037760) (lf 8560289137286418513952) (lf 8781505959233624260750)) (node (lf 5973352521) (lf 981883682867068980) (lf 5973352521) (lf 5973352521)) (node (lf 761889) (lf 1022395190134030348) (lf 761889) (lf 761889))) (node (node (lf 12550627467) (lf 3408183) (lf 5903633720499123699724) (lf 12550627467)) (node (lf 9002857885867424759956) (lf 119855828041818) (lf 8560145035292481929272) (lf 9002857885867424759956)) (node (lf 43435743043599) (lf 8412643141396086767674) (lf 43435743043599) (lf 43435743043599)) (node (lf 108807456308923179341512744) (lf 675621314609987604) (lf 108807456308923179341512744) (lf 108807456308923179341512744)))) (node (node (node (lf 1597579) (lf 2007219) (lf 1130531060154433562) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 3441003) (lf 8117288049742616723476) (lf 88255274414891845003001860)) (node (lf 35738356244535) (lf 9298077842039919706156) (lf 35738356244535) (lf 35738356244535)) (node (lf 48934106488855) (lf 9298140910026889052236) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 9887652990688889487364) (lf 1139548161054572732) (lf 1022439172344627238) (lf 9887652990688889487364)) (node (lf 33538393350181) (lf 927840488345157684) (lf 7674593216869081333786) (lf 33538393350181)) (node (lf 1613893) (lf 1026916380605972526) (lf 1613893) (lf 1613893)) (node (lf 68725718556749) (lf 1026938370301657174) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 10182981059645284720644) (lf 3326229) (lf 1044959920871243838) (lf 10182981059645284720644)) (node (lf 106114751783085) (lf 1035940071326973957) (lf 8117423166527531106340) (lf 106114751783085)) (node (lf 5167996939) (lf 1144016568389681206) (lf 5167996939) (lf 5167996939)) (node (lf 59930430971941) (lf 1022418279878557708) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 12684894357) (lf 3277117) (lf 8191147079233580695564) (lf 12684894357)) (node (lf 31339772813337) (lf 126451891093509) (lf 7969930291925018607676) (lf 31339772813337)) (node (lf 8781587041621250719886) (lf 1035930176930496570) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 109412288176133264657432618) (lf 855765299705135124) (lf 109412288176133264657432618) (lf 109412288176133264657432618)))) (node (node (node (lf 319495) (lf 8389566549) (lf 1022425977802244128) (lf 319495)) (node (lf 88858040197222780681601030) (lf 3219847) (lf 8117396136133673811988) (lf 88858040197222780681601030)) (node (lf 17114341567) (lf 981879284820557868) (lf 17114341567) (lf 17114341567)) (node (lf 9076798002144061571222) (lf 954876378753957966) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9961593105863934074886) (lf 8523817025) (lf 936845487771353136) (lf 9961593105863934074886)) (node (lf 130304812884109) (lf 117656670355510) (lf 8117360113933724549152) (lf 130304812884109)) (node (lf 125907840344261) (lf 7822257255745224917044) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054863) (lf 1135026961187274842) (lf 6376054863) (lf 6376054863))) (node (node (lf 1677910037) (lf 3424547) (lf 1022438074980466758) (lf 1677910037)) (node (lf 12148170915) (lf 1135020364855738446) (lf 8117504232420335550502) (lf 12148170915)) (node (lf 44535388872717) (lf 1144030862041055286) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074083391570215076) (lf 1044959917515800588) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10805797007) (lf 3227975) (lf 5903624714399380570126) (lf 10805797007)) (node (lf 1531963) (lf 138547391594616) (lf 8117540284307098763344) (lf 1531963)) (node (lf 114912791167120) (lf 927847083871420480) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389533805) (lf 1022401787874983958) (lf 8389533805) (lf 8389533805)))) (node (node (node (lf 1187975) (lf 8523800663) (lf 846766896543399972) (lf 1187975)) (node (lf 3825541157) (lf 864785695381127212) (lf 8560289130689348747284) (lf 3825541157)) (node (lf 35738222010401) (lf 864786790262161454) (lf 35738222010401) (lf 35738222010401)) (node (lf 119311374647448) (lf 1144027563506401358) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 5436088337) (lf 3227907) (lf 972878681226281016) (lf 5436088337)) (node (lf 105015240155307) (lf 963872583764852794) (lf 8560145022098342395936) (lf 105015240155307)) (node (lf 127008023060679) (lf 918833288083767348) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144036915530088654) (lf 9372081023002843512934) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 14563877013) (lf 3457325) (lf 1044959922616074328) (lf 14563877013)) (node (lf 93091568007182266614972436) (lf 1144030862511161428) (lf 8560172052492199690288) (lf 93091568007182266614972436)) (node (lf 130306960662733) (lf 138546787582006) (lf 130306960662733) (lf 130306960662733)) (node (lf 9076870068535266394278) (lf 1022418280012775438) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14966513807) (lf 3490133) (lf 7305658328797149446158) (lf 14966513807)) (node (lf 35738222026797) (lf 6862999537914772619308) (lf 35738222026797) (lf 35738222026797)) (node (lf 1744981) (lf 8486529200181396406336) (lf 1744981) (lf 1744981)) (node (lf 7584211047) (lf 1022425977131155478) (lf 7584211047) (lf 7584211047))))) (node (node (node (node (lf 286739) (lf 7583965233) (lf 1022420479841370138) (lf 286739)) (node (lf 11208532131) (lf 3408231) (lf 6789077440436839301140) (lf 11208532131)) (node (lf 106115557138605) (lf 7822284272944942678060) (lf 106115557138605) (lf 106115557138605)) (node (lf 134704470204565) (lf 8486457149184428113996) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 9597722763) (lf 1007675) (lf 1022418281623388198) (lf 9597722763)) (node (lf 3959775267) (lf 1026916381612605486) (lf 7969885235038023893014) (lf 3959775267)) (node (lf 869299194305118368) (lf 8486430111093989425198) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9224362949183415074970) (lf 9371981933915436531796) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 10403094675) (lf 3326221) (lf 1022438074309378108) (lf 10403094675)) (node (lf 62125695688749) (lf 105560632983557) (lf 8191147092427720228900) (lf 62125695688749)) (node (lf 14027399367) (lf 1026919679140855860) (lf 14027399367) (lf 14027399367)) (node (lf 663585) (lf 1022399588180606988) (lf 663585) (lf 663585))) (node (node (lf 14698373275) (lf 3178809) (lf 7231844329804901122060) (lf 14698373275)) (node (lf 34638441930791) (lf 1035953265466703877) (lf 8191246182614638837816) (lf 34638441930791)) (node (lf 114912858300615) (lf 954865383637680186) (lf 114912858300615) (lf 114912858300615)) (node (lf 128108541542568) (lf 720657310883774484) (lf 128108541542568) (lf 128108541542568)))) (node (node (node (lf 7158066364012550996100) (lf 2056419) (lf 1022408385615937568) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 3408241) (lf 6936714443421567451156) (lf 125906229436579)) (node (lf 69823350956087) (lf 927836089292013612) (lf 69823350956087) (lf 69823350956087)) (node (lf 103367511432038939215151174) (lf 1026932873280389196) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 9887797121270329483268) (lf 8523604031) (lf 828759095103651888) (lf 9887797121270329483268)) (node (lf 90673421238059478307651620) (lf 1035926877187244037) (lf 8560145018799807512602) (lf 90673421238059478307651620)) (node (lf 55530505183301) (lf 95665565597742) (lf 55530505183301) (lf 55530505183301)) (node (lf 139103053766861) (lf 1135024762163953750) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 117110136283283) (lf 3277079) (lf 972885278296047684) (lf 117110136283283)) (node (lf 7084346957107568115856) (lf 1135019265209892940) (lf 8560226089090658467876) (lf 7084346957107568115856)) (node (lf 13758980291) (lf 1035933474257109046) (lf 13758980291) (lf 13758980291)) (node (lf 107598678058756990325784612) (lf 1022421578413490188) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14832607393) (lf 3309887) (lf 7231970430594467725324) (lf 14832607393)) (node (lf 66524816023605) (lf 1135033558861054054) (lf 7674737351848366751806) (lf 66524816023605)) (node (lf 1712209) (lf 1135009369001230394) (lf 1712209) (lf 1712209)) (node (lf 1941707) (lf 891794096724164628) (lf 1941707) (lf 1941707)))) (node (node (node (lf 1368199) (lf 7852433461) (lf 990879885596262432) (lf 1368199)) (node (lf 127005338427555) (lf 3441021) (lf 8560136008302017871892) (lf 127005338427555)) (node (lf 17114325167) (lf 1026915281094344748) (lf 17114325167) (lf 17114325167)) (node (lf 5973401685) (lf 963883577471844430) (lf 5973401685) (lf 5973401685))) (node (node (lf 13892706443) (lf 8389599345) (lf 1022438073504071728) (lf 13892706443)) (node (lf 8707709976289488486540) (lf 126452897726518) (lf 7674674284960909033504) (lf 8707709976289488486540)) (node (lf 8412634141899923931268) (lf 9371783757939645825076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69825364451415) (lf 9298194966416557129828) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 2214797333) (lf 3227941) (lf 1044959921408114758) (lf 2214797333)) (node (lf 837768498751226002) (lf 981901276059746388) (lf 7674674293757002055728) (lf 837768498751226002)) (node (lf 100344827939109294114947140) (lf 119854284357686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 65427989127207) (lf 675618016075104270) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 12819112087) (lf 3375437) (lf 7674521152677973508110) (lf 12819112087)) (node (lf 94905178124558541550665754) (lf 139647037456504) (lf 8560289163674697580624) (lf 94905178124558541550665754)) (node (lf 6107619411) (lf 8043735284817523802176) (lf 6107619411) (lf 6107619411)) (node (lf 7315693645) (lf 1022407285433204758) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1187973) (lf 7986667575) (lf 882795693562429476) (lf 1187973)) (node (lf 7046897705) (lf 1035922479140667397) (lf 7231844335302459260950) (lf 7046897705)) (node (lf 4362575905) (lf 7084387489496965791790) (lf 4362575905) (lf 4362575905)) (node (lf 1794139) (lf 8412679184486756958292) (lf 1794139) (lf 1794139))) (node (node (lf 11879456911) (lf 3416479) (lf 990893081346408504) (lf 11879456911)) (node (lf 105015240155279) (lf 102263641997370) (lf 7674737335355692335136) (lf 105015240155279)) (node (lf 8486430125394151096454) (lf 927840487338524724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6376103969) (lf 1144052852273938552) (lf 6376103969) (lf 6376103969))) (node (node (lf 1269787) (lf 3457327) (lf 1044959922884509788) (lf 1269787)) (node (lf 101716973740181) (lf 117656670568534) (lf 8191291214212866113584) (lf 101716973740181)) (node (lf 130305886822541) (lf 7600923351756606799930) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454243941) (lf 882783598934523918) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 999887088542466190) (lf 3473751) (lf 8191147080333092323342) (lf 999887088542466190)) (node (lf 68723570860077) (lf 7822230229749414133804) (lf 68723570860077) (lf 68723570860077)) (node (lf 51132995510293) (lf 1035933474928508992) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735143) (lf 990874388038123542) (lf 8523735143) (lf 8523735143))))) (node (node (node (node (lf 1335429) (lf 958547) (lf 1022424877887946778) (lf 1335429)) (node (lf 12013854883) (lf 3178857) (lf 8559982885914686996500) (lf 12013854883)) (node (lf 139101174472877) (lf 8486367059599694495788) (lf 139101174472877) (lf 139101174472877)) (node (lf 9002984002601856041108) (lf 9371900864724097204300) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 10403045515) (lf 2056379) (lf 882796793074057254) (lf 10403045515)) (node (lf 12550774955) (lf 95666572296238) (lf 8191291199919214952470) (lf 12550774955)) (node (lf 4765294659) (lf 954858786031042606) (lf 4765294659) (lf 4765294659)) (node (lf 6241869901) (lf 1135023662652391508) (lf 6241869901) (lf 6241869901))) (node (node (lf 14161207443) (lf 3260687) (lf 1044959920737026108) (lf 14161207443)) (node (lf 62125695672361) (lf 105562042728512) (lf 7674674287159932289060) (lf 62125695672361)) (node (lf 14564270277) (lf 9371981916323250487348) (lf 14564270277) (lf 14564270277)) (node (lf 811075) (lf 1022405085738827788) (lf 811075) (lf 811075))) (node (node (lf 14832378011) (lf 3309881) (lf 8560009903114404757516) (lf 14832378011)) (node (lf 30239992635415) (lf 125353252028516) (lf 8560226100085774745656) (lf 30239992635415)) (node (lf 114912858267791) (lf 981886981401952314) (lf 114912858267791) (lf 114912858267791)) (node (lf 128108407095464) (lf 747678908648046612) (lf 128108407095464) (lf 128108407095464)))) (node (node (node (lf 565253) (lf 1859763) (lf 1022418281220735008) (lf 565253)) (node (lf 6641602578041397330052) (lf 3424627) (lf 7674593213570546450452) (lf 6641602578041397330052)) (node (lf 69823216672815) (lf 8043735273822407524396) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610110881991) (lf 9371981929517390020684) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 11611021453) (lf 1148555360443678910) (lf 855780692867924016) (lf 11611021453)) (node (lf 103915460059301) (lf 98964972961844) (lf 6494001599448057430048) (lf 103915460059301)) (node (lf 97926681079912863791333380) (lf 1144009971320422446) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832804045) (lf 8486529214475047567450) (lf 14832804045) (lf 14832804045))) (node (node (lf 1237015) (lf 3195163) (lf 999906876060319812) (lf 1237015)) (node (lf 864788446912512144) (lf 954876379626373198) (lf 8560081975002093977638) (lf 864788446912512144)) (node (lf 14698537163) (lf 1144019866924613686) (lf 14698537163) (lf 14698537163)) (node (lf 134705812644037) (lf 1022425976460066828) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14832607373) (lf 3178821) (lf 7674728317161321299980) (lf 14832607373)) (node (lf 106115288703145) (lf 8053981189) (lf 8560226103384309628990) (lf 106115288703145)) (node (lf 7583965261) (lf 7822338327135587500096) (lf 7583965261) (lf 7583965261)) (node (lf 1958091) (lf 1022435872601735188) (lf 1958091) (lf 1958091)))) (node (node (node (lf 204805) (lf 16443547861) (lf 1044923081460310048) (lf 204805)) (node (lf 1035923583082487942) (lf 3383707) (lf 8560172037099036901396) (lf 1035923583082487942)) (node (lf 35738356260897) (lf 1135001672419770412) (lf 35738356260897) (lf 35738356260897)) (node (lf 66526426882073) (lf 981897976518230094) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1140973581) (lf 8389533761) (lf 846777891659677752) (lf 1140973581)) (node (lf 34637904994343) (lf 9060679734) (lf 7231970441589584003104) (lf 34637904994343)) (node (lf 1630279) (lf 7896071253637961613364) (lf 1630279) (lf 1630279)) (node (lf 14967070935) (lf 1144039658134306916) (lf 14967070935) (lf 14967070935))) (node (node (lf 5972959257) (lf 3162407) (lf 1022438075651555408) (lf 5972959257)) (node (lf 33538930286629) (lf 1035944471454072916) (lf 7010609521500759752752) (lf 33538930286629)) (node (lf 100344827939109294114897932) (lf 125352379449398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108203214782563297027211302) (lf 720654012348891150) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14966841505) (lf 3359055) (lf 7010483402019495477262) (lf 14966841505)) (node (lf 105016045559963) (lf 7084333445201925619756) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698586323) (lf 9371900858127027437632) (lf 14698586323) (lf 14698586323)) (node (lf 7315497005) (lf 1022413882503069718) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1253521) (lf 66528440295513) (lf 1022431475628900388) (lf 1253521)) (node (lf 15637749927) (lf 1135001673023848492) (lf 8117288050842128351254) (lf 15637749927)) (node (lf 4362477601) (lf 7600923345159537033262) (lf 4362477601) (lf 4362477601)) (node (lf 52232909905947) (lf 8412697198885266473044) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 14026940557) (lf 3383707) (lf 1044959920468590648) (lf 14026940557)) (node (lf 96218744414351) (lf 1135009369739460666) (lf 8117504229121800667168) (lf 96218744414351)) (node (lf 1646665) (lf 8412670159695316156468) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 137999715950628) (lf 778321) (lf 778321))) (node (node (lf 1270064574753816586) (lf 3244337) (lf 6936615359831718608908) (lf 1270064574753816586)) (node (lf 103916265447589) (lf 117656804851798) (lf 8191345257408394657840) (lf 103916265447589)) (node (lf 8707854109071898132620) (lf 864793391090106426) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454243913) (lf 1022431474152505358) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 999903581216882830) (lf 3440987) (lf 7231970431693979353102) (lf 999903581216882830)) (node (lf 68723570810925) (lf 810742498980167724) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510599237843) (lf 1135012667536048192) (lf 121510599237843) (lf 121510599237843)) (node (lf 8523735087) (lf 1044959918186889238) (lf 8523735087) (lf 8523735087)))))) (node (node (node (node (node (lf 155653) (lf 17114718415) (lf 747682207182929946) (lf 155653)) (node (lf 1319057) (lf 3514795) (lf 7674728318260832927758) (lf 1319057)) (node (lf 139101174472891) (lf 7600896322462261133356) (lf 139101174472891) (lf 139101174472891)) (node (lf 121510599237829) (lf 8412643151291691417676) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 1646761) (lf 8121032761) (lf 1022439172210409508) (lf 1646761)) (node (lf 15637815465) (lf 1144008872412823596) (lf 7674638250666331865110) (lf 15637815465)) (node (lf 106115691323553) (lf 864786794020339758) (lf 106115691323553) (lf 106115691323553)) (node (lf 104576584816600607743361050) (lf 8486529211176512684116) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1204243) (lf 3293449) (lf 891816086956720188) (lf 1204243)) (node (lf 8781442908838841073806) (lf 954868683044978752) (lf 8560262115688654241824) (lf 8781442908838841073806)) (node (lf 5436416069) (lf 963869284357554228) (lf 5436416069) (lf 5436416069)) (node (lf 6241853473) (lf 124807724097604) (lf 6241853473) (lf 6241853473))) (node (node (lf 1532059) (lf 3473717) (lf 7674512144379207122956) (lf 1532059)) (node (lf 103915996881045) (lf 1035947767908483077) (lf 7969840217733447778360) (lf 103915996881045)) (node (lf 52232238784583) (lf 918836586618650682) (lf 52232238784583) (lf 52232238784583)) (node (lf 66527500738633) (lf 1022439170734014478) (lf 66527500738633) (lf 66527500738633)))) (node (node (node (lf 1597575) (lf 2023669) (lf 1022438072027676698) (lf 1597575)) (node (lf 55528894341157) (lf 3342697) (lf 7305631310497920057364) (lf 55528894341157)) (node (lf 16980091053) (lf 7822338316140471222316) (lf 16980091053) (lf 16980091053)) (node (lf 52232775721031) (lf 8486484170782192386124) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 7453250302387237781643) (lf 114852565098911132447113276) (lf 1022435873809694758) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 98964972421172) (lf 7969714100451206758426) (lf 12550758563)) (node (lf 13624729795) (lf 981880384332185646) (lf 13624729795) (lf 13624729795)) (node (lf 6241820749) (lf 9298140915524447191126) (lf 6241820749) (lf 6241820749))) (node (node (lf 10182836929063844724740) (lf 3227925) (lf 972881979761164350) (lf 10182836929063844724740)) (node (lf 91882494582086001678942224) (lf 954875280248963148) (lf 8117414159328276348964) (lf 91882494582086001678942224)) (node (lf 1663051) (lf 1144013269855305780) (lf 1663051) (lf 1663051)) (node (lf 1859747) (lf 792710506875322380) (lf 1859747) (lf 1859747))) (node (node (lf 14832328845) (lf 3506491) (lf 7674638245168773726220) (lf 14832328845)) (node (lf 1515577) (lf 126451354222597) (lf 8117450201319434911804) (lf 1515577)) (node (lf 131405532684431) (lf 9298185936127558189114) (lf 131405532684431) (lf 131405532684431)) (node (lf 811083) (lf 1022418280415428628) (lf 811083) (lf 811083)))) (node (node (node (lf 1105927) (lf 8121131093) (lf 882793494539173920) (lf 1105927)) (node (lf 1368103) (lf 3408249) (lf 7231952420594004721684) (lf 1368103)) (node (lf 140200686117051) (lf 963864886311043116) (lf 140200686117051) (lf 140200686117051)) (node (lf 122609976533143) (lf 9372081008709192351820) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 9961448974183116652550) (lf 1040509) (lf 1022425978875985968) (lf 9961448974183116652550)) (node (lf 130304812916909) (lf 105562176487478) (lf 6936768493214165762080) (lf 130304812916909)) (node (lf 125907840311491) (lf 1144013269854765108) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376087639) (lf 119854821408858) (lf 6376087639) (lf 6376087639))) (node (node (lf 14429642899) (lf 3244321) (lf 972886377807675462) (lf 14429642899)) (node (lf 3557187603) (lf 113258624122958) (lf 7674737338654227218470) (lf 3557187603)) (node (lf 1679437) (lf 1144026463994478646) (lf 1679437) (lf 1679437)) (node (lf 9003074085041039229092) (lf 1022438071088152588) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 990895282450497676) (lf 3342661) (lf 8560262104693537964044) (lf 990895282450497676)) (node (lf 101716906541208) (lf 138547525812336) (lf 8560226106682844512324) (lf 101716906541208)) (node (lf 941365585509941392) (lf 918839885153534016) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9224444023323630321834) (lf 1044916484390543380) (lf 9224444023323630321834) (lf 9224444023323630321834)))) (node (node (node (lf 598041) (lf 8121147495) (lf 1022413883442593828) (lf 598041)) (node (lf 3825541159) (lf 810742499986800684) (lf 8560226080294565445652) (lf 3825541159)) (node (lf 4362592305) (lf 8412526041208705155118) (lf 4362592305) (lf 4362592305)) (node (lf 119311441764553) (lf 9298194954321929224270) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 3288473613) (lf 925761) (lf 891813887933464632) (lf 3288473613)) (node (lf 61027123585063) (lf 864793391962521658) (lf 7305766425083811184672) (lf 61027123585063)) (node (lf 98531217821732469624815622) (lf 9298023803242437673012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967038159) (lf 1144040757645934694) (lf 14967038159) (lf 14967038159))) (node (node (lf 14563877015) (lf 3326247) (lf 999917871176597592) (lf 14563877015)) (node (lf 93089501971846011145191444) (lf 1135023663256404052) (lf 8560145030894435418160) (lf 93089501971846011145191444)) (node (lf 121510062301381) (lf 8053981238) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608413863) (lf 792711606386950158) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14966546575) (lf 3375445) (lf 7674584203072756809742) (lf 14966546575)) (node (lf 9224227823600260169882) (lf 783720901215895596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14430134419) (lf 981890279936835648) (lf 14430134419) (lf 14430134419)) (node (lf 16980484269) (lf 882787996981035030) (lf 16980484269) (lf 16980484269))))) (node (node (node (node (lf 155659) (lf 7584161873) (lf 828747000475746330) (lf 155659)) (node (lf 12953329809) (lf 3457381) (lf 8117504219226196017166) (lf 12953329809)) (node (lf 12685107373) (lf 9371783753541599313964) (lf 12685107373) (lf 12685107373)) (node (lf 119311307415701) (lf 7896161338824648720460) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 1812045835) (lf 1024123) (lf 792724800526483494) (lf 1812045835)) (node (lf 3154485291) (lf 864786795026972718) (lf 8560117995003019984918) (lf 3154485291)) (node (lf 106115288670369) (lf 918829989012013102) (lf 106115288670369) (lf 106115288670369)) (node (lf 9224371956933029675210) (lf 1035944470044786772) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 5570207763) (lf 3244301) (lf 972880880249536572) (lf 5570207763)) (node (lf 1450033) (lf 1035933474257108997) (lf 8560036937906308562980) (lf 1450033)) (node (lf 7047094345) (lf 9298140896832749518900) (lf 7047094345) (lf 7047094345)) (node (lf 729169) (lf 666609717308719116) (lf 729169) (lf 729169))) (node (node (lf 14698373275) (lf 3424567) (lf 8559964867118130970636) (lf 14698373275)) (node (lf 9002839869819446395028) (lf 119855828107354) (lf 7969876246530466807864) (lf 9002839869819446395028)) (node (lf 52232104501263) (lf 927843785336537146) (lf 52232104501263) (lf 52232104501263)) (node (lf 108807751456828358694338600) (lf 1022399588717477908) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 1335443) (lf 2023651) (lf 738678306463055904) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 3457387) (lf 8560009907512451268628) (lf 88255274414894044227608580)) (node (lf 35738356244527) (lf 9371864818334892130348) (lf 35738356244527) (lf 35738356244527)) (node (lf 47834326425623) (lf 9371927886321861476428) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 9887797105876965343236) (lf 1139548160517701820) (lf 1044926379995193382) (lf 9887797105876965343236)) (node (lf 26941055082509) (lf 954862085975212084) (lf 7674638252865355120666) (lf 26941055082509)) (node (lf 55530505150531) (lf 9371972905825460846638) (lf 55530505150531) (lf 55530505150531)) (node (lf 121510733455565) (lf 1026938370838528086) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 10268876947) (lf 3162391) (lf 891820485003231300) (lf 10268876947)) (node (lf 106114751783081) (lf 1035940073541779532) (lf 8560145024297365651492) (lf 106114751783081)) (node (lf 6107553867) (lf 927847081589604406) (lf 6107553867) (lf 6107553867)) (node (lf 57731139018789) (lf 846753702403866636) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14832378005) (lf 3309885) (lf 8560081960708442816524) (lf 14832378005)) (node (lf 66524279136309) (lf 126452763656294) (lf 8117504244514963456060) (lf 66524279136309)) (node (lf 8781650092566125297806) (lf 102262635364410) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958125) (lf 1022421578950361108) (lf 1958125) (lf 1958125)))) (node (node (node (lf 581639) (lf 8389566517) (lf 1022431475360464928) (lf 581639)) (node (lf 88859811084653856798556166) (lf 3375485) (lf 8560117993903508357140) (lf 88859811084653856798556166)) (node (lf 12819325103) (lf 9298140892434703007788) (lf 12819325103) (lf 12819325103)) (node (lf 9076770979996205891734) (lf 9371900865823608832078) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 9961593105863866925062) (lf 1040497) (lf 972874283179769904) (lf 9961593105863866925062)) (node (lf 6936768500368374268044) (lf 125353251864630) (lf 8191147090228696973344) (lf 6936768500368374268044)) (node (lf 125908377215173) (lf 837768494254080052) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604055) (lf 1144034160576233562) (lf 8523604055) (lf 8523604055))) (node (node (lf 2214797335) (lf 3457315) (lf 999907975571947590) (lf 2214797335)) (node (lf 12148170899) (lf 963886877416013908) (lf 8191291208715307974694) (lf 12148170899)) (node (lf 51132727140365) (lf 1035945568885194806) (lf 51132727140365) (lf 51132727140365)) (node (lf 65428391796839) (lf 1130531059214909452) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 12819112091) (lf 3260743) (lf 7674512145478718750734) (lf 12819112091)) (node (lf 34638710399003) (lf 138547525812344) (lf 8191327260602071187536) (lf 34638710399003)) (node (lf 114912656949392) (lf 927847084408291392) (lf 114912656949392) (lf 114912656949392)) (node (lf 7584194637) (lf 720658410395402262) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 1253511) (lf 8523800631) (lf 1022420480512458788) (lf 1253511)) (node (lf 7046766629) (lf 864785695515344940) (lf 7674539171474529533974) (lf 7046766629)) (node (lf 4362575929) (lf 1035923578652377134) (lf 4362575929) (lf 4362575929)) (node (lf 977398781112287384) (lf 1135020364117508174) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 5436219409) (lf 3260675) (lf 1022435875017654328) (lf 5436219409)) (node (lf 97318524510351) (lf 1026922978548154426) (lf 7305793446681575456800) (lf 97318524510351)) (node (lf 127008023044291) (lf 9298077846437966217268) (lf 127008023044291) (lf 127008023044291)) (node (lf 6376104025) (lf 138546787582064) (lf 6376104025) (lf 6376104025))) (node (node (lf 12416458905) (lf 3522861) (lf 999920070199853148) (lf 12416458905)) (node (lf 93091568025196665124454420) (lf 1144030862041055239) (lf 7674737344151785357360) (lf 93091568025196665124454420)) (node (lf 121510062301325) (lf 139646433427510) (lf 121510062301325) (lf 121510062301325)) (node (lf 8781695141208057757862) (lf 846754801915494414) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14966841495) (lf 3539285) (lf 6936768483318561112078) (lf 14966841495)) (node (lf 68723839311931) (lf 7084360466799689891884) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133264076869) (lf 1026926275673751616) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523751535) (lf 1022431474689376278) (lf 8523751535) (lf 8523751535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 111225344864161882050265136) (lf 855768598240018458) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 3424615) (lf 7969669061156398088212) (lf 11476967587)) (node (lf 12953559221) (lf 7896071249239915102252) (lf 12953559221) (lf 12953559221)) (node (lf 9003002018649834406084) (lf 954875278705459276) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 10403029131) (lf 2072827) (lf 846767996055027750) (lf 10403029131)) (node (lf 3959775243) (lf 1035923580867362862) (lf 8117459187627968741398) (lf 3959775243)) (node (lf 869299194305052832) (lf 927837188266770478) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9224371956382669815962) (lf 116556286525524) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 14161191059) (lf 3162383) (lf 999902478013808700) (lf 14161191059)) (node (lf 62125695688745) (lf 105562042662976) (lf 8560081973902582349860) (lf 62125695688745)) (node (lf 14564270279) (lf 9371972909123995729972) (lf 14564270279) (lf 14564270279)) (node (lf 1859683) (lf 693631315072991244) (lf 1859683) (lf 1859683))) (node (node (lf 10805797013) (lf 3211577) (lf 7674566187574735667212) (lf 10805797013)) (node (lf 34638441930775) (lf 1035953267547095140) (lf 7969930289725995352120) (lf 34638441930775)) (node (lf 114912858300559) (lf 9371900854828492554298) (lf 114912858300559) (lf 114912858300559)) (node (lf 1049465172316979368) (lf 1022405086275698708) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 106501) (lf 2056403) (lf 792721501991600160) (lf 106501)) (node (lf 99517413531813) (lf 3482023) (lf 7231862348601457147924) (lf 99517413531813)) (node (lf 34638576148527) (lf 9298086849239174463532) (lf 34638576148527) (lf 34638576148527)) (node (lf 103367511432038939215151126) (lf 9298185946023162839116) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 9731940491) (lf 115457101795695841518534718) (lf 1022418282294476848) (lf 9731940491)) (node (lf 90673421238059478307651596) (lf 1035926879402246196) (lf 7969930273233320935450) (lf 90673421238059478307651596)) (node (lf 55531042054213) (lf 1135002771931398190) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853197) (lf 1144031961552912470) (lf 14832853197) (lf 14832853197))) (node (node (lf 14295441557) (lf 3293463) (lf 1022435875822960708) (lf 14295441557)) (node (lf 864788446912544936) (lf 1135019265344110668) (lf 6789194543922755797030) (lf 864788446912544936)) (node (lf 14698520779) (lf 105560632983606) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076771388835266596) (lf 882782499422896140) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12684796045) (lf 3350935) (lf 8191201122429109239820) (lf 12684796045)) (node (lf 94298575369917379513745432) (lf 1135033558995271782) (lf 7969885257028256448574) (lf 94298575369917379513745432)) (node (lf 5436465229) (lf 1144016568390189114) (lf 5436465229) (lf 5436465229)) (node (lf 1941675) (lf 1022425976996937748) (lf 1941675) (lf 1941675)))) (node (node (node (lf 1630343) (lf 16980549861) (lf 1022438072430329888) (lf 1630343)) (node (lf 783718705347707014) (lf 3473789) (lf 7674701299961603538964) (lf 783718705347707014)) (node (lf 1144019871287689390) (lf 9371972904725949218860) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 66526426882133) (lf 963883578008715342) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 13892968591) (lf 1024121) (lf 1022439173015715888) (lf 13892968591)) (node (lf 8707709974640019669132) (lf 8926396470) (lf 7969822190140798730272) (lf 8707709974640019669132)) (node (lf 8412670170696942895236) (lf 7527136372163099492404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69825364451407) (lf 9371981942711529554020) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 3825410069) (lf 3260709) (lf 972891875365814352) (lf 3825410069)) (node (lf 1482805) (lf 1026937272199315540) (lf 7969822198936891752496) (lf 1482805)) (node (lf 100344237589254090412032012) (lf 119854821228598) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 57731273252903) (lf 1022399588314824718) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14966595735) (lf 3440973) (lf 8559964868217642598414) (lf 14966595735)) (node (lf 94905178124558541550600218) (lf 1144052852743716988) (lf 8191345279398627213400) (lf 94905178124558541550600218)) (node (lf 6107586627) (lf 954868681635692608) (lf 6107586627) (lf 6107586627)) (node (lf 7315693613) (lf 747680008159674390) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1253509) (lf 17114783975) (lf 1022424878559035428) (lf 1253509)) (node (lf 11342766245) (lf 94566926385196) (lf 7305631311597431685142) (lf 11342766245)) (node (lf 35737953509409) (lf 837765195719196718) (lf 35737953509409) (lf 35737953509409)) (node (lf 52233044189267) (lf 963886876006727764) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 14026940559) (lf 3482023) (lf 999900278990553144) (lf 14026940559)) (node (lf 131404458762415) (lf 102263507845178) (lf 7969885240535582031904) (lf 131404458762415)) (node (lf 8486466154191170060422) (lf 9298086853637220974644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376071249) (lf 137998105337868) (lf 6376071249) (lf 6376071249))) (node (node (lf 50031738707987) (lf 3522863) (lf 1044959923018727518) (lf 50031738707987)) (node (lf 103915996995749) (lf 117656804786262) (lf 8560226095687728234544) (lf 103915996995749)) (node (lf 8707854109071898132676) (lf 7896071256936496496698) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500755045) (lf 1022424877082640398) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 999903581619568790) (lf 3490135) (lf 8560081961807954444302) (lf 999903581619568790)) (node (lf 35738221977645) (lf 8043591158634331406380) (lf 35738221977645) (lf 35738221977645)) (node (lf 102762974726248130400632900) (lf 1035933475465379904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449927759) (lf 1022438071759241238) (lf 7449927759) (lf 7449927759))))) (node (node (node (node (lf 1597573) (lf 958515) (lf 1022425977399590938) (lf 1597573)) (node (lf 8338730055520019054755) (lf 3211625) (lf 6051252713483388846100) (lf 8338730055520019054755)) (node (lf 16980123837) (lf 864785693971841068) (lf 16980123837) (lf 16980123837)) (node (lf 9003002017000365523092) (lf 963882478497087564) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 11476787339) (lf 2072701) (lf 1022424878693253158) (lf 11476787339)) (node (lf 11611234443) (lf 1135002772535476270) (lf 8560226081394077073430) (lf 11611234443)) (node (lf 97322144410151951708749891) (lf 954858786567913518) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8389369947) (lf 1144030862041350228) (lf 8389369947) (lf 8389369947))) (node (node (lf 7748434236364146507923) (lf 3293455) (lf 1022424880303865918) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 105562176946240) (lf 7969822192339821985828) (lf 62126769446957)) (node (lf 15638012101) (lf 98964100481076) (lf 15638012101) (lf 15638012101)) (node (lf 811043) (lf 738667311346778124) (lf 811043) (lf 811043))) (node (node (lf 10403094669) (lf 3359035) (lf 7674584201973245181964) (lf 10403094669)) (node (lf 34638307581975) (lf 125353386246244) (lf 8117540271112959230008) (lf 34638307581975)) (node (lf 122609573945487) (lf 9298140900131284402234) (lf 122609573945487) (lf 122609573945487)) (node (lf 893027) (lf 1022408384810631188) (lf 893027) (lf 893027)))) (node (node (node (lf 1155205) (lf 1728691) (lf 846764697520144416) (lf 1155205)) (node (lf 8412490009117514285188) (lf 3473779) (lf 8560036929110215540756) (lf 8412490009117514285188)) (node (lf 11732417495893935570990) (lf 954857686519414828) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 122610110881943) (lf 112158240014412) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 13758505101) (lf 1148555360443547838) (lf 1022421580829409328) (lf 13758505101)) (node (lf 103915460059277) (lf 98965107179572) (lf 6789149504627947126816) (lf 103915460059277)) (node (lf 97926681115941660810297348) (lf 9372080992216517935150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353237) (lf 1026940569324912730) (lf 16980353237) (lf 16980353237))) (node (node (lf 10256632912558071889926) (lf 3244315) (lf 1022439174357893188) (lf 10256632912558071889926)) (node (lf 864788446778294416) (lf 963883578881130574) (lf 7674674288259443916838) (lf 864788446778294416)) (node (lf 13893197963) (lf 963882476215304246) (lf 13893197963) (lf 13893197963)) (node (lf 134705812644005) (lf 1022431474018287628) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 846764701211852940) (lf 3195205) (lf 8117450174931155845132) (lf 846764701211852940)) (node (lf 106115288703129) (lf 8926462064) (lf 7674737355146901635140) (lf 106115288703129)) (node (lf 7583965257) (lf 7896125303430559924288) (lf 7583965257) (lf 7583965257)) (node (lf 1958059) (lf 990873288526495764) (lf 1958059) (lf 1958059)))) (node (node (node (lf 204817) (lf 16443547829) (lf 1044959918857977888) (lf 204817)) (node (lf 1035923583015338118) (lf 3408255) (lf 7674737328758622568468) (lf 1035923583015338118)) (node (lf 35738356228145) (lf 1144008871808729132) (lf 35738356228145) (lf 35738356228145)) (node (lf 8120901717) (lf 9371927887421373104206) (lf 8120901717) (lf 8120901717))) (node (node (lf 2214731791) (lf 1024065) (lf 1022420481854636088) (lf 2214731791)) (node (lf 26941189316623) (lf 138547391594550) (lf 7674692299359418548256) (lf 26941189316623)) (node (lf 47834058006599) (lf 8043645206227906461748) (lf 47834058006599) (lf 47834058006599)) (node (lf 140202699612367) (lf 1135032458745413732) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5973155865) (lf 3211559) (lf 1022439175163199568) (lf 5973155865)) (node (lf 33538930286613) (lf 116557158940756) (lf 7231970450385677025328) (lf 33538930286613)) (node (lf 114912724082885) (lf 1144039658134208566) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805726957799) (lf 1022405085873045518) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10403111055) (lf 3408207) (lf 7305631307199385174030) (lf 10403111055)) (node (lf 9224227824150620029098) (lf 7527055302971760164908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14295916739) (lf 963875880890449984) (lf 14295916739) (lf 14295916739)) (node (lf 16980484325) (lf 828744801452490774) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 1384593) (lf 66528440295481) (lf 972867686110003236) (lf 1384593)) (node (lf 11879653541) (lf 1135001673158066220) (lf 8560009908611962896406) (lf 11879653541)) (node (lf 106115691421881) (lf 7896071250339426730030) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909840411) (lf 8486484175180238897236) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 11879587985) (lf 3178761) (lf 855787289937690684) (lf 11879587985)) (node (lf 105015105872015) (lf 1144016568860000314) (lf 8191291205416773091360) (lf 105015105872015)) (node (lf 4899528773) (lf 954862084565925940) (lf 4899528773) (lf 4899528773)) (node (lf 6376005665) (lf 138000521257008) (lf 6376005665) (lf 6376005665))) (node (node (lf 1270064576834265106) (lf 3260721) (lf 7674485122781442850828) (lf 1270064576834265106)) (node (lf 103916265447573) (lf 1135024762768031830) (lf 8560280138883256778800) (lf 103916265447573)) (node (lf 8707854107422429315212) (lf 9298023806540972556346) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243881) (lf 972855591482097678) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1318945) (lf 3473755) (lf 8560136005003482988558) (lf 1318945)) (node (lf 11658900736126696718380) (lf 9297969755648862617644) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 119311307530437) (lf 1144019866925006912) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449731119) (lf 720660609418657818) (lf 7449731119) (lf 7449731119)))))) (node (node (node (node (node (lf 90119) (lf 17114718383) (lf 1022408385213284378) (lf 90119)) (node (lf 1581217) (lf 3375461) (lf 8191237152325639897102) (lf 1581217)) (node (lf 103916399665325) (lf 7822257251347178405932) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705007239381) (lf 927853680941187148) (lf 134705007239381) (lf 134705007239381))) (node (node (lf 7379454317793767374980) (lf 8120901689) (lf 1044925280483565604) (lf 7379454317793767374980)) (node (lf 15637881001) (lf 810743599498428462) (lf 8117360108436166410262) (lf 15637881001)) (node (lf 106115557171377) (lf 9298023799943902789678) (lf 106115557171377) (lf 106115557171377)) (node (lf 104576584825607806998102042) (lf 1026937270790029396) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1543675923) (lf 3326217) (lf 1022425979681292348) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 954868683179196480) (lf 8191345248612301635616) (lf 8781505959783715651726)) (node (lf 5973286981) (lf 9298122882434240004148) (lf 5973286981) (lf 5973286981)) (node (lf 761937) (lf 138003474047068) (lf 761937) (lf 761937))) (node (node (lf 1794203) (lf 3506485) (lf 8117234002149041668108) (lf 1794203)) (node (lf 6936804533563976614036) (lf 1035947770123173978) (lf 8560136028093227171896) (lf 6936804533563976614036)) (node (lf 44535523106831) (lf 9298077849736501100602) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528037642313) (lf 1044913185855660046) (lf 66528037642313) (lf 66528037642313)))) (node (node (node (lf 1204363) (lf 2007267) (lf 1022439171539320858) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 3359083) (lf 7674566191972782178324) (lf 88253503491431971867082756)) (node (lf 9298023808194401697964) (lf 8043699245025388494892) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 65427317923927) (lf 981896876469731404) (lf 65427317923927) (lf 65427317923927))) (node (node (lf 1155085) (lf 1139548161054703836) (lf 990883184131145766) (lf 1155085)) (node (lf 12550758539) (lf 864790093427638324) (lf 8560009910810986151962) (lf 12550758539)) (node (lf 14161600707) (lf 8486529190285791756334) (lf 14161600707) (lf 14161600707)) (node (lf 8389369941) (lf 9371927891819419615318) (lf 8389369941) (lf 8389369941))) (node (node (lf 10182981044251920580612) (lf 3277077) (lf 1022435875420307518) (lf 10182981044251920580612)) (node (lf 91882494649641645491159056) (lf 963882479503720524) (lf 8191201135623248773156) (lf 91882494649641645491159056)) (node (lf 5302231115) (lf 9372080995515052818484) (lf 5302231115) (lf 5302231115)) (node (lf 1876069) (lf 1022413881831981068) (lf 1876069) (lf 1876069))) (node (node (lf 14832607387) (lf 3522875) (lf 7969786150348663422988) (lf 14832607387)) (node (lf 35737953558581) (lf 126452763590758) (lf 8560172059089269456956) (lf 35737953558581)) (node (lf 8781650092566125297862) (lf 9371972912422530613306) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811051) (lf 846758100450377748) (lf 811051) (lf 811051)))) (node (node (node (lf 122887) (lf 8121131061) (lf 1022424878290599968) (lf 122887)) (node (lf 30239724216359) (lf 3449251) (lf 7674674278363839266836) (lf 30239724216359)) (node (lf 12953575599) (lf 9371909854331165917228) (lf 12953575599) (lf 12953575599)) (node (lf 135804653068439) (lf 8486457150283939741774) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 9961593089371192508422) (lf 8523817073) (lf 936845486160740400) (lf 9961593089371192508422)) (node (lf 103915460010125) (lf 113258623778870) (lf 7305703374689027883040) (lf 103915460010125)) (node (lf 125908377182403) (lf 7084387492795500675124) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087631) (lf 1135026961187209306) (lf 6376087631) (lf 6376087631))) (node (node (lf 963853893275631750) (lf 3277089) (lf 1022435875957178438) (lf 963853893275631750)) (node (lf 3959873587) (lf 113258758340686) (lf 7969885243834116915238) (lf 3959873587)) (node (lf 51132458688525) (lf 1135020364117164086) (lf 51132458688525) (lf 51132458688525)) (node (lf 8707908163813707907236) (lf 1022439170599796748) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 990895282853150860) (lf 3162439) (lf 8560280119092047478796) (lf 990895282853150860)) (node (lf 105565532782744) (lf 139646903238768) (lf 8191345268403510935620) (lf 105565532782744)) (node (lf 941365585509941392) (lf 9298077853035035983936) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941613) (lf 1044959918052671508) (lf 1941613) (lf 1941613)))) (node (node (node (lf 598057) (lf 8121147479) (lf 828752498033885220) (lf 598057)) (node (lf 7046766631) (lf 94566925910060) (lf 8560262109091584475156) (lf 7046766631)) (node (lf 4362592289) (lf 810743598491795502) (lf 4362592289) (lf 4362592289)) (node (lf 119311374647496) (lf 113257751642190) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 5435957261) (lf 3162371) (lf 1022425979412856888) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 927843786745823290) (lf 7674701306558673305632) (lf 91277957943850287122169894)) (node (lf 98531217821735768226848774) (lf 9371810779537410097204) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114587351) (lf 1135033558257041510) (lf 17114587351) (lf 17114587351))) (node (node (lf 10805780629) (lf 3375405) (lf 1022439175700070488) (lf 10805780629)) (node (lf 93091568025198314593337380) (lf 1135023663390621780) (lf 7674728336952530599984) (lf 93091568025198314593337380)) (node (lf 130306155323589) (lf 138546787516470) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407143297191) (lf 1022413881966198798) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14966841499) (lf 3424597) (lf 8560027918612425900046) (lf 14966841499)) (node (lf 1548349) (lf 9297942734051098345516) (lf 1548349) (lf 1548349)) (node (lf 14698569923) (lf 9298140903429819285568) (lf 14698569923) (lf 14698569923)) (node (lf 15906480301) (lf 1022424877619511318) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 286731) (lf 7584161841) (lf 1022418280818081818) (lf 286731)) (node (lf 2617548835) (lf 3506533) (lf 8560226076996030562318) (lf 2617548835)) (node (lf 139100906021037) (lf 7527136367765052981292) (lf 139100906021037) (lf 139100906021037)) (node (lf 134704738771093) (lf 8043735291414593568844) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 2885787659) (lf 1040507) (lf 1022413883576811558) (lf 2885787659)) (node (lf 3959791659) (lf 954858787440328750) (lf 8560136009401529499670) (lf 3959791659)) (node (lf 7121298999747529801888) (lf 9371864819434403758126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9224371956933029675162) (lf 1035944470581657684) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1812127763) (lf 3260685) (lf 1022435875286089788) (lf 1812127763)) (node (lf 26941189365801) (lf 1035933476337795136) (lf 6936768495413189017636) (lf 26941189365801)) (node (lf 7047159881) (lf 8486529193584326639668) (lf 7047159881) (lf 7047159881)) (node (lf 5973352481) (lf 1022398488668962828) (lf 5973352481) (lf 5973352481))) (node (node (lf 14698111123) (lf 3473719) (lf 6493974566855176880140) (lf 14698111123)) (node (lf 9002857884217955877012) (lf 1135026961791287386) (lf 8117450199120411656248) (lf 9002857884217955877012)) (node (lf 100949364644900102929465414) (lf 8412670162993851039802) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 108807751488355205487591464) (lf 693635713119502356) (lf 108807751488355205487591464) (lf 108807751488355205487591464)))) (node (node (node (lf 1597587) (lf 2023635) (lf 1022407286104293408) (lf 1597587)) (node (lf 99517413499043) (lf 3506539) (lf 6493992585651732906004) (lf 99517413499043)) (node (lf 69823350956091) (lf 8412643133699505373228) (lf 69823350956091) (lf 69823350956091)) (node (lf 65427317907527) (lf 8486529206778466173004) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 81000834017446539126980612) (lf 9335178535360133824700) (lf 1044959919260631078) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 954862086109429812) (lf 8560081968405024210970) (lf 33538393350157)) (node (lf 55531042021443) (lf 1035923579323858990) (lf 55531042021443) (lf 55531042021443)) (node (lf 139103053766869) (lf 1035945570093285462) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 12147925139) (lf 3211543) (lf 1022425980218163268) (lf 12147925139)) (node (lf 106114751783057) (lf 112159112495180) (lf 7674728330355460833316) (lf 106114751783057)) (node (lf 6107521035) (lf 963875879145439286) (lf 6107521035) (lf 6107521035)) (node (lf 107598678076773038304280644) (lf 1022420478901846028) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12684894349) (lf 3162431) (lf 7674674273965792755724) (lf 12684894349)) (node (lf 66524816023607) (lf 126452897874022) (lf 8560226102284798001212) (lf 66524816023607)) (node (lf 8781650092566125265038) (lf 1135009369001164858) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941731) (lf 882786897469407252) (lf 1941731) (lf 1941731)))) (node (node (node (lf 1171591) (lf 7852564565) (lf 972865487086747680) (lf 1171591)) (node (lf 88859811120682653817520134) (lf 3391869) (lf 7231970434992514236436) (lf 88859811120682653817520134)) (node (lf 140200551866543) (lf 9371927868729675431980) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076798001593970114710) (lf 8043744299713359953998) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 11745239183) (lf 8523751489) (lf 1022435874480783408) (lf 11745239183)) (node (lf 8707709976289488486564) (lf 126450682740741) (lf 8560081971703559094304) (lf 8707709976289488486564)) (node (lf 125908377247941) (lf 837768494790950964) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604047) (lf 1035953266137808996) (lf 8523604047) (lf 8523604047))) (node (node (lf 3825410071) (lf 3178789) (lf 1022439174492110918) (lf 3825410071)) (node (lf 12550824099) (lf 963886877550231636) (lf 8560226090190170095654) (lf 12550824099)) (node (lf 51132458639373) (lf 117655797940278) (lf 51132458639373) (lf 51132458639373)) (node (lf 61029942616103) (lf 666610816820346894) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14966595739) (lf 3293511) (lf 8559955861018387841038) (lf 14966595739)) (node (lf 34638576050203) (lf 139646903238776) (lf 8191345275000580702288) (lf 34638576050203)) (node (lf 5839167571) (lf 9371873836529263165504) (lf 5839167571) (lf 5839167571)) (node (lf 7584194605) (lf 1022405086409916438) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 1384583) (lf 7986798679) (lf 855774095798157348) (lf 1384583)) (node (lf 3825606697) (lf 918828890909671468) (lf 6493974572352735019030) (lf 3825606697)) (node (lf 35738221944865) (lf 95665028251694) (lf 35738221944865) (lf 35738221944865)) (node (lf 119311374549144) (lf 1144027563506466894) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 9731956877) (lf 3293443) (lf 990893079735795768) (lf 9731956877)) (node (lf 105015240155303) (lf 1035930177802911802) (lf 7674728328156437577760) (lf 105015240155303)) (node (lf 127008023109831) (lf 9371864822732938641460) (lf 127008023109831) (lf 127008023109831)) (node (lf 6376104017) (lf 139646433427568) (lf 6376104017) (lf 6376104017))) (node (node (lf 14563942553) (lf 3408175) (lf 1022439175968505948) (lf 14563942553)) (node (lf 103916265447603) (lf 1026938371845161046) (lf 7969930285327948841008) (lf 103916265447603)) (node (lf 130306155323533) (lf 1144052852273938486) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870067985174806694) (lf 1022420479036063758) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14966841487) (lf 3408215) (lf 7674638246268285353998) (lf 14966841487)) (node (lf 33539064504365) (lf 7527082324569524437036) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133264076821) (lf 1026926276210622528) (lf 51133264076821) (lf 51133264076821)) (node (lf 7584211023) (lf 972859989528608790) (lf 7584211023) (lf 7584211023))))) (node (node (node (node (lf 1138821) (lf 974965) (lf 1022421579353014298) (lf 1138821)) (node (lf 12013838499) (lf 3457383) (lf 8559964871516177481748) (lf 12013838499)) (node (lf 139101174472885) (lf 8043645201829859950636) (lf 139101174472885) (lf 139101174472885)) (node (lf 8117540287063797563540) (lf 954875279242330188) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 11476770955) (lf 2089211) (lf 1022420480646676518) (lf 11476770955)) (node (lf 11745468587) (lf 95666438012974) (lf 7969930271034297679894) (lf 11745468587)) (node (lf 869299194036617376) (lf 927837188803641390) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1810525) (lf 1135023662652325972) (lf 1810525) (lf 1810525))) (node (node (lf 10403111059) (lf 3211535) (lf 1022439173821022268) (lf 10403111059)) (node (lf 62126769446959) (lf 105560632983559) (lf 6936804524210208047140) (lf 62126769446959)) (node (lf 15638012103) (lf 1035926877858742324) (lf 15638012103) (lf 15638012103)) (node (lf 827491) (lf 1022401787203895308) (lf 827491) (lf 827491))) (node (node (lf 10805797005) (lf 3227961) (lf 7969714092754625363980) (lf 10805797005)) (node (lf 65425170178103) (lf 1035953267681312868) (lf 8117504242315940200504) (lf 65425170178103)) (node (lf 122609573945543) (lf 963872582355566650) (lf 122609573945543) (lf 122609573945543)) (node (lf 1049465172316979368) (lf 738671709393289236) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 172037) (lf 2056371) (lf 1022413883174158368) (lf 172037)) (node (lf 125905692598437) (lf 3359091) (lf 7969732111551181389844) (lf 125905692598437)) (node (lf 69823216705591) (lf 9371873825534146887724) (lf 69823216705591) (lf 69823216705591)) (node (lf 103367511432038389123694614) (lf 1035940071998275660) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 11610988683) (lf 140204310257855) (lf 846773493613166640) (lf 11610988683)) (node (lf 90673421238057828838834188) (lf 98964972896308) (lf 8560226083593100328986) (lf 90673421238057828838834188)) (node (lf 55531042086981) (lf 1144009971320356910) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353243) (lf 1135024762164019286) (lf 16980353243) (lf 16980353243))) (node (node (lf 14295670933) (lf 3326231) (lf 990899676805562436) (lf 14295670933)) (node (lf 797232803100295312) (lf 1144026463994478597) (lf 6936768496512700645414) (lf 797232803100295312)) (node (lf 13758980235) (lf 105561169854518) (lf 13758980235) (lf 13758980235)) (node (lf 130307766132933) (lf 1022424876948422668) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14832279693) (lf 3547567) (lf 8560136003903971360780) (lf 14832279693)) (node (lf 94300641436780481776779288) (lf 1144040758115811430) (lf 8560181067388035842110) (lf 94300641436780481776779288)) (node (lf 62127843434573) (lf 9372080998813587701818) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958115) (lf 1022431474555158548) (lf 1958115) (lf 1958115)))) (node (node (node (lf 139271) (lf 16980549845) (lf 999887084851019808) (lf 139271)) (node (lf 8486285992611741450374) (lf 3506557) (lf 8560145015501272629268) (lf 8486285992611741450374)) (node (lf 1581121) (lf 9371981911925203976236) (lf 1581121) (lf 1581121)) (node (lf 5973401673) (lf 9371909873022863589454) (lf 5973401673) (lf 5973401673))) (node (node (lf 7600842263877932630150) (lf 8389599297) (lf 1044931877553332272) (lf 7600842263877932630150)) (node (lf 8707709976289488437388) (lf 9060614198) (lf 8117396142730743578656) (lf 8707709976289488437388)) (node (lf 8412670172895966150788) (lf 7600923348458071916596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122610245099727) (lf 125352379547748) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5972893717) (lf 3309861) (lf 1022435876628267088) (lf 5972893717)) (node (lf 33538661834789) (lf 1026937272333533268) (lf 8117396151526836600880) (lf 33538661834789)) (node (lf 100344827939109294114947084) (lf 1144034160575987766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108203214782563847118798918) (lf 693632414584619022) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12819112079) (lf 3457357) (lf 6493974567954688507918) (lf 12819112079)) (node (lf 94905178115550791936065562) (lf 1144052852273938439) (lf 8560289170271767347292) (lf 94905178115550791936065562)) (node (lf 6107586579) (lf 954868682172563520) (lf 6107586579) (lf 6107586579)) (node (lf 8389501005) (lf 1022408384944848918) (lf 8389501005) (lf 8389501005)))) (node (node (node (lf 1384581) (lf 17114783959) (lf 891802892817186852) (lf 1384581)) (node (lf 11879653543) (lf 94567060602924) (lf 7674566193072293806102) (lf 11879653543)) (node (lf 4362543153) (lf 9371783754641110941742) (lf 4362543153) (lf 4362543153)) (node (lf 52233044189211) (lf 963886876543598676) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 10805715085) (lf 3514795) (lf 1022439173552586808) (lf 10805715085)) (node (lf 131403519221903) (lf 102263642062906) (lf 8560181050895361425440) (lf 131403519221903)) (node (lf 8486466157489772093574) (lf 7896161325630509187124) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 778329) (lf 137998642208788) (lf 778329) (lf 778329))) (node (node (lf 50031738707979) (lf 3178801) (lf 5903597691702104670220) (lf 50031738707979)) (node (lf 103915996995733) (lf 117655797940229) (lf 8117540266714912718896) (lf 103915996995733)) (node (lf 8117504253868195217548) (lf 8043645209526441345082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 57731273498697) (lf 891790798189281294) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 999903581619568782) (lf 3211609) (lf 7674674275065304383502) (lf 999903581619568782)) (node (lf 68723839311925) (lf 8412526040109193527340) (lf 68723839311925) (lf 68723839311925)) (node (lf 102762974726248130400632852) (lf 9371981922920320254016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449927727) (lf 1022439171270885398) (lf 7449927727) (lf 7449927727))))) (node (node (node (node (lf 1138823) (lf 974931) (lf 1022431474957811738) (lf 1138823)) (node (lf 1351717) (lf 3228009) (lf 6493974571253223391252) (lf 1351717)) (node (lf 12685058221) (lf 864785694508711980) (lf 12685058221) (lf 12685058221)) (node (lf 9003002018649834291348) (lf 9298122895628379537484) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 13624270987) (lf 8389566557) (lf 1022425978204897318) (lf 13624270987)) (node (lf 11745452195) (lf 1135002772669693998) (lf 8560262110191096102934) (lf 11745452195)) (node (lf 13356277955) (lf 9371900848231422787630) (lf 13356277955) (lf 13356277955)) (node (lf 51133398294605) (lf 9372081013107238862932) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1220629) (lf 3326223) (lf 891817186468347966) (lf 1220629)) (node (lf 62125695672337) (lf 1135012668140126272) (lf 8560118002699601379364) (lf 62125695672337)) (node (lf 14564335817) (lf 1135006070466281524) (lf 14564335817) (lf 14564335817)) (node (lf 1876195) (lf 1022407284762116108) (lf 1876195) (lf 1876195))) (node (node (lf 12684845205) (lf 3391803) (lf 8191093036038052151308) (lf 12684845205)) (node (lf 65425170161703) (lf 1135032459349426276) (lf 8191345261806441168952) (lf 65425170161703)) (node (lf 131405666967695) (lf 8486529196882861523002) (lf 131405666967695) (lf 131405666967695)) (node (lf 893003) (lf 792714904921833492) (lf 893003) (lf 893003)))) (node (node (node (lf 1220741) (lf 9224480056518695862450) (lf 1022420480244023328) (lf 1220741)) (node (lf 8412526037914533249156) (lf 3506547) (lf 7674638249566820237332) (lf 8412526037914533249156)) (node (lf 11732696719620923899950) (lf 954857687056285740) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 119311441649815) (lf 1135019264605814860) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13758734477) (lf 1148555359906676926) (lf 882802290632196144) (lf 13758734477)) (node (lf 103915728511141) (lf 1144013270325116980) (lf 7674593220167616217120) (lf 103915728511141)) (node (lf 97926681115943860034904068) (lf 864790088797044788) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16980353229) (lf 1026940569861783642) (lf 16980353229) (lf 16980353229))) (node (node (lf 10256777027746147745798) (lf 3277083) (lf 1044942872669610052) (lf 10256777027746147745798)) (node (lf 1466419) (lf 1035941173053407310) (lf 8560118003799113007142) (lf 1466419)) (node (lf 14698504387) (lf 1035940071326974006) (lf 14698504387) (lf 14698504387)) (node (lf 128108474179749) (lf 972854491970469900) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 990879889287708812) (lf 3227973) (lf 7969885229540465754124) (lf 990879889287708812)) (node (lf 864792845361676440) (lf 8053981191) (lf 8191246189211708604484) (lf 864792845361676440)) (node (lf 7583965201) (lf 8043699256020504772672) (lf 7583965201) (lf 7583965201)) (node (lf 1859787) (lf 1022438071625023508) (lf 1859787) (lf 1859787)))) (node (node (node (lf 335889) (lf 16443416757) (lf 747687704741068836) (lf 335889)) (node (lf 1384489) (lf 126452897726469) (lf 7969885233938512265236) (lf 1384489)) (node (lf 35738356228129) (lf 1135001672419835948) (lf 35738356228129) (lf 35738356228129)) (node (lf 8120901705) (lf 1026933972255146062) (lf 8120901705) (lf 8120901705))) (node (node (lf 3288473615) (lf 991345) (lf 1022421581366280248) (lf 3288473615)) (node (lf 34637904994319) (lf 138547525812278) (lf 7969840204539308245024) (lf 34637904994319)) (node (lf 56630687948871) (lf 8412580087702768582708) (lf 56630687948871) (lf 56630687948871)) (node (lf 14967070927) (lf 1144039658134372452) (lf 14967070927) (lf 14967070927))) (node (node (lf 10268893333) (lf 3227943) (lf 1044959922079203408) (lf 10268893333)) (node (lf 31339638464533) (lf 116557293158484) (lf 7674692308155511570480) (lf 31339638464533)) (node (lf 121510062301387) (lf 126451891093558) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407277777095) (lf 738668410858405902) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12819062935) (lf 3440975) (lf 7674566188674247294990) (lf 12819062935)) (node (lf 9224227824150620029082) (lf 7895990184446622285868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14295916691) (lf 963875881427320896) (lf 14295916691) (lf 14295916691)) (node (lf 15906676941) (lf 1022418280549646358) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1646737) (lf 8121131113) (lf 1022435873675477028) (lf 1646737)) (node (lf 12416524453) (lf 1144008871808172037) (lf 7674584207470803320854) (lf 12416524453)) (node (lf 106115691421873) (lf 8043645202929371578414) (lf 106115691421873) (lf 106115691421873)) (node (lf 104576584825608357357961290) (lf 981901274516242516) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 14027071633) (lf 3211529) (lf 1022421581634715708) (lf 14027071633)) (node (lf 131403384938639) (lf 1144016568994218042) (lf 8560226086891635212320) (lf 131403384938639)) (node (lf 5436416071) (lf 954862085102796852) (lf 5436416071) (lf 5436416071)) (node (lf 778273) (lf 138001326563388) (lf 778273) (lf 778273))) (node (node (lf 1270064576834265098) (lf 3309873) (lf 8559928838321111941132) (lf 1270064576834265098)) (node (lf 101716973625493) (lf 1135024762902249558) (lf 8560289146082511536176) (lf 101716973625493)) (node (lf 8707854109071898083468) (lf 9371810782835944980538) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642341) (lf 1022435872199081998) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 4362346513) (lf 3490139) (lf 7674701296663068655630) (lf 4362346513)) (node (lf 106115557187765) (lf 9371756731943835041836) (lf 106115557187765) (lf 106115557187765)) (node (lf 119311307530389) (lf 1135012667536113728) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718439) (lf 1022405086678351898) (lf 17114718439) (lf 17114718439)))))) (node (node (node (node (node (lf 155655) (lf 16040714415) (lf 792718203456716826) (lf 155655)) (node (lf 12953329809) (lf 3391845) (lf 8117459183229922230286) (lf 12953329809)) (node (lf 12685107381) (lf 837764096207568940) (lf 12685107381) (lf 12685107381)) (node (lf 121510599237781) (lf 927853681478058060) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 1138699) (lf 66527500640313) (lf 1044959919126413348) (lf 1138699)) (node (lf 8560118009301034123428) (lf 95666571755566) (lf 8560081966206000955414) (lf 8560118009301034123428)) (node (lf 106115557171361) (lf 9371810776238875213870) (lf 106115557171361) (lf 106115557171361)) (node (lf 122610379350171) (lf 1026937271326900308) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1812111379) (lf 3178765) (lf 936852083230507068) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 981890280809250880) (lf 8560280130087163756576) (lf 8781505959783715618958)) (node (lf 7047028805) (lf 981883682330198068) (lf 7047028805) (lf 7047028805)) (node (lf 6241787937) (lf 639588119544446988) (lf 6241787937) (lf 6241787937))) (node (node (lf 12550627475) (lf 3522869) (lf 8559955859918876213260) (lf 12550627475)) (node (lf 9002857885867424759972) (lf 119855693824090) (lf 7674701319752812838968) (lf 9002857885867424759972)) (node (lf 52232238784527) (lf 9371864826031473524794) (lf 52232238784527) (lf 52232238784527)) (node (lf 66528037642281) (lf 1044959917650018318) (lf 66528037642281) (lf 66528037642281)))) (node (node (node (lf 1335435) (lf 2007251) (lf 1044959918455324698) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 3391851) (lf 7969714097152671875092) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 918828890037256236) (lf 1564735) (lf 1564735)) (node (lf 52232775720983) (lf 981896877006602316) (lf 52232775720983) (lf 52232775720983))) (node (node (lf 42334217707533) (lf 1139548161054703804) (lf 1022438072832983078) (lf 42334217707533)) (node (lf 1417261) (lf 864790093561856052) (lf 8560027925209495666714) (lf 1417261)) (node (lf 8338874188302428700867) (lf 1026916380069101614) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8389369933) (lf 8486529212276024311894) (lf 8389369933) (lf 8389369933))) (node (node (lf 10182981059645083369476) (lf 3293461) (lf 1022438074443595838) (lf 10182981059645083369476)) (node (lf 91882494649641645356941328) (lf 981896878013235276) (lf 7674701308757696561188) (lf 91882494649641645356941328)) (node (lf 6107537483) (lf 963872580610506806) (lf 6107537483) (lf 6107537483)) (node (lf 59930430971973) (lf 828739303894351884) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10805747853) (lf 3244349) (lf 8117360102938608271372) (lf 10805747853)) (node (lf 31339772813353) (lf 126452897808486) (lf 8560181066288524214332) (lf 31339772813353)) (node (lf 8191291231262545068174) (lf 1035930176393625658) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 614443) (lf 1022420479438716948) (lf 614443) (lf 614443)))) (node (node (node (lf 188423) (lf 8389566565) (lf 891800693793931296) (lf 188423)) (node (lf 56628540203047) (lf 3187075) (lf 7969822183543728963604) (lf 56628540203047)) (node (lf 140200686117039) (lf 981879284283686956) (lf 140200686117039) (lf 140200686117039)) (node (lf 9076798002144061571270) (lf 954876378217087054) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 81605370723237347941498886) (lf 1040505) (lf 1022431476434206768) (lf 81605370723237347941498886)) (node (lf 130304812884133) (lf 116557158711350) (lf 7674638256163890004000) (lf 130304812884133)) (node (lf 117111747322053) (lf 7600896326860307644468) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604059) (lf 1144034160576168026) (lf 8523604059) (lf 8523604059))) (node (node (lf 1253401) (lf 3359011) (lf 990900776317190214) (lf 1253401)) (node (lf 12550840499) (lf 1135020364721520718) (lf 8560181054193896308774) (lf 12550840499)) (node (lf 51132727140421) (lf 1035944469373550646) (lf 51132727140421) (lf 51132727140421)) (node (lf 9003056068993060733092) (lf 1044912086344032268) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10805797015) (lf 3211591) (lf 8560289126291302236172) (lf 10805797015)) (node (lf 864792845361676440) (lf 139647037456496) (lf 8560226107782356140102) (lf 864792845361676440)) (node (lf 114912791199888) (lf 9371864829330008408128) (lf 114912791199888) (lf 114912791199888)) (node (lf 7584194661) (lf 693636812631130134) (lf 7584194661) (lf 7584194661)))) (node (node (node (lf 79791760605869320014184452) (lf 8121147447) (lf 1022418281489170468) (lf 79791760605869320014184452)) (node (lf 3288670245) (lf 837764097616855084) (lf 8560280123490093989908) (lf 3288670245)) (node (lf 35738222010417) (lf 9371756733043346669614) (lf 35738222010417) (lf 35738222010417)) (node (lf 977398781112287384) (lf 1135020364117442638) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 3288604689) (lf 3195139) (lf 1022431476971077688) (lf 3288604689)) (node (lf 91277957943849737030778894) (lf 954865384510095418) (lf 7969849211738563002400) (lf 91277957943849737030778894)) (node (lf 98531217821735768159698950) (lf 8043699249423435006004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114587343) (lf 1144040757646000230) (lf 17114587343) (lf 17114587343))) (node (node (lf 12416393365) (lf 3440941) (lf 1044953867785887832) (lf 12416393365)) (node (lf 93091568025198314593337364) (lf 1144030862041055237) (lf 8191237171017337569328) (lf 93091568025198314593337364)) (node (lf 114912724033677) (lf 139646433361974) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394310) (lf 828740403405979662) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12819030159) (lf 3473749) (lf 6936723447322287325198) (lf 12819030159)) (node (lf 35738222026805) (lf 9371729710346070769708) (lf 35738222026805) (lf 35738222026805)) (node (lf 14698569875) (lf 9371927879724791709760) (lf 14698569875) (lf 14698569875)) (node (lf 1957999) (lf 891795196235792406) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 548875) (lf 62129454063665) (lf 846761398985261082) (lf 548875)) (node (lf 87650737709102135901454371) (lf 3539301) (lf 5903633724897170210836) (lf 87650737709102135901454371)) (node (lf 16980091067) (lf 7600923344060025405484) (lf 16980091067) (lf 16980091067)) (node (lf 121510330671253) (lf 8412670172889455689804) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1812062219) (lf 1007707) (lf 828753597545512998) (lf 1812062219)) (node (lf 3959808043) (lf 981880385338818606) (lf 7674701301061115166742) (lf 3959808043)) (node (lf 869299194305118384) (lf 8412643134799017001006) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9224371956933029609626) (lf 9298194957620464107604) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 10134659219) (lf 3293453) (lf 990895278759051324) (lf 10134659219)) (node (lf 35737416622125) (lf 1035933476472012864) (lf 7674638258362913259556) (lf 35737416622125)) (node (lf 13490512069) (lf 1026919678603984948) (lf 13490512069) (lf 13490512069)) (node (lf 729121) (lf 675616916563476492) (lf 729121) (lf 729121))) (node (node (lf 14698111115) (lf 3522871) (lf 6789122472035066576908) (lf 14698111115)) (node (lf 9002857885867424645268) (lf 1135026961925505114) (lf 8560172056890246201400) (lf 9002857885867424645268)) (node (lf 100949364644900102929465358) (lf 954865383100809274) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108541542600) (lf 1022401787740766228) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 1597603) (lf 2023603) (lf 747685505717813280) (lf 1597603)) (node (lf 125905692565667) (lf 3285391) (lf 6789140490831622602772) (lf 125905692565667)) (node (lf 35738356211759) (lf 8486430109994477797420) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232641372183) (lf 1026932872743518284) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 9887797121270128132100) (lf 2089087) (lf 1130531060959739942) (lf 9887797121270128132100)) (node (lf 33538124849165) (lf 1026919680147488820) (lf 8560117997202043240474) (lf 33538124849165)) (node (lf 46734412161093) (lf 1035923579860729902) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 117655798153302) (lf 14832853205) (lf 14832853205))) (node (node (lf 14295408787) (lf 3227927) (lf 1022431477776384068) (lf 14295408787)) (node (lf 106114751766673) (lf 112159246712908) (lf 7969885242734605287460) (lf 106114751766673)) (node (lf 13893214411) (lf 981890277923356726) (lf 13893214411) (lf 13893214411)) (node (lf 107598678076773038304280612) (lf 855760901658624012) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14832377997) (lf 3244351) (lf 8560117989505461846028) (lf 14832377997)) (node (lf 35737953542169) (lf 1135033558256893957) (lf 8117540273311982485564) (lf 35737953542169)) (node (lf 8781650092016033906830) (lf 1144016568390123578) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056429) (lf 1022424877485293588) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1237127) (lf 7852564533) (lf 1022435873407041568) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 3416479) (lf 8117414150532183326740) (lf 88859811120685952419553286)) (node (lf 17114325179) (lf 1026915280557473836) (lf 17114325179) (lf 17114325179)) (node (lf 1777753) (lf 8412679181188222074958) (lf 1777753) (lf 1777753))) (node (node (lf 11745222795) (lf 1040449) (lf 990888681689284656) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 126452763508790) (lf 6936804522011184791584) (lf 8707655931444491223180)) (node (lf 7822338331541218279556) (lf 9297996781644673400884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 52232909938767) (lf 1035953266674679908) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 5972893719) (lf 3195173) (lf 1044943972181237830) (lf 5972893719)) (node (lf 12550824083) (lf 981901275925528660) (lf 6936804530807277813808) (lf 12550824083)) (node (lf 59928551661581) (lf 1035947767908483126) (lf 59928551661581) (lf 59928551661581)) (node (lf 65427989127239) (lf 1022398488803180558) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10805764239) (lf 3342663) (lf 5903633721598635327502) (lf 10805764239)) (node (lf 94905178124558541550665770) (lf 139646433427463) (lf 8560280156475442823248) (lf 94905178124558541550665770)) (node (lf 6107603027) (lf 7896161332227578953792) (lf 6107603027) (lf 6107603027)) (node (lf 8389501029) (lf 738672808904917014) (lf 8389501029) (lf 8389501029)))) (node (node (node (lf 1646727) (lf 7986798647) (lf 1022421580024102948) (lf 1646727)) (node (lf 7046832169) (lf 954857687928700972) (lf 6789122477532624715798) (lf 7046832169)) (node (lf 4362575921) (lf 1144009971319881774) (lf 4362575921) (lf 4362575921)) (node (lf 119311240331416) (lf 8043744303011894837332) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 10805715087) (lf 3326211) (lf 1022438074040942648) (lf 10805715087)) (node (lf 97318524477583) (lf 102263507779642) (lf 8560172043696106668064) (lf 97318524477583)) (node (lf 7896134315035445444742) (lf 8486430114392524308532) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 778333) (lf 1144052852273938544) (lf 778333) (lf 778333))) (node (node (lf 14564139161) (lf 3440943) (lf 1044956066809143388) (lf 14564139161)) (node (lf 101716973740197) (lf 1035945571099918422) (lf 8117504237917893689392) (lf 101716973740197)) (node (lf 121509793800333) (lf 7527136375461634375738) (lf 121509793800333) (lf 121509793800333)) (node (lf 1908841) (lf 855762001170251790) (lf 1908841) (lf 1908841))) (node (node (lf 855771900466610318) (lf 3424599) (lf 7969786151448175050766) (lf 855771900466610318)) (node (lf 68723570860085) (lf 7600869300864496861228) (lf 68723570860085) (lf 68723570860085)) (node (lf 48933972254741) (lf 9371972915721065496640) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210991) (lf 1022435872735952918) (lf 7584210991) (lf 7584210991))))) (node (node (node (node (lf 1204357) (lf 958563) (lf 882790196004290586) (lf 1204357)) (node (lf 11476983971) (lf 3539303) (lf 7674539170375017906196) (lf 11476983971)) (node (lf 12953559213) (lf 8412580083304722071596) (lf 12953559213) (lf 12953559213)) (node (lf 9003002018649834406036) (lf 9298113888429124780108) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 13624254603) (lf 2056411) (lf 1022421580158320678) (lf 13624254603)) (node (lf 11611234467) (lf 95666572230702) (lf 8117504223624242528278) (lf 11611234467)) (node (lf 869298094524989600) (lf 7896161322331974303790) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6241869909) (lf 1144030862041284692) (lf 6241869909) (lf 6241869909))) (node (node (lf 12013723795) (lf 3244303) (lf 1044938474623098940) (lf 12013723795)) (node (lf 35737416605737) (lf 105562176880704) (lf 7231952429390097743908) (lf 35737416605737)) (node (lf 14027399365) (lf 1035926878395613236) (lf 14027399365) (lf 14027399365)) (node (lf 843875) (lf 720652912837263372) (lf 843875) (lf 843875))) (node (node (lf 12684894363) (lf 3277113) (lf 8117288045344570212364) (lf 12684894363)) (node (lf 31339772698647) (lf 125353251962980) (lf 8191291218610912624696) (lf 31339772698647)) (node (lf 131405666967751) (lf 981886980865081402) (lf 131405666967751) (lf 131405666967751)) (node (lf 128108541313192) (lf 1022407285298987028) (lf 128108541313192) (lf 128108541313192)))) (node (node (node (lf 303109) (lf 1859795) (lf 828750299010629664) (lf 303109)) (node (lf 125906229502117) (lf 3391859) (lf 8560027921910960783380) (lf 125906229502117)) (node (lf 69823216705583) (lf 7896161321232462676012) (lf 69823216705583) (lf 69823216705583)) (node (lf 119311441748119) (lf 1035940072535146572) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 13758472331) (lf 1148555360443678942) (lf 1022420481317765168) (lf 13758472331)) (node (lf 103915728511147) (lf 98965107114036) (lf 8560027928508030550048) (lf 103915728511147)) (node (lf 97926090784102505085681668) (lf 1135002771931463726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139103053717709) (lf 1144031961552978006) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 7822230218758660702340) (lf 3162395) (lf 1022438074846249028) (lf 7822230218758660702340)) (node (lf 864788446912544912) (lf 1144026463994478599) (lf 8117360117232259432486) (lf 864788446912544912)) (node (lf 13893198019) (lf 1135012667535654966) (lf 13893198019) (lf 13893198019)) (node (lf 130307766132901) (lf 891789698677653516) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14832607381) (lf 3359043) (lf 8560145011103226118156) (lf 14832607381)) (node (lf 94300641436780481642561560) (lf 1144040758250029158) (lf 7969930293024530235454) (lf 94300641436780481642561560)) (node (lf 7583965263) (lf 7600977398250670227520) (lf 7583965263) (lf 7583965263)) (node (lf 2056431) (lf 972858890016981012) (lf 2056431) (lf 2056431)))) (node (node (node (lf 204807) (lf 16980549813) (lf 1022439171941974048) (lf 204807)) (node (lf 1035920284480454790) (lf 3539325) (lf 8117450179329202356244) (lf 1035920284480454790)) (node (lf 35738356260913) (lf 94566053969964) (lf 35738356260913) (lf 35738356260913)) (node (lf 8120901719) (lf 981897975981359182) (lf 8120901719) (lf 8120901719))) (node (node (lf 1187857) (lf 1024113) (lf 1044959919931719728) (lf 1187857)) (node (lf 1433647) (lf 8926462006) (lf 8560118000500578123808) (lf 1433647)) (node (lf 8412670172896167501956) (lf 7822284277342989189172) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140202699612375) (lf 1135032458745348196) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 3825475609) (lf 3326245) (lf 990906273875329104) (lf 3825475609)) (node (lf 29140480991253) (lf 1035944469373550597) (lf 8560118009296671146032) (lf 29140480991253)) (node (lf 100344827939107644646129676) (lf 1035953265466703926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108203214782563847118798886) (lf 1022401787338113038) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14966595727) (lf 3490125) (lf 6789122473134578204686) (lf 14966595727)) (node (lf 94905178124557991190806554) (lf 1144052852877934716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14430150867) (lf 9298113881832055013440) (lf 14430150867) (lf 14430150867)) (node (lf 8389500973) (lf 792716004433461270) (lf 8389500973) (lf 8389500973)))) (node (node (node (lf 1646725) (lf 16577781975) (lf 1022425978070679588) (lf 1646725)) (node (lf 12416524455) (lf 94566926450732) (lf 7969714098252183502870) (lf 12416524455)) (node (lf 4362543137) (lf 7527136368864564609070) (lf 4362543137) (lf 4362543137)) (node (lf 51133398278171) (lf 9298122900026426048596) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 11879456909) (lf 3547567) (lf 1044936275599843384) (lf 11879456909)) (node (lf 105015105904807) (lf 1135009369605242938) (lf 7969930276531855818784) (lf 105015105904807)) (node (lf 8486466157489704943750) (lf 8043735278220454035508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6376071201) (lf 137999447515168) (lf 6376071201) (lf 6376071201))) (node (node (lf 1270046982567772170) (lf 3211569) (lf 6493893502061884063756) (lf 1270046982567772170)) (node (lf 99517816152213) (lf 117656670634070) (lf 8191327243009885143088) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 864793390553235514) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642343) (lf 1022425976594284558) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 999903581619536014) (lf 3359067) (lf 8560117990604973473806) (lf 999903581619536014)) (node (lf 68723839311917) (lf 8486313016404165951532) (lf 68723839311917) (lf 68723839311917)) (node (lf 102762974726246480931749908) (lf 105561170247744) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523735119) (lf 1044917583902171158) (lf 8523735119) (lf 8523735119))))) (node (node (node (node (lf 1204359) (lf 811059) (lf 972862188551864346) (lf 1204359)) (node (lf 55528894275619) (lf 3260777) (lf 6789122476433113088020) (lf 55528894275619)) (node (lf 139100905971885) (lf 9298023798844391161900) (lf 139100905971885) (lf 139100905971885)) (node (lf 1761367) (lf 9371909871923351961676) (lf 1761367) (lf 1761367))) (node (node (lf 11476885643) (lf 8389566525) (lf 1022431475763118118) (lf 11476885643)) (node (lf 12550791339) (lf 1144009971790233646) (lf 6493974574551758274586) (lf 12550791339)) (node (lf 13624713411) (lf 963865985822670894) (lf 13624713411) (lf 13624713411)) (node (lf 68725718605909) (lf 981902374027870294) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 46732801122323) (lf 3178773) (lf 1022425979815510078) (lf 46732801122323)) (node (lf 62126769446929) (lf 1144019867394883648) (lf 7231970443788607258660) (lf 62126769446929)) (node (lf 15638077641) (lf 1144013269855240244) (lf 15638077641) (lf 15638077641)) (node (lf 1892579) (lf 747674510601535500) (lf 1892579) (lf 1892579))) (node (node (lf 14832328853) (lf 3440955) (lf 7674593209172499939340) (lf 14832328853)) (node (lf 93696104730989123407855654) (lf 1144039658604183652) (lf 8560280143281303289912) (lf 93696104730989123407855654)) (node (lf 113813078204559) (lf 1026922977138868282) (lf 113813078204559) (lf 113813078204559)) (node (lf 892971) (lf 1022413882368851988) (lf 892971) (lf 892971)))) (node (node (node (lf 1351813) (lf 8389599349) (lf 855771896774901792) (lf 1351813)) (node (lf 8412526040113556504708) (lf 3539315) (lf 8560081965106489327636) (lf 8412526040113556504708)) (node (lf 106115691405487) (lf 9298113870836938735660) (lf 106115691405487) (lf 106115691405487)) (node (lf 135804250415255) (lf 1144026463994773580) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 7527046280383705464964) (lf 9408965512754617893054) (lf 1022424879364341808) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1144013270459334708) (lf 8560036935707285307424) (lf 97318390243469)) (node (lf 117111478853827) (lf 981883680853508148) (lf 117111478853827) (lf 117111478853827)) (node (lf 1135028616763703500) (lf 9298185953719744233562) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 84023517546404981246148614) (lf 3178785) (lf 1044959921273897028) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 113258624057422) (lf 8560136018197622521894) (lf 3691421747)) (node (lf 14698504331) (lf 112157702848566) (lf 14698504331) (lf 14698504331)) (node (lf 130307497435301) (lf 1022435872064864268) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 990895282853200020) (lf 3260741) (lf 8560181039900245147660) (lf 990895282853200020)) (node (lf 105565532881064) (lf 9060679792) (lf 8560181070686570725444) (lf 105565532881064)) (node (lf 101553901283135817486237712) (lf 8412634137495366893632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859755) (lf 999880487781253140) (lf 1859755) (lf 1859755)))) (node (node (node (lf 598033) (lf 2023543) (lf 1022408385884373028) (lf 598033)) (node (lf 2751782949) (lf 783720902222528556) (lf 8560181044298291658772) (lf 2751782949)) (node (lf 4362592313) (lf 1144008871808794668) (lf 4362592313) (lf 4362592313)) (node (lf 8120901657) (lf 1026933972792016974) (lf 8120901657) (lf 8120901657))) (node (node (lf 5435957263) (lf 8121098305) (lf 882806688678707256) (lf 5435957263)) (node (lf 61027123601455) (lf 139646903238710) (lf 8117414157129253093408) (lf 61027123601455)) (node (lf 98530627489893313900199942) (lf 864790092018352180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114587355) (lf 126451891175526) (lf 17114587355) (lf 17114587355))) (node (node (lf 10805780631) (lf 3260711) (lf 990910671921840216) (lf 10805780631)) (node (lf 33538661720085) (lf 116557159006292) (lf 8191201142220318539824) (lf 33538661720085)) (node (lf 114912724082829) (lf 1135033558256894006) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407277777063) (lf 1022407284896333838) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14966546583) (lf 3457359) (lf 7969714093854136991758) (lf 14966546583)) (node (lf 9224227824150619963546) (lf 8043564137036567134252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698602707) (lf 9371909865326282195008) (lf 14698602707) (lf 14698602707)) (node (lf 15906676909) (lf 846759199962005526) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1384601) (lf 8121131097) (lf 990882084619517988) (lf 1384601)) (node (lf 15637749925) (lf 1144008872278605868) (lf 7305658333195195957270) (lf 15637749925)) (node (lf 106115691389105) (lf 8412580084404233699374) (lf 106115691389105) (lf 106115691389105)) (node (lf 104576584825608357357961242) (lf 981901275053113428) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 14027202705) (lf 3227913) (lf 882808887701962812) (lf 14027202705)) (node (lf 7010555477762724118670) (lf 918839886025949248) (lf 8117540257918819696672) (lf 7010555477762724118670)) (node (lf 5973286983) (lf 9298113875234985246772) (lf 5973286983) (lf 5973286983)) (node (lf 6241853521) (lf 138001460781118) (lf 6241853521) (lf 6241853521))) (node (node (lf 1269907) (lf 3375413) (lf 5903624713299868942348) (lf 1269907)) (node (lf 134702591025317) (lf 1026940570734198874) (lf 7231970454783723536440) (lf 134702591025317)) (node (lf 1695823) (lf 7896125300132025040954) (lf 1695823) (lf 1695823)) (node (lf 62129454227529) (lf 990869989991612430) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1297071879269580816) (lf 3539291) (lf 8560145012202737745934) (lf 1297071879269580816)) (node (lf 106115557187757) (lf 1144008871808253996) (lf 106115557187757) (lf 106115557187757)) (node (lf 121510330785989) (lf 1144019866925072448) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040911055) (lf 738675007928172570) (lf 16040911055) (lf 16040911055)))))))
set_option maxRecDepth 524288 in
private def p36862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27fa4f7c89510e61ff445c4973912e515a334c89310aa1aec4524337942633343348d0928b634843f08ce90d320cda3d7d48d11711a1e52289ee8cd3284c66694511a461ecc3d787ab0cd2348446d8ce1088622e441789728cd3284c666866928a2348c3d987af1a36238c670844308060f7c34393f8945717649ec4a13a8b634843f18bf9051a1f6c68887150fc233a468d88910f8a1ec43d787ab1456514469188b728f6217c4398d031a2e33043f48771295e342429387a914522914509946f293a1d541238cf109b2319406985aea95f516c69094511a461ebc3d58a2b116e20b43d886b50d15518607f80849457346ca308a2b0dbe3422515d45b1a421f846748699145552b64da89a49457346ca30945b1a421f8467485270d821f8c5fc828d0fb6344438a8d1b11221f14a5687a9145628cc4fd867d0ba21b9468154ad8f5e1fa43f78d1718ca21cca0588e319c152ae1948304a953263450aca331429518e3d494631341529e2e38a4aa8bf2244214945ea94b1744361867ca94703fc2e594a181060cea4ecca5913b1519e38b9466a93f1ef441b8690a93b13743aa549b898200c2a4cc281078d525e5fc87d919d1525628d8084a8e722642f383e127b60d341a79472a7f3226445488ab10524fe249bca47126d524e4a289019202019a2f3c8990f820a8c15285e6a923250c4caca411329523e13f8796933328044cc46338ba218ca47cc8f912c9523641783da949b28ac3d4453d913220ec1a6834f0a7a1a4a478c8f11499522e44c829f087e0f7aa44c29f0f85521e06985aaa7ff1f949ff54838532102c9ffc0bd05a127de52c89f68cd34ffc44c840f0cd2342435a818b0d1a1a3c41387b1115919a69ff8669290633a419bc527111e103c19b8899281234443e8948519fa23cc25a89f711f227442a885b91a35521642a86bb1151520e9ff9481881e22643f086bd115519a69ff88990d2a103ca40818b1a121a6434b8ce90cd233f2a40c69527fe2264a4083e1105220ec456868d0fc2342434c8ce8a9031a543d987c127ba1a3c67e86971a114fce44c93f2a7ff516c69046698fc24f72332c665010219a29f0c5db0bba00c255dc899089e22fa19bcabb15721b049f087c105460a9419b8d230d8e342444c93fe866f4f843dd948086670cdc03d8332a7ff06442f253e1a7fe4f8469194818d8251f644c844f11794ffea3e8d0327c2348c36088990f72200c67886cf1a12064422793ff07c551f69f08d2310ea1b0444c844f11754f86a3e93e0a8ff14ec29b8030a8fb06443638d088eb31c5c3ac53e18d82226436686cb0d8e33c468493e11a0551ee43a88b6a8f3113445c547784f209cc3a14a278e3e1c8c12a4a2591f228943d4496d8f520b945138a4f12d927f63d48a4b14b2289247ac8f513f951d605e82d2a8e714fc29ec53d006151c629a8531006151be3b88756a8db1c84391803093ab28cc4ea499d8fca50a2479c5cf0d3a19f22c4c717133a268447888f312da284451582e70b121d624b9c40107b516262c487a891ef23dc4b9496f92de51ae5228a12a8d30a3c17243c187821ea2a33c4dd0eb127c650a8a3313e151963d489fb28c728cc51554619196348aa2fc345079d5176147834507ad516e46b8d1aa8b31734318545790aa1ab445245558cfa1554a2ac9f714b22742a29c5190cdd4df6408880b26f951464658d1aa89f27dc52c8a4a92e328cc4b8544d821e04daa25c05104a62004a09544988b60ecaa23c3b500ce265c480ca2f1201511624e84f0871f00fc139821104790e161c28829071d510e028827505da094aa20c921149225020bec5df0d1905ee0be800b02f550fe07081fea87b0d1c1ed543b8a22165c2e25437a86e4bcc27e92f6a87350e49608271259950e6136826f25ad50de27f850925e150d601e8167010950ce3b18515283d50c638f87650f8550be108823aa85b09fc3ca542b8e3a1c8426852eda5da4bbc28192fca5d74bac97a84fb25dd4bae280850725d54bb6285850725d950a644c82990f85509e0b78521284550963ff852f0f85507e028941ea847014413b8084a84309b423383b2a83f095c01784f2a83b014c28a8084a837203440892fca8331214160833aa82f1c7c44a8873107950560d381ad0719253e524894ea8230144a08541384e601441088256a81f0bb4a07541184ae0064042540f80a209d412c49c5948e271240dc88b281a1a041e889f7103623e452588a2a81b222c4cd89a311f223d452589fd0cfe1a0440c879d1145502e40284471171502644987db10a6229aa03c51f0109501622093fca80701e4333540193ae1ea447a8a2c831f201c2d7418d831a063c01845c794b2266a2e0c5c100fa171a9ffc83b0d2517962f28692a7fb226414c83ff07bd4f9e38a884f0fa64f9a9fdc8990806110445393f98f660f6a9fbc34707194fd64fb85cf096a23e44f185f28e831c743a053f387ba0f7c41487b311594fc644b85330d211b5644b85df0daa14e434553ef846e4fb638e84cd0e914fae527899ca7d30d041e753e784461cca9f2c51b0f2d4f8e14c83dea7c314e42ef86928783293c51343bf878201fc1df53df911e173c34f867ca7bb215445653db8d2220ec1f045e78d2217962f285e700614f66356868aa7af1b2429284dd0b191e4603c807f06751e3e3c780830f21) (ReplayFast.packedGroup 6 0x291644c93da94831fcc9eb4a3f87ee52e251ec899299128ee44893e8946b011c72d4a3380a252ea517c281296128b644794a4945305841de4a238fca51d250fc43328b923ce44788f2943b03dca0c43d391220f4a396c7150e59048e01a8122844f00dc1134229806e08a2112c037044912e601c84b8896f00e425b44bb807212ea056c033015902be01980ae815300cc05440ab806602aa058c033016104fe023813e827b011c09e4141808e050209dc0470275030e02280c2818f011406340c5808a0312065c0450195032602280c884970124125424d80920932124c049049104a601a8128897b00e425e422b806e08aa127c049049d049e01a8126824b00d409244e180961382271c04b09c5137e02584de89cf012c27344e5809613923abc7170ead281e5278a06929329644a4449b94b2126a481ca59120523ae51788ea937f28bc4df495f945e257a4a9ca2f12a52436517890c940728bc50f497b945e25ea48cca2f1231272e51789ca91d3290447449c9948228724deca4113792576520895c925f290449749239482248a4daca411391263e4da898e930f26d44c3496b936a25aa4f9ca0313e527a650189e893af280c4eb4a0994662932107ca33041d24165228904930329144c049e5948a27924e1ca45141126ce4d989c2944326cc51149cf9366273a500ca01144126c650089b0935728044d5497d940225f24b0ca0112c12556500895491cf292447349bb949226ea49cca491271239652388e4935b291c4d64959948e2562410ca3f104126de51e8820929728ec4104949946a20823d4ca2d0f51251e51487a8893726dc24d420f9296083a482c949041d240e4a3820e80cf241403348fd9206019a47dc8fd00cd23be47d8066802723bc00948eb91d6004a476c8ed002523a6474801291cf239c009549f896a1f444268557014a0b4c10e8732879f22441e743d791220f5a1e8c89107a10f5644883d49147222c45148b3911a22ca340c88f0d011a1644786848cfb223c33e467f911e19fa341c88f0d051cbe38a872e8e631c5439847338e2a1ccaa42c05329d9520e3f29482a7c722649f1545191325142a3dc89528f5512e139944aa7bb224c9ee547791265212a26c71d28ed511601e944ca87b014ca22417d912e05f2a19c899287950be139942ea85709e4a19540b912a502a129c05104a50956028825484af014412b425b80a2096a279c05309e513de02984f689e3014c27844ef80a613ba27ac05309e922ee44a88ba9173225445c48bd912a22f245bc895116d22fe44a88be84b3014412c423b807e08ea347c8970d1d1a3644b868c87c722641f14693912e1a4a345c8970d151a4644b86909457225c51548a9912622a210dc7230435129e39084a681ab013406a476d8e3e1db20a2c04f028902fe01d80be826f00f409b47438e3a1d0a3a3c71d0e8d1dae38f876a8ed31c7c3b447678e3e1d9a11cc03f0471090601f8240847b00fc11e423f807e08fa268c04109a1133e02084ce89ab010426a44d38082134a26bc04109ad0f6e44c83da87bb22641ee43df91320f7a1f0c89907c11d1638e87448e931c743a448ad912622b2455c8931155229e44988a6914b224c4524d9b9116366a971c03f25c54ea644b949e944f01445134c59808250aa472c8e50025027604e87c297cb31645f28c850622307a5f2c31506362f9262ccdf919660c3c62c44a589e61c84252883c8bc720f408d92ce8bc31efc15282a3107a17842f18030a69f4d3c96d870b25b94d3e388870f27514b3e3df87bd014651b2961d34f259e11d4961534f88ee11e49a74541805a00942a054ef838a06fc04980bea9db164425184f09b37223c4488d9aa9d71f4c11182b0a9d30a6420594e7832a0b42a72c53b01a2028aa71c16f0779538629785aaa5c701b4010823ca3b34b8c8ec858525c9511e38b87f510de091c3ab499b82a6511a47cc8f9133525be4b782e4a9bf211c3e78715111628144bf8a4b0e660dac2f888a292d3260c5198968a7d30a3c9f449df9466277aa6ac22329a953761a08364a9b722441478433079d53661a384070719535e1b28a0b941628cc4c1545f851a0fa4a2f54d5909e1c543e9830f05160fcc39794d3856253465048a4512cd4b9e972870b25cd533e4b889a0a99b0d4c1de54cb84be42b2740ce8100cd532617582f107c5531e0338e8101615316a2a8550a98728cc50548ff948223fc03354c188260e22a46c067291a0892a5fca09148a2942a5ec161010952ee17682549257291c49554b182d652c251bca4f146e20825f5d4b918020fbc5f554b987e20fe4662492194922482a5bcbfd07de302a752c06701523a0648488fc9cb7041409e4e4d8d861b143638e549c531b2c75286c91cb51b2e36586cd1c99385e71486970d32385a714ce290d463a024c5ca45131552d64278a39948a28e44104913948e244a4f8ca1513411d56436863113e21d52484ca49121152ce0b694b181f60212727c0fd01092e064848a4912592dfe023892d02791b4e5c08b7f01091b4636886d31c9d17d64f185f4a95f019c113948d929e23f24c4d3eb131151e6026830892a329044a8546f81e60212a2dc16f0109187644986bb27b9185630a88270c39515e252849d0c2551460c193e388164f8a9ecc34f069a51c2509c895100a51e24d2c9a5136a)) (q (ReplayFast.packedGroup 6 0x23eab43c51f0b955a162908796ad07273c49a45ad823a0d742f78619071633e22d3c5a70b595a063fe88be864723f44be8322acb359644a64911896e26cc488567f8f2e59f603f866cacf7020c04083c4acf303fc2e5567780f219b2b3ac56b0b95572e03f95caace704ec00882488d5714cc35554e190065382b38c823105a185ab37c80508a222f2b36c7ab0f7215e2621cc430cb6195c61b4c43987a1944621566b8d72185aad6c7e52b5959a633a9610accf26cc494566582da19b2756c7711d59598e28088feacc3020c19c565f90ae22b2b2ec55f0ada1f0aadcc2852b7117ee2fd86091079596e0a48105024a5954062565992b2092ab2bc0ed2bfd59564918916aca71cf42695651820a0492b27c1052c59593610a823cac971cec11e564984e6094ab23c73d0f315916031805f00ca08944aa8927121e590e0919641801602a2b1ac06300be00340089634ac7f18f40a2563d88ea0edab1dc2272c732554487563792a2242c0545635815257340925633820e0492b18c05f00ca0b6c044824b015a24244ad562f8b2a190c277562d946a58ae496962992420492b13c6752c29589600580aaac4725544935621872e083412656138112584ab0fc9091229575e09195d7027958761a58030ac37234c70056198112031ab0bc05f00ca0ab42338320ac270314b098914ac2b04340bc813d125e24eab09c9090155584604580a902f224dc483560f84f608f2b06c85d026a582e1c4838d2c1309f411d5607867e0e941b25605829657b40868917125e04f2a4ac0412929580e39e84d6ac03338c60f83ed1af5333e66783e917f530261f983e7181157fe04880beabfb034c22955fb8d4a1a6c73d55f9909a213c4208cfcabef219432b86c30c6157d642e93e10c3157ce3619376abe3043409d55ef81ba036c96355ed811e0312af5c0e901be4752af4c1670719579e8a290a30ea645a2af2c1610789578eaf18d2310a23a6aaf1c843108a3402527c50f149d57861068224abbf0afc11d4beb9f8a0d7c8434be985e203c41984a3f97d628fc1f583f517d1577614c95c32bb720a41f055c1ab8237eaaecc1232baf248449655d590ae10241a388a72ba71ecc1f049d993b21542ac5c33f2b1527664ec89d0aba3233c4708eec9427113414f8a13105e0f8aae7c44308020f741ef882f0f7622e2ad2c7d12b4957364868924ab9701e419c55c98a4e155aae2d5c72b8a39caae3c6570ca23a4aae2c65b1d5d570e3f1840d114d570646d8eeeab7f1f8c45355bd8e161542addc7ff10ee13b43b355b98a421e62adbc223109e1cbaadac715147155660cc849087ff0ffcaac55b390ae229aad0d5a11bf11ebe22184032ae61ebc45355b190c628e2ad7c857082a229aad6c2950f8556ae07080b0ab53088c1b255a78b9e19faad2c4b50e65568e11b838cab13101cac4556f826a55ba478c8f1114556864698df6ab3f173474f45e18bc20f82acec85b0e81563642587d72b19566e0488030ab3321bc4338edeaaff10fcabf55978652124aacac2370709564e43888671d5d56463ea944eab1f08dc3a154a9a9520e7aac6c3f91145562e38b886f147156261a383dcab0f234c4618eecab0b217409a8618ab0714ac2938e04a7df21649f7558185162892abfc29f2aa155f605e87e5052a0ca4168557b907e21247495493a92607faabcc08300fe19baabbc7c105a10f461a283d0aaeb03d42bb47af8f561ecc3d75573904620a445c87bb07b555c642e81350c2d55be42e8388aadb05ac1e2556b80f2172aab4c3470711548e2059522858f0b1c3e15567846e55963ef8748aac701e43375561905e0f72aafc61b2abb05b4aadc5190cd9556614c83daaaaf14cc3598690aaab103c9f95553853250caaa8c3fd2865553e51587b112e5553625084ceaa9721cc3fe88b6aa9310fca8c55478fca02f42bc554590a228e2a45c4012915550e10a8238a8e7062c2009472aa831274277549b826a0d24a4d861aaa7f1f44328884d0b9a1a8ca9ec4b50be615444ea89e6aa7727cc4db5539908217443299514aa6f1ff443985130a421d9aa9ac7fd10e61db43b3953384f21e62a98c27904a554be25b89b300cd54b63ed8853114913263ee84c90e8154ae47a89b6aa171f6ca855515896a5452a94c16f0cd9549e0b7866eaa4b0a143c9552385320f82a90c2850f2d547e47e8961049154761828307053a095aa8dc6310d0e27e2a8cc29f07b5545ea278680a7b71f449ed55158d3a4fa4479544fa89e228aa89c8e71229544609f950f925623baa86c8590e81542e4298740aa131ec44525507883622aa195c32d06560212a82c6990a4e28b2355c6ab2a0717643455501888e53fe40288bca9fb1cb4a7dc5f313d22832a7cc41b281153de3ee8859099a1d02a7ac7e10d622292520c5b3148153ce69988e11ac553c64ef89faa9db1f8445354c9900651eaa63c7e10d6e2292a5dc6bd29731f8445554b18c7219b2a52c7e10d7a2292a4ec5d10d4251d6293867ca8bb09ec12054498b9e5066295867ca7d317cc4f289f8864f23f44be8326a7b712d439653d78f9e228a72dc2830f2d296640188b693bb277434386308b4f1ee42d34a4f893a13ca479c52711e516263fd8588949b00cca634555911e15523aac7170ea9179644b85e4949321b4a4e47af912a1eba523c26d2891) (q (ReplayFast.packedGroup 6 0x3f42e157d7893e1342beaca3714221d6231cc51d0b2a18e427757d38ade180c26757d180961264a9757cf80ca0aacb1a822712a2254c48589250152002c092438186de08f21b8c13706e20e0441e57cd893a293c27787ff0ed15f2e0a89632812f025404b87c2af9314740b1863b0ccd5f1e39e84d0af8b161c06256538a36594abe1c2e1018557de13995f6af83250c0ff57bf8b0a0312bdec2db01855eee03d8083017e00a42675689806a5a22bdcc03502aa1424b4457b789321d4c27057b588fa0b0c19957b38112152405657b190aa22a2affc03b01ea02122b6c56d2bfd5ebe27d849909be12dcbd6c9bb138d5bbe40188be94770f9c2158a3aa99311441294e178dc25322706c4a109a9168e2d18e170d4a1a9c70645a38d36385a2cfc8032dde22f217ac59f0b461f0a175c2eb05ea1f0abd5c6290279157e07c855f012e02fa057c0af2c725782bd4c10706ba048abd3c2ab01595e9603f80810ec61e5abbdc2632ef5591e28d96468e771cec1c757a392c20932bd0c02f0056134c0408136a80701f4a01579f84be0834114564f8292593a04dc09b05d60352a03c0ff280d5e761778255004e0352bcdc5170ac6183c2675799811e030abcbc7e3104a5e5621188a6af273e6c3a98fb2af2318a47fc578faf1e42dc23990daaf1f11a423690b2af1b0264a36560581b65812bc1c7bf2f055e2e05180f1019e0ce2bc4c04f022a5e1e0c0946caebb5d7483390db06be3e8abc2c0db1ef15e0e169976705a13a0e3bb8e82af030d6c0a98122aeff0524bbec10502755dee1c883b2aef31ddc6f457778a3a59e2bbac51d0cdd5dce3b88e36aeb71c7438f8d0d1a221ddc6875757aeae44fc281915ca9975d6ca659086aee30d7caf0576f924a0492bb6c03f00760b4abb5c0e12ed3022c05457678e3a1c8cb07576582d2181c337576381d603747bc4ead8e3a1c7c7578ead1d555d860eb8308ae775cec68b575f86be33e2baed75d1f4e0d647cb575d86b60d7483555e9877e57a41e2575b84d6099482f5759807200dc83957578a16141c897548d841a5232baac57f2df55d4e07080e91e755d4647f88fb1216590e4909642ae9f0df4b7c574d81220352191c80f06455d2eba590d704c242b2ba5c26f04ca4232b89c5132e2545968b291550dee456a8b2c70d0df64592ba4c16f0a2619baba3c93102795d167d986291f155d0e50489a107a95d0603d8079078d5cfe0408083078d3a3633a8ff29c233a1c3b88e8c9c1f385470887731c1d5cf63b88df2ae771dc468d573999ae337425a8cd2ae6f244c0615735ad2224fab7cc71d0e465be2806c5c712fd3e3e806900106ba3e3ab99c59909e15cc63959044ae5f052c09e572d8096011c7f4572b8e1e416ab94c82b106e1c7c390864b0c92165427857278be233e2b92d7251102220c8755725a1f222148b45723ae461c343839160ae4745643819154ae2f5c44b8b57218e3a1c8c13f823ca9fb1f4425a94fcae3f5c748224c598e3a1c8426994c718b15c76388912eae371c448ae57198e3a1c8430184d2ae2f412c385904eae2b280447e57138e3e1c8431c84f286470b6c19157118e1e1c448aa570f921202a2b86c5630a2e1342ae8c8e32ba15c2e1cb8fccaab7556c30d56eb807a5baab84d0871f8a0d7487c57078dce1b9428e96770b915c1628b970381f2159c2e557018e3a1c7c037806d0f255bfe833872b21c159d607c9674adfb457440890d6adf703e42e156f984fa08f2b45c15104ca5a2ab7bc84f0e560d92b7ad039205a0d747c956f3ade640e423a9034ade711dc23c90b2ade345348b286291fe95bbe0f085aeaddb0a141de56eb8222024ca3656e9904a2292b73c51f2dcb03fc2e456e388465b8642988acab1f216cac756df8f561ecc18256dd871e57dcb6dc7df0e8158fe0b1963eadb3058c31e85130cd55b5e24e84d2adab09dc12b544582ba5112afbc2110471531e42a94c6a66b0b8499a434d8ba257da151c34d05460f6aa98c76d2a621d9ab69c74904fe1d02644c5b90b6e3222b54c7dd09861d22abac7e505a54d7e42096a8a64b03f407f8492a36746cc99282ab26bd179607b80ff0aed14f607e9574854b064429e8191054a0f8a29ec83b0a790a963e082a3054a1792b68c4b52d795b3e13e8240ab6718642b78616ab231024ad9549da93a1a84ac84a498e2e2922b66c80b0b195b2e40186e7157514fe96392e508b64b4229ec6930a7e14f235bc6b727b9509638f9424ac3b0a5c14d961ca7db21649f64a07940e1cbab64c0e3064202a44848976ad8f0c6c15854dd87625372b62c8770ecd5b0e5128964ad8328244a556bfa98627eab5ec72d0aa25aee4eb8a0cad7309fc12056b7867e2522b5ac51b09a15ace4ef858cad6313743aa56af851a0f3a9f7c7e527dd5ab611b87df05995aae2eb866cad531df43964a07940e290ab53c34b025a0e22b52c2d505a208b414d8030ad4717643579570ab1f1f7cac74c39ad4630e434d8c3ead471a5c3528c4aad430d741124117828a046408b883cad3f14bc40395acad3b137c48ec9cf123915f63d587b90aed15d62be87b10ae95a6e1a682a307c15a66091969787662664493566789f612640929667096d5a563a9824aad2700140555691925604eab47c03301ca23bab46c7350aca1342b45c0e10066011c0829689ac52) (ReplayFast.packedGroup 6 0x633e3d587b90ae5633614083c4b19721343e3877d0b9e12d4293872d2d7e1a0ac62c1c501ee53ba24fc49f099d62e6c6298b918b56306c608d23074a35aac64c169026d13ae02984eb006161061f99840b18f1ee434958c586360c3c65a50f1a1e243b44a458c38eee3b4a9c6c07d294149269cd92490bde4e32c60c3b1075a330ac5fc5cf0d0562f628a96d2b17703fc19d58b9862a2f9ab69d6d30f2e1d02beac88f0b9e28da4f9c3c5071518d6438871709ba5f544db839b13e618d2a43c807290d62de14f844b07c526361478345048e0e7c1728971131962d6116821ab1630d1ca91496f848e25bcc58574391225d0ac59c2850f3153761f382232d5e4034a6e560f87ce1f1cb0788f92d5d5b1e1f9830f051653aab07c223051a5b1aabac7e52aea583c16855178a4e1a84a8b47f98fde1fe474b56c3915622a43d5882311710ace188828b2d860acaa54c86f048e52a4c58c771288d5abe1a083ed2d5d1cbe42789a1133e530c4c0872f11060d92c57c3a3091d3a0e3be8e82afab1c5cbea57db82965f6a2f0c8990bc112be0a884ae8cc3055433057d189f65f42057c25f015d0dc60b38370b15b1444333569982a65a62252c053094915562938554ad531074b54587981b261e2bdec08f2f79167e373859ead0b0a14b42567f8a4259fac55c5170b8554564269514b1431ff4c5058a982c20f0ac45c4ff311561f60a9987c9313013c4c457a982a65ea2c14c0df30515e9e07197a6af7f037cbdf57c581be5f12bdbc5072f6d5f3628797ccaf57053cbd557b381be5ecabb8c25f2ee15e76078979cb14f0544092561381b2584ab4ac2652d295a8613496a0b14b235cac3449b8e32126a482c71b1209083e38d820e92071c6c48156e38fba5b8ac4bc873312d62460b19890b10309fcc40586d8a3e61b2b46c51f2d191d7628a875cb0ab1084c2a564b84fe592a2b6c0ed0ad957d609895f4870309f41c0564784fe591ac09c28530295f1e28d97c6afa709e4c0957838a325f4aaf0c25f2bc14d7e3e3935eae6f1eb4bc14a498fe62922b17c5112c5d577620695dcac330364b0c55df84f6577aaf7c0df2bdd57ae07595eaaafb105cabe4a35829228d2519c2751465287e4488a1e943b0a0450e497581ba0c94b9b8974813703c404d56d78a1e5b5aba6c0ed2e995c6628c9718ad0321ccb40556790b6559a35bc7e10d6d55062879540a90b1444a42544b8422512aa1ec50f287950be01f942eb147201c0698308b14321cca9858638696618a9ecd47127b2061c1f054dd908a5372b71c6bd2dc5627e21188aa8403080c1008084ad53216c11b8a232d520a6c14b803106966276096838cb137108ca0458998d6a5b82359c5330d661a3a4d2c9a507a9625e3729680b12b35946d684331965516e140945ab12709ec11c58618a3e6182c48c63f02891d1e42c8746b11f1474335588d8c02184441e588b8c46160c26f5889810601f415f95df004e02fac43c02b02896216023814f11fd567611c959d04750bf6132872b041a089a04ec0f101aa026c04e42a185420bf404e5883900e16a2b01c51b2c05620639e823cb0ff056c47f4009807226f447f8009096d59163dd87c10b5d58d6b1a9644b0fb0d74094587b83ca22e2c3cc54d2c2561de23c81feaa6b54d43c758758f561eec16657cf80c6017cbe7587380461342c38c97b128961be0b680fd292961b62b2873509ad61ae0b4866eb0d303cc06a583b81f260eaa03c283280d0286050809f0f85619e2b186033005619607e85ca8ebb1d742cb84f0b0c70d24018586185061e62c2fc02f047559261089648af371274bcd585d8b36616e07985c29c9f1f5429386a10aa126260af8e4e87430d141d08989079d616640284511171615e1a4834b28fd615635e965ea853548ca1498538312061ca3658518a4a1542c27c7210e3e20dc4158647309b14442785677883651da183c07d2ced0bfe18387bb05fd612e45488ab10ae0cdab70c7db2dc16126390871d09a5611e2ef86d70d15611626e87710ea9610e34881cd0d156106111930cb07f13743b98754b07b1b7c45d562b820a58aab28c1492ca139c63958e70b077159c05f58398a9660d60449834b06f1e3c9f6c7dd27d960d606c80aab06704bc33757f78b065fdac18c20d049160be30f866cb05b007c00b81690a3a0212c15c513010960a604797beb04f14442cc84eeb04b273c03358238bd219bac10c1630cdd0b560b6866e85970b2c3d982d4895f022402f8909124202ac2578124abeb009400f8017005657d2c0fc61f0cc9607609f981bad06138ac0cc16d2bfd605e290866eb02b05bc1e157ad89c65eb425d58138ec6095ac08c51b09a5603e28a84f2b01b05bcc05c5210cd96026ac38eeaae6b08e4b6d823cac5305bc290866a93eb5cd40ff46618cc258a44fa580782466016a2081feb007127428784ceb00305b4a2957ff8ace170abfec5190ccd5fee072854901555fe604580aa8dc321d437096eeafef13f426f57f5850a0212bf9c5d90d215df64cc8932ac570524b15977cafe309dc1de57ef82da5f82bf6c08901b20312b2dc0d92cb55fae28984eeafd309fca0e57e7821e0512bf2c5d90d195f8e40188bcafc3147433656638096598abefc015003a02121bfc37f06de20f2b21c9092c855f762a680aaafb7011ca4957d98a3a)))) (q (q (ReplayFast.packedGroup 6 0x3354c2a99cb19b2234c46e8867068a22443598449040a27bc66ec6530b9a210c7628ee10d86639cc6a89f913da6414ad386331cce05c409c86e703e5336646988e111ba61546fc4cd5b3a2335447088d319b1335646999d7339e385c4218867068a224435e952d338e611c4708cd519b63374ce959d7918e3494ce399d591c23392ce8d85511ba234cce88eb0b3a727e4c8e59d191a6238446e98551bf266dcce559cf91ba238446999b71bf167364638eeeb397615446999c9918e342e46e8eee9a0b3414ce386b31a1534163598cda99b3341466c99c7883652eace2c3ed18c1670e70098551b8d670613d8496b37f11244f759bd93e2287ac91c7db324566ee03a803f007a01cc1e28384b08f1ac4c235851896a6142ab1c07d2ac550062929400b0a316ccc2856c38f6222b2683cec508365b0cb7088a91156109c42b87e31a0d66e62249896b24f21d44488ec508365024a5d8e1728163aec7128e5719421c543e884b50b6614941479926b36f21d42249938a9b70d14a6d59b59bde63d46e355d7820a575aa39c28f079d341e75d8c4728e6341acd9c7b127b966c635a9954ab2b04d4aca59af893a1342b6dc8592db566b64919650aec30764bb04c3f98521a8c61f4c258d361a9c6125871b0e207facd5c205030a06facd4c211310151ce42083450756088cb5783ed28e6267a701c5b70b72380acd3c5190c356696254861ab33f201cccf59a399c6107460f59a1888a0c02b2cc20d2cb208a2ccfc0d3060556d6a968deaaa13108466f4cdd99b633742e795b48d1b1a3434788272a11667643b88010ed1666e03d8079078564ee24b9443092163d638a84b531e914d605b85350af15b1640096c4b1b31b6c29c98d93275529e1e794a7114551ce4c0836489d713ac3b64abb8d6a51ca1efc3df0f762aeacccc7ab333152ae40294aab33359b42bd85170b91665e1409434b32b1ecc453599380f20cd2cc8c04f009a07bacc6c41b3319663e20d88a6ad5b0ca4b56589988366262cc6c6b52d85662e123899f13160e7acc4c3c30929033603d80cd2a3918d63f98634b30f147cb3c544790ce091ca238883073d66160c286d8b30705840a259818a3e170acbfc8d12b0d5ab614a96acb2fb103c0c183deb1cb1494c724757848e1d5a152c6df054965ee40195918dce22f2a19c40928661eccac859798fa61ea2cbbc7c7062256dccbad4d129d565ce11195b71417282c1b5597186820a3411183d5201a0daa2fac8430b9a194c4a485f4b28f103cca3596f8fc622aa397c7d30e5d597e210965eb2db1ad4a96548781a6201ca4387c106091cbe1a083ed2d5e088c397596b90ae22a2cb4c5c71409659e35a996590ae1084454596390ae108445359038a56640acb0c7bb05a1657eba681f4894f130c25358f38e2e63caac0c5272b010f7620083dcb08f14ccc23595d8f8e2822bcec2752f39656e05081bab2b309d419a59578fea2632caac18502f964d6c9a818532a9107e42b87e3083e229acaac7b93295654e43a883c8db314e436e868e82fb1b640be5951808200f492449fd8e2e1fcc4fe594f86e620f2ca6c8291151651e35a88a9104e20a4ca3594b8bbe1b5c3495949b08e1ee4c9a594783161ad41f087c10d21651601f803d071913b627688770ffe54c24b6c7170fea091c4b6481f91224fac40f594383ee07cc04c80d4815b022406c80acb2835d340f8593f8e2e14acc795489912a2014a44593d90ea1b5c45d566180fa5982c9dc6db14b164e637288bab0ab1f84c2a5937904a229a2f3c18b0bcd64d636b947ab1b71b7c227819131b5207e40f8a36957721d43728aba8d671b7c0c286b2b267145c26b55d9820a0524aec59318dce5bbac97c42929b963b6c0b852131d964b62269518ad6f219cb5b591d8d2e6472c95c7fd0ecd64a628c84d6b24f1feca00d40130a12dfe473814916fd646643a88053231649642987db0e9164663729918b247010401f874887bb060c1ee5589889e5622c90c8750c8d63c642184b529f663c2c8fc44f28a164763629448b2372014c8cc451117d54562e79514aa4f5cfca9359178d8a4e5ac8ac4dd0c6156c638b95b0ab13060cac44e2b8d521a7c71559138f7a20f240fc7a5103e0f3ac88c5390d1d18963128a38b21f1cac25c58bf8d3e62fac86c50b11fd642e4138690b213112c1ef5907817a0ccac82c6cf2891640e3fd8a0892bf257c4a2590180a2014c3b658ff8f820b3a124c24931fb257c49856a9ad5238ea3abc7e90eee218c3ab55d9abb204eac7dc035007217dac73c71731cd63e64b088ec930b27a44c258f7ad765722c7ac5f313d226dac79c7f31449572634e95c887a71e9c1e958d590866352c78c4b526bd63be233847325c163b603f8798934b26949c558e790da28e2c6ac71710c65f5214bc349052d554e3fe88730ed14e2e34e98d4a4934e2caa99248b16b1a7429398e6852f0a5cc5a4251853a094410d58eb807e00ec16555a390b6568ac68c69d31a163a607b80beb1cf5194c6a58e58fb22822c71c28106614e2e92485ed0be24e2aaa9d2430bd6491a202c4052aa5638677598df9dae1dcc77058dd8efa3b92c6dc3e30f761f0445f98d9905a1a4ac6bc5610ae21f0ac68c84d096a6344c6ac5cf31a9527ea6189d5293d63562938682b1971a74c6558d392922812c68d6bf0e65) (ReplayFast.packedGroup 6 0x359c2fa8daeb3af234c42d42b1856a038c1585491a9220ecaceac8c710b5560e2229582b39f068c2b9535b85564d6aa00c4b52801640e1479902b22b12d43e886a3322964c62e69930b36b173c25a869d0bed64c632885f2b22b16cca0047f18a4e1a742e787d1096a223438a99ab11e654544fd89f92986275450489e527b6155c2a887f10bee09ac28580e502aa66d2c7bc4b531ee569242dc85b1186216c42b88cb1dd553163e38697096a149c47985b929890f461f583d098bb6294778485b90b6215c62e88d71d33236c6fb4c5d9bfa238c775485b90b61c5442b885d104664547788e991dd61124c9887c71cd61fb42db8c5d307a3b2262ec88f0a56647436289fb13be28242c78289018255446d8828f051a32dca558c5cb22b2174ce798a533aa217441184493262675c2e788d71cca1b14c8e89f90d0e66dc4f78eaf1dbe571c4369914b3b30544c0359d791ae3b0aceac8d71d25674e25a93db1016393ace7d8a510461124c1e4ed78dce296242dced710b6673c46b8ed4b3a3145413f8798aae7110c1fe9572b39f234c76b59cb8c76199276bc85b10ae3b6c46e8ed69d0b24044cb83b29d073a1474987731d1538467418e10b3931ddc3b88edab38716cc292953eab7b23cc4fd89d50a4e12d43e895bd2a2966d6b8a878cb35723ccb5f95a4b317144c27945398a721b6c34557f58c2606ac30c5507ab9a59426d4c51f2fe9369e35a9506945736a446e8da68dbb14e436e8a2ab29b180c2be593f8dca51eaa46c25f291959ce497895d2ce564e604480c2b26b0de4c97c2bd2bed64ae28c8041009a03c4a2d5927881e51dac8bc0f7067553d64708a44a7e34fc441394f488131024cb555c3848e37d26f3c8552b8529165168d7d0306234c7008a2d1afa219c52286950d761af46ec88430cb62c7c59085e71bce173c447840f2baa5024672833f336929165168d7d11a638042078a45329a0f82522c8d31c0228b46be840f0f6622aa2f3ca450d6a179ac87c8eb127a05dac84c29f03066422c82c7e50532102c51180bd099a08bc9ec857aaad3101c09a885d2ad163562e886cf2831627e254811d0c356256740976a945b231c470989519ca2114516961ab12b17d446388e11bb25874b0d5851a88204a2b0ec42128ed08de20e81352ace08dcad184c52c39611e0829688af7b149c50456f79842088c67256c38d765b82b56c3ef07d63392b2cc25f2cb156de447993e854b113c15255b18a0e643aad4c0dd2f79569e20896acab4b2134ad2559f90ea64e21eec44107b94f6e42693daa9371f4cadb4381842a0e02522c6b5081e062c1f088292d8629122d6c3a30b5928e6414949a945b17d446383452b4e1aeca9594772a5a0f942108a2d14726754acf877d29ae237c61055a79bb2237c74b42378fbe107409a9567046e0b4cad184c5016a618aacfc8c71bf6347cc978c5aab2f01ec3cc5583840a1232a6bc7d32b6e088ca6b552b8d76108c9eec7e327b953e63b98ed8a8c7650c07881f694871f44c2849f18dbe290a3abd4db13e21d5a766c3453316536a751c873281534163d5947a99bb0a3ca3194da94871124a5d4a2d9bde237c76c45f591a617d24f4c4172b2d17d64f485f5145a290c46e99b7089227bc6824a438bea290a4f4d9c90beb28b42fa8cdd13d21124cc649e9945a337420d94090cb623742fa89e91086219c1a288911c4a3aec35198f5324e567a66ec8e111ba337435a8de099bb238432d88dd0bea27a44218867068a2244a968de1326a37ac6e08ddb0d461734c7a45f591ba341c20d940913d2231c43383451122106c7638e3f1db21ad4cd599b10d461c5408e85f51d6528e61d683ab19c928b633889e910ce0d144488a2d1d46237434b8a39089266dc66e4a398b9e210c20d9409089227bca5d86c10dce560c33e89f9147256c438a8ecca97722ec45e8823288f1eac4534ea3945a27a442188c710ce0d1444888dd0cb63bbca7c85cf1c7e3b6434e98f4945b173c4f488430bd2219c1a288911a0e237432d88e10d2e3704c7a8df90a4e37aca048421077e337c1d58ea30cca376c874952b14593a8e6e08e170dca17046e485b3322d341e46388dd11c237ea66ac7e3313d290e46e88e11bf127a64698d070d6633541d5884310ce0d1444889e9288e1124cdb99c713de3a8c76085cd0ca61c5c51b8a4311121ddc762544793d2341c35988dd11c237824f4cd070d6633541d58867068a224446e88e10d2e27a422499b7338e337610289ef19ba3ac24f4c6970cb627a2878c873325527a66fc86bd297654b41f289e91bd5341e4698d069a3b23847004d079a3a341c46388e11bce3804a7a8185104e555a683ccd50756210c4638867068a173c47086971a0e3476ce399c893d3173c42187152faa26dc4a48a4313d225fc44496f70be5341e1a983bf1c021af4a5d952d21e20f942118def12fe56a461047a593f227fc51c94ad0f4a0f52682c84310ce0d1444883c91dc23b1475887170dbe1734410894b2cde263c50a9895288e32ca66cc7e12b5d33564698cd919aa341c68e84550d2e341268ecd070d66336466a869711c2336a683d9d719b3335466c88d30d2a231c46e86971a3a1acc6834d1db0aa3bba66cc8d330aa33542a188c70d2e2384ce186b31bc9335646988dd19aa3364ce38d1c99b3238446e8cdf19ab)) (q (ReplayFast.packedGroup 6 0xa8cc04429f85463bb414f82411d861ad475782e71d261734ae382a31dda21a4448952d1daa659468d83412ba237dc1cf83d1b38e38ea1cfc84d0d4663d2173c2a305ce3bacae896771bed0b9ec5282a384823b0c36f966f2a96358c6588edf2b320a8c2248df705ce4fbc51d945f07d62052173c433048e1fd41a289a1133e25c44c5946908ea0e7a151c2411d86358c36f954b1dbe59bc6588247327a60f445e8eaf105a1ee440186931cca05c4cde9466853f230c775424187a20f4c173841b05ce090435e8e3b0d763a4c34a83d11dda1b1c40d424185ce54b476a844d07a20b9c120841b07a50906173829f1b56659468d822307da1c94153840910aa3a4c34b9323047e0904017802b010601fc26981370cde4e8c92785ef275d0a7e1e88eed0d8e0b9c5de8bb9081e5b8476a829f19620a2c1518d1b109e102442a8e930fe21d62204c8a905cd0a8e20482e6853f0b9c207996b05ce0a7c20796e11daa0a9c1e88d1b04460a8c21f83d3aba237da151c2e7081e5b841e88eed08620a8c1ed823f10524ca4a7686991c750f461e8867f1d260b9c34086bd1c761a5c1e98dab081e206ea0495bd1da91a0633f82e707a636ac3ac8e9305ce0f4c6d5840f2dc23b5434b83d12b7919fe17383d3324e36aa1e9c2e707a654ac62b96771bee0fa435d961d2a5a346c76a884f0446358ca2f900d2c0d10e651d88f92d8d0f4e6b18e930d2e0f4417383d30d7a615468d885108721b94ce38d1b1bee0efc1d2939c88730d1474985cf0d2e223c75795930cca571c8af93d3136e23d421c43d39d261a5c1e882e71c7623cc4fd89ff13aa52b433f8eaf2b8e54541e9467f9c763a4c70b8e6514860f4e76a87db10a6663c6fb945f3136315a1e8c6c50d860f42173c2e70d8e1b14361889e87a3399470b8eae85cf3bac1738d1b07a6315c20298a507a2647c6d543d18682212c34d888f089266dc4f78eaf1dbe1744c7389f907a1101674c8eea87a70b9c68d8eeb1d321a6cac68a4b13ee62941e8c449336e10e475788bd31aa200c73242e79dd60b9c6d5958931490b9e1e88c571dd60f4c1738eed086a358a173ceeb07a2315c1e9842707e20a343eb869b05ce292c4fb84392d023b7cadb97e31cc90f4e1f8828d0fae1a6cc5282e71496171c1e783451ac50f4677598a507a205c4c588dab083a101433f8df708920f4c6588449040a567c249849113de3abc6b1830b07463b7c43899568cff236c77544398dca1b9c75798d51cc910161e88171316236ac340843887a33bac1e88427080a36ac33f86818852358a33fc3d1087337dc21384051b56358c213843319620f4e10289e887a30f446d5840511b662942218df687a310e434d83d11bee0faca0683d310350f4634d867f1c76149c34089ff295a0f4474995bd1daa358cad38a1f19610f4634d867f1c76149c34089ff295a107442b81351ac60d1450f83d71962629414488050652502c1e88301105e21cca09838c8cff1a6cabe8cb110ba19fc34085d10a56230c44fceaf1cca385c776489d8d72071242ec9ff295a287c6b148159a36315c20f8eea8eb3520471d4631845a2172173c2e7114510e65df8bbb0f9e1f5421c42e58fea0b922c4c281066910363f1840d0532576c456444d99aa315a21cd6a91da90f466b18427089a111c6d583d11bed0b9e44f88150b12399417387fb0fe632c476f887330b10b9e1738ec3102a227c2c48e650a56227421c881911161d64658991908a259bc75789ef0d82635476f89fb13f213744ef86870c621c2c2c64759902e640c4d094db1ac5162676b86e71006358c439966f117a3b7c658842708921fd41478ecd1bee11d417242e7913e10e440b881511162efc5dd9587054a1b7c9f78d631b56552cb3789a11dbe32c44b88a150fea091c219828f0eb20b9c2c48a0909b203047328523100616ba9f7cbbf17760a9436f8d631b5659bca6d8cb08873212c68d88471daa55ec3eb87d518ae4fbc71d4431886232c421c8d6288635b346fb84311ac562be219834528d2536c1cf830b07ca62bacf7c18533dd644e28884f2a94f0d0442594a6a8cf21b4a334897912e644c349584b87ca0fb4c254689905a1a2445b468d8d6a1a32cf7c6b51b4e106c3d8990b115155162e79544b3db14ec06885aeb2bb1c54cae59eb90aa2292cbcc0b70af51566224997a8aa715643ce85528f2b1c7c38e8794a99f1c54448828d32f10b9621994db048e533c17259e9850a0f0acf3c27f0475679642b838d071209f4ab659e3898a186acb7c22320dd519e3f99466ab9f060cae756cd8306522aa28c44128a151ae049803094931064cb749478fe6137438b8947078251ac4ed96cd149160fe42b803f007a0e2a522ca451a7127ce42b8075007e00f403989f290bb08c4a17876d33a21da242dc7f3307d215e42d885710ba238446988dd1bf1217642d845511a62172cefc6e52a95645638a9914aae71df43b98df09a3b677c699485d91ba217468e885b10ae675cab98df8b3c335cc2fa8d2cb3bf17d46bb59d79aca17d46d659d59af617d469b548d80925232259c4b30f061cb242ec85b11a62172c63d8c7117d217642d885710ba237474a4d1d90ba675442b8d1d33ae3a72ceec413092d347642d88d310b6675442b88291ada17d46da83dd33aa215c68e885ab277094c1dc993ab3b7) (q (ReplayFast.packedGroup 6 0x96c6378bb52122425c1ec81cb212a11a48184bb585ae1c7c5db8247176a614a396c3ff05ae1c7c3968bb7048e2ed4c29871f05ae321c63787bf10720f8c6d990b3072e3f640e896f29b6720e43df83e30e3e091c63782db061e3154c588d19074a3da40ea96f28e5b1c7c39182d704b64234396871f0e460b5c12d8c6f08ea4242396d8c307ff1c7c39182d704b631bc3df88390e5a0ffc6d98401212a125c1f0908d0f5a53a40ca961b055a3c826d9c72d048e100438f8bb505ae2edcad343ff8e5a0b5c38f8db3176e091c5da83ff08fa569a6d9c71f0e46096c6379091212e4fbc23e8bd1179a569a396c72d0e3e1c8c16b825b18de3b348488ee71b664fbe4418885215a60ac8514ee785ae1c7c391825b18de3b348488afd1b66220c1d590ad27de334252bcfe1072e42521ffc71f0e3a3b4c3df88390e4655441ff8d1918aa08fccb7472d9bee0b5c63787ad0e3e2094b958247197217d4c52872d28e611f44538a571dce3ba2a39d0dd22522214bf4852122493b9e637871f07de3b9a52bd0db22322214bf4852122191cb663796fd0e3e5cac16b8cb90bea629438e82471da637dc1a283e528e626844cf94ad2986260452b872d18aa60f42098d188e5b0f9438f871d1da6210441b88252f2e10447748d190f9e228c1d583670e5a1a54c4f572b9bee1c7c39182d704b61c743c790acadfb081424b4ee79a3204d49944ecd9456091c63a4c6faf2637dc773972b2daa3b34c5c847b090e1214c4a90ad21ae416c89482d918de32d41cd96fd1ff25f2437e9172ae575b5476698b908f61214c4a972b1bee42b486b912905b2637e65a88d719755cae76687ad2b5e531c7668487312a3b9c0b78df733360f0c82d80830b965c6a773cecd312a37dcbc984872e5532e67738d6b048e32e2c5cc7b50f7e121423d8300af2720943d688a713155caeb9591689ccb5e4c7e24dfbb17239946fd54f9b1c64502771d8df209137de6fb871d0e3e0904a7c8ee2b1cf140427f9168ae1b1c74390970cb1c745743a9909eb1bf40c43a9905ab1b7141c2869132adab1c7c39196d4b16f44b43959076ab83614cc5b4ecd8f5a0efccb188f8976f2b845db8247154125c6ae089711d99631ea1d905ab18729146ff4c87ab86321ab54c7bf10721eb41f0819b2d51403680690ccab4f1efc41c95a6b14b3a441238d48ab87570c69c589b8a3e5492c4ac71f0e3a1e3ac1ed49b32d25abac15c5212fd160264708edc94930a1452457e985061e5268dc71d0e46346abc7d0791e3a1524839578d9e6a152c8975731a06a0aa481e56cd83625c5aa5bd4b707f20fc466854298f6a1ef441c87ad19a22afca148bfcad8f3cb4880854922112a7e54f8aa130a55ab678c9035055640b2b54c2d32c372a0c53f9852abb709e412a55d199ca2c7c3da87bd10721eb4b5683f91afa50a461055c78a421e52adbc275144d569ec2983e0ab3301f403d8794ab2741ac85b82ab1e59561e868908105563d0aabec26904da418aabdc4a90c313eae83790dd06ba3eaaa89c56709a1536e8a487072281530638f87210c7a13caa37d05f0e56426aa34c60b1d2550eeb98902ca81b069c0c992cea7df20e4c1f87bf0e3a1eb4391882508260e1cb5399e728da02d4168539d8f5a64da994c839104a5302927c7bd0f5a65e274cc7230e423a628cfc34107de0d92806cf9f0bde42fa776c7ad104a06b40d788ac9dd701dc037882b106e20e44188825035606642f14edf8446308276ac1af0ae53b3646b8e009d8709e45134eaf905620dc41c8831104a07440e585e29bef1c7c6fb4e99831a4ea2749c519309137d638e871f1bde1dc46fa4e65990e0c446104e3b833a04bc0d992ce9bef37dc3be87711dcd37de38e871f31863b7214fc8dd053d36aebc7903d2072119c81a4d638e3a1c8c15e8d1b84f608ea685d0810e5644da658c7bd106e1c743d68721104a145c28c85790c2e135263ed0451e6a406407081513129317600598a698af5a9c05a946c977f5c6c82d4bbd822a5e325ddcf8722520b848564bb9aac62c1628e85c896070a2ccbb4a498a3e1e5250fca1f0e221c3c9e44a439486090446b99c91dc9290e46988dd31bd28ee47088e30481287e97f870b25f128566918d130ee63462504ce971d361df474449e981c226de0a881fe93173174cbf8d0a91f323e4467897191c2236c77848f991f237f44618dfe91f3231cb0d48d581f6638a44fc51d28dd21fe63e8311182921f6187831b152921a64708c5e8bbf21d42ef868090bb200c29785ae9037235c578481595ea237457847f18ffa21ccc8047558a2614742d246358eaa21fc31a47558fe613743aa887d0c691d666bb8d7b11a235e236ac03f2fd11a4e8cf91ad04ee094a340c04f00a6193233fcb41167e00c22c8d5130189113646382408863235412041918322636c417883b318d10265818b05010910160b4810f0c7605121e8c511287617142c887c2873f0e5c12642a580a660aa14fc8cb11c637fa120c29f1b5609047618bbf1776179c77582a531490b9e14f8dab04823b0c173818b27c50b9e14f8dab04823b0c5df8bbb0bce0a7c6d58eeb080a110cc52429f854657446fb839f07a20b9c749839f04823b0c35a82a32ba237dc1cf829f1dda22441208ec30daa54b45248e651daa315c3fb828d32290f4e3518a42873f) (ReplayFast.packedGroup 6 0x295c7b98d59075222c40f4913a9ab320ac550c7b51171118e84d89771ab242fc1308aa1225e03ac231881106492a8684d8d59217e1ed4213882b0e3a1c7c45c83a9116244ec550989b227d2a864ad89150e4258bc0f4912d1ee65a5406e800d15413566213882b0f6a356445c83a89ab3109c84d895b0f7e20e438f8721116244ec6b6848b090a41141ed8d252e3a2924b178d59227d35b614095e49ab344b43a9824f086a28aa692c26104ca42fc89f8a491a4934e630f871f0e42189c3179133331644b2694c04904ca23ea692d71d1a334114668c16b1977122cc664c0b98160e5c1c88fe503a2446a605cc0b197644fc38e871f1aba330e2148d5899775fa428f8521225e1c2c8994cb98362229a655c04920e65d64106951e990f302c1db4c7589f2636c2808c6fa98244b2633c839104a358c1c497669817302cbf48521110a44ca62bc1ad220131563de87ad1daa595a605c883227d2f9e0a88122976f346c15380a8973f1c7c391825704b6504cb6a886904ba0b5c83990e1217e0aac2398320964322fc58fc8b10751295e38f872305ae0b8452b4aa18e3e1c8c06197c305ae295e12d909a8eeb055c073987106411cbe60b87710eea0c9a247c0db01ce3d92232c03d2819117e46388cf1bd910a63b9877104810fde3da87bf07b3013402883088753262c1fb83a9091e0f6422f842931850fde41287ad331d0f66bcb83a9084e31bc41c871d0e4650cc11f846507b2295c1fb844a88cb20943d688a70806630a22fc8250f5a229cbcb848f075231bc38e87231b4a302c232845f1afa105411f8cd1044637dc3974465af2e123c1d4842718de1ed43df87ad154256bc6be842f08ca118c63a9039216621a41849091039e2bf61cd8fdc9543302c38e8da518de1c8c11f8db319a10f6624783a9085e0f6252bc7bf10720ea421383e3091e31bc52b8ecd2c35295e38e8b9f08951cbe83390870722285482f448f8e3a356c52b979717fe1f4c3978aa1091e0c2c3d68825114e56bc1f2840315fa330c694949b051a534a550cb1f154235b258fc48f1a721c746ad8c6f0f5a2094bcb8bff1a36229c58f9067044610846614b1f88be0ea2397c71f1ac21c746ad87731ad5123e1d4842718de2c7c69c848f1ad6234c20d8d6c87530ea43978d39163f23846b54aa191b634e2397c3a90f5a209455083a90e5e35aa57ec71d15fa356a397c72f11a635b2397c71d0752356cbcb841508062ffc661872f1a512bf6bcb841517fe088c6614aa1914e295e6b68d6b11a2359a434c71f0e4609d412b444b90d201442254407880e40e2225c7b50f7e112ca3c8869907257021fbd83f15790ea61d4898a87d700f439187210132044401843d997ce1c746558c6f0e4608fc7668c6687530ea42108a5715420f6438e979718de1c8c11f906710d20fda1ecc71d2f2e31bc391823f14ae419c1ec83eb15fa2a841fb90dd1d9a112c6d28a2d1db92bf6655822317cd2a8620d83a887d72a8422a83ea954353d46914a57b1820ea420d98c2942b1c7c391827904ad0fae1d4841b19c90ea61ec83eb075243f21fbcce51dbe37ba1d4cc6f21b60fdc41c8825142a3f8452b83a9307e0e2408781d103ce51b481e8f6d010e055c54fc0db088b0ffc06143a9875228547f08a5718ce11146724a5798de436c0e88477207928561d48c6f21b620e438e871f0e4620941cb909504ae504c13c8387142a44621d4cc6f21b60fdc38f8723074a0e9c1d4909504ae096c17d940f282609e47b690b720d65d7488c8a5720225bac79682ab14ff0224b644a57811e25d42228df4875331bc86d83a9074a0e5c7f081dd03a2079c808903d1eda036c396d79907ff244c49f81fe87ef013c0288a5687d731bc38e87ad07fe0fac00f806b25c62afcbae81370c3a2f5c1fc83ef2d522bf21f5c3ff07b21efc3d6871f07d64e741fb872d06520b34a098b208e5b1efc41c8cbb18ce0fbc3968c7487ef1efc41c83f72a921cb654f83e087ef52dc6da99c51a490fae1f5979707ee2c7c6728c2107da569c6be43f787ee2af45fe83e92b4e33421fbc3f307ce29fcad38c0a87d71cb41f58bd31a4a0f9cad38db487d70fd41fb83eb157a50a2396d5d11c010ffe1ec8c6f107220941c383ff0e5a2a84c614bb59faa3fe43a98fe895432a844128c6f10720e1c68d96fc96431ed43df99a0954331bc3df87ad15420b4441c983f104a315a550d7970652637a396c71f28261ed43df871d0e4601b40268b21154208ec194830287ff11541ff829f178d0ffe41c87bf07fe0f8439683eb11b236ba396c8390f7e0f641ff83e10e3e2094637838728261ed43968c751b6a5e5c68d8dab06060754180472d87fe11546378839104a0e241c387ad07d21cb4bcb88ad1a3606ac6d5472d98de20e4c1f88252d4e51b41c387bd0f7e1eb46308233016a5e2c1684407ae1640c21ffcc6f107260fc412838902225e1a1ecc71f0e460b5c12d83ff07b2114c84b8c6f21ba321c1d68cb887b31efc41c872d07b20f846b18bb5176e091c38f871d1da620e43df83e118de101ca918d1918aa3b361d28db38446419a5dbcbb510721efc1ec83e10e3e1c8c16b825b18de424420398c0976b0ffc16b87bf10720f6439683e11ac61c7c391825b0e3a37bcae1905f080e548cb7b43d987fe0f645908b1f30a50f6638f872305ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1340f18bbd2eba44ec7f28d392bad042623190e108ee118c8708153021207fa259c71d0e3e0974138913f0a3e1e4a084c46321c2054c08e80351e061c4c38e871f1282250c4a28921132a25ec084907318ce42fc13684b306a6048c1db8007110623fc89f84f9285912ce23190e1023a319c85f826d02a600d438e871f0e461c84b90823f071e08f489f82a72136020cb318321225a0b6c27885991ee504264a189951282253c4908153006a09a41ae987d02460edc1d980070022042c0848867108623fc112822912921f4c50284b288c728a45ec90bf190a41140a884630e5e250c68c8df48e5f1154294c0e703fd118e5ec90bf190a4114073815111aa28a42d88463121200d43df871d0f5a11e460c8695034606943978f3505a22edc60b80b10152590c42785290fa25af260cc709226d1cbe85f826f01ce31543df871d0f5a1c7c0d181a51e6a44041688bb708da1cbc60c4d1997b242fc1378c85208a039c0a88c55006a24bc47f8c751b5532d604480a8990b2f6485f88d508c6242408e87bd106e1eb44128197032a06648808f350af644dc30d88ad055a038c05480891ee6078c34585a297b3235423189210e3a1c8c5ec8f350076024caef81a120e644041af8195208a05440918103020a51b40278fe497b323542318909190a32d47b9808901520a9c68d9073055e440463e8c8508c6242465a8f73011202a41538a2901fe0a0468d9073055e4404242833105ae292489f826b17b23154490803502a2048c0828fe518ea23fc48b9938996b2f6446a8463124207248228151024604140ed8fe4990b235407080d9208a07247b94c7d832e41125ecc3532df241cc1af8c7d2201235665a8c85208a118c484901917b23cd468c90bf0916041c51489210f6a1ef4091812700b605540a485e92ff25da48998fe52f92150c153851d2fb253042d780d311a932d6231890920322f6479a8d19196a42fa68cc0e3176e5da265acc85208a0d4cb7c907306be4404243816b2931321680c8bd91e6a041c231892112120544bb58d2502462edc880835319092f6680c810718aa28a42318921196a41140a8812306a65be48398d1917b209ac6faca49227d3466514871f0e4213e402f8a49227e31d42808dab225a24c427889190afe1664af68f7298ab012462a4cb5996a42fc68c8c571a4b041c231892102460d4c1af96f920e534660b58a2901f200ec231894f02aa05248998fe50a3a508c4c4909b04fa41cc0d6910105525dc265aca290076041c2318921050232d40918155029244cc7f2851d131132d6391871d2bbe41cc1af8c5697b340640838463124241140a8812306a65be4839835f22022f64642d0bf18fb12141df4c55adaa426a5ecc035208a05440738479292528a6b8f8a29217e118c4a796d5213635f489789090f6a1efc41c87ad104a315488d830105b231f4642910107b62f6422b8c71115a0f2c0cc9018990b06b40d88f35226e2edc2a580b097b3446c85f87bf10721eb488083db08ae31c464283cb07e24064a738bd898fb42fc897882b0f6a1eb441284871172229c4088cb5118632ca62ac481145242fc231894f2daa426c6be912f1212315479a8eed035a06bc880913708de20444508df898ab02945db976901624064bc68199226d2ede38e8723054e0aacb0490729453118c4a796d5213635f44848c551ee628a479a8089176e411405482a71a3634948394bb798aa3dcc5148f350112118c4a796d5213635f40248d19225e242401a8151176e41ccc1a825f11fe245c2d980c4945331547b9828108c6253cb6a909b1afa012468c80350e3a1c8caef80f720e6097c514848505820684198901905ae023c0d6904502a223fc48b80c294531c8c38e95df20e60a04b6a909b08c6253c490811d10722094880838d06be5dc41538c7d01264064083812302a205248228fe5091628a263ec7bd0f5a63a42b981a3035e40648228be7820e2f9a62ac463129e5b5484d8d7d124201346fa907318aa41140a88c7d00760244a368103195644046d9c35f024532ae3de87ad058206e42b9965698fb00d4b6a909b08c6253c6be8df520e6097c68c804918aa41140a889091e6a36cc880848519560a9c63e95ab1c035e346b6c1a5226d32ae839825f01e20a041988be905ae446c655839b1ada3f926fac04d0502118c484871d0e4600fcb7c823b2bbe0d4c1538f352c865da40a49019177a3f9262ac463129e5b5484d907318aa3cd4692cd25220236ce15797709a4b3cd4231894f2daa426c6be8909032e06c480c91372f1a5fe262ac1ad18aa34948804d7da25e1c7439180eb01be039407490bf1ee63cd482281ad2bbe315488090731a4b0a9cbb84d1989f235f2231d6d5125a00d484d804908c63f940a48d251b5623ec6d98d19225d36ce2318fe5020a36cc496851d0a2237d48994d1981d603a468c90be9bef122c1e24db388c63f944968105105620e4418871f104a36cc8999729094a37d6bd5912c9b67118c7f2892d02de60bc51a4dab9fca1c7c39084f91afa292489f8501225a13cc30f8a349afb1c7438f8d7c9ab30364c9c446388c6446c6d58d59217d36ae231911b1b56039c6d24daba1360984231911b2136012401a871d0e3e36ac47d84f918ea549489f4dab82a236960e890449afb5494bab4d5988fe35b2231c42708c6) (ReplayFast.packedGroup 6 0x6a42328f352e6e4404456985d02125e345fbcc2518512fce0038faf007a2fc4097946d010e25f4193863b1fca04fc89b861f0296060480c810d2c2a04f4496890917e63cd4070869901552fce4be83270c763f940a5861f027e001c7d78bf1007a04bca3681812032043409e89311232493c3319713225a02447b998292c0a5d548974bf1800e3ebc4be83270c763f9409f9137031a05a43de87ad17e625f4193863b17e23f9252bc7bd0f5a209452b4bf5807a1eb4a368137249e597c2d14bf38b465dd42b94bf1827e0faa5f6d5fb1d1e1a5c7604bb78e3a1c7c5214b9f970a1a6c5d94a57834e06a42bd88ad0b4504fe0038faf033e04fa0c6c0071f5e00f439187211d32063409fc1ab203204fc822497d800e3ebc088872f82ba5f9a088cfe502221cbc80c4111864e001c7d7803d02220c8c0c081e528da3dcc88d805107ee426c52b839b150d1cbe3978327000e3ebc01e87bd0f7e20e43d6882502e225f40d581a70352075c0ec91370af644041f088ad2236168c1e5812f102a4b3a514c04d2b3525f64be9044942b1a640bc497d983204fe0a5810d000e3ebc0db81b522023cd404580e1027e5dac485890f120e24244a8897d126e25040bb81ff07ce11a45cf90e121365d3caf090728e5f001c7d78671030a40649d4810d036e06ac0da9101208a3cd4070813f2c211a2e28e9764896705a4bf04463821e51b21f5c7ad2dd10c9e89d8327226e001c7d787ad104a118c1f588ac88c71ef43d68327096615ec79a913b226e118c80c8675106e1a2c0038faf0e3a1c8c2d181350e5e08fc83986f1208a06a488082af184a312a397c327000e3ebc09a9137096644ecb9b83eb83520faa259d13b064e44dc0038faf034e0faa231c0071f5e0c9c89b913b03260fae3789044864f44ec0038faf03561bf48224323809a0faa112c71f0e42644a09fc2a702130abc15690731a3642fa003c00708c6438408e826d04d242fc6339072800f0424897846321c2054c0038fe5020a089479a83230246249409f895314510c8e23190e10e3a1c8c1a9835d06b641cc88082c5047d08960038fe5020a011c084912f08c643840a9811d006a1c7439180e5027e048c1a9835d20e6319cb90823f217e44fcbab82a7101e11d4193413f820a011c897846321c2054c01a871f0e42247c492892b120213e4bab84fd225a13cc30f813f072e285484d4007821244bc23190e102a600d402784b30e5e24945db80071ee6011447d8909129e0c8c839835d2f52048c80c8103002208945ec8f35306a0abcbc68d6d22012f663918721007651aa191c109225e2edc01a84b308c643840a980071ee6011447d89090e5e2494027811d10721c8c3908825007e0c8c1a983890246040c08380312032024c79a8e0130690c8e231811d18ce42fc02290e102a600d438e8723071e5c8411f909b227e0a9c1914007821244bc5db872f124a12cc027846321c2054c01a871d0e462f6485f800720e600fc5de9019020e048c1a9835b071e5c8411f9101213644fc15382c51a523cd448488d4800f1cbc4928bd9217e04248978bb70966013c23190e102a600d41ae97a9024640640038011177a23ec01d894f1e6a0aac1124bd988c6438408e8c6720e65ea40ed9018976f037c0748f73039e4112397c109225e254c3978a2981d6037c6be90bf1ee6426c513c27505de289a397c109225e12cc23190e102a600d4480804b00920114896909b1ee61cbc04185130a2a289c899913f05de221c85f880f04811cbe01a8109225e12cc23190e102a624040228f73009644b438f872109e253042d091330de644ea259c4f90a1213f463791328213118c08e8839104a1cbc1c58c67217e438423a81092032041c23190e102a61cbc1a98123124e266408e8839104a0e2c259871f2d32504c84d977b072e446c7f28da502124064083846321c21cbc1a9811d107220941c58153024624844a08c670a5242fa397c1092032041c23190e102a61cbc0918921128228a48228bb7217e11cc2944bb79452411423190e108ee118c0849019020e43840a9872f0246249c4cc84b3190d28a623190e11452302c434909a945328a483981092032041c23190e102a61cbc0918925121a42fc5db8f35055623525dbd0bf145241cc0849019020e118c87081530e5e048c4938999124a254c2598bd9176e0aa462b4bb78e3a1c7c5fa8bf72bc22edc84d8a15227d2f6651487bf0f5a06b41664bb788c643840a987732c7928a60849019020e118c87081530e5e048c4938999124a2434259811d0e3a1c8c6339721047e42fc89f82a711aa3cd4162910108ce220c1db48d58116038c054472f8212406423190e10966054c08e8035105620dc41c88310e3a1c7c3918721104a0d741ad9073220200fc633823d2e424b8c11f838f058a42fc041913f054e426c79a80e300925da448588ff2cc631d489697330bc5042623190e102124114397835b032e4402397c109208a118c08e87bd106e20e43d687230e4220943978f35145241cc1c588d522025cdc1578a6314c206640c691370c3615ec5f98bf10d3a2fb2514c109208a1cbc231811d0f7e1c743d6872318ce28a411f819705a128a62318839023a20941c488d5821231f2397c109032a4112084c46321c2054c08e810901ce038406d90bf1e6a3dcc633803b0342)) (q (ReplayFast.packedGroup 6 0x13fc0638fcd310a097411e902d0f2a09ac82d40c7825e03040279789259d028e003871d0e42028c06390490a1e13442a1856f1816584c78c456f8e3a1c8428784d12dae1c7c527943d01821ed43de904b0b565c4c321904f1f9a1b2c2b786ff20a51b2e2a185e90f7a1eb478c8579306a183c48599ad1f25031e003871d0e42031c28b8c0b09a2150c36596131e711b2e38e85173092302cb8680c100821c7c5dd878f0d952eee029882b106e20e44188825259e04bc30b94c10bc51b2e2f488370f5a20940cb8193115a185ca6086cb01122edc7a446cb976e3d247e2965b1ff116fe0bf9786818f030400387b50f7a20dc38e871f0e422094063851b302213442df943d167a1b2c2d545bf800e031c06087bd0f6a16a438e87210a3613443df88390e46209463a8b3d2a8e2eec7d999e7032a06b47769077282a44141f08c54818f030459e80c701821ed43de87bf10721c7438f8c570b5245445f781af1832150c0ca80bd035a3bb480d910507c227842df8e6314560fc461749e19cc230b41f88d888b7f142c06f87710b7e278448995ec97df030462b8fb30f7a1ed42d480c701be0114020871d0e423ce40448c6f09a2306403780830a3245140aa819903624b3c80d95a7020613542f486bb2c662fbc49282a7121a02a262bc7b50f7a20dc38e871f0e422094a1e850f2dae16ac26886cbae2659aa063c0c10f6a1ef441b871d0e3e1c844129141287a143c52796d70b5613442f497130c86150c7f58b3d1f6a56ccb288f3b124a2434c1a40a38182001c0518c7d190e031c3658b3d834e06ac5dd46cb990e031c8ae85010f7a13643da80c10b521efc38f86cb22422cf443494f9213e0c241708c90967b44848ae80c10f6a1efc38e871f218e0c1416e8c8f19221dc464946cb9f6a1ef43da80c10b5220e438f8723104a1b2c51994f9167a439c633907907160d746774b3d8e3e2cf47da8041145e14648aa8cb11c8a17b462b8eae996320dc4128617035e3aba365c03522ba011406090c72ec609bc658915502aa23fc48586cb0e3a1c842f485ed09aa45642a1856f306a3cea658ce930bd21b2e49781d11fd5031e38e87210a2e13442a19613181601147a485010d963c9406e826f018e071c28b98490bd2302c78881931e1a24be0a49846818f037428b98490bd2302c0208f15018e3c44af68917124624bc66340c79e2a023c13780dd0a0203f402280c1009e26240af92cf0206043c786968902a63ca4a11827d1e423c7416d820d018e5a5448dc96112351b2e6058517309217a406080410d963c540478cb100b6031448b8923125e331c788804f259e28bc0878f2902a63c32658cc0b2e1a3d0c65882d72b6e3c841708f3103a23c540478f1119e607647a24cf38cea18bcb0a46cb98165c3426c882b0f6a1ef441b9843038e07340e585af1e8a22fc3654cb18a2e61242f48c0b0182010478a808f0196245c491892f198e3c4402792cf0206043c0928f0c990f136428d8c8701b203746588c0b2fd23c92643c71d0e42146c268854309b2321c4858917306a32c460597e91e4a032416b82db1d863c82658c71d0e42146c26880c11961321e38e87210a3613442a184d9008a03043da87bd2c26321c6058cf2998f59440868f0d2f56331a679c9230e421c74c0885e90a361c7c3c9952504ba09fc7948f1d006e61f46428f0d198f51a479f4cb18f6a1ef4643c5a91e7615bc3de87bf10721c7439188252a8e065477681ad034e679c1f0838d22123ed462a9078990b13fcc3f4c7d8e3a1c8482585171816134478c85432c25028e00385b10e0a028c82997192e2d31d638e87210a36604435c84d081471c140518006980745843148ff28da70fc445140a38f7a13643da80c10b6216a406f804500821efc41c871d0e461c8462b8bbb2e3206640d881ab01460f8463784d509a21aec03780830a363bac018810317de0a9c0e986d3011202a4b0f97be97df17a441c871d0e3e1c8c11d960d17de300c83e97b91867095ca654c0398aa443488c826b2f712fbe7868fa71f2e0abc5f78c3307de300a637c0c117765c6435c98491dd6150c0e996130da5315e3de87bf10721c743918825032a06bc77681ad034e0f848888fbd1832551cb05871d0e4608fc8408c5586be2fbe6638cf307e22fba60cc8370e3a1c8441284d509a2146430b4bbb8f7a1c743d687210af21354268806f196204bc2324a8f914240f2369cf3f1e761bcc7a24327906e20ac3259149064e45821fbc3f72e020144036871d0e3e2e2454786d3170a1dc45dd4c1791721ba2605c71d0e42145ca894bf5a2da45243178ff297e710dc1d446cb875220ac41b871f287a193472686ca97e3456c2c2914c973f5bc45cf86230c4e3fa25cfd1450c5e3fba4bec04f022a2f62193d1711fe622043148eac831b161c2c591408223587c05441098a265302003c0071f5e0424899811103561c3c8224111800e3ebc088810f02ba25f4084813f007a20dc41291370c263a645fa413f905620dc02780530c950426084904512fa0c9c31d8fe5027e3062084c10900a2426c036806f12fa0c9c31d8fe5027e44dcb89912d000e3ebc3de88370f5a1c7c412819303521a444568b9f0ea61e5489f410992fa0c9c31d8fe5027e44dc0038faf007a1eb4412818d17e204d4097866328da493c5f99045034e) (q (ReplayFast.packedGroup 6 0x408a619c00701825c640518f431e2a3c4437881df1e892cf6484892118ba02aa554c1fd014603a407390c683fb07f400380c12e3251a460c85431d2617a40518aa715fa3d0c0708c3322922cf455490229867001c060971903fa3d0c3d6946918321ef42bc85430e3e50f426a857f2c263e0259ec0a3000e0304b8c81fd15fa3d0c070851928d23064bf49171154e054401a85430a022cf47c0983512162424b318d2904e2429cb6a90ee967b001c06097190a3207f4bf48afd22e23d0c5538e930bd2028c020804d144e2ef4853968b1fe52bf638480a295670384554d7cb2b9a5fe2553c00701825c64a3480a30e123ef20fec00701825c64a3480a318162bf455381a1000e302c0608e930bd25c6405181fd18661c1c37d8f81204645b4be59713123e536c489982883fb028c0a88aa7034203dc0038c0b01823a4c2f497190a3251a40208837107201340488a2728da040c08d81632982021460b94db04ba0a0c0fe968909fa14048ae41fd8146054400380c11d2617a40268041012251b40818125124e2664c9587230e3a577c60580e903fa41e41ae90e6954f03dc391871d2bbe001c60580c10a32010459e8aa73256516c3de87b500a616a40288043009e028c5578151000e0304a34882510720e34b8c871f29b6316483c91091fd60d7caeb8ab309ba2aa262cc00701823a4c2f4971901461c1c27e90811fe6429c12f892e954f028c59e8151000e0304a3487230e3a577c5538e930bd25c64bae8129124a249c4cc81fd18661c1c37d908121de45b413497132292012c62ac4fd120130ce05180070182302cb8c870922b130be280890083fb001c60580c12e32028c02e80e9155e07f48ac90e7144e0ecc378909f0722456c890971305e22a12234d0e708d2442259ec007018251a4605971901462bf67de87071f69118e38e87232e96577ca6540c1800e0304b869711014504ce083968881a3013c23140c18146001c0608c0b2e45030606080070a36028cbf480d1219a1c0c86840d18182001c28d87ad0e3a1c8426887bd0af220dcc0888250c2e04bc099804101a2001c060851b0e3a1c842688837302255c4b9087ad0f7a15e46178b3d01465fa463e85430e3e5ca462a8a4f15fa41f415580b11212250461990eb18af11cca1f4c338e3a1c7ca924c2f8e3a1c7c12e879295fb2bf4155870321012bf6b968a4d09fe2bf259ecc59014503060038041106e209459e85171816612430b8133025e03440604afd8e064522068c7210e46013c0189789028a4b3c06881e9309d03060038b3d0a2e612441b88250c2e55c438e872109a2302c02087bf0e4630bc0608afd047e4b8c71d957495fb028c38f80070a2e5ca45278c5718aa5cb46058c59000e302c57e80a301b61c74390851709a2150c38f8723306a242c47f825d186530be0038b3d0a2e612441b88250c2e04bc0998c2e98df5cdc11f4c2f8146001c60585170e3e5ca45278c5718b230bc05180e100661c7c00385172e52293cb96871d0e4213442a18c0b00821c8c02680f300620214043825d18dd31f607380e11e4931be62a88fb121202ac62ccf3f0e063d0a62bd8e7228a14348a84c5582b2052c7f74c2f9efa1c0c7c04c178096012484e4c03980645225f8c839104a0f94c4e8a3e967b5c8c0514afd806e00cc78e4aaf81d25e12553c035006e3e5a542c7b50f7a5d340f685a494c745a4bc8915087ef424457e90dc864f024404c81c2818f1c7cbad83f708521df468a40a38146001c0638f5b064e302cb86804d0082298ca3485bf0379298e193970d0e27414c380904e8a6b0a14a1a4327a0965c5cb8c870520a50636a72946c818f001c0638327312a1464bf78c59031a20ac41b871f03ae073c32684d58b3250f2193d8950a323164b8c9469183201043de87ad0af21c8c390818d009a024401888371072073c0e4811a818f625419380c687ef1c7cb9d975a818f1eb441283f70362229c5db80c687ef1eb441288a5176e45743829170864f001c28b8c5901fa20ac41b85c9031a166c2cc86470e3e001c527851701fa1724c24970d18b21c7439084d10f6a1ef42d786ab039e0c9c5cf83f71d421a6c75a43f790561ed445b88c707510ace415883703ae073c326418d976e3e1a063d15d0e1645a2051c0070146031c00382b33092145c38f857f287a06345f887210e3a01bc74984d5008220ac3da88370b7e074c0ec955707ed0ace00380c1185e2cf415943f78c96305a159c71f0afe50f40c68bf1018220dc38e8721104a0acc30b86b9035e13440e98eea87d320ac3da848311710ace38f857f287a06345f880410f7a1c743d687210a325c642688579032a20dc41c87bd0d22074c08d87ad0af203d4052816d01821efc38e87230e4214d4aa381ad1dda00c4b0683e11b362054391806d0e3a08f402887b50f7e1c4c10281d92ec20fdc29583bd2eba2a145318ab7155e2a9c3fd87d307d20aca617c0070a2e2eea616c43507512fbe20e823a977703f42bf85c8952322e447c4a878292575a542c71d14be2a445458a851d9a2a1a4bac08912e91b2e79c858b1e8915be0ec88b8818f1c7c2bf943d209216142c5904b20ae1c74390851709a2150c6058f19306a242c49198490bd25c340638f93037a59440ef8fcc818f302c78c80d90066145cc2480410e3a1c8ca348135209e) (ReplayFast.packedGroup 6 0x3d7c395803b01ae1c7c28e843b1ea621a47b08753172a516c7b483971aad10ee28e843b000e036c02a84371eee126405181fd1f0e1c8c38e95df1ebe1cac01d80d7009e058ca2d80851ed209d47b08753091e2704ad885430b89123e106805f00ba25844aa8a01049a5e7c1d5878a8877001c06d8055086e3ddc24c80a303fa3e1c391871d2bbe3d7c395803b00be035c3da87bd0afe16bc21d804f091e1474be481630bd2021425d827513723d844e297b6891f00ec02a872301461c74aef80db1ebe10dc21d897d0afe3ddc00381fd1f0e1cac3df88390e3e123cb6a8a1d1ec23db41f097b70ea6271c515894f2f3e0fb417e448f81b601547be8007014607f47c387230e3a577c7af872b095220dc41c88251ed216b43818f4f036a3e0221dc57f01b63ddc00380a303fa3e1c39581fb105620dc38e871f0e463d4c21d806f0a3a3df432586291d4e1d4c7b08a330b7e07ba21dc0db1ea6001c05181fd1f0e1cac38e871f08763df4b9486291d4e1d4c4348f608877036c7a980070e56028c02e80d70e3a1c7c4348f612f6e1d4c4e68b9512c2516cb108f688183016c02f80c0886f015402984b70b2a10dc06d80550a2212dc2ca8f8329821bdc7be443783f607c40bf8bd88287166425b4055828601520bdc35f2bad050e026803b012205fca364055809a00ec048946d0146289c0fe87230e3a577c02a80d7105620e40bd843701aa0b5c1788a3d087612dc24781e90286646c8418b1f20dd123e08180070f7a20dc41c871f1f92046c7e88fd51fd22ed40da820d09325a545158691091e256a25bc71f0e4261320a1c00708761cac04880d7086e0354051804d007651b4513882b106e20e438e871f104a03440f48143112e646c11283a9096e3f047cd86d11f6512de048882b01ae0354c8d83a91072209441b8897000e1cac16b804d007651b40818a270e3a1c7c25b835f097a445484a91050da31b443a98eb8897b001c395804d00760244a368103144e016c02f80d703720b0405f8543097a27044d98961125204942f890a722920834b4a44bd800e12f425c85f10932452225bc05b00ba1c74091891f124a24dc4a9979f04524014854800d0da205e221dc0a30122035c21b80d505e205ec0fe882b1ff244a40f4991b163e45ca21bc17b009a00ec048946d0206028c0fe87230e3a577c41587b50afe166c2cc843b086e3fe40f388bf163e44a221bc72301461c74aef817b0afe166c2cc84b7144e001c41587b50f7e20e438f900520023f2480d97b7041a079c3a989cd117e0f8c80a8a2b12c20ea421b9694896f1c8c051871d2bbe07f4048804d007651b4081817b0afe166c2cc843b107220944158837112e289c44f81e7096d227e003883710721c7438f811b1fa22ed40da872b1d1a3ae225bc0d30e46028c38e95df03fa0244026803b28da040c0bd857f0b36166421d8839104a20ac41b88970f6a1efc45f83e3075212dc458911e896f013401d809128da040c0518a270e461c74aef8055096e22c484b44b7800e126438f87532f6e28ac4e3848f20de10dc21a8c6a891f001c01c871d0e3e083439588e702ea3ae221dc839104a20ac41b88970146289c02a800700721efc38e871f2152420c8128ff5229a45cc10684990e561d4cbdb8eb9138e079c47383e302ea36720fec51f2fd105ee0518091009a00eca368837107204e408d87230e3a577c08181b503fa289c02d805f01ae001c0bd80d50afe166c2cc843b2152427424c862f0183030409e443b906e20e409c811b0206028c02d80d708765cbc09d8b9f072e60b414090f50c5e439221dc0a300be24c44e5843b0de2453221dc139000e126426f97b70c5e2e7c8b9851d2fd10c0624c84de82f71c8c051871d2bbe0244026803b28da040c41b88390272046c0da81fd144e017416b82f1060224cc0bd8961200a400421d98308603040c0518a27009a016c06b972f0276187c112830107360e5c88f90dd2f560a040b3889f22490c060819097213a0e4cbd5909121460a04c16417b81460bc416b80910366013401d946d0206289c391871d2bbe017c02e8007126624b44b0893913760c0421d9097212a0f2c0bd81770d321a5c00784b688771c8c38e95df0076017406b839b072e41bc86e820d050229240b3824b010a44a42888753223d0c064d8896108760c048379831212d10ee84a983120d50c0622c83cb087507f60518a2700b6017406b9081214e08340fe80d505ae0bc4893839b0493092409d41fd8272016c02f80070afe166c2cc8bf5229204f424c80c19262272c26f40a381ce20dc41c848f18fa0134048803b28da028c09c80c121a2068c0da811a8183039c07490c7000e03042f590cd0a3a17c47cf81693045030663e848f009a1a5401d809128da001c2548837104a0304097861a8183039c63e848f01d2431c06b80a30272013401d809128da1ed441b87bf10721bc486981e303da166c804811b07c642ec06a83010f7e1c743d681b3025a42dc1c783cb20c60b346648d8d04463012051cfd903d21bf48694007800e028c0fe80c118fa302c55440c181462a9c0a881fd000e0304b8c8c1915fa61dc8684c33901a220c1204c199282001c0608e930bd22a9c05189212f965c64a348c190a862cf4b288c33181631644be8feb0e0e3fca62cc00701825c64051901d0e0e)))) (q (q (ReplayFast.packedGroup 6 0x516c04290e704f60a0c1cb907922ba53e43958d56831b45047f5882b0f6a20dc3df801501aa5d84c8d915b0c9a0ea431786cd167504ae06b851d0b92001c0c680a301c603647b28143218612647ec812b02da147402f882b106e15fc2cd864d21a6199c31785e909be5ebc4e3854d12424344b2886071f3d063605180d9025608340a181fd1f0e147402982252e263e0c7a982b31ed221a47b08397031a187c02d882b106e20e441888250b7e3d5c2f1808b2c2a06ac33a8f80831b001c38e803f031a2b2a159c61f02da016c06b8281091650d47a794cd2bad083610681fd10d20acc7c38f770ea63d82106c1fd0a3a21a466882b304190bf600384a90e5651bcb7f83971fa10ace28e82b32cc90836003871d0e3e3d4c7c38f611ed20e5c5688d57159e1caca59827b1ebd06363958f5e8257147405180e301b2015406b800709521c7438f8f5b206a01340a181fd144e40c4771812b28b600fcc638b928257416c7e6871f20720e5c4418d5c818315342f58e0a8147028c79c80551e320304b8981d71e12037c79d80cf844a032e28897288183028c79c80531e22015478c80d7000e20ac3da87bd106e1c7c3918721019e187c32480c10a263c342788a350afe24cc49889551232063478485ab01ba3c940fe8f4902563abc0e58483146601d401f8f151e423c7404782fd01960a9c16b833082573d1441587b5025506367a280551e3220ac3da81d502572c8479840cf9e8a20ac41c88310e3e209411284a51e76144c3798f3e8183015478c8007095220ac41b8839104a03040c988970356295c7a140c18e3e028c79c8721105620dc324851309e2015478c8053007a1efc0c9812f0319028e78880a31e1a0414067862f0d82001c24c84d900aa3c6441587b501821b2c78481d5117e1b341d440cf80aa3c647a280cf03ae3c22067c0a31e1a001c24c8f1100be12a43de88370f5a209406f80dd1e763c940fe8f49019e04ac30d857b1e8608343958f1d1a36358cbcb85a3030a070a106c0070be212ec4d989292ca104ae02a8f1901ba3c94786805b03623cb4aeb835306be5d9c78e40cf81be3cec06e8f2503fa3d2402a8f191e1a0414003849900b6017c2548837104a187c314862b1e7e05b428e86670bd2186c34a81991e2a023cb289667123e249449b89bf02f212ec393855481473c44051861f0c5e18a47a28f3f019e3c2406f84b31e75033e02a81d71e31028e0518f3b00aa3c640d587051e85028e02a8f19000e1264788805b00be028c78480dd1e4a07f47a481931e2a043409e89311396138c3a988691e41028e02a8f19000e126426c8f11105620dc41c882506463c5408680c10afe075c7a2864d112e06ac00384a90f7a20dc3d688250af63d0cbec86751e7e184c2f58e6e80ab017c06b800701c2036c05180552ea63c240fe8a271e923c840a18f3909321d4c0678f1102563c54086820d09c65a0cb97420d82863ce431786291e8a3cfc2cd8b048257001c0a18f3909320c8c0f18f0d1e8a18bcc0d8a34819f038402a80a32ea607f47a480db1e12289c79081431e721d4c095804d177a033a095c0070e3a1c7c01f812b1725033e02a80e10146036c7848a271e425d4c0fe8f4902863ce43a987bf10721c7c78a80cf1e5a0f8451583cb03ce3cc2095c72b1e39033e095803d01a2015407080a301b63c245138f212ea607f47a481431e721d4c0038d631e3a1cac0f3882b0f6a1efc41c871d0e3e3cc41f18a2b03d2033c45f8bf3194904ae07080550146036c7848a271e425d4c0fe8f4902863ce43a9800710561ed43df88390e3a1c7c0958d631e3a1cac0f38f3107c628ac0f488bf185a355a095c1fb0375015605180e900b6035c00384a90e3a1c7c391803b2bbe01545578cab20f201340488a27221251b484f8103041a1cac8ae83db087604ac06881e707663ed4890892706be11644cc977b03d2439cb42916488771c8c38e95df20f2001c25487bd0f5a5bac7da9771054e673c05f412b81d2015405180070e461c74aef9079041a1cac8ae8283155e013401d809128da035c41b8839023604ac0da80850a425c8a178c283007620ac41b871f0e420bc454281ed301e50740b4864887b703a402a80070e46028c38e95df20f22abc513909f009a00ec048946d020612a4655805b01ae20ac3df8839129a254c49283b31fd65a4421d83972242439c178847f03c2035476b83e12bf90ece884803b08d10836074872301461c74aef805520f22abc513909f009a00ec048946d0206001c2548cab2212016c3df8839076644841ed820d129a254c492843b1fd611a60688db31f6910ee02d839b2d210836106805d01ae1c74412979f044e0a9c1fc83ed017e53b46d143b381460ecc14080e90e461c74aef805520f22abc513909f041a013401d809128da040c02d805d01ae20dc41c82f103ce11fc5f481e1150a3fac08d82a703da50d4113915b0a2625348aa892b086f189c09e43b380aa03a40518aaf144e427c00384a919564424391871d2bbe41e402d805d10721c7c41290e708d20e1c1ac8d0d2f3e253c4c983b32ef6091c89082f118c50156051886901b6015421d8f7d086e3ddc00380a303fa3e1c391871d2bbe3d7c395871f1ec21d4c76781fd11023e1a25ec8871d9d10ee06d8055086e3ddc00380a303fa3e1c391871d2bbe) (q (ReplayFast.packedGroup 6 0x631c0658f5b011e033c450871d0e3e1c8c76881ef14663b8a067c05500b6089425b85950c3e589c82b40cb8e461c74aef80070952069c0fe98c71072066c3df81b307c240f43d68825036a22b438f8a270182050c771812d145634341f78ed0814f0044051819b00aa069c0d988370f7a06d4348903501ba3d6c060812f025a029cba79721207230cc82d40a78f5a209445690530f7e0b3481697311871028e008803b00aa001c2548837104a028c0ca81a103463e4c829861b0be2029c81a80dd1eb601342df40a780aa40f47c98011000e12a441c871d0e462094aef80cf205a0e340958f5a8147028c008805500b6001c254883710721c74391811b0182029c7c98f5b020a037c06e904b206a1474aef81fd10d240b4c639031019606e481e835f0246588cbcf40cb81ae004401d886900aa3e4c00384a9106e1c7441290530c3617c45aa962b28b6101a053c8371072046c05180110076016c00384a90f7a1c74391882502da06bc0d68eed0c361a4405380df01ba032c28e86670c3e0634aef81fd10d250541068fbd222205ec840420d800e12a441288370c361c7c5f685a30a86493ca3680531cca014c00381050be2599c556910506be41da0c6c007201243447cf810d0be258b2053c8390f7e06b41f088370f7a06bc34880070952209430d816d01821c743918f4f1f0217c405395df1eca5d8c28e86670c3e593a053c007018206bc7c085f1035a3db4776803b10721c8c3908825282a0acc7af40a3802200ec00384a90f7a20dc3df88390e3a1c8c39088250c32028caef80cf031a046c10681af035a3bb4a0a869107c2029c7be8f4f1f023db47af85ef05670d7c5568cc919ee33fc01883f10d4202d405b8c22814f20e400880a3019e063410681ad106e06bc41287230e3a577ca0a8eed000e12a430c80df019607f405391691f7241f488691610e560d7cb9340cb906e1ef4348800709521eb42b985a322b1029e39180110e3a577c41b80070952209430c80cb044a07f40538fbd1f2e5d147e285eb1ce1029e00384a90e3a17bc0539151220a41dcc5b975e814f041431480a6841b015402d8007209e3e4c7ad85ef020a037c092904b123e032c112892b2f5641220c6c7230e3a577c41b80070952209430c8055107206540d0904f1f2640b47ad903d071a17bc095c35f01be33e482581fd318d033e008803b106e20e402680c10b7e046a051c837000e12a441286190022015441c87ad014640d48278f9301ba03ac0828f5b2096050c06080cb2092046c31481a3034222b405340a380221ef441b8839035e0654776869102360304051812b1efa18a4067412b8c3e037c06e90c7219a089431490c2814704ac06780df01ba431c06580a2819f3d947bb80cf2ec504ae41b80070952209430c882b09b2192c05180dd1e9e04140538f7c818300ec39187211451029e02f80070bde19844698e76814720dc00384a9104a186480690d11cee1a6c737401180aa016c00384a9106e1efc3d688250146038c095818d0196089400890c3206a3f6486686292fea03040d581b11f3e403416881052cce029c61b40c1800e12a43de87ad0af603048684011831a04ac06582250146036402a800709521c7438f81fd041a00444348cd11f9a3d6c827905b20623b8c824839b0c524104753943b03c2358cba781ba8023083409580a301b2015400384a90f7a20dc3df87ad104a004402895b7144e3d6c7a98f7d09165fd41598f4f007a5d3c0d481ab08ca112c7af82d31eda15ec7c088ad17e20abc61f42b38bde58aa008c20d031a07f409580cb044a015402d805f00ba001c1598cd1209e40c47719049093218a4271981d139a0044bd142b3831a07f409580cb044a028c06c80550e3e3f347a98bb503ae2e7c6a5420d831a07f409580cb044a028c06c80550e3e21a4106833105663fbc7fc8fdd176a0c8a198d0390e3e413c82d8ee30647221c6ae42b390d207f406582250e3e5c946ae8d4d2bce18a45cf81d71eed083643481fd0196089420383230566346c6b19725066208341cb8393213a425484b862908d6120c6ee4331af2e0bf638e871f14863fe2159c71d0e3e0acc7f78ff9176a0bf425e42b385660832191c8691ed207541fb42b3800e12a438e8397213a42b4a378629110e3aaa065c82b106e032c325420da1d60e5c851418d8256028c07180d901ca01548258feb1ef2431c513909f041a439c1cb818d21ce45543d6882509120fa445383a9110a230c6b4418da2aa3fac41587b5106e1efc41c81d703aa07248ad8649117e0634890420d944e427c8aa8feb10561ed441b87bf1072122c0ea912103ae07241cd915b0c9222fc0c6c3e30c4e34b4693842d075104ae05180e301ca0154095904b218e05b465d818d0a26028c072812b01c6431c06c8f79144e427c7f5871d21ce0e5cbf4915d041a220c661418d831a028c06c80e502563de402a904b0f6a1ef40eb85a4831b04ac05180e501c6431c06c8f79144e427c026805520963fac06b882b0f6a20dc41c871f104a063403b85210a2653e40ea85bf2242075c44b839b22b6193445b8e4d1a9d083605180e501c6431c06c8f79144e427c7f5800709521ef43d685770e3a1c7c87383971aae34f439584b52f1e351cbb3813518cd0636513909f009a05b47f580070e3a1c7c39084f1031a) (ReplayFast.packedGroup 6 0x1d403b8799002e2a245848aa514d22c64589877d0fb90f1e21086d10766005c00c807500ee094c1e387992aa50b9614782e4878f103c20d83e50da2005c1e382a314762c645448b0d15c61d5c56042a395de0a8c56985f516b50f1e35d8661083601cc1f283b300ee19bc211807500e60f1c2328b19161255cc3fb446588ca21a4ca88e1116b5223696b847926ad21a601e80410c2a005c2329951151a2d4c55594d514dd1fde00b8a8916122a945348b031625198642a8660819f033c9c2835f24951f7600b8071007e01d4153831104460cd498946d18aaa1b2a1e9c3d328aa6472358c24728cd028e0519203240a160c900462b8a565194c8e4555919611322a2c41731d5148ece38b2c88331064c7540cf86b2033a1fec3f90faa281450789c3144a25ac52882b50a8a56321f9c03d007e215c1fe93f6866300fc02087dd0e910c8e47a94ce85cf011c497401785ce005c44d855485cf0fcc498893912620fcc1738331064629b401e803b08361af4216c20503890cc649883f313260cc453443f3802e0fcc4638bc887e70b9c00b88cd10d210b449982e7119a21a421680170d62227c3f0801705ce2334434842d10c222fc42787d30e2a18ac01d804107e60a341a086bd0af6148c297897d111a01cc038807500ee102458085cf0fee5b021f9c2e7119a21a4216807500e622fc1a983c70446005c01f86d111920ec41f99314919301d40398353078e088c315807100ee26c420446d191921b44571442d917e088c315801716320fcc3a2842d081e2bca216cb19085a583c12048bf917e2cb4c2a8ab88d631f8401d80410d6124ce4648afe90d323341d98869002d1ac629986b10af523361738933119926c6039803d007e01dc337865b246a4c841ad931a926722fc5968cd91572088c20d8cd9157218ac3a283ed15e653b441495488e8b2d7c039803d007e010403b931f246217bc337932085cf005c038803d007600fc02080770a8624c44d882e7137e12d4191893314ee2b5c4f98745082a2bcc1208385086a27d42e585b923720abc99649f5807600fc020931f274246c423f935a93e712d4039803d007e010403a83c313ea2ae2499c323136212d4039803d007e010403a893314ca17d4533874508060f0c53083ab24864c5c1af937e9267005c49989f293eb088c98b923308360d6c98f49f3918a2b4a499c9b1002e17d44998745118a2bba499c9b1096a005c0398075078624cc01f8041075627ca4dfc931119b0ecc00b88c717310b9e49883b3002e0b9c434cb9911922c22173c01710d22c644df8a77119a0b9a4dfc869163226c425a807500e60f1401f8041137e119455c89f384464c5a4dfc03d007e10841c249b18c5622fc5af49939192005a4bec42d29b924e61988a769267231455a4931979222fe4638016913f23245834869802e21a44648b1290d3231400b485b808e5442191c41906451d16abf834713e51b462078401163918ae00b855510aa18aa2aac8c711862f2200bc0170aaa1b2e5e688dd17891986039803d008201dc30a8635ad56186a315c073007a010403b862b0bae19b435d86148c5700f402086bb0c3510ee21d857a8b5b1c54a5a45a5855a4c422aac4bd0aaa01cc01e804100ee1864c8c866c8aab208cc2c44bd905a616225bc7d52a2d12962a4983488cb119455c83a515ad11961d683b11545112e411882d0c3510ee29785c8802f112c21d844b00e6006c03b801716be2b9c5638891068a19bcc8c84512cde1b7c5a589ef0d821b9c5a7865716b213cc59c85d109ba18d49d9401780e601dc3378017094a12f42aa85f5158a11945678873096d119636485cd0cb611922aac5cd0cb62b9436488e115c6111c4f78aed08cb216c4698464897b15545748875281612f22aac5f5159221d425bd40b11c22b02252c017096e129425ec8e115c512de2fa88e1158212963739500802f005c51d8b18802f2b5c0398071002e006c03a8077088e5404a0589ef10ea50445d584f3028a2ddc32886e7168613749a2929107364eca241c4dd28b111a656d85f515ed119623285f515d60ecc57b446595960ecc56d444b8896060c5094459861227bc12b444b95be2f345b4844b2afe2af41d5807500e60f0c01e804100ee1164337924888b3112ca45840100ea01ccabf83c3087e5562225cadf29ea2f3221dcadf16d22f342fa8afa880f022406c811132710fde38a8a2512ca53aa1f4c84d29f90f6e01f80410fba0f6a1f1d49b07da65d21edc7970e890ece42999228663108c191c2950fc65db2178c051009a1f043dc8308856703c4cac42258a1e66ba04ec2ef05ea5e743b2809c841b5a840c6d6232f5105ee16d8320825b06f40df82c9017d04ae0a589f4819f0d7492840cb8fa25b42051c0a3278216149de40a38b16161c9dd401180aa001c254883710721c7439188250022028c7e681af034e06540d68ff31f16186c08d8fe10be203047a980dd01963f647fc95df1fa25054395975e8197028c06f80dd1fd607f47ec40a78b2a12da051c01100aa035c00384a90f7a1efc41c871d0f5a1c8c41280a3034e066c0da81b31ffa414c456903d07c2029caef80cb209615cc06f85471eb62a3c6c28e330796631c17890408197015400880a3034e1c8c38e80a72bbe066c7fe81b3207a1eb441281b5115a414c00384a903fa))) (q (ReplayFast.packedGroup 6 0xf8e0a481050c5e0f8cba344698652560a232c4650d361a5c5b2446596a21a945c744358dfe4bea218c8f32d7e4f6a20cd50529e229021c5c85707151046af686c502f10ff615688d487ef00546d443f385565e9c006822687af173c43587eb086a5f5441096c114b652b4459867b07ad0f8e48c89cb018a003c26f43db893213ec25d43c78066036447743c18c1605a4a29436189ba0d32198c07d00f61e5a192c0150f22501a16fc0e12ff1033e281850b277d01de01a803322fd01ce7448223109e1f4c38a8353054e2dac4488341051a0fb4504949b07c665cca6b983d00e62814507815304da37642e3896b07aa0ac415a81072c665a2449284f912f62434bfc85430962135c03b841b1d3a0ff416f8809064901de98f96b9274901d6b038d4880e7213c1f6828d07c6535c22d983c80e3215c1a5838c8083053c09e403f802a013ca5e403d81be1614064403b8c7a58fc01684f280370e4cbbf401990921a7ca2798be802f00e42a485032a5d00563ab801510ae00f401f94d90032033c00b8a9b0aaa2f4c00a8af715b610cc20c8b1d003600ec209844926b100ee067801908322c742a28a79002e010454d401b819e005c54d8019007600fc1f282cb14f2006c020c3111781006e067801b1662010401e801510ae0f94ca2883b15ee106458e803f179211a45b1861b003200ec1658a790d5e2e34293807300ee186433687d9002e2a6c56d8433051e22442aa8bd312da66e45d840198032005c03880750669006606780150082559c00c401b819e005442b833100332f0406780171536005400c830b062a0c4458e8a79082263aa00cc0cf173a01d403b8bc90f32006c067801715361fbc2aa8bd3002a006403a83f315ee094c56d828f0866554c4b78bb0802b00540678361178210c45894361802a033c3ee80cf11b21192051d1f326c60b8499c401b819e234446f8b1c802b033c00b83c106c20f1c291807700361b441fb89ef09e2006403a801704aa0f04051801500e203540678b4716622ec41ed8b9d0f261dc4acf8b7b09ba4d1c90482e127690fde22486d0878f235c1e0c0cf0eae2f02051c0a30a462cfc06788d7168d028e0518017152a033c00b836191ae2a6a051c0cf0e8a1b2c1b08071002e01d43a2833500ee148c2a185c50da2005406a83c700360104145954b09e2028c1e083f70d2621a49b8858b26d50fde01d803f22f6478c15591ec87831f6429283c7019e16d42a38bc1174a222c42583f913fa228a1b0c5b30d8201c400b80750e8a0cd43fd852500ee148c2a185c5078e00fc020858f0d261fdc145886921924c3c86298e514a64d94157803f00e201dc29185430b8a4c3c1e3803d247a0d8486290c90da2033c020854f0a9a4dbc1fb83c11462228c5e08b9d10261b7c3b787470d7d21a6368803f05ba0c4418782ab1626112499347f7819e1b2e53988d714f11a4e00b803d0076006401f91832336468c1ae82db0d25163e038801700ea1d1419a87fb0a4a01dc29185430b8a005406a83c7019e00f401d803f0082480c8bd91e323961b2c8f6858f0a9e0aac1af836113b623c453c474580e201dc29185430b8a005400b80d5078e00f401f85b30fee478c8e5835d0e8a47d23fbc5b300e201dc29185430b8a1b4406780170032006c03a886910fa552c12a84f111ae2ec43fb8ada90fb1b4406786e50dbe235c5bd8b8d11c6541458e89fb0892277c4f78a41176121a62d9807100ee148c2a185c50da20f1c0678bc1109621a436086e50dbe2dc45c3949d07de647c57748698da2148c00b8019003601d403b954b04a62b4c2788ba50fef091c9a1858b26951b2e01d8041240615348bd45238aaa148c36547dd91ae2c72291c5230eaf235c46982408a47033c291855916391986437898c8a47236c20c446591be2f2220cc0cf11c62f02204c42713dd0ececdb8144819f033c1d983c7956a237455c43b390ae0f1cca2882f0da2229c3d588b9116e00f401d87f685470a8c385870f24490a8e9308711244d033e1a9807300ea0f0c36883b3078e102445383530cc21f8c23287af0832033c039803f008201dcb3b866f0a460a8c1af88dd26364c5c2f78b5e8813106406786610da201cc038803f008201d403b88550cde1d5c291835f26364c5c2f7870b16be102498c8657338e2d2c70b85c28eaf0d4c3a2c07300ea0f0a291c07300ee19bc20c803d007e0104923922f24861d5c46e865b16b510660678661078e0ecc039803d007e010403b835906b648cc20c88a710aa19bc91a888517322c645af84b50a45106601f803b007a46041d9801700e201d403b87e3066a1e649169237055a220c53b40cf878e51dc20c80cf06ba0f1c039803f00ee19bc3a288852641033e20c83a3078e0ecc01e803f008201d403b924d2462033c441872b173110661a983c700e600f403a84190786490220cc35300e601d41e183c7007e01049bf931508321d5e1e383b3007a01d403b8b990e56033e3cc80ce883300fc1e3931506c20d5c020937f0eae0ecc039803d00ee59dc33793830bde22043ee8b5329ae106453747dd8e1622049c09861019d1d5e3308b1911ba2c4a330c01700e201d422a833908aa0f1c00b803f0cc221f43ee984133761d5a3fbc1e503b206ea3eec3b311c62e5a3abc8e3156919861e3803b007e0b2c4708a7688cb) (q (ReplayFast.packedGroup 6 0x569221fc7af18be1ebc46e8c5a881b1ebc201840d18a610fc3d78c5f08061fe4a5c8c2a8ff305c43d7840318b6062c62698cb2f623102206c7af081a3b743d78a72887f22a445588292ba5103620187af044610340b889f5087e5ec44558e9b0fc21fdc720443f93ea10340b8822308061ebc21f97b111563a5c3f087f71c7d10fe3be949b140a223c3e982230e2a100c3d797b127f222ac21f87e10ff2173c36587f71a851fe64478e19193a1fe4ac049f583161ebc76388dd1d951036201844127e5062e3d78a7106a6062c4fa86b531321034037806d00d62a0c9718ba1178e2f4457087990786088c3be83ab263929dea26825294e7237476c4a718f5e062c4fa95d5157d29be46e8d2294db0204ab54a698362679240cc27f050a0e2a14dc83b083a0e34116892f016a0a6c40c4a6791a63902532c5550d76262a2d6c3410b59185ecd3861694c357e468888511d0d1aa63548dd10d4236e2354c69f0d5236f211cc3790471297616c84612d91296e155976a8943146c25084d2948f03840954a39870e0d241294a318ace133a505c0d92ed1244601980e312010926bfd854912210036006831b062231da006cdc1061e322a005c2612ce6245c061800b001a09222c3c1690c165ff20a0c393028110de08684368193161c0644a078a221664c2d4985840a1242466c41b2a11191e1128e0d3252191a444c097017d20660c094e48ff7210450388888e631d84a0946b7911e5ef2264c0ff2dce13242e445e7a5261c0c94843bd84fa0ef22a9c7cf147223321b4c0f706690d8e1b48b8314622ebc019803906c62c2cc4c8ba917462e449af8a0d13ae671cb3b8b2916ae1a8c2dc855286c7179c55886b706c5179e5188baf06d22e0c35a873132d50d8e5188baf06d22e0c35a87312dc22e4452e85e7145600dc01a834107ce0d8c4c194c314c21f1c5d1473194ba0da45c18a31175e179c51586b5006e00e401a83e50842108c5588a7106821adc1b1898329864f9c39846b7874a2b321b4c3690d6e1a5c5ab46b786d21a545188baf2f6228c45d786b708422ac235bc3690d2a28c45d786b7109e1cc235bc3e514622ebc01b80350d6e0dac1a0840f14551ade1b4869514622ebc4c194c30d6e1cc6a968b908d6f28c45d7803927ce108c538436994622ebc01b8039006a1fec5158a4715620d0440c8b29130a2e44427836916ae54ac35b8a7107ca282c9f34369948e2ac44c28b91109e1c543fd8a2b0682223c01b8039006a173cc7d89e713c627aca618949130e1cc41b4887b175126165188baf10322ca435e87fb1456291c5588341006e00d4b7083e514b613345ab85cf10a263ec4c2836a94b700cc01c8035237606cc92b48198ff628ac5238ab1068228c45d780330072149c52d855713a6270c4f28981103229845c887db14ca21443348b5694cb28c45d78037006a63ec1b58b5707ca1872530c0370072213c3994819806600e42938a5b0aae274c4c089c30ff628ac5238ab1068228c45d78037006a20642e7873306d62d5c5c883e52d85296e5188baf0f8a1f443ec8b9114e2214cbca4a4794622ebc2108a468ff7296c5188baf14c254ac14c840f006600e401a87fb165202f435e96e3230a46ecbd095748ff728c45d78a612a562d5c2078033006e1feca048b9094c328c45d7840f006600e45388a5b156229845ab85cf10a263ec4f394c313aa4f9c5c8885329da2ca429387d90aad29865188baf006600e435d861d0d6e5b843e28b291722149c2ab96bb27cd296e5188baf081e291e5188baf30aa2ca40198037281258745c887fb16ad29062e798fa947b200c227959092d30dac4b482b4947352fc01b8039108e1cca518c8d3175128be0a6839309ae5df45234a2985ba1f7250ec0e304c23a0446a44f184b2096c041802f09e1277643684dd0fe61b3c29585d113ba163200ac0151c7516fe00a85be81a300540684a0f802a569a504c0151d31080600a8200854b005415245e7802a179a4fec015320908de00a823689d7005427549f5802a2aea4f9c0153189262600a898893bf00549ec49db802a615a4e5c01530c526fe00a945a93630054a034993802a5a922f0c0150bc1263600a8a3886570054195497d802a53ba2f1c0150bc525be00a92ce92d70054a594939802a28ba499c01528fd24c600a9470925f00549f04919802a51b2478c0152845236e00a9426806300540184085802a021246cc837334a001a466c84727ad232644a995287bf060c22783de917f005428e946089af053409d42358106159cbdd823509ad137e02584de9167223caa243f384ce0fca44fc15718ad0276513809c82f703740bd489b81c22cf2095c10d0255222e0258c8490fb0fbca53486b806e5232434c6972b79198621986609027212c8cf46d38fae1b4a404c84d33691fee3e898f68da30fb436847f78fa2634200bc149002d1fae0839780860313ec180403b8a2600ea159c2ef05651f7606d97988323113c0c8454f888e153a36bc8572d4d0e1e42b8386871b215c1c6438990ae0e222efc6d70bbd1e4e42b964a8e8b1ee4ccc473b911e62d237fc85728291b4642799708d972114b5b46938a3e52c22c7c0392fa1153e14a94aa8a8b005429082832965048e1c1992e802f041409140058a92002448580ab000a003c00b452390ae1cea26fc0e918a9) (ReplayFast.packedGroup 6 0x55a409a85e92ade1b5c1c2882f10760d24a258273282659243b382d71662027c17d8a7f2ca224944868b4f06360c7c23391b5196a47ea5a7c5e9026a592416b8051107609cc59882fb14fe5944492897b289620bca098767069209b45a781c30d76532447c4b53902247025a7c273107620e441a8051026a215c0cc95710c3605b4152849d01ae272c19080a1054e1cfca174a7f84da49448c391cd08ce0ab453f409f829a09b4185813506a617a404f8a2f2ca22494493890d1332070c35d8b3908b70c6c22d875896732c841db89ef169d2cc609a8857035e185c5a94a2fa4aa48640868a2e813f04d442b8199013e186c24e80308eb346dc46a92b0874309b422b8209048655a45988b5508ea10841f285e9026a2ce40a983530252249c4cc842716420edc433875911a20e8414699a296ab17a409a8b3902a60d4c094892512f600d413680512ade0e14274883b04e6592494682d705f6474c02280dd120213e4b0b918b035e2d4ec0c95709673074490a4b3184da115c59c84750bd2054c1a98129124e26641049569026a2c841db8b3108422d3c4f79413071620bc1a488b9100a096a5a7ca2d0eb12cc61048135070a504c4f78b3096730144185813510ae485492a81cf239a0b74274841d035a461c20382ab246e09ccb24942f2dbe1d04265820089d3057c02886d7070a051413994132c92080cb6284e90109082602881350826082c104956f070a504c417883b289609cc3b38085054a143cac2445788ae2ce499e85e9026a492cb28891f12260d4c5a993890396075495795a923ed2ce623a85e908ae2d3cb288927133205341858b0306a62ce25a7c475026a48ec5a78457072e587446b8d36969f115c09a83530bd211542098b4f24964cf49c29651124e26ac5a993892cee2bdc22388dd0eae32dc18883fa96a70e6caec4b4f88aa115c1858b0306a617a40a68b4f16772cecb284b4f826a115c91d83972cee2d2e46e8b438eae35a222bc13508ae492c90a820508ea2d0a5a3c81124c52d0e09a923b0616073c8e682db165a074492a4b2d884e0e4417f8c6888af0d4c2f48b43168e115c5964b4788ea2d0e1a985e916864a2c99e8b2d05b2073c8fb80dd038e4abc08397992caa049a5a1c30b16060d4c2f48b3f82a62cf60948b3b924e266459cc8dd076d2cc64628a44965b4e240e8928a88af0c6c22b831f270a06b40cb91af255e5da40838b299216248c0934b2182a65a5c0944b1fa4560b9c93d4b1d95e6242a58cc66d0cde187c2f4964e931715544c54b138a8617a4c014b0d8f5a1ef42bb4b0b85b6101a584c85706ee20f2583c2bf31d12c0e5818b0704de098499e4b0796064ccc13293569607098c138826d26712c06132827125752bfe95f826325ad2bf6108944295f7597405f4af79196262a579c27132192bbe31497ab2d061392429c8530fb662f4a854aed848216e42db8e068c9721dc325400b85b6002a575ce051c2664747124ae99b8216cc6e44ae7aa0e02a2572c1532d112b8e0d581a911510f8e2c583e28adf15bc45b4ae18a06001256fc829114d2b6eaa58a2a882b20bc4148415288e22e256bc7f32d612b4e28b85ca95a3201445c4acf8ba2546cc6a458981ee16224ced54b03ca27ba498c93113392b360b580fd07ed2b2e14a871d0fbe1f0a564c857329d17662ec86ad0a710f8e06c83e2958f145cb3c45a98f7a1ed42d443058b0a60a448e84e0813f026404f8304958b00d4ba84ac18e7a617cbe34abf81f2145cbff4ab38a862aca1c0c73d070220f42eb84a0957b03fccc04abb82da199a55cc07f33252ad611194eb29a2569251bc4dd146e27b4a2c4ab18432095a066d51d019a020c2e549738d5a25cc3d897f2955f4acc38892a2955b03c40424aab95564b4c38592d095571c44387939295532aa48c180e922fd2aa607280e124492a9e39e96b8954b014413c808487af0d141eb4aa38d82531254dc84d27ea4e2a54ac215047d169642688511a250abe8d985a505520abc8d445a58b4a4672547c7110e1e4f2a546c7b30f560c0c23f830895130abc542c72b0c2529ce03e8a7294f34c94b3c8a7381060cd2538ca711022203495a4a71a556202c9564a6f901a4dc2039cd01188201cc6c943d98f661eac1ec4a0d9c9a38a24fad2e70e1e1c449db494b810622ae03f86668ff722cc4fc461d931a0e32309cc5111ba313a21fd43d32410d1e41e86130952001a0c5c7af068e062c5378d1e868f215c1a393fa881b3b74a628e9a8317100ca04818a867f1104cbe418b8f5e10fc206833f338e1ebc7208de70f5e062c76585270fc60a642018e9b0d3a527c4fd938b02e2501219fc40d0fc6062c3d784030c3a671c3fd833f11ba38fa19fc867067e213c38a87e3053223747638e97111e149c34c85cf293e252a3fdcd551a92359c6a185cf0cb61a5cc78440d83161ebc2068ecb03161ebc46e8ec6881b1ebc206843f94e63b72206c40d0d7610fc3e98223109e22ac20686950f5e27d43fc8a0d0cb60eac43387fb0efa1af471f4a0d881a1a54427843f04461f4c4fa87af0ff21af472047f98b9e149c25a95a533561fe450686f313af275c2a849f58f5e3a6c46e8e9691571ebc45585cf1a921aec20648ab915610343d786bb1a9122ae21f840d0f5e356c1118d6b10a21a5432d87f90d7a350a3fcc4b529f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2932488c135101a499c381926491834adc93d919904ce0aacb1a82e6911b1cb401a826f063e4bcc4889272880f0b7420347598a020b9a236d1c3237e462c27f82e68627646c06a42019bf6230c5f2412b826a215c09586b90b820c4c100882d14ca200c2b7445b86360c4463f431382561ae42e08a6d0d7604d41a985e908b606ec236851d0c06172c06b80f306261d64446899711812236517899886270d4c2ca81df145a265c189473f91ae0ab41fd4313901a115c90a9251239a461c92f9259008e052c01982ad080e13ec189949288db116c09586b90b8204d41a985e908da25ec522958515a6035c079899500ee266439f888c948b20b452c8a64932b28bc4068151025224844a080e7132928be40686fd24d125ee09a845b037604ac35c8a6d0b821aec3acc30b03ba1d6424988f888db04d422d812b0d7217041a985e90b3625ec2368a2d93322306406927b25c247848cc80dd11812666406922a88db17a4073846d132f05440948921101a25044cac45703fd11b6406846c92f704d40ef81ba8e7f09bc39f91df239e244628682e68e7f09bc022873f0a1a465496e927711830ab40448ae6911b4c24981927b0c4e2a1a3bac9cb006208441c6475983ba1b84112473f8e5a04a44928901122203748ba472d82aa052493b43ff87fe031230ec14b02b2484a2ddc50d0a02497222dc12b0d72170409a885708b620b476b8a64876f0a5c05a892e8257027c1858135025605ac07e83b7038616ec28e85cb040a06040bf97ef0bae0f14036827d0c3916ee09a83b7038603f40b595712ce2185441d85d70a2e2b4c1c688f10b9253dc2b2827d2f9a0214026802104760b440e696448a532f944608dfa89d30c6c18a8a5e89bf2c3c3bb8b1a876f03f40b5813510ae0edc28e85cb2e0a53dc05e861b10760e34b06827d004260621dbc1352ae2185441d85db0a2e159c1c684d104fa563cbef983a8257027c09a81c501f20edc28e816f0256172c41d94f7017a0e34b06827d0042021222bc46f08f24b821dbc135038a06fc04995710c2a20ec2ed85170ace60ecad184d087431c8c3d688392b3a0e2a1b9c15130a227a218fc04b185d0bee8c491910a0e0b9a150c0f315a5089608a8144840303f42e58ad308ad027e406809e825704d442b81c52e0a186a04fc30b013e04ac96b80e7111a17a409a924b02a20d4c104412b88ea08940a6826d040210742108413013e04d41a985e902562cec915412b81ce053417d812b020a601a095c0e7029a09b40959219145e07fc49f894312262654150831f076d0bee0a6826d16760694384926685430b5c17d87dd2399089623a826d06a617a459f809f040204d41a992152456039c0ab8373044a48ec1d0921908ce0a8492a446d8e1e4992150c1350541119e0ab846d2ef50dce09a922b0842104c1a9883b06e648dc1d084670372461c15588d73345119e09a8857037a186cb828b46874304d41d04225826a027c90a82012ad20e2c233822488db2654be04225826a486420e942f29ee48ac0ab80e704da108420983532826592423681b9230e022c1129491287d089616b8157287e11144a191cd132a0bec0f483b72d020892236d22b24ce06f4381870724ca498c28e80f90b95119e09a922b242a0e860d292670de2077c93442a181ce079c1d091cc8403027c09a83530bd2080496b924b270a039c0a8846d041360140944201aade027c09a83530bd209b4c77820104120534150812b164259441cb8921257e2504294412ba47648ac90c839701ce04aa150d8ef04da04d41a985e905421ae40d18467164259441cb8921257e4684246c94113d1119e0a6804731de09b491d922b24a2461c1cb80e7055a00cca108e85132e13e42dd897b24c605ec2e580f323990a860a698ef04da20ec09a885706a617a40e2861b05425c142338035164259441cb8925257e4d1c26f934c88cf48ac931870724cd082604f98ef2ade20ec09a885706a617a410481bf0376116c136941b02ae2cf45a3445bacea5c1422bc51d0c310e8616d872c8413080404f98ef04da0d4c2f48b3f04110c7e4688be48543014c1504209826a485491d98ef061607740ed848d24aa0b645964201813e55bc4178135070a512ca0996490ece0804104835304da63bc0a685e9167508260a682d700a263bc09a83532456039c18f8209145e486417d872d23990c7e92882d704da461c15687748403027cab78135070a63bc13686d706a617a459f8200854304d40e28209037d08965168a45118235ea104c83b026a215c0d180930c3612744e54201ac920b5ca25882f28261d9c028883b107220d409a8857242a58fcac2966b093a08944e5873f0542025c53f409f826a0d4c2f48457013e492c10081ad032e06c48d792af273e038c083808b024e249448697f92fba150c2a5938f273203f45694201826a492c02885e92ade0e149c2883b04e613a4598928b235e0ab40718ae70112022c8fb81c9255d027e23a835304da0e840a685e9026a55a422b8209013e10840d6819703620c7c59d814d04da461c90c9267021a038c019804700a2116c18882ab246e09ccb2482fb239a356448b88ff09f2080222dc0e303b259a4934431f945e5944492890d08b659444938999124a24340a6826d16420e4c8db875905564cac59c9412813f0e8422b820900a2) (ReplayFast.packedGroup 6 0x13a40c0c72d013e0284142961d061604d442b96a32cd65614ab88c750a364f94c598735098a26a441a836d03020f14035823704021ff44ce8889037506061b6882f0a3662cc262828527ca591cb0e813509260eec1fd82cb0376116c0c081e5139611b434087ff141a0abc54188c314f50fee417873f00d20fea39fc51b292a5f7cc809875017d1cb604f80a1050a587439685212d0a05bc3368877078a502c57b44e9813e1484274472d813e028414281352b0a55c463a851b27ca62cc40087350e7e20d41b6872d132e656a39fd585013e146c274d61d026a26a221dc43b0b9502864c6809f0bae1cfc2909665026a263441d838b013e206439f85210f3208c439b87972ade107420985f9106e20ccb0e899509d224bc05081bd148a025a050c0a1148b1ff41004995906e20b44198801132a24bc04b80a10379266618a8be2931b263420e84132c3a26644354a2f90ae2064a0b8796801b00345ed8315181928b61888c829333027c39f961d026a266429089a990ae20643cb941715ed22264448097134f01a44e54999905e616457b472d93321e3c39693e4933320042364997905e20d43cc8797098a20044ca8097139513a62748a8b062229aa237c46f258526564009900931b027c09a838504fe1cfc29087992b2a58744c6830b2dfa21aa4c6d56f12e320bc464d8592c3a2bda460d6470c351cfe04f961d026a1cfc41d838b2ade591c209841d0c2a299425ec4bd10d5228641687f10c6224ba39fc09f2c3a04d4ac29647070a104c20e873f10d7235c5f2473f826a027cb0e95852c8e2bdc1c5882f30b11cb603684c5139511b6417851b3202272c24e84c52a661db222dc895050a04d463a851b2c8e4f94c59838d0fe21ff439a84c50142272a22bc1510e5910fe06e91dc87f702cc4e54379826a55c430a883b2c8e0e3218ec31d181a16d4607431d862200342da8c78816f0d2c41d80b713190c663cb87f1010904a622d8612815f159cbe3409f861604d42f4809f015e115c5388129101a0d4c5a98b4701c6041c0938925121a5da41fe82ab087e0de440893ac8253203409481ad035e02bc22b830b14e2027c09a83530bd22d1c0838127123e24944938913135611b44088035279e4eb494d88a108de05241fd831d063111b640883530bd204d40578b4708ae0c2c5388107024e249c4d58129035a06bc9e793ad114211bc1fd831d08d90c6602380f502d60c641548901266213e413e88f12bfe4d3402695a9241911b6057812906a617a409a926308ae4ad40838127123e244c1889799039e483222bc129015e04d40cc8197032a20341a985e916a62d1c40880e3275a4f3c450846f055a0fec4d389a912462434b208126825302bc04f830b026a0d4ca0d812914e2115c23681ba88af02bc0948135101a506c5a38457037221aa22bd41b061629c41a98be7124225040738457136d04a605781350bd22304406941b06a62d4c09481a510d504a65a3941b02a204a449389ab08ae204439f93ac918302bca0d81a3101a21ae4088709279d1ece5588775a8260e321b9d26306e64702370d3cf0de24f4231ac27d071917ee42b88d902de0144108892f0c2e0dfc3368877282514a646b83fa88db0de44068b53168e2f9c492890d14b610fe4089330863f058411281dd0bae1b84ac281df312e10fa115d26124b648e40ac804b0ea60d8ca49412b80a21dd2057c80d013e04ac209842106da0c7c42b813503622364115851d01fa172c2a1816b11e2065c0d6837906a602bc236882d0bce5fba236c31f01fa08ac28e85c90b9614bc04f812b082605ac478842110ae04d40d888d9035a0db420e830b1dae17ec2bd87b3333e14a2057d0291e964224857808b055602ba115c12b063e065c0d680fd0362027c0b583790842104c09a85e92ae259c430a85db0bba175c28b814511e25f3440680fd02d6145c47883530c6a11b411580dd01c645f2236c0fd0b9207542cd96ef11f108ae458892512a6247c489846d0a8621ac26882670e4a08acbcf82ab234122c6094801702aa4a72236c91f124a244c486886b0162099c23640b1855602c2435d1e5254e56a49854635a42a49948c392372476497c0a780e3055613fc435431f813e04ac1bc813506a617a451689990c6a230431a8135013e04ac210831f119228b44cc837908260d4c2f48997101a26540ee81df2fc64ba498488b112e128b60958421082611e446b8a0b91ba37f231ac09f025623240b7851d026a215c0dc97050c69265e28e813501e6172c35c81db0379265695292b72332478408382ab1652282a464c8c900f201ec095809f12f7104c1e248c9919204ac04f84132cf524461558a8491930c7c09a812b0842172c35c967111912306406919901c62302464ced715ed223606e80e322e9044608897ec863f027c095836d0842104c09a85c10d720c7c28e885711b254a42eb85e7919223e218fc5c10d72150c04f812b06f204d41a985e92ae218542ee85d70a2e5c14aa085c9037a01e406b814512220c7c39688c102522234492431f806a05440948925124224344a0897b04de0c7c2f382e70a1a1dfc8de97cf265d25ee4bd81ff063602c48e286f1238d25ee0f281ff0636118405891b6922304d404f95710bba175c03c814501ae0de4488921b241e489c8bf922b04d60aac023850d029e)) (q (ReplayFast.packedGroup 6 0xe1626392fd24ea4af413282e6865b028435d8af706961dec1dd813508261cb419680f1054a0db4026847f0916028430186b913de1ecc1c283352ace0a5c33081bb013203540bf89330b3d198602698892e9a0e3437389db10061d521c2c1350696104c3bd832d0916028435c83292a02595c0f181ba865b0d2c3bd847f01421aec57b89ef2d0a04d41a584130e5a1dec23f80a10d7617a41a9845509161e1c157866115ee27bc3d981bb0776180c2fc832d0dd221d4336822514e60a9cab3838514860dca374c3530bd227bc374874714860dcc97e466186961dec23f80a10d76198440c968486ff215c3d587b706fe1d22330c1350696104c3968661106a04d41a584130ef611fc05086bb15ee1dd6a0589ef105e1dd2330c34b0ef6122c3c38413026a06ec23f80a10d760cb433083072b3e2bda330c2af0e5a17a43308335054e1c441c246e9912a2a841bf432d86961dec2458413026a1e1c0dd847f0e5a028430186af10ae0ca41968a8d0cc21d044b8960d00420a744df83093146198c0fb88050dd11e1e1a5877b026a104c39680a10d721aec3c38833106b094cb24834986920e32419c47f065263a40138257103327bc57b478786961dec1dd813508261cb407b847f0142068c24586b90d761e1c19a82bf00e207bc01f866302891e1e19498e9012a0c244028af68ef70d2c102834b0826028435d877a8f030224be2477b95ee11242484735a44a45fc91091c90112140c1244661809e058c11286630109186e0a98151029249ba30acb0115fd17ee35d80b28a9f140c25d442d8f0e1e043bd8ece87333f144058fb4870b02e4263823101122b9c330436d809a2ab2193c80b26d108ce38883fa845b0144042412ba6e6141c9b240b9a326202c8cc40b7a44a4bb490f920f22fe48ac910814d0e69028609a80a1016e1074ac78819017204ac21640b99032081405b8135083a0284ac781c50172206411980bd0c3608b430a8857070a0c9c30b836d02de125a1c2c135016e1074050958f038a02e440c8233017a186c30a80b5037e54ac0408493092e109c0ee83a307762bdc46b82a5112a43c42a788dd0bf6290c5a18edb196e3b949439339073252a2119c23307720e12193c04d064e24ba30ac41d026a02f415f861a8bbb14742e5412b816a02f420e81352ae218542ed85dd0256134403783b6903302dca9580b28c37215c1c68385107605bc30d861730e6021205bc0b7100308141a547c981b203948f6473f90164a1a39bc50b04e20b9a39ac27100091cb613d8281070916d648f892512262434bf685b530691a068f6880b23e5119e8d5880b2345094612880e101d2468a128d18d01ca4b1a0c7c933031d08de11b91d501b2463205bc135016e0942157c2af08ce039406f917488cf464c06c91dc855f038407480db22f5060622e846681774d4422e9360816f02ec0c082af016d198693a880b24f508c68ee880b23c102de03d806d026a02dc118418180f601b409a8413030202de05b897c817704d405d825184a2071231ad2c7259a49b428582e68c63011401a918924f649e4937983902a62c722ffcaf3122d13b68fa91d1003647f2275d8390a16011c0a682711d0113a68c1924524a6022422e8444898f4894405922a898b055c0a59210817702ec1a54447888e4de437d936e888f1c1c378937086db01340768084817702ec20980a1026a06fc049836d07760e8c040961d098a124c57b88d7088e110c46e8d69196e36c43f786611dca43c4aa595372961131609a8413037e024c05d80a106da58741dd88570b122bdca05882d10ea556a25ed5ef2bd647b2236caed0efa380a104c15104110fee963880b25990de691f880b24790db609a8857070a55bc41d83490c3608eca7b84c5134e25f205dd571107602ec0c08231055f10840594231826a18d4ab7418188260ee4ab740bb8142587415781812ae220ec09a8615038a06fc1c68231012602ea157d61d03025874ab8883b2ade0eec059423781c2036c8bb40bb817601f4263897c846304d401080692c1a53dc4be40bb8bb6021449780bb04621342050c2af2a5610741bc80a12b725a1411b87f102010abe157834bac3a02ca157c34b08260eec1bc85212d560aba080c101179623145eb42af88260de4b4295b907760a1409a88570c36591c1028135071a215c30d84cd13e60aba1a5c0a104a310840c0c4130167235c4718a0a814304d442b956f070a20ec460409f90fe0c6c18a8bde8103027c05080b30bae60340404101918623445e840978f921f3453d4081816620ec09a81010102081453440818202027c050828503025484040897b016604042ff809f03021e3cab380a12a4201bc532883b2c3a04d41c68737046224bc04b880510d60404532830b04031124249418181662994b0e809f0302104c20e84bc830329943fe882d107604d41c686311142616404b873733a2628204bc8371066025ccad4101813e02841428379082655b409a8615013e028428d98b30e6a0de420e8413050a4f94b2380b32c3a21ac41d8251132902ce04f80a1050a02cc0b58205078902ce04f80a1050a0c2c09a88570e5a060429095b92d0a05bc100882f06960db41a4836f04a64fb415786030cda1d2427687ab0b8254c427582a50166040404c81ba855f4fb409a88570c36071426283fa8403) (q (ReplayFast.packedGroup 6 0x105c19a485991c616f241ac80b26f520ce9b7880d279d003604f86990019206623c85bc87f7506c1fd480197ca1a6c04f411982c6051433681190c2d1cd66628cd7197a17d4670400ba52e4e549a4920b029a002a049c093017d14fe2b981b5161902ee29f8735017515ce3d687bd0ae51f7e3d687bd0af51f26301966c8f6f67546eb479990ca219c4318d4a80170e5c00542ed85da0ce23cac52111561e5a3c3c16304491e16041967c8eff1f7cb69477b85060db21f1c16f2e7e19b2095c12b26e248f48f691a326d60f8c94147798f5a1efc1694775889207ca3acc7b12aed1b863d5996089eb24bc37043858efa1ddc7164297aa6e0a5a1bfc37f070912f697484bd24f50b1e28984f485730ae41634737ab965984336434b8576635c1a54297912a554c878829728611cd62398461270d1cb614697428dd31ba418d8a2c8dd3266460e46e190b2678c01846358c6a4ee21f3ca3f07ce0fb460f4661900a547231ad39907264a6a318cceb0d36339a30dc5b71a8915066988d2f1a5a277469543518a820d4230cc7b131fd11b60a89492863b0bfc2368c89063a028a2edc163301619b40418519310e5cd442c823c8baf67649299245030248e22dec9b728825f2a2ddd39926620d7493145b5837a0b040df412982520c6c18a877d17c51626ce498dd1da104ce0a88132898f012c024804523d1001630a8005097e0dca002c5bd00090cae290948e845f5cd4b26832a82ff060c0bf8425045e00c2128c2510b69033e26380cf278e13ec9e1442d8296055c9454009a5de4c1c8cc927b25ae4bac0a68008870b186c907814d243d08261c2820925120d7493e43bb8a421e64a9a807f09950c7e1dd97791bd90a763c8858884031e3c14e4077840201da14ec31f085a4d5c18f829c84a3039c12845b584a203ac071919289d71e3c223812909d60eec2944589860e528433645298a521b8218ecc89062a0c72294c6fb0e0e4f52279c5a70a260eca193cb03088e0c9a277d8c72d5a184a276c00705963c9485b90d71512418a275c315063623745f144e98b6e16e46db44cb8a2652c2067c4fd019d131e3bf87850ef23b3a262c82511b112fe25f9387251e0e5c9a044bf897e4a241c89280897f0e4c1cd933a897b0e4c1cd92ba89471b9cba6448ba42e58ac935445ba4a658ac94744458296055c944443f94e62ae433643bb8efa5cf2189c0ed01220c4a1dbd5f72db60e3a1d9c8030b56169c29b84f2816f011c05b432d81ce12f2193c327001f003c25e4327865a0c9a1c2d651123e2484495894103fe03a406d84ec86ff05442624373a4ea58ac912434b8952001c16282c905761d0cbeb87c2865b0cb49789275244a1d6497e434982de5bb2196c80f0659003e075843e801300241a4800e863f09bc133826d063e4c7217dc089287e11144a083112e1d003e01c88ff12161534bee800f2a5d04ae17d812a8693242cb49429d863e0a72196cb1f09fa4bd2195c72310790c7e12e96dd16050bee281850b26d10a76134827126250a6e1548612852f128c2774233831200c2118c2af09d2472a05bc04b009249fa002c5b125da2c7c05b861b05f60b9c002422b8fd26112002c00524e1082e0288275010901de105922900ee4724907917f243e13ac915420b81be03a48e442018b620abc1009651124a2434105873725aa463cc1c91d684174c1c8f09839233108062d882af0c62473a05cc205016501c640080a10d762bdc1a5807108260802038c08101421ae409a88570ef60a041a584130776122c23f820b045602e40388ac70b8259e453c861900de0a6a05cc135009a03c41b68335052e02e40dd8099125e05fcac284bf006102e6026813501220edc15f9585053a0e32038c1350696104c3bd848b041608ac23f83bb08aa0a0404080a110ae0d4c2f480710c3257d441685db0bae299445d814513de1b9c0f784f703460abc05c87970f1e559c539407181421aec0388af6845759241a4993a80e31dec1a5848b00e20abc20981350376028423f8455050202041a985e9063e116c4f787b3336e293c05cc0b904660dcc10485bb0456099491c40b98e22202c05c84c7046216d445843298dfa2a3a119d437070901c6050820b0ef60d2c23f848b077604d420986bb0346162415f807104662bda14ec4bf139508ce1d981ee84171dec1a5848b0826028435c86bb026a0ca410596570cc206ea105c0a10d762bdc3bd834b07760204464882d2b0a104c09a882f065211fc05086bb0eea2014184829d2c1a132c19588d711ba2f2a093c73524421264911408181421ae435d80810a3a29b42e0866d1c2e2bda040c34b040a0d2c040832d024e08cc09a923d08aa0d4c2f48251041508ce09a832d0102049c91e834b08264d74119845501421ae41a981af0346595c96392ab054e2f9c49389ab0a510c9e90e92b9259a099431a4233865a04d41a58455014202041a985e9024e48f4119820523461f2491e85e9041508ce0d784bd041708249634127865a0d2c20980a10c0617e435d86e907720eec09385212b725a143ca980b10ee0dfcc8080850416124c2248af6824f0cb40508603010204d41a985e90e5a119c1198379033229c4083808b024e249448697fb064d1cb619680a1010206bc11946e9869608141a599dd065b028435c97770659198657b81e32a01) (ReplayFast.packedGroup 6 0x59bc0b181450056096c081803b0f0e1e1433684f90a3a14642be88bd089257940f38737055e049c2638379160604cc538437fafde073c0e894e1117a11c425e4207800a59bc103837f08925f8c1b9437f841205fa103c17f000a5fbc1bf8449040e22f4bf184bd0cc90dfebf7817f06fe55742ba437f8362116433241f390b229c20e2c6ed26f9070e0a48cf282ff1994002966f02fe070c22497e3038a124c248946302de08940f941c5840a070e2fd817f03860712193d66f11765f8c4118326838700140e181cb1176208c416955e838705fc0e142d3916213ca0bfc17f0d76001416980b92fc505fe00282d32fc6113c2248a59105a20bc411954b0896185c527837f0b3e1ec4452817f1cb60cac517861882ff00141698a591046552c2258a4f06fe167c3d888a50a6e20b430b97d72fc6200ccf684490e86020414b817e86ff0014169954b2fc606f418ed7ef03aa13ca169c0052cde0b4c224831d06fe07ce002966f03e607d40b18145004a0c1c06a4327864e0dfe3c38373860e650a193c11903e50c7610282d3863a0694002832705a50c7618e85c10bd20014b37954b2cfe1cdc538825107f621641bc4327810200141b987870c12180c28c831d2a960b1c2f4966f077e02ccaa7952d114a13443d587e3005e22f412d81e10b820ccc3c78833001a0c9a1b9c603037a0c76002955d03620b4e22588b70f5667ac05942b9912a058c08b429d820e238ccec42378ac60712118c4a3046d0066293801883cb28ac6b88d7313ba35d20e6c445258501de2e0845a800b001403b819b0cca00140e687b5105661ea0e6c1e50462001403b819f2f6222d40b481cd0f0a04d41e1853c83cb01dc2fe860d000a225441e819d00ee17f4306860b000a067c0b48895060e1e14c0581e5039a616445c87ab0f762294a86829d05a60cd4265429d86ee08ba118c005033a01de332800503ca1e140e68077034251dc04098150a8202ca03bc00503c601da104c48b0cc902ee35c866480ef02ec00281df03ca0734b8389ef0cca1e14b3f85e9298e53dc35c889d0102605446b80b300ee2d2c2c487110c69025604a928280ef01dc1b940bb8cca02043c288b1000a077c32786e703ca073436f81e313de59fc10496772a561aec1f1829d2a5a15e412c831d0175082600281e5039a19940408785016608240d28466841302cc22a800503ca27bcb3f81cd1162078c15786e70cca02042f481df038a105c15c83730ae210fc24282d706fe2d2c11884bf2bee08221b9d2e507f60dcc93a848507264b4210dc5210f2e54d43ca832b00da09e410d84f487cf28fc1f38ce28a83068424840bb897e02ec2a045db8a421e543cb827f306d15e64f7866089a715d43f0952d0af214c42694005800a19922ebc21704a516ee23d88b88ae31c244194561904a20e441b85e28947039c4464005800a531c05c84a2865b0cb40df44a38102001435c97070f0a531c251860b0aea06cc0d398150a7b124405944a38d72531c44a84c50a7a1464b32866d037e06f40b1816f017a15842b881ef0946284c1758495084914f6c67844b1171132e24980b2897b65343a2448ba98e02ca051c4bf1022028a196c1bd017a1092007c32d001d11c63dc87ab01fa03d4238400ba6de002c06e920a88e31f2429e4005800a1992235c263267d116e35f8834800b0014040878508b608142248467b02a124222dc00508b351dc059444588e211ac960443d96661a645c7430998521a64625400b80164dba05bc8110e7d00163328005061205a445886e7060e1e14336980b099613e4a9b843d08aa112424484850366106c097886b30b262440f7979d016e116438884bf088a119c01980e108b6524c95482652569119e8e091ad11062d0a22dc03301c2291ca49929b04ca4a0222cc8d708b212fc97e8d5f0eee35a222cc61b101612f221ec6070c1a0a7416183bb914a02ca1a8c467101a2d4a184c8b1000a05a4c0586650c0e222204ac80d2535001604a86650d76001215cc8dd15d90a5e037806b0cd9001622c80950cca180c2f488b1115e1b9c0d881b905720a5c0f681e913de5e740598455090a105c1bf8005087e0b5c38884bf08b6122c21e89af135a248c49f97cb155207fa15cc6df312a59fc15c89ef08a25ed214bc2af0cca02042f48785052e11542248485082e27bc0f785db087e0b1c3a39859312200ac0818257024e1c442eb85bb11ae1622093c4c7019e0abc30a812715ca235c2c492d6852f1e1414e873705860adc402845106120a5c0f7825702c6621a15cc6e70cca180c2fc86050f0a22541dd967f0e9227bc3fe8873282e2b2410a844f06a20ae222cc0950cca1aec04a88b1036206e422c82510cca17a40f689ef2cfe29c41fd80b308aa16f41bc4459812a06c433280810f0a11640b181eb331202ca22cc095036207bc05cc4490165025633280b911821e140de85b531d2645cb2b843f004e025423e880508b1230624488c1100a1cda05cc665017222c442a88a50f562304a9683bb10fd2306b328519089615ba458c51d14da19b205cc0810f0a02e40598449302a12521bcc379101a2d1a435c86b2cc122ae6698dbf1ade60f460642b98572550a450c4790d531aa46eb8dc50d3a3792444c1a910ff20cc38483fa90ef09b4a4946198c32109241ac5a3106720cc408883490d7)))) (q (q (ReplayFast.packedGroup 6 0x2bda04ac00f0362025431d81bf0dfa0fea04ac0950372003a04ac00f06a206940d88251012902de49f894112562424b12813c812b0fec30f8a71016e02540a5810d027a24ac49f88e303fd02de05b814b021a04f42dc821883f30434b9741f79412168a0e1c59b038507d646588d71c8507ce0728ae083e31ae44fe41cd84ea0bb2058c0e30161072e34e8a9a8193037c06441bd82b210da0a0c14b0281064620b8468831f01141e3417b84c205ea0bfc25f2c4105f60a8861c825b09fc560412b8a2e28c2093c531094d044e13e823881431b7c0c840778f82277a007c12900ee003c1bd83be80ef003c03b80a1090e063a050c00f024e003c03b812b0142115409686630bd205bc41983791632044c1bc83fb04a20d442de89b714e225040ed889b0a960252096c0f3040e1772050c00f014204ae007816f302e19bc28e887e814302841df407780ee003c05083bf0253106c0f24127ab7254b40f24077801e05bc0938487035a605c33797492a4e147428c817f084265542ba8076824f003c09381a103ea11eca93842103c9049e093800f02de06f4c0b866f2e92020c28c857502fe061403b84210836538a093c00f02de5dd2089c1e5298e049a007c1e50402003c0f2409380960114903400f822606cca9681130396073443a86e52cde66dcaa58ed7062663b45dc81ad07f6024c31e8529063e108c0948447001d049e21196568227079409581130c1a07e2089c127025605a409681cb02fa044cc0b845a8227106c0f8812b084263240899445083605a4337851303e619320f8c875053d04b6093812b02d215d428c860b0cdd049e09581cb0a3a07dcc3285dd0b8201a407986e303e2043c4b7820903ca183437181f10c7a18dc087863f112620f42079677025a385c0934209a88a1084209820883ef04ac0fb81e48413511431b885706ea179a0fbc51d298e61aa095c21b040a079409586690f5607da103d4c703c904ae104812b039606f40ea8205040d086e0e581bc841304ac0e581bd0836063e0ea82088257079410d81cb02fa54b40c78575037a05b4c76866f1066144c1028cd5053e1b94b37959f001a0744382812a8437072c0de851d05a908665c082de83eb07bc31d81f48413567c14f4207ab3e23e20e5c1cb03ca080642a81f9914a1eacb3b81f783e651ec14f41f38dca0a7a0f2caf7336e02ca0e5c1e52b3e072c43a8ed7336e2ee4059952d31da21fa0f2caf7039b106c14f41c58ec613c20e1c0f3160905fe37185a6801f05fc8ea921d25824b1c9628045006a054c2c2800f23aa4b1c96685ff2bd906fe9be8a6f27a1063ea96851909a664a2015c385005505fe94f92a5101e4a82099c31506362f72096c8072c8a063c10c8302824f114c0fa411b81b603848bc411987f20fb46c240cf806a266a012c7c70f9a184a002c0050cc9002651f9600800b001400497e30892296401286071046200c0b4866d0eaa1ec41dd402baee638c2004c0250e5e033c00280092cde00aca3140cf800a0024b3782050e6d00260048664812759bcca0400980120094002966f2e9a1cbc0498009034e0092004c025000a59bc3978009089208141b94009804a001439786070c1a182c2f4954b058e193c06787ab0f6222f4a81844f026a0efc08c85430bb61f84a7b85750fca08042d897ef084a07040bf81e103ca0c7c11883e700124e9c9d2842d0b1d046601280050c0e1cbcb37860d2a9602cc5718cd52a5a5ec43c7819d03e202ec27583fa819f0094303860d077502ee28e985a81730fc41724093833607c2040c14b05f500ee07e8b04804b0014aa58081004a5f8c01d81e710ba0b4a012c005010259bc05d812703860094015c4490e6d009600280bb0232024c040966f2e9a049c0e181dd2a96058c0a280250236003c538837907f60a741a98151006a00b4bc1802b058e112405c825b077e542c2638b03019e238ca49411b8bb60cc408d80be8173001404080bb024e02e40e14127817606bc08cc005010259bc0b18119024e200c29787550cd9049e0028081017604b40e181dd0266049c0df41c3a9fe1e1ccaf4119817604cc0408163000a04640a281dd004a63a409685b4823353fcbf187872e9a04640fa41338102058c0028133311e02ec0e18567089622ec26282b910ae0774a6397ef0892113c19641c3916204ce040816301760014aa5812d0cca59fc33685e906f20fec28c844b1176296418981dd001e07ca096c081000a04660e888bb104604643324127858211f4199411b8236180c3ca411b8f2a0cac3c786052ac9024e2b585c0810302ec002966f0126046c09684490102641c093412dacde5f8cba681f6810305bc1df83c50102252a093c11b012608242248494823702ec0d786650176065404994c7000a1aac05d81332cde552c0fc84492fde176c18e82c7017a0ccc419837914e220040e2868126d64a0c9b8808f0385024e33280050176049c04981a30d761dd40594093824e0014b3780bb2a96225419384c5060e024cba680912cae078452c8803037e04b4411882f105a112c15d82f50236185c10d834a82ff11bc0e64093800a049c193844903e202ec183809303424f740594133acde0754bf1974c824f081405d81ad08b102ee103816302fe049cc47866b0a3202ec2ba4127800a05fc103837f2a96176ca7b94c70bd2) (q (ReplayFast.packedGroup 6 0x17bc55946cd850220ac41b883910622094af28be90bc5191638e871f1c221b821c4c645071107ce003915d03e63d2224fc49f000e12a438e871f2d8e1b3488c802b1c5d1b8638e871f1d0510f621e869b0d4e2c9a234c13f00a6013c31f84691805158641588310ac11b6e3df871d0f5a0b3cac386128ac3075c0e985608c931924003461785da1aac30a90390c2e40b2366c00720d61cac88c46ab8d5609c413290908d5743e413190ac8c4318845d3429b8f7e1eb4166800709521c7488890d122e24204685829a8787001c38e83c2855b001c01c86aa85530aa41568f1c8d6f252c19d46ad8a3a172405d8069002908be00384a9105620dc418871d0e4620945f7822e8d57524c352c15102ae3e8a31ac635144e305a342d02d318e5cc4309461d8ef2001c38e861c8d03001c38e8f2d20d6244488c43c78e261c241e346638e1e4432330c82b106e20e441286bf0b821b6c44b464d80aa40d40718f188c9317ac2f88fb88c8b001c25487ad0e4609f4ace463f800e1c745928b4d096a2db2004c009147e3024667461b8c3655f413390668c6b012c0228f768c4b45b48ac86fb20a51886a7c87111dc51876816903d1e322a2482d461baafa42ca2e5c06f00d2172a30cc75316dd185e8188fcd0022001c01c972d11fa2584771817e8c2b185481c814d1f9918560a581571fb91836322872e8c13181c332460582ae05340ad92768bff237437445fd9172262a221c4431315116622c8aae8bf314442fc45fbb21622922fcc56b2df515d644283b488af115c2ba45ad90ce16b22cbca3b060509462b3980282030404128457d8b2e15f22f3c6cd0d8e39622f0c241118e0caa0bdc26105b605ec125895d12f1176e76586c51cd911ae138846a8baf1d8caed425f84da097a25fc649097e20ec2f045ad90c6358222bc2d90b590b260b399e882fb05f422b42bb85760b243e145bd8dd2090225fc823104e1922251c0f30b79115e22b84bf029e483a198c4a30ec60cc22e2c2ab044d11160ac84448b7b16642be45b5861e311a2d6c2dd23cd15e6bcb85788b3f675c74a458f98e632642fa8c6c8b131ddc3be8ca48afb14442e4457985321f8c37087590f8515d699a91ea8ae31444c32454b8c421892241c86d09050ca62e083288a830a3444898f28a7b20a4cca45378ff65122279c52b31aa2b3c4fd870b2d650b1e16384f289a71dbc269453197f2231c5fe452f813e378227bc09f19410ec638b87f50d6d0eb61d88cbf19b60eb468443b1876234bc1d58de289e7515c27b44d3a9ee134a1d8c3b109e514a66e799e11bb914566978dd10bea378a27ac31118f513ce68483a51aa513c6146828f17c113ae38a940089d3500c2e244d7ab9626c2269c58931c1134670585f51a75132e3db8dfc8993113cbf1443f887e1a12263c52b28ca635225bc84b096d10fe44887a4868f20ac1a3434b8d5a0d2a174c0b305d110de21b86eb087d12fe0be8457244d12f62748ae8894f209441b957b000d128e28a97a51549127e00384a916190c7e18f8deb2ae609021a3c825107220dc1a3446788ce196c3288d0288cf33d432b8cfc86530ca424f44598e1e1162194c32908cd127e19493010df24bda24ac5172a99122e28b849e87fb1facae683fc88d311a45b284690d462cca238d5cb100e11c221fc43f26f111c603f80ff0676572cad68a6c88df146c55244698d4a1a9c59144678e161bd497d445b8e1649d222cc70b25410afe58382bf004e624a229c6570ca23852225c04b008a476a223c39309ad04460448110888b053c0ad926e887f4ddc38192ca886f4de49ba86f7259110d60a581fe86133094184434bb3665fca196c34b06590cae1958240885b13242e0431d900e2b2a03ec07d2b2d08c6118831c884b0fb46cf43ff81b60ffa1fdc3fb0cb6194464f43fb9936195c64b43e79092211c4258cf887c70c142d143c78e1e45821bcc71511220d04c6993e686eb0dd41bc43c39822184c25a8c0c877722442d6437f86fe373c32d8ddc871f238c75942fb853e0bea1bfc6570ca237521b9c37f143d0d461a88372870b0614c88437986f20e1437b86fb27910de697f93050de64be21bac37906e90dce1b986f50dfa4bfa1c2d3cd0e1a4f4a1bfc7050e121c0497b43518dde0d421bac375086a4c021bcc6eb0de21bb497b43758e061c1c9e54373a7a61c3c98243518e021c24980434b8e021c2496e432da75e1c3c96f432bb3b63a5a181c30304810c9e1208d330756337a18ece3f0b6639a2189c0070a9a151c79d4307860e39fc34c8e14860f1a5c3518e26860b001c25480bd0fbd0c0e68e8dd285f7341c12042f781f22bea17ac2f52592038c8cb42f581ce03848d342f38a3a6172176c0070a0e13ec8a842e994765682172cdd31bd612d46e042d38d6a282215cc04d00a6169a157ce23096a3ae214ec5cf27d2647212fc2dd12e9096e1e9861284a32f1c4618bc283cb3414452400f83ca108c20d800f0666646414f42398f22558ca50866e846316e42db8e0884030ba417987c282532154337409589fa0c12007c0950402003a04ac0950a42605c03f87970252677c14f421b893213ec2714219938a138a104c2f70bad081ea17841d071d080635d81e4812b025410385c11c2e003c10086bb15ed081e00786b904030254007851d2ac6172c5dc8e170d7a) (ReplayFast.packedGroup 6 0x30405384c503e6001c3d688250de203442a681011e8a22b4179801481a3015437880b5018e0304053800903e603442df81c081a3002426284b30c3e17a400386ad002a15fc2cd81432f5e453205ac1f30012015406080a7098a031c259861f0a3a1c8c390812f006204d450485e90f5a2094b7d81b3016a15fc4568a0f0612040431880d102321bc481e41018e3a1c7c35386991d92081c76040d1904a00243d688ad000e5ebc3188119220a5c4c88a40c780aa030406383130201031e39187210012015406080a7098a04bc01881351412001c3d68825036602d44568a0f06121c24825903d0a8e046431840a780121c7438f81f7014e1a8c34c81fd1412031a060c055312a1c2482d405583e6002400380390952414c02a82390bd213140b4989522e2141c06085430ae61f7c28e84b301f25bac30f8085204609740688ff3008e052ca8781f881a3187c00480070c760424068916d22920244bd7858b1f01030600481f304721314c4a871d0e461c840609777026204bc09a81b300620a6c05a823e8263002406081f3047262548b88249026201ec2ee41318012131438e87ad0e461c8411e823b02620e0c4c942498012001c2548d0b0db50306003800903e608e4262989522e2141c2f484a90e3a1eb43918721104a456409781350062021c3129713229212641248f430366030405a88ad2222283c2d48f81047e161468589e084730024829805503e6001c25486652ac655e430f95c704720214152851d2292456431299cb1fe6052c12b85730559095e0258007001245c428380390e3e1c8c2d9854906023d0c4e288ef04ae118a156c009020245c211cc0070012571c8b8850700721c7c391814702d205bc0b18fbd21de3fcc082827110b60e5c12b90a6840f1dcc75f40c79cf21dcc73d40a78012001c38e871f014e1a5c0fe8a09018d07f6169830683ef00240fb41f380120f1a09fc13f2e02014c028804f00121c7c8b890a72292300c30c41a580a6013cb80883100120d1c09f863f14c6014438f8b2f1656029c32995e682031c7c38e802b1c5e10a471a40c7855e1dcc71040a78e3a1c7c70740098012029c3d6882519710026053800910561ed42b78100814f0024035806f014e031c35d866e818f002405397170d7a172a053c00900d601bc05397650cda19bc35c806900de031c2e18e170201031e2f4970100a60bb4027801100a21c74063839900e24b8ca6582e705f9031eb80805300a21c7c31040a7ae2e0024053806f10565b9476b8100814f029cb8b80092e0201b403787bf0e3a1c8c2e5967527fe08ec10340a780125c040d281b9036e1984b8b400980121eb441280c7114e031c20d80a6818f1ed441588b71315029e3da882b116e0bea004c23903e6031c1668009014e1a2c0da81b7033e07f424882072ece1b5c0f6896e840f001c38e87790c3a198c38791691e7e2a2483e40a7859a07cc00480c7040e07f4391871f092228cc3558c6708aa029c176863503d60ab2103c1f3001220ac3da847d083617f2004c2cd03e6031c0fe88390f5a2094103868b036a06dc0cf8a0f114e0b4468d83870c3a002433142d18f5a2094453882b0f6a5cdc36b896f11f207b445c42078f5a209410388a705d1081e16680c703e620ac41b8839106220941f281b9034a0b94bcb86bd0d76103c16882f3040d0b466338839071607f4185800710561ed438e972505a222e41d4845f119e5ce41e18d791baa370c7c78fab079a2ad2172c82b0f6a2a440dc81a505a320ac41b8839106220940f681eb0bc50b360f982cd08fe12149ce882b0f6a17f2166c1f305a20b94ba782cc85cb0b4417285bf03750b960f982d10e3a1c8caef82cc85a307cc0db81b9034a0b4421083be85a320ac3da83bf083a1b3454840c7818e08e60d584a6818f1eb44128239114e08e40f982e505d2031c0da819f05a25d9c36b896f03da1242168c1f304720b9417480c7036a0b4430e8bb72e35031e1688c6726525d7406342ad80220ab430b40c7818e2efa172c1f310561ed4174847f0bf908e60f982e52f2e1aec20d82392e2d0b960f9882b0f6a0ba423e85fc85a360acb8b422f81fe08ba166c28110722094af4422f8a3a26fa103d9cb0bc507ce0f981b7273a07cc0d581f3000e12a43de819f040e1a2c30486070a7e1afcca5898a840f08bc10381f3045e6254ba782cd176e1c3c8b442cd8f7e1eb4166800709521c74342422f836e07ce3d6882503e632e40f987ad104a229c0f9831f000e1c7435e86bb083610843329527001e5bcc17241f383e60e243df87ad035e0b4441c871d0e3e1e3c117838d09da1a04154871f0e3a1e3c5db875717d62fea1c4c1b103e508be41c871d0e460e2411f4207892e0ba20f9c1f305d2124c1748449131507ce18f989503725c4c38e83fd09de081c117974b00f61e14abc863b0bd21ae430a85dd176e07ca277c7ad0c9a0bb400384a90f7e1c7430d82cf09de2edc3528fc521ae421c8a897091e92012c1558ac487fb1ed441582e90b76262a18fc31f10561ed43d68825114e62545db82e9131645a47e290d7223222e4387905b033206bc24090271e920ff487c44a7833206bc2b0431f894e1c7438f98952d9a06e40d281b10cc21af420d85c105f6385c51d837f063e45a2330c4a7000e2edc4c591691f8a3d24813905b0cc2))) (q (ReplayFast.packedGroup 6 0xccc19b831332f6109c1ba81d503a20ecc2d380830a1e214c12c802b05d6002c00686eb26d900ae2dc802b11c622aa11ec3010ab20ccc00286e7063e0cbc35d88e3047a0dfc29485ff2be50d1e0ea97e2866f200c3738301116e208ca5243138ab20c4ca79432fad96113c20781832ac10c4e2ac88e306250c7e35a83848627237469a431183065552184c6c327a50c062ac82e884af132c35786df04ad0bf64698d7884331d5c69082fd1a120c0410c83091a2254b4a0486bd0846525a184c2fd1a120c0410c87571a421f4c3e88bf919d21af466a43018eae348417e8d090a56149c6788ce9294a671c4118ce11dae0c0217ec7571a420cdc3348cfd0d6a66c40c2952d0bf61b646818d110a6633c4ce18ce884331d5c69083370cd233f410c8bf919aa108c35e9409114e33a4688882307a633c476b830884330bf410c83098aaa348a10cc219199a0a34448966f2a9631946608d17086625b4188824085fb1d5c69083370cd233f434b85cf04323334360867d13f227fc34394ad0aaa348c37286e71a06119c67884831a2e27bccdf82fd28be3302182c5cf0a4e54f210cc2190aaa573c6914301919e348a10cca3b19c100663ea8018832b1cf41bb8219032a128209bc10f028a624409b423386fa57da0fed69d2bd907c6b4181f8832f05bcb9f866683130e5c0a595f0830f022c67941378c6e04fa093c51f154902f62ca954080ef1274b174031881600c40c1969a8063520c20580bd0fca061c14c957500ee07f40f88137032e0cbc0c48031098615dc11988270afa049a119c4c30fca15dc14c88990e8210b428f94250efd065e0c38137017a102c14c95752dc6110c9fe4187869e061ca914137817a102c14c957500ee288ca41827b0fca22640cb93e3040204da0cbc0bd08160a64aba80771446520c13d87e5113206241198031032e080426195190aee20a42164233830e04de03b95cb067204dc07d85e50376130c11941f18532102c05e81f12ae90bf6227873485ef1f541f388a2827704341cd813a85e7118416e8a9e85db235c12042eba5324e5c1cb934a85cb1c4493b42d38cae0902168c80331b21a2429c42cd8b1e090214bc275052d0aee08285f102490abe3ed9962855b224466e42a98fe61c5c29588910fae0a3439685412d82292c33b86d284571ad435d8555053a114c51d88dd1b86390470a8e270836173436194091c621564703822b337e38da14ec29d0552386c15687af2cee13446bf42ad9c36231c70f42a99c3a234c70d429d9b76238470d429b868214da14bd6491471095e0c297e4820322943e288a907ca09044668dc11aee56d460d8de11bb62c541a0884511221c5414682230ba2219408083bb129212c44b3899f12fe53ac15883d506ca0dac136817315c909261248429195a1df4657424999521624653423f8aca156c09a40099b2a365c6c58a2b09ba002211ec5151ae9027e297809f0b6a13da11dc7cb0fb2306a04cc09930d1001e00382ba8473001c2384219800e2c22100c0070401081e00382f6822f001c08b41fd800e24c20fbc00715f507ce00383808383001c1e841a5800e52220cbc0072d3d0656003988c8287001c175413f800e0dc209ac0070f8504ce003883c82631264271412f9dca137475a41198b3e0902088c13309ea304a084c64f086d0406427837881a31a5c14e40158d2e0052063c0d90221030643085ac816b156c24540a780662872021c26114b9005642687f8802313fc57740098d9e2b3a003c8250f5a1ef400384a900120044021806f00d6029c33784c5002a06a40c981a7115a4ea42bd843c814f010c0088009000e12a43de88310f5a20941a3813f014e22b477681a9032e15ec32493a9034a1a645a840a7808604fc4188009068e004400384a908d211943ef81952751010e004804307d6029a021c011008605b4004800709521eb407e851d087619bc0d384c4814f002450480a7002a004400384a90e3a1c8c2b985a3098a04d40d481a72e6e283c1898bf7047e18c408c849e814f0044021816d002a0024003871d0e3e5664c1585212b8e605cc05952504fe131409a81a9034e5cdc053854d06263ca478e8f251e5a172415483591c2e14c2053c009000e12a43de87ad008600440b69817098a069c2bd81a9141e209445681352e6e2824ae3827f305600543188bf70232564a021c0a7008620c40048347002a1924322870122d1029e0048a0910620d1c00a8011000e12a452b404380120fac00a86490012282441883470022001c25488390e3a1c8c2d183e30ae61f7ccf38a49035a1bfcbae8cff0d3633da00ac009312a45c400483eb176d0046004800709521c7438f8723002a01b402880532e0200448298ee320b62e54a1d823b2f2e2ecc3538305165500463848015027e004430f829680235c0402982ed009e004402880430012001c01c8ff3214e45248b8814b04ca12643a98055843223ba00ac009000e12a438e87ad0e4607cc02a80150ae61474182924f123202d426280a72af219bc7c995c72b3a05bc2f8905b074250ecb7a8cf8816b05a4c1940a78e12015200ac05500121c7439180c10ede029c2628135016a034400a8c6f0c3900560038055016a034478c854d03e6002406080a7098a031c259861f0bd21ab400a857f02865ebc82440d1816a031c0048a0900aa) (q (ReplayFast.packedGroup 6 0x27eca8299b71ce90a5646e81ee849323746c8423d83de237435e825703de086411e8dc3336e08aa11ec8510d6a1a5421181ef0b7209246cc852728123684a62823d0d822b6a124c8510d6a1a54a95842303de2244adf9409104609246f18ebd2816328c3f7828f322a156472c42498b721f2c1448ded0536502c14a824885375414c8e8eab1c2e397a14ac28f13f60ec4cdf8ece851321a437a801e84b31c5425a89d70f51095e47181ee8493149c65480cb07a6007c3b78249192a56ec1fd423d8ee2032a11dc8cb03dd08bea048edc840f1ad4cc242038aaa371a0f7ca3b03de647ca958203336e0c0a101c1ef047654ac211991f045e080c103830313e2389474f8e572812670c75d423bb23e54acce38302845f156418142078ce2108c0f7952b0cca0904101865b323e17041038dc115d60a7470299bf13f21b0c71a86870905081e12082071ca21b0ca9c94091cb9081e34b865b07a61b142d99153083e50246878d9f1d520d044328536840707bca9584231476374ccdf84490ab227c4ce381a51d16567c72381bf083239ca0f7c2fb2a5651442f041d982e257720eaca3b1ba506fe70a88dd1c25069673f88dd1cf904460b180b8806311cc43b401d803a00c2084c01d045d040600e8acc81a7007425f40cd803a135a05fc01d332d02e600e88be81470074c0c40a1803a151204fc01d0649025e00e83f6810b007429a4083803a61ba037c01d137d01b600e89b080d70074a4a4069803a25aa029c01d1271014600e892e809f0074a1a404d803a0212011c605088a4b4a010c0210e1e116a010c2e52529007e3e88304803b007400f875704822f2cce38020803f007446e88e1003e671c58b401d8b960074011844d178d008e00e88cb11ba2f4200ec053009a007401180510b4e013a028c0230dce013e46e8b44804703345a0401f8eae2f0a00ec01d003e008647188dd1635007e010801d803e00743f88053009a008c5d38449336e02848ec8b7317121c4438789dc80471124cdb800513e9007e102801d0fe201a4036806f0042007c0ec84510f2e0ce404181be804328ec58b401f8fe2014c026806d00de1e5c00f80211476137a010d1ff0b0a4ee200fd3b110164ed200ec01d0042007c56a842f013e2c5a00fc021084e007400f87f1004610bc04f806d00de1e5c035806900a201340278339078a137c05140238046237c56c402395b22b0c3d788d115b90086213801d003e2a64213801d003e237454b401f85e20f640d2401d812e00745788a9708662b5200ec8d7012e02e400e824115ea1fc400f8a9d15261fa405f401f8fde02fc0668b48803b02e400f801d0042008c46e867f019b1b9c15c40b9902a025c05c82410fda02fc54e843315b902fe21380bf019a2a642158b1a819b109c3f88051009a671ccc6967708362eb454c8b2f17162d8422b8717051e1f2c1e5873a817f01a40368339066a105cce3998d2cee5024a5d8b2f17162d845518b9a8173025c21387f100d201b405f80cd0e2e218c46e8bc3017254ac3f18cd50846107ca5d833916ba369c34a8ab70d820a6c5c440cd91ba2e9a05fc06d012e01a419a88dd0173109c5e18a9708562c5c102841b0925025e21387f1112a01a40298051009a01b403782ff05e20f644028ad129fe620c09a882310ea1b0414482950f2e0ceccc780b917862ecc57c8b4916fa2f2c04b8777112213749e392090b02251a05cc42705e2014c02698830172206c034806d084e013402882ff05e2201444a83d9026a0a5419d8ad110be1fc417680cd017e0fc44688a74819b23445d340bf907e109c4688ad514ea0d1415480a1171102e65a088d11689028610281853321027e026804f040a11040c181ee810701ac034806d00de0c6436486c5013e02840418b790bbe2e2a050cb730bbe2e22041c5b70eee020a04fc7f116de177c5c2408380a601349e3858b241900ae00586e706021564401802b117a531c22785968057002c12088e10ab2020c04f802b147a35ea015c559013e00ac3738803014251f46b740a18dce59bc050855906261b9c40184c9180235d463887d9111e149c145954b117a28ac213896c8143156405080be813f027c1e48083017202fe00585d9060502e61e48256813f1b9cb37802b001637046f086e71122002c1898527190208ec278843312da552c6f840838056020c18986e70ab2552cb3788d3183a37cc05c8c82810728f42ac82fc8057002c18986e710060c042ac88b7117a385cb378823089e00ac36e85e90d7628ec080402b8482163c181830f180e17d461d400b9c2e002a006c0f9017d002e373954b066e1564401800b08a2034c00694a30199003606984510ab21b9ca43938d0765002e00286e7100608f4005800d0b560d1c1ba400d86020014373831f047a0cdc2ac800d06021b9c18f823d0ab20ccc002833701066594015408390061b9c19b800b047a156419981090ae20d1c2d7402b877e4dd49bb9353075a1a64361829c80170c0400286e7063e08f42ac83370626200c2bf88950f621f0429d965f0016081c2c997e3066600ac006c6e90222003404f8657061100ae1df802b0212080c0e8986515a6020c12c81d5250a4d541cb933683ab1bac8d491f130f24d9a015c3bf26ea4d4c8f791a5075a1a64b09400b8dce0c042ac823d2cbe0efc002832f063e) (ReplayFast.packedGroup 6 0x745ea40cf81960054395829b043e1ca401b8075054e1c944fb80cf0a4e042c5b58121023e1a841f781bb096e51d4529817302ea174c0fa412182162dac14d80cb00ea005406785c70e56087c394803706820a9c42787250e2a223c0c881211292174c2ea86790ce6047c293834107de06ec1ea8a53052607d64ea88e90aa2155c48580e5015104865b5852713ee207408f86a103761a0c529817302ea27542a885570a16039409097688323042c5b5829b019601d400a80cf0a4e27dc395821f0e5200dc1a082a7109e1c9438a888f0ba2047c4a486a1037618b43418a53093605cc0ba89d511d215442ab890b01ca5da2090c90b136a23a424d85830e9e1392085c29b0196005403a80cf109e034e34e81ca819f00741a0884f0e2a223c70c85cf1292217c2e3872b0e521c943388e431c560fbc4518a5113ca17cc06787a70a560f54704867b326238647218e2b1c3e1b8c32386bf2789033e1a0888f0b9e19c471583ef114629444fb876f27be152c70f888f1a86562c71c95bb0d8a382200ac29b068201d44278671019e1e7c14780151c32323400e8e431c560fbc4518a5113020d941d1819101a6371a00ac12113ee033c14882930f4e1e7c14d8341109e1c9400a8b6b16ce047c35083ef0376294c52894c313021ccc1b583650956054c0ea810b020e1a0a0eac8eb2edd033e14d8725019e173c0df81f5149607520fac0cf0b9e06fc3e8852716ce2dac2ea85d305360d04065884f0e4a1c5444785c7144a047c35083ef10fa228c1ea8a5102ea2604409836b04e2054c092891f12b22394481874d07220b8c12740cf85360d044278715111e04840678948824301d414d8725140a292c09095a503ab047c0ddc6a107de0bda090ce19024205de00e8e4282430d041f794de819f0a6c1a08075109e19c42e380cf1c32007472183ef0f9e38ac1e788a31a8629441ca89811025033e42f80cb0e4a1c5444785270fa228943a580cf002a047e1548e9c819f1f4444787150a4e28943f3829b13ee0d04065876f109e1c9435083ef05ee1a0c2a98a5314a205cc0ba94c313025694399836b06ca2dac74884ab02a604943b4891f0486083c472407581960a6c42787250e2a223c03a80730b9e05dc59b8b351856361c3e9822306820fb414681d5023e53ac15882b504de033c0dd80ab0242242c1b586d112ba260c4bf81732986171c4a487332d5e12b44748903073a0b6414a411f87da0d0411185cf109e259c4c083bb06ca21ec72040cf851a0fb41a082230fa6173c42788ff11de242c4ac81f5023e0a2415a896712ca270c4c083bb0b8e0d941ea96af10f605d41ca80cf08720a543998905095a239214ac751049d0a260dd80aa83eb0a341f6834104461f4c42786d112d205d405541d58f0639020ddc3ed011614b414a41778e4a01d4039829b109e07d40ea40758536213c392867102ee01d40c584010d321afc0ea822303ea3a741fc81ba83eb088c3e8801483ab1a6462081cb85121be4434417785361c9470c8c2b044605dc6e3818b1c860fe434f8401031619c435f81bba6462a541ee417791c2390208eca511302034eb038d4280eb0a6c42780d3188207546ec8e9d04460fe4350958d14a2260403a40d38fa20a6c06981f51841034e3e880cb05360a7c08e80d3002a173c4278715111e0d7c1aa880913c6252462f886717fd047638a938b0fee072c4fc89e510120d5c459887918bd034e14f829b01961f4400a8a7d15020064630840f0d3a12d42e787d10a4e213c3928715111e034c2ab89d313a227944fb88090be623cc1ab86c11166152c42f8c450c8e4e8c8d881af0dee4b62069c17114fa2a0400c8c61081e1a7425a87d10a4e213c3928715111e02940bb801f0aa2193c4e989d113ca27dc40488f3023a0d5c36081bb1166152c42f8c4501a6191c1e981cf018e47e20bbc08b04420f24427850b01ca02a4485890711fe24dc1d78121053a27ac4c38367068605da00cc69d096a1f44293884f07ea228c00c8a5314a2530c4ea89e52b4a155c727829d0442022c28580e51d490a7e3e8829b03eb088c00a40cb81960a7c14d82b9140a526c615801d03e90ae60658e190b9e0a6c38a888f0571032e14f829b109e149c172869d0b72032a172c29f0e4a0aa446b8e9c853f0a7c74b42a983aa0074039429f853e173c14d888f05520074615949b140a1c5415cce410d96350a154ca671c850a7e2e7829b109e149c34e843107d21bcc065429d8b9e1a7425a880902aa17ca14dcd01053633b439285a50d3a545437c801e85371bd4680886919d90a562e7828d06821b441ea89a11346530c47a93e70be21a0a0eac249047a0752124c23d11c623746ea423d88060f7429e833e8477210c422884119f107be35d83108347173438b886d146d00763f1996319aa08ec11e87af08460efca95801d053207bc4498249325a0f840cc81a3033e15e4b3095cb2cf219bc1518aab269e0d6c12bc8dd0431092621187e315bd08f60f788cb0476062c14f81ee847707bc46e823d0476095c12487e31bfe369c7654249847a08ec0f7952b0492237474d424999aa1af434a8295047a08ec0f7952b0846578c72085b9045f0a24117423d99aa54ac211825703de1f8c35e86b5047a06940df888f0a4e092414a8dd5331e50244118e872816326c3f7828f32ba))))) (q (q (q (ReplayFast.packedGroup 6 0x23400040558e321c5c27f8054811b00d40198fa51e56057407c804c8003000488b850d00d242d4137808d207607f40904001811a40ec03490b51dfa07d40009093031a440c05781fd04da099c86c906902c208443c9873103e6045a057cefd0e2e00d401b8363015e3e948348761005e0654c4041fd8096039c02b87190e2e24044778945138a138c30f86230e5e444c7d281eb21f611844db40af806e00cc83480af1e55063624e875d2d1a0632000c261000107d604681f520750636be98763042e521409a41378e361c5c0c6407f80d242d4046903b00f601fc12e8137222e049c849800103eb13fc090d103093a58bc090418d84960b6416d90fb03ce3daa09bc25d01ce015c2868001212609dc86c847303222724be0400181ce015c0008f6b03d2048637b91128003012438d871705b6092c4ac895d11de245c00080c2811b145c4c480fd038e403c12e815f00d242d438d871703a2073c87d8f6b01ba0b74bcc891712ba2724125909304ee11bc86c8191222d01a638d871700d2145c07f811f21b2023481d815f131201b4105825d222e424c090910b032228644ac824d0722074487d412182425fba046c069023e436409b872f1f4a1c3c88581110f0e097413d900f011a41a20a9c26903b2588cc3e413780d2047c86c851702421c3c885412181fe058c088806d0416097413d91172126054c834411f850207d2034c0692076441c08f870d2215047e034903b026e436488380570e361c640b18519023e445c141877b00d63dac07b80451e5600cc0448121028a1cbc0818fa503aa17a433541218e32187c31d863d2226440c3c0891d2fed047e0b180e900ae1c6c38c82710a160484834827b009a0db407b8f6b1e560114019968f0112047c4728103028904861388037023e1e1c397900f1f4a02360c681d880d304dc86c87170e2a02348858519014201a4090911708d609ec849906902a61cbc0e881cf1f4a43ec7b5835d05c259620a9c0370e2e1c54067811f091e2732046c0fb02be04dc86c910700ae14240a9820b009a424c12e828304f6012488b9069032200dc510806701be02320a9c7190a36143c88b9103032228644e2988b03a6444a09bc161050204dc01f851902a637dc81d415383fa442a09bd10701f603c407b903b1ed63cac09b8153221504de0b08efd041e3e943058136841f00cc044804500ae1c6c38c87170df6444c0ef900f020e02540ea91030bd25b620fec70d220d07d628b80ff007d05de282817683b31c6c38a835d045106ee381903a83231c5c38a888704e214343c541778e321c542f784ba82a7441c07d81498e1a40ea090c27500d1047e31e91030096015c06785013049047607480e7220e42d413a80b882171c4488340cf8e321c5c30f863d22061404271406384c2099485a80a1222d018638c871509760f6c27c91030c7a599202dc6fb2225015e02b903b02963f7c0a88fa5021e055c86c81592216018c0a38efd0e321c5c38a872f026e58fc30f85e90c16440cbd690fe80af015c0e38fdf0292064c7d2405780b6018c38c900f00ae43640ad8153029a442c7d28fdf03a61cbc88981cf0c3e18f47b5910300b3162c0fe4057a01e01847d281491fbe041c02d805900ae1c6c38c81d3039e444c7b5808f11ce23ac48a893d082102360e78f6a80c3016c02c8057028e1c6c38c81ab034e443c795808b00c202347ef814f021a442c47289072fba032e1e090fe811b069c79581d1039e081487d8f6b29320ef485a90690556101a030c1a71e56022c02d8061028e0df4046906912a2242c05482ab040a633485a408d8e361c541a9837d011903060d38f2a814b064c807408d845241a203ac5ed2ca10066447862a802b0a6c427808d0d3a173c25a80cb00ea005405285f3110201d400e8ef10536213c046869d019601d400a80a514820a9c5e7801928a2630a052c40b0532007434e84b50fa2149c2e782a70ede213c38a888f13ce278ca6189d5293e27dcad295c90aa21eac9c5821d0442029404580e502e20b2c054952327c65a6c485833d105e27244a494430ed20304067877110de359a067c7d10a4e1a7425a85510a163ba4ce9878c802b01d400e808d002a36d406789e729862754ce98dae819f023414d85cf0d3a01d400e80151b6a042c47984b5109e1c942fb85f3023a274c4ea89c314a6033cad2411d8d3a12d43e885270de61542085c4b5109e1c944fd89f911ea530c4f28a552b4a17dc067c35f05ed023600a807501960a6c6c380cf011a1cac393801d1c86033c42794511b8e0fd408e88a2819f1a7c0bb408d802a361c2e7807501960a6c427808d13c627944fb8a51021600740678e4282171e743e7868303b2390a046c84f003a390c3e7808d0e66270c52880cf91460fd4a288dc6811b007472187cf0816173c42785f70be61dbc38a867106be0d5c4518a511166217c067852b1c1238fc3b88e390ffe1d9cc01808c819f007472187cf1146292c4fb8a510816173c3928715111e19c433e86c10a96387c323808d8d7e4e8a00ac07501960a6c4278671002a1ca40678a4b011a386400e8e431c560fbc451408d819e292c4f189d101960054395829b04421ca401b834100ea0a9c42787250a4e06ec08f85cf0d3a5724404829d0be61544072835f0a1a042c47d89092ed202a404689a48217) (ReplayFast.packedGroup 6 0x16485a8271330e445a02cc0011fbe011c23b846c807b006c7d280170e321c54281854f097217c42a4910f1e5606bc388903a8037005c01c87190e2a006c88b85070972016481d803d21b2016c0008fdf008e015c38b8715021242d413780e700ce01fe5108069901a1e2201ec05920761c6438a80170036445c28384b902d200e40008fdf0e2e09c403490b5007a441c28e80ff0172082c13d909320d2220c0bf878b1442258a02cc7150e32005c00d91170a0e12e40d38f2b0a9a016200dc169002e1c6438a8521003601bec1184ba80d309b40008fdf01ce11ccbed4065833e403a02dd107007b15242a38f2b036a443a00dc1690e361c54032850309f6441c881806d216a006c81d806101fa256c36a894f20d2089c15580c0803705a4349807e802f27044dc89bb136625844898941125200f481d801b09f2019402f85050a06141c27d910b220e445c881805b216a005c7d2805d01e603e47b58f2b1ab25fb416b82db0afe071484940179256005a02ec0011fbe1c6c38b8169010a2a9486c839f2125005e0008fdf2efe005c4db8353074a604c86c405b803613ec8818507222e140c8838505221613e44d989291372244c0008fdf00ae01b40b48fa50576443cb739675094615fc79597ed1ed5006e01e903b137224ac0008fdf00b6442c00d8fa502d2017407380e9023a01a485a91072126403c084818921b1017600d8fa5007226cc01e903b00b6442c4dd894100023f7c023805700ce097402e90b504da099c86c906906fa538c22a843480bb00047ef804700ae26cc01c806704ba016c885801b1f4a05a44dd80b9220e01747b5836d0a42445c694826b212641a4177964880bb016c885801b1f4a05a44de890b1372271401c805d2206023407b84a51e55017638c87170185006e01c89b3007a40ec02d910b137625044dc892b138a00047ef804700ae1c6c38c8717020a23940438a350c3e017403380af00a23dac85a80891e5603dc00d90d9021201bc88385132206030e2c284e0803700047ef826904c6006c834909315fa43ea02ec03d207626cc49489c112aa00047ef805700ba039c07080e9216a3cac8838109002e0aec86c8353221e07642b582bf20d102be0008fdf146a187cbbf8929008e015c0338051216a02bc87d81e1201e2f9cbe589b706a60e9c2f48455032e4362057c0f100023f7cbbf8105088e0e6c86c909305de236cb24911704d641a2028cefd04da0984137826721b2424c88b90693026084429196290e620dbc028813280b700f481d89b3125200047ef805b1f4a04142f798a6812b18a410d406981c2066c795405b807226e44d9803d2076016c807803d2076067c031c703221d016e49580011fbe011c02b871b0e3207e408681bd0c3e18a447291132206021c047808b1ed63cac2d080ed01aa07b487d813b21260bbca1590b5222e039c1378066807b26e401c805b00c6442c2f7803d1f49018e4e0896100c226f448589b3137200e40008fdf008e015c38d871900d2441c04a80d701f603bc07a8067216a3dac795806304da099cbd980892126436483482a711ca08cc0828fa4812b01a4883816d13822584030805b0bd226e44e280390e2e0234881981f043502364d989c100023f7c02380570e2e1c5428982a504ba019c06f80eb1ed642d43bd820b00de09ec88b909321b2123c834406982da016c2f4977480c300047ef87170a0a140c28384fb2216441c88b910302da03f409381010daa424c86c817f20d1016e4d9892900023f7c02d96511f49016e4dc8039007b00047ef80470e361c640d381931e56403c009c08b021a2392000c03d00b6444c0098fa5021e0004881963f22161bac02cc1ab221d000601e80131f4a073c7b5872f0c3e016c88981c7201e000487f871909f6016406c80c0802700f40e3900f02be000487f80390e361c6408381cf1ed6011404788e511ce26e448a8177221601842f480131576623c28991073052440a009c00121fe1c6401c803d038e403c08381cf1ed6011438d808f11ca26e40bb910b0026273c38b861f0c7a086c881405b83a600f600090ff00721c6c38c903b00b63e9401e911303d207ac0ef8f6b21f6403c02280db011e041cc8788e511ce24fc48a89b708565e6202dd03b000243fc77e87190e2e1c54087872f0c3e00f4889863b03d207ac0ef860d0c82190c8858f6b21f6403c881850501b6023c09889c7136a26ec48b84bb2f3228a4be185e905ae42d48499445027e0a5a01ec6fd2075000601e910b0002441c02d911303a6052202dc001220e00f4379910a807b00f402d900e807b00048838069216a1c640ef811503ba1e1c0ed91132c7e43ec30f8f6b22060b74bfb891d0079016e046903b0002441c04a808f00b50256046903b0002441c04a805b9ed607a402d40958002441c03490b500ae1bec179911303d643ea046c001220e01a485a871b0e321c5c0e381d103a6073c80790fb22263dac04a82dd008a023c88180c92c7e2454081810f11ce00d47d2400180d242d428b80012216023481d8989038e097480781d1039e43ec7b582dd01ba023c0618917136a25444ae8137212609dc139827921b241a488b81d9019e1cbc7d2408d80d242d407380012216058c28b808d0e5e08943338fa5201e17a440c408d8002442c31d807f8dfa444a000c51700fe)) (q (ReplayFast.packedGroup 6 0x205c022808f11d6239c49e8915007901060d090168073187c01c403d811e036c06280d102f100e62f48665226217b401c40178de244e2006c00100a25c140068017226201040d09017009e3dc401e86f1038644e2027c107006a1c6c38c804e801b187c01a871b0e32055402d81a1202e041c02e909900920754043800d0ad606b4008c0112269017602e912b0a2205540838125124a280c780861f006a03e438d8719285644f4286819121be09dc01f88f1283e3f8c0b58765008e189c82181d522720194043808f0b2a42f40fb809b1ee1019613780e705cd01760838155006a1c6c38c804b0c52188c0ea8fe32272023c0f48f7080b71c6c38a82a705820b1485e907104ce054c11390df12a62494b2881251fc6040ccc14057a09a0d2481b40518002005cb828041006a1c6c38c81ad2086068480b81072f96247c49581f91fc61bc489c81e91ee2013e022808f03a901060a8803d835a410a01dc9c509c6411a00bc71b0e2a06e489a81ad034241448108151002d00e60dc9134802f041cbe5892512a6005cc1d82a705820b14867907f004f099c1134017806a1c6c38c8087012207540228f7e80231c0c821400180023f7c02e8fa5020a009c885805b008224b400b90ff007a145c38b80390afe0044881806f2e063caa01cc7190e3600047ef805d1f4a0414027804711ce2484013910b002e43fc01e8517157e3cac03a8089221e3dac2b1985a804f017401e803b0072009c7b58065002e43fc11b80ba807700e40138f6b0076440c0328f2b002e43fc01e80011fbe015cbec81c90ac6403c0eb910f030e444a01cc03d004e3dac01d910300023f7c02e8fa50e321c5c2bf859b222618bc27389cf126a28d2013c7190e3600047ef805d1f4a0414027804700ca3cac04488e7125a2454472803b220600f402b8039146a5dfc6ac861f09b60b5c0c7825d048a424c1299649004e41a40288269216a042486c403980023f7c02e8fa5020a013c023806500723caa01dc0651e5600047ef805d1f4a0414027801721fe011c38d8719093a01bcbf5861f00763dac0448b7e807700ec00b90ff093a0194795803d0c72444c03797eb0c3e619c88780f33156150c03d403b80ca3cac01e806f01c200ec81d407b80ba3e940008fdf146a24b4378890920765fe40e4900e80df00047ef805d1f4a0414027803d008e15fc2cc8f6b00730364044803880cb005c87f97050079016602c84e280c31c5c38a806880bb017400b80ca80bb00f400b90ff00023f7c885805b00ba3cac030910f2f36440c27f801b0356273c81d893503f2019202ec05d00b600f400b90ff00023f7c12881a70336440c81d900f09fe07c400d406381fe02fa030c70300c240ea02ec01721fe183c88781bb00ba3cac030c0a500b6013c0008fdf008e1c6c38c810d0116239c496804080bb005c87f860f221e1c0c0d3903a80b7187c01e801721fe000402e8fde809f00f400b90ff006a00dc0198fa520d23cac0d3903b00b6442c027860f00c501763138629222602f4881404f802e43fc01e80351f4a00dc83480331e56016c88580f90ace1c5c1b1851700023f7c1288235092a580c881804f0c96445c31490d9110e2dd202dc0f90a2e05a430582350099016630f8586807b00f4085903a807b005c87f80592216146488380011fbe011c02b871b0e3205b402d900f021a0184795803301ca022c47388e5123e241c01e8f6b01de013412e805d11f63e9427e97f92c662c4c881403d80023f7c086803c80bb1c6438d80011fbe016c807810d00c23cac01980470116239c4ad910701ca005c87f80592216146402b807b04ba23ec02e850b222d018603081a71f49018602c910b00c217a4037861f002e43fc28c8785014501be000964f1fbd018600b90ff00b26004885405b8332441c382910e80b31c2c883403d81be005c87f80011fbe011c02b871b0e32239c01c892d0afe161409e91030c3e550201cc71b0e32164200dc7190e2e18a427140178e321c5400b801b221614140bb84b91f4a016c00d910b0e2a1c6400b8505097617ac88781771f4a00047ef8717033e403c086803d0072440a01ed7ab2d06025201cc03d002e006c88581771f4a1c6438a85050972150c25d85eb221e06ac81d80011fbe067c807810d0072011c02b871b140e14442fc8f6b0b863cac08d808f01fe239c47290b5122a23ec48388d5061a356201ec0170036442c0bb8fa50e321c5428284b90a8612ec2f5910f035640ec0008fdf033e403c08687170afe00448818a070b2a3dac88986272c09006e00b87190e2a00f4883851d00b240ec0b6806f007a441c28e8059207605b407e804d04ba006c7d2850709f6018488b910312b6040436a894f21b20764834405980363e9401e91070a3a00047ef805921b205bc58c405980363e9400b80011fbe1c6438a8059221e17c425d83db2c56593c2839103072e187c88b942b2125016601e9107002e3bf438c8715011a3cac02c85430ad2157425c8507222e02bc22a847308ba42d487d8201019902be38c8715002e023479580590a8612e427d9103007a441c00d8fa500023f7c08289e9128212bc2518f6a80b3038401e910700023f7c00d8fa5020a00e402c850709f6445c8819987140e42d47b58473095e1232046c03d220e1474b3a405980023f7c02380570062) (q (ReplayFast.packedGroup 6 0x98c8428123215500b6025805500f6187c3978ff68053003c38c87170a0200a40168f271e7a064450c89c509c6006c30f872f1e1d00b60168501009600cc070803d007200fc132826b211e048c832403f8096140401c805500f6187c3978fda807b0384019803f005b055c0ac90e8805300a401a8033007a00b40ad8041835240da01ec03d007f0174874403d8a02012c0d49037007309c4b8a8190805300a401ac1a91e2d00a606c8029005b06a482640298a021c6438b81a9206e3d640c88a19138a138c00d86231f9607a482a40118a02012c38c87171e66437c898803304e2056c0c88a191442271403384e3003603843118fe32086074c89c400f81fe02fc0848517226206dc0d48010801b3eb478585170066003c01a9803099e3ec4016800d1f4200a47e180391f3a0424029811f1f6e3e447c4817d01c201ec132826b007900e6280804b00661c6c38c87170e2a038c13780391f2203f416a816b009a3edc13e8f950556089c4a68957129e271451088fb09c619643c5403984de012c01c8fb702b201ec02a8f890c3e660a01cc26f0a02012c38c871702de00e450c8a21138a019c271814b0c3e05147c4403984de0182014cfad001a3e84c018fb1326602d428b8ef50e361c54b0181011f2a3e4407080391f3a00a4133822712aa27344878041007d00e61428485157a62ec18e80cc801b600c7d8804b016a00cc28b80391f3a03fc0328fb709fe056c0378fc330da580c55e8f950afe09a400689c511de016c0708f9080df064450c89c5001a15fc2e1406580723e74c018fb10066145c16a8f9101c2055ccc38fc300bb09c4027c04b0e2e1c54280806e8073600c7d8804b0066145c38c871701c609b40278fb705aa3e440ab80391f2a580c7e1850100ce273c27084e30afe187c274403988e6055c13680e330063ec40258517099e00bcc9980b500663bd438d87170e2a0aac113894d129e25444ac897711f6242c190850114b60b5c7e18f8d30da1ce402e8f8902fe3e6413c82550ebe04d41048fa905ba00e202ec2d700ba29dc7cc405d85b207747d4404f84da038cc018fb1009600cc38d871509fe056c47d8067129e28840c88fc32c0600a41138f94806b003c28b8f0b0a8600d47ce805d1f2203f416a8fb700ca3e8413680751f8601fc7c4898904fe013a03fc15b04da038c2a180331dea1c6c38b871500f63ec424e875d2ca608fc7ca82ab044e25344a88959121605fc0568f991e9a085c17c85d680f7011c314805480eb056c13680e300661c54286819114362884484894f00ce0fcc02480471f2a3e647c4827302be08b2032c0fd0a863c2c0b5804d04ba01d202ec56300b900d62b18fbb001e02d428b80351f6201943848f9080cb3bd402984891f420b547db84ff0dd63efc0e98f890036273450081911f8601b411c96e6806b158c7dd8517093a00d431c8fbf0de20b547c840358ac60192007c00f006a01967db87011f7500f67ca99351f31003e01e800f1f62130401a806480eb03f4026827d009f013c7ca40658c723efc3778fba801f003c0328f9080df019c51088830f15019601a805d8e123eea01fc285012e00fc0b78f891f6e015e27f801a80a30b6c125404f8e361c54027400f89b200f426685650a2e3c2c38d87170e2a03f40078fa100a60404243816b1f3a3f0c02688f104de140413e8f991f2a0aac3098227059e25344ab87bb12b228843b5824b0f120c546f4400f809613342ad8565006a145c0078fc300a23edc27f815b00ba016c4e2805680bb09b4c308f9c80b700cc77a818f11de3d340718f9d0912050c066405797760032028c5430e361c5405080831f3a097413f8f95009f0aac1138951121602c2007c7170e2a1404138804f03221e247db800f2cc9013e2808fbb0e321c5c50c89c509c6187cbf787011f6d00f6785803d158e3e72020c0f3196a3d3201ec03d1f2a0aac020403d807a3f0c13785170e361c5c02082a730ca0a842e08f911e9a15fc044804f04223e6416d96191236092a027c1131f4211cc0ab83fe80830a842e08f4d0afe031a01ec03d1f2a1cf403e9686807b00a4071871b0e2a099c1138951121602a4044803985423d3201ac03503623e4201ac6030e1e3eda014c2a7055604b47ca400d8e321c5c27f84e0800f0004003970503663eb2003c001001a17a401c8567016a04ac12881a1092a00a4c1d82a705820b1400e8417035a06e43488007006a17b4354904d08f2432a01ac0350e361c548af90cf20fe451c828815509fe039c133804b295d001e01c8567034217a4095802930760b0400e8417035a06e424a80b50d22010408380350c9e01448288f05007a001c0278f7e80a3193c01c8567034217a4095802930760b0400e8417035a06e424a80b50d22010420e82c5054e094438d87170e2a01448239033205608341338057044e41644ab850100fd014601c85e9025600a4c1d801d0ace12540d080b503721a4420b86a90c9e0b040d68041020e00d401e84791df63d8c003804f8b3a02ea020c5e9200e3fec45090208073010401c81b9226a17b489885e9006a1c6c08381ad208600f47b8804f054e0b1420e841720e208341df90de809f3c042af856d009e42f40a1957906d1013e821851d01ce013c7f181f9125619bc49f816f136e11cc86f404f8a3a608201ec71b0e32) (ReplayFast.packedGroup 6 0xa4819804b009e432a014c0330a3e03f4026827f20c2064c0149006809700cc0a6804a80a700cc0a6816902ca432c819804b81c201ec860979b007d01160ce9006807b008c4ad894f04c61c6c38a806d02d2059401e8f3d209a011422a809f054e0af4113907a808b008c4ac893f029a50fa01ec02312b226444ad894f072e098c0a68039802e00f404f401781fe1c6c38a82a705860adc15e82271e3640ac77c803301c201ec83a849d03821d7411f40118e361c5479980330022437c00b90bd00da051c0b4815d02ca44c47f1904301c200e484c8263072e008c4ad8959129e264401e809f054e0af41139070807b11542ba403980da05747f181692262051c86f812320e209a403d83312255008e1318022802f00e400890df002e3f8c0ce9017010e227a011c71b0e2e0e7a00bc15d007a004486f889f127e25044ac89090022437c13680e30a3e1c6c38b8a5b2ed241c4153838304fe57dc026909901e6092c16d8f708023147c0ce837b02ce02140808285202e01b406b80f3208642f47b8801131523f8a008c045011600cc38d87190296004c086893f120e239ca1f9769122a0c3c3ee400f8002001c006871b0e32003c0118f33217a00cc00891310352410c0ce81b7202e44d404580171fc6011c02c4017a26a101400b403d833a405a008c011007306a48214011a27a14341378f330e2e1c540ac801121be06741bd901700d244f413780e30066286450d8a21002624240338fe314b60124a229071076e4262008c1590a1a193c79980e300660e8c0c880390022018450d8049008a44ac0ae890921323dc428880f3009a076c139901714b641c2011c001000e0034011803d035206dc02d8f16807b145c0008007001a00ee0278f3c8047145c0008007001e0034011804b021e00ec02990b121d2182c0db819d319202d416a97c921da402c20e838308261a3c81b90f320ca19d423c803c80a70dec0db94450352182c029904c8077193c0d481b7007601fc82c403b807600fc819403b84de01940ac90510e5e187c0ac850d0e321c5c38a865f0dd61e2c82a8a1900ee00ea032c26f01c600cc03287030dee45ac03b81e90e5e451c049861f00a9019682886eb0e5e415430f807703d2411c22580548097012c03281a9033a023403787031f9501be03787031ff501be0a7804701c600cc38d871901160434473870300de4162046c7032065021e009893e80df143413788fa80cb012c28b81a9009e00cc38d87191fda4134023819d203e022c02cc013021a23a4483893b142a0b7a025c04b036e145c027915e809700cc0d481b705ea4144867916f1fe205640ce826f0a1a011c810801311dd008e0008007001e0034011804b0c9e01640d480332066038c7e5804700dd0166000804b000206dc01983a302b60384381806522dd012e025819d00b2020e07090cb1fda407c2398013127e10d2025c3a3006606740d48ffb28724164819904d1f96022c00980e30c16011c0a6890711de02ac28085433006411a011c04b004601d60ce81b703523fec8199051209a182c05a97c9288a1a3c82a841d0706104c33a902b08ea00f61558c148047008c0ae80330a2e056c0ce81a91ff64164819819101c6286c01e8909008a5da47ac82ab01e640ac139804c8097055c0708033036e016403a826d08e601fc041915f0de2458c03b914300961404a49408382ae1c0c37b803d22d6012c03b914680ff459c381916e80eb432c01fc703219d008e28b8023035240bc0db90a50e0600b602790a080470e8c5818033009200b41c19445033a06dc0d4860b004640cc071806e80470124019871b0e2e03840ab802300ea00f401f90cb08e6079c8918391049a257c0ff40758e06459a01fc15700920e8c019803f007a022c8658f7b08e60b6c54f402d809205741d180330a2e0a1c026898901ae03cc02c802d00df4164826815b007900b602480330e361c5c0ab805d007a4354842802d1f09017638d8717219641ec7bd802d88e60aac0bd4023a2de00f48af400f801a008c28e800f009e44f2007c00d005a003a014c08b00b9003e0148023001e016486f912b0a3a03fc0b4820b213202e413d90710066067480b808b00ba3f8c087963e80bb012438d87190e2e05fc08698f880b31474027402d801a00a401181a902d202e428e800f005a013c86f402d8a3a00b4821804f8c1661aa016c03304ba03840ab804e8053008c0b480b904f6097428e80ff0416003c38c87171e4e3ccc78f8f1b0c16067416a8f131e2e055c0148f370a02016401b80490e2e1c544e689c5091e23ba014c717315a5b6430f8f0f03f263f40bf4023801e00a401680231e7a3ccc01a8f372f36016e3818f40804706a402e802300de016c387904680b7190c02d80bd208501be0db835080bb008c898914300ba1274b17916303521bc48264023835200cc011914321c63f9c823850d088a011c0708038804700cc02d90431f96413481b8023093a011c0c8803d143203640098f591ff61664c1384d501320bbccce4061a1be01847f14065a1da3fc4030c04700790176898979b22bd016e38791312f36014e384915e807f402c80f803d8a1a00e2016c029227a459c8a7979b22de06a438190588027011c019871b0e32004a014c00f00523d1c8b390f70066056c01e802d01c206a482c403d84d2)))) (q (q (ReplayFast.packedGroup 6 0x6438b88171d9e232ccdf822e804f0c1c71381bf184e38c4362852b06465122011c5e70bb500562f48014803f1a7400f401b8d7a08aa00bc23b14c1004e44783d680231b14279400f911e131a006c00d0e121c1496d400da5be1c449d5400799f617d46654003877267041c34001800e0004006800f0022000c009815d00da005c01190b0802f004c00d8f27008205740138f6701e601ac13f9065002e00d2013c02d01c61c6c38b80890152242c4a8895d004e41940148031211d009e38d8715004d00b615382ab00724192011c37b050a62a200dc37b0591004e28f871b0e321c5400d8047004600b4017819d010a04047fd80f31e2e022c009810d1eb200cc474894d122e56a481780292056099c2e2402f805a1c6c38b87151e4e40dc07e8165024e01ac847825d04fe41941558227129a2564009824b20160b6c0e48f66805b00b4858903702ca01b2016c167020201b481940238036147c011802d1e46018c793402d8a3e0384016819d06f6059c042806d200e004c49f843508aa5d02016d0b100da05a487481b70e0643b2011c71b0e2a039c011803704ce00bc1558017044e2544485802d006b0674805402d8a3e067404280f3005900be023851f0e361c64793819d06f6059c0428f1301e60434783808f11ce2454ad48a291e3e3cbc23d97f08047147c0118f271e36021439e807c8047039c0a5851f033a008c153802f002624fc483843505be0c5c2a18045009e04b483d402fa0163ffc1bd8aa68047067428f802320163ffc01a837b010a1cf4c40895b01e600bc4848f552d6a150c05640358a3e1c6c38b900b1ffe021401480f320063d54018c26100a1008e00989072ed5006e28f8fdb1e1e06741bd8167010a04047e3806d01e63f2c7eb8f51002e3f3c0148aa71fa60a9c58540178e361c5413382ab2c76296a001c0110006005c00d81a91f95006e0ae806d003606a4819401b82ba01b438d871504da00d400d8353035201d402c815b0062008c15582272c722352018c51f0e361c5c13f873d310200a4553804d005e40bc15380f32d6a01240538f590a8658c200dc51f0e2e1c5400d8023070609fc39e9881042a084ca2289891a1a00bc30886011dee5ad4099875b047d008e0d4902a8037038c136815d0a3e1c6c38a82ab045225344a889591216006c011827908de26240798cb51eb1008e81781932ed2400a00dc26d0e361c5c126824b07220b6c00d81d103ce3d6200dd03f039e3dba00bc51f002e06dc7a0804f0e063cf200bc0170036008c0ae81b700da00fc0ab826d0e0600c201cc383154d00c60db80e100664294018914700ee1bdc8b540318092015430f872e804700c400b401b802e00a400d8023006306dc3818ff08047038438d871502ba01b423780f3004606740db803f0556089c4a8890b2ed600b665a8f5480470574036802920c23be40708033113e250c445818d20e9006e134803b1f9e05740364017802e09741348263007200a401d8fcf022241ea00bc51f0036005c014804f01c21c6c38a8fed20f60574036846f219603cc1558f7b044e0224b1b401b8e361c5c011860b1fda057403690cb08e6067480f808b003600b413f8aa700d60a9c079817b1ef500b6865805d20f6079c15580432245006e070801a8047038428f804f1fda0574a22806d00370d4c1c1818100ba079c89140178a3e00b2001c0110a3e008c0018017003600e4018802c807309a4136905d21160e0c15e8aa680630534022819d2005006e0088003002e006c0a68029007a00ec28f8039008a0384019807b01c200cc0a680470b621e843d1879b0dee1c0c025847300a60224a1f803107fe19542c689d9016d014e0298f7f03c24082029d79b0ac6452cc2e8f7480974304bcd90ce808b038401980470e361c640458013021a23bc473892d0caa07e201cc139007205c40278082807b03fc0254039833a013c80f401b8052000c00b80e1007201b4237803b01e600f4239801b20da3d74040825e803711cc0708033029a011c28f871b0e2a0aac113894d129e24ac009897711f60c84029801b008a3bfc0c6405380a60b740278f7a80a706748094045808e05344a788fb129a24ac03d801b223900f685c845d0726291c022403b84d209b4830403982d2000c00b870f224611741c98a47033a407a00dc6550281005e0118003002e05348178029205609a401d807902d2413400d9033009640fc1c9803d1322253401c403d9dee27140c68057208d006e014902b0e361c5400d403b805240ac38d871500da40cc00dc2ab044e25340098058802f1c6c38a80fd02ca01b4237806b2116097413f905d0556089c4a680130326400a001c0230a3e3c7c13c80031e2e03f40b2804c8007147c01d81fb00463c7c0148f1b04d200dc779814d007a3c8c07f804b1e5e0e4c001805f01b63c1c15982c3056e005c04e894d1e6e271400d404b88fa073201ecef3029a039c03d818d1e6d00a61c199a880071c6438b80291e6e13fc03d862900066072014cef30319008e0a6851f04c60e5c0118959132200f4014804b03523c5c23983b5009e221479e404b8046258428f804b00a601660ce81a91ff5014e01980470e361c64045810d11d9012e019802312b2098c0a6804701c623bc4c8839708e60ed4027819d027219740414029807a098c28f8f2300a6) (q (ReplayFast.packedGroup 5 0x16dc772812f040a004476486df0d660ca2008c86d00221c044ee400f801623740068af68017237417d800b0166238c0078df30026378c00ac6df030a1a32009c71711c602cc00e8c1d0f9a002c3f6888f0a561b140098d79051a00644a38dd51bba215435d86e503c9003e00e8c1d0f9a1fb4aa588730ffa677c4f786c10dbe15bcc2c80051bba109c2278de3190616f41998d351af214ac2e8828b001e0864b5783ed13460ab447a90cb20661c0ca0c400f8b6e1fb42bf996500e2615434a837f0b82454c007400b85f602cc4718dcb003a002a009d481081e51dc6e19409049253146f640099316001e17d8003801a231c001818b002a59dc1954003acee001c0019964800f004c003841b281200742a1818b001a1564cdb8449040a170433294bb269e1b0446e95c50012545468784250c2500266c78cfb07da30ea001c013000e19c420d86990a86062c00695af0ab266dccdf8449040a17043328799082a52ec4c2800313ea2374102934f06a6571400483cb08b2067c0ef81e30f660a8c0108a8d2bb210cc1664007acee004c2a1818b001a005c00f801b0d6a0b44cc699490b8219941b9848111ba001cae283ab27261c149cd401bacee005c006818b0035007e0c5800d32ca1ad400dc1a511ba17d46cb4017801a67bc46e8d508027062c00999c7001a23746c0401591ba0032009c00d2cee671c0df85f511ba34fa006c241003a106ca048205001a009c10c802533de59dcce38013034a389c6248ebd051a0fb4014830b1569004e006841b281259dcce388cb002a004c15440158ab20094cf7967708360074ce38aed0045004e00a8edc801b106ca049677003a671ccb182410f56004c0068c27187a184c2dc884d298a007c36086c7188651ec62f40138482671ccf78e270b72005c00e802b11963b2a006c025051a658c3e287ab0482003420d94092cee671c01781bf1c62006c6a08715109a64fc0098e40805f0904cf79677338e0c1c20d9409003a16e400b802b005e1b1c74d8edd006321340e5402f91961032016ce9b1dba54fc75b401784820094cf7967708360074ce38022801b67bcb3b99c7004a106ca04801d32ca005c102830728120034c258c27189230f40e58612801b22a4006832d14da147409440298446124c9868427101a60f2013d45d2d9e125a012d677047a364420d94091b422134ce38d8333de034c6cc4023912250240128307004e381c72c8e491862397c293828d298a54fc12c86c10046394c3f3947a804f0c1ca0480250fda009c0148c4904b630f2014c89128120a3401487ed1d0e069438a800f119639d4cdb8e9a80531fb4a0484eb1d7a) (ReplayFast.packedGroup 4 0x54cb3802332da00042d98525005a54fc00b8d128003004c720800119d9008ecb386b5328e007400a952d00e5006e00a82070006006c6e684210d6a66c40c298552dc2080c6ef834b1bde670c6ec4021986a0c6c734401f84ae337a00dc00319ca0066005801786a6006400088e10006005c0028d76802f00740158003089e060c20783df03de5554c8483bf06fe199435e8333097a17049b693930bfe0c9a000c005003e238400c801b054e00ac1f6834111220d4c42280031b92376c58a8b1110ca1b2401086df1bc214ac2e8843f02ea05cc0118df10ffa21cc01287190e36239448f800113da102400b400180061c546f58dc90d92195c4328633069a13643b695f7324a12a40688dd32ca21aec9f6800115d2370434c9156804b174443283411122211441094ad08125aba011c5d110ca1c5ca9d83608043000c470801900360a9c0158dc9003e376c364865706a60d0444888452a9637c40d184dd1ba6215435d82c7077e0c9c9c8401f91c200641e48003000a64fc18187ab0cd1006e00188e1003a001460d40198006341a00bc341103d004e2aa8d86802306144b9400f800a374a006c0031bc623746f0400b8482001646b8005001e002c46e800d0fd21fbc7728ea3196d0016007800b11ba003418099b7089239ac75a800513de))) (q (ReplayFast.packedGroup 3 0x5e0008e66802b0004659401380023bba008c0011bf1003e0008dac801b0004762400b80023b82003c0011c79000e1808001947600040018011001d00060009855000e006410c40078002615400b85e9000623840094001800e28ec000800c800f001c00585e9000623742cb4007800e562400a85550d32006c01880033012630a00dc2af000f001451d8006802b000c0028a3b1b81004ea4087348023587400c8003003d001e001801919bd000600088af000d000600886b5030a4fc4cd886b5003a006c00a8207000600047258e551c12194435185c1046200849e4936f28061ada000d9b1003600541c799b1328e) (q (ReplayFast.packedGroup 2 0x902001c001003e11244f7800b0006005c00d801f0d92112400782d30042008c00a966f0dbe003400385d1003a2b5a011c7f310e21ac41238a11142e4fac47b898f315d00060008240800f0034003801b002e1064005400180026732010c0010231007e00082e8803b0004269401b80023ac200cc0011ac9) (ReplayFast.packedGroup 1 0x143ab8003003e112400040038006567c00440038032001c2aa80132b9e000a003c01111c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36862 : (runProg 6 (evenMask 217) (s36862,get4 s36862 0) p36862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h79 h91 h112 h120 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36862 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u117 Z2845 117),Z6238,(R u1 Z4 1)⟩,⟨(R u79 (R u78 Z785 78) 79),Z3756,Z7009,(R u79 (R u78 Z785 78) 79)⟩,⟨(R u78 Z1529 78),Z5102,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2171,Z5652,Z2171,Z2171⟩⟩,⟨⟨(R u68 Z172 68),(R u64 Z3069 64),Z6386,(R u68 Z172 68)⟩,⟨(R u68 Z1013 68),Z4187,Z7221,(R u68 Z1013 68)⟩,⟨Z1638,(R Z5243 u120 120),Z1638,Z1638⟩,⟨Z2319,Z5766,Z2319,Z2319⟩⟩,⟨⟨Z384,Z3355,Z6538,Z384⟩,⟨Z1177,Z4426,Z7480,Z1177⟩,⟨(R u4 Z1828 4),Z5381,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z5922,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3566,Z6734,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1330,Z4628,Z7691,Z1330⟩,⟨Z1981,(R Z5528 u120 120),Z1981,Z1981⟩,⟨Z2679,Z6086,Z2679,Z2679⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z2929 57),Z6277,(R u65 Z26 65)⟩,⟨Z879,Z3799,Z7074,Z879⟩,⟨(R u78 Z1545 78),Z5126,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2190,Z5681,Z2190,Z2190⟩⟩,⟨⟨(R u65 Z219 65),(R u64 Z3174 64),Z6429,(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),Z4252,Z7301,(R u117 Z1065 117)⟩,⟨(R u65 Z1694 65),(R Z5288 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2356,(R Z5793 u124 124),Z2356,Z2356⟩⟩,⟨⟨Z456,Z3413,Z6578,Z456⟩,⟨Z1203,Z4468,Z7526,Z1203⟩,⟨(R u68 Z1864 68),(R Z5415 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5978,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),Z3594,Z6816,(R u78 Z686 78)⟩,⟨Z1367,Z4692,Z7733,Z1367⟩,⟨Z2021,(R Z5574 u124 124),Z2021,Z2021⟩,⟨(R u53 Z2726 53),Z6125,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 Z2948 57),Z6314,(R u68 (R u65 Z65 65) 68)⟩,⟨Z916,Z3854,Z7118,Z916⟩,⟨(R u79 Z1582 79),Z5156,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2228,(R Z5706 u124 124),Z2228,Z2228⟩⟩,⟨⟨Z281,(R u64 Z3266 64),Z6465,Z281⟩,⟨Z1116,(R Z4318 u91 91),Z7423,Z1116⟩,⟨Z1743,(R (R Z5324 u91 91) u124 124),Z1743,Z1743⟩,⟨Z2401,Z5830,Z2401,Z2401⟩⟩,⟨⟨(R Z518 u15 15),Z3470,Z6630,(R Z518 u15 15)⟩,⟨(R u57 Z1242 57),(R Z4540 u120 120),Z7599,(R u57 Z1242 57)⟩,⟨Z1919,(R (R Z5451 u91 91) u124 124),Z1919,Z1919⟩,⟨Z2607,Z6013,Z2607,Z2607⟩⟩,⟨⟨(R u78 Z702 78),Z3639,Z6872,(R u78 Z702 78)⟩,⟨(R (R Z1443 u91 91) u124 124),(R Z4714 u120 120),Z7805,(R (R Z1443 u91 91) u124 124)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5594 u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u117 Z2751 117),Z6158,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u57 Z3000 57),Z6353,(R u4 Z155 4)⟩,⟨(R u4 Z976 4),Z4126,Z7158,(R u4 Z976 4)⟩,⟨Z1614,Z5192,Z1614,Z1614⟩,⟨Z2266,Z5741,Z2266,Z2266⟩⟩,⟨⟨(R u4 Z345 4),(R u64 (R u48 Z3283 48) 64),Z6502,(R u4 Z345 4)⟩,⟨Z1146,(R Z4368 u91 91),Z7451,Z1146⟩,⟨Z1788,(R Z5349 u124 124),Z1788,Z1788⟩,⟨Z2444,(R Z5864 u120 120),Z2444,Z2444⟩⟩,⟨⟨(R u68 Z580 68),Z3505,Z6674,(R u68 Z580 68)⟩,⟨Z1308,(R Z4580 u124 124),Z7654,Z1308⟩,⟨Z1957,(R Z5502 u91 91),Z1957,Z1957⟩,⟨Z2648,Z6050,Z2648,Z2648⟩⟩,⟨⟨(R u79 Z745 79),Z3689,Z6944,(R u79 Z745 79)⟩,⟨Z1498,(R Z5069 u120 120),Z1498,Z1498⟩,⟨(R u121 Z2123 121),(R Z5628 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2787 117),Z6194,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z2868 64),Z6246,(R u1 Z11 1)⟩,⟨(R u78 Z796 78),Z3778,Z7020,(R u78 Z796 78)⟩,⟨Z1533,Z5113,Z1533,Z1533⟩,⟨Z2176,Z5662,Z2176,Z2176⟩⟩,⟨⟨(R u1 Z176 1),Z3076,Z6396,(R u1 Z176 1)⟩,⟨Z1023,Z4202,Z7242,Z1023⟩,⟨Z1646,Z5247,Z1646,Z1646⟩,⟨Z2334,Z5778,Z2334,Z2334⟩⟩,⟨⟨(R u1 Z395 1),Z3373,Z6546,(R u1 Z395 1)⟩,⟨Z1181,Z4446,Z7486,Z1181⟩,⟨(R u4 Z1836 4),(R Z5394 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z5954,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u78 Z633 78),Z3574,Z6749,(R u78 Z633 78)⟩,⟨Z1337,(R Z4636 u120 120),Z7703,Z1337⟩,⟨Z1990,Z5536,Z1990,Z1990⟩,⟨Z2689,Z6101,Z2689,Z2689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z2934 121),Z6288,(R u65 Z30 65)⟩,⟨Z888,Z3805,Z7078,Z888⟩,⟨Z1554,Z5136,Z1554,Z1554⟩,⟨Z2198,Z5685,Z2198,Z2198⟩⟩,⟨⟨(R Z249 u14 14),(R Z3207 u128 128),Z6438,(R Z249 u14 14)⟩,⟨Z1087,Z4272,Z7326,Z1087⟩,⟨Z1712,(R Z5300 u124 124),Z1712,Z1712⟩,⟨Z2365,(R Z5803 u120 120),Z2365,Z2365⟩⟩,⟨⟨(R Z466 u14 14),Z3420,Z6594,(R Z466 u14 14)⟩,⟨Z1210,Z4493,Z7535,Z1210⟩,⟨(R u53 Z1881 53),(R Z5430 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2573,Z5986,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z690 78),Z3602,Z6826,(R u78 Z690 78)⟩,⟨Z1397,(R Z4697 u124 124),Z7754,Z1397⟩,⟨Z2026,(R Z5578 u124 124),Z2026,Z2026⟩,⟨(R u53 Z2736 53),Z6133,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u57 Z2952 57),Z6322,(R u4 (R u1 Z91 1) 4)⟩,⟨Z938,Z3868,Z7124,Z938⟩,⟨(R u79 Z1589 79),(R Z5169 u124 124),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2238,(R Z5714 u124 124),Z2238,Z2238⟩⟩,⟨⟨(R Z306 u15 15),(R u64 Z3271 64),Z6471,(R Z306 u15 15)⟩,⟨Z1122,(R Z4334 u91 91),Z7430,Z1122⟩,⟨Z1750,Z5330,Z1750,Z1750⟩,⟨(R u48 Z2406 48),(R Z5835 u124 124),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u4 Z548 4),Z3481,Z6638,(R u4 Z548 4)⟩,⟨(R u121 Z1270 121),Z4548,Z7619,(R u121 Z1270 121)⟩,⟨Z1937,(R Z5472 u91 91),Z1937,Z1937⟩,⟨Z2611,Z6022,Z2611,Z2611⟩⟩,⟨⟨(R u79 Z733 79),Z3645,Z6886,(R u79 Z733 79)⟩,⟨Z1447,(R Z4722 u124 124),Z7833,Z1447⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5604 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u53 Z2755 53),Z6170,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u57 Z3011 57),Z6361,(R u68 Z160 68)⟩,⟨(R u4 Z984 4),Z4138,Z7170,(R u4 Z984 4)⟩,⟨Z1618,(R Z5209 u91 91),Z1618,Z1618⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5749 u120 120),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3321,Z6513,(R u4 Z352 4)⟩,⟨Z1157,Z4386,Z7459,Z1157⟩,⟨Z1799,(R Z5360 u124 124),Z1799,Z1799⟩,⟨(R Z2448 u112 112),Z5868,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u68 Z587 68),Z3531,Z6682,(R u68 Z587 68)⟩,⟨Z1312,Z4586,Z7665,Z1312⟩,⟨Z1964,(R (R Z5506 u91 91) u124 124),Z1964,Z1964⟩,⟨Z2661,Z6058,Z2661,Z2661⟩⟩,⟨⟨(R u79 Z749 79),Z3713,Z6964,(R u79 Z749 79)⟩,⟨Z1502,Z5074,Z1502,Z1502⟩,⟨Z2136,Z5638,Z2136,Z2136⟩,⟨(R u53 Z2807 53),Z6206,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z2879 64),Z6254,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z3786,Z7042,(R u65 Z840 65)⟩,⟨Z1537,Z5117,Z1537,Z1537⟩,⟨Z2182,Z5667,Z2182,Z2182⟩⟩,⟨⟨(R u65 Z202 65),(R u57 (R u53 Z3123 53) 57),Z6406,(R u65 Z202 65)⟩,⟨(R u53 Z1041 53),Z4232,Z7273,(R u53 Z1041 53)⟩,⟨(R Z1655 u128 128),Z5263,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2346,Z5782,Z2346,Z2346⟩⟩,⟨⟨(R u65 Z418 65),Z3380,Z6554,(R u65 Z418 65)⟩,⟨Z1186,(R Z4453 u120 120),Z7509,Z1186⟩,⟨(R u68 Z1851 68),(R Z5405 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z5962,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u79 Z641 79),Z3581,Z6785,(R u79 Z641 79)⟩,⟨Z1346,Z4673,Z7715,Z1346⟩,⟨Z2004,(R Z5548 u124 124),Z2004,Z2004⟩,⟨(R (R Z2714 u120 120) u124 124),Z6109,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z2939 121),Z6298,(R u65 Z34 65)⟩,⟨Z899,Z3827,Z7085,Z899⟩,⟨Z1560,(R Z5145 u124 124),Z1560,Z1560⟩,⟨Z2210,(R Z5695 u124 124),Z2210,Z2210⟩⟩,⟨⟨(R Z254 u14 14),(R u64 Z3221 64),Z6449,(R Z254 u14 14)⟩,⟨Z1098,Z4293,Z7368,Z1098⟩,⟨Z1724,(R (R Z5307 u120 120) u124 124),Z1724,Z1724⟩,⟨Z2382,(R Z5812 u120 120),Z2382,Z2382⟩⟩,⟨⟨Z476,Z3427,Z6609,Z476⟩,⟨Z1229,Z4506,Z7555,Z1229⟩,⟨(R u117 Z1903 117),(R Z5438 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2584,Z5994,Z2584,Z2584⟩⟩,⟨⟨(R u78 Z694 78),Z3611,Z6840,(R u78 Z694 78)⟩,⟨Z1407,Z4702,Z7776,Z1407⟩,⟨Z2030,(R Z5584 u124 124),Z2030,Z2030⟩,⟨(R u117 Z2740 117),Z6141,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u57 Z2956 57),Z6333,(R u68 (R u65 Z117 65) 68)⟩,⟨Z956,Z3876,Z7135,Z956⟩,⟨(R u79 Z1599 79),(R Z5180 u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u48 Z2243 48),(R Z5721 u120 120),(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u79 Z322 79),(R u64 Z3275 64),Z6478,(R u79 Z322 79)⟩,⟨Z1126,(R Z4352 u91 91),Z7438,Z1126⟩,⟨Z1761,Z5339,Z1761,Z1761⟩,⟨Z2413,Z5855,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z557 4),Z3491,Z6646,(R u4 Z557 4)⟩,⟨(R Z1282 u91 91),Z4560,Z7637,(R Z1282 u91 91)⟩,⟨Z1945,(R (R Z5484 u91 91) u120 120),Z1945,Z1945⟩,⟨Z2622,Z6033,Z2622,Z2622⟩⟩,⟨⟨(R u79 Z737 79),Z3671,Z6911,(R u79 Z737 79)⟩,⟨Z1470,(R Z4728 u124 124),Z7840,Z1470⟩,⟨(R u57 Z2095 57),Z5609,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2759 53),Z6178,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u57 Z3015 57),Z6369,(R u68 Z164 68)⟩,⟨(R u4 Z990 4),Z4169,Z7194,(R u4 Z990 4)⟩,⟨(R u64 Z1622 64),Z5222,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2295,Z5755,Z2295,Z2295⟩⟩,⟨⟨(R u68 Z366 68),Z3331,Z6519,(R u68 Z366 68)⟩,⟨Z1163,(R Z4408 u120 120),Z7468,Z1163⟩,⟨Z1814,(R Z5370 u124 124),Z1814,Z1814⟩,⟨(R u48 Z2458 48),(R Z5872 u124 124),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z599,Z3540,Z6694,Z599⟩,⟨Z1317,(R Z4606 u120 120),Z7675,Z1317⟩,⟨Z1969,Z5510,Z1969,Z1969⟩,⟨Z2667,Z6069,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z753 79),Z3721,Z6979,(R u79 Z753 79)⟩,⟨Z1509,Z5078,Z1509,Z1509⟩,⟨Z2154,(R Z5643 u120 120),Z2154,Z2154⟩,⟨(R u53 Z2817 53),Z6217,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2917 57),Z6262,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z3793,Z7066,(R u65 Z851 65)⟩,⟨Z1541,Z5122,Z1541,Z1541⟩,⟨Z2186,Z5671,Z2186,Z2186⟩⟩,⟨⟨(R u65 Z212 65),(R u121 (R u117 Z3149 117) 121),Z6417,(R u65 Z212 65)⟩,⟨(R u117 Z1058 117),(R Z4244 u124 124),Z7280,(R u117 Z1058 117)⟩,⟨(R u1 Z1663 1),(R Z5273 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2350 48),(R Z5786 u124 124),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u65 Z428 65),Z3386,Z6562,(R u65 Z428 65)⟩,⟨Z1195,(R Z4458 u124 124),Z7516,Z1195⟩,⟨(R u68 Z1859 68),Z5411,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5970,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z682 78),Z3586,Z6791,(R u78 Z682 78)⟩,⟨Z1355,(R Z4682 u124 124),Z7721,Z1355⟩,⟨Z2010,(R Z5563 u124 124),Z2010,Z2010⟩,⟨(R (R Z2718 u120 120) u124 124),Z6117,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 Z2943 121),Z6306,(R u4 (R u1 Z39 1) 4)⟩,⟨Z911,Z3837,Z7101,Z911⟩,⟨Z1571,Z5149,Z1571,Z1571⟩,⟨Z2220,Z5701,Z2220,Z2220⟩⟩,⟨⟨(R u78 Z268 78),(R Z3259 u128 128),Z6457,(R u78 Z268 78)⟩,⟨Z1107,(R Z4302 u124 124),Z7411,Z1107⟩,⟨Z1735,(R Z5311 u124 124),Z1735,Z1735⟩,⟨(R u78 Z2392 78),Z5823,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z493,Z3443,Z6617,Z493⟩,⟨(R Z1233 u120 120),Z4514,Z7576,(R Z1233 u120 120)⟩,⟨(R u117 Z1911 117),(R Z5442 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2600,Z6002,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z698 78),Z3632,Z6857,(R u78 Z698 78)⟩,⟨Z1431,(R (R Z4709 u120 120) u124 124),Z7785,Z1431⟩,⟨(R u48 Z2044 48),Z5588,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u117 Z2744 117),Z6150,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u121 Z2980 121),Z6341,(R u4 Z149 4)⟩,⟨(R Z968 u91 91),Z3881,Z7150,(R Z968 u91 91)⟩,⟨Z1609,(R Z5188 u120 120),Z1609,Z1609⟩,⟨Z2252,(R Z5729 u124 124),Z2252,Z2252⟩⟩,⟨⟨(R u4 Z335 4),(R u64 Z3279 64),Z6493,(R u4 Z335 4)⟩,⟨Z1134,(R (R Z4360 u91 91) u124 124),Z7445,Z1134⟩,⟨Z1765,Z5343,Z1765,Z1765⟩,⟨(R u79 Z2440 79),(R Z5859 u120 120),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u4 Z564 4),Z3498,Z6658,(R u4 Z564 4)⟩,⟨Z1299,Z4570,Z7643,Z1299⟩,⟨Z1950,(R (R Z5496 u91 91) u124 124),Z1950,Z1950⟩,⟨Z2639,Z6041,Z2639,Z2639⟩⟩,⟨⟨(R u79 Z741 79),Z3680,Z6937,(R u79 Z741 79)⟩,⟨Z1476,Z5060,Z1476,Z1476⟩,⟨(R u121 Z2115 121),Z5616,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2763 53),Z6186,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3060,Z6378,(R u68 Z168 68)⟩,⟨(R u68 Z1006 68),Z4182,Z7198,(R u68 Z1006 68)⟩,⟨(R u64 Z1626 64),Z5236,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2308,Z5762,Z2308,Z2308⟩⟩,⟨⟨(R u68 Z373 68),Z3341,Z6526,(R u68 Z373 68)⟩,⟨Z1167,Z4416,Z7475,Z1167⟩,⟨Z1818,Z5376,Z1818,Z1818⟩,⟨(R u64 (R u48 Z2462 48) 64),Z5898,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3547,Z6721,(R (R Z621 u14 14) u15 15)⟩,⟨Z1325,(R Z4612 u124 124),Z7682,Z1325⟩,⟨Z1974,(R Z5518 u124 124),Z1974,Z1974⟩,⟨Z2672,Z6078,Z2672,Z2672⟩⟩,⟨⟨(R u79 Z757 79),Z3737,Z6993,(R u79 Z757 79)⟩,⟨Z1518,(R Z5085 u124 124),Z1518,Z1518⟩,⟨Z2163,(R Z5648 u120 120),Z2163,Z2163⟩,⟨(R u53 Z2821 53),Z6226,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u117 Z2846 117),Z6241,(R u1 Z5 1)⟩,⟨(R u79 (R u78 Z786 78) 79),Z3763,Z7010,(R u79 (R u78 Z786 78) 79)⟩,⟨Z1530,Z5104,Z1530,Z1530⟩,⟨Z2173,Z5657,Z2173,Z2173⟩⟩,⟨⟨(R u68 Z173 68),(R u64 Z3070 64),Z6390,(R u68 Z173 68)⟩,⟨(R u68 Z1015 68),Z4188,Z7232,(R u68 Z1015 68)⟩,⟨Z1640,(R Z5244 u124 124),Z1640,Z1640⟩,⟨Z2320,Z5774,Z2320,Z2320⟩⟩,⟨⟨Z387,Z3357,Z6541,Z387⟩,⟨Z1178,Z4430,Z7481,Z1178⟩,⟨(R u4 Z1831 4),(R Z5387 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u48 Z2467 48),Z5923,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3568,Z6742,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1331,Z4629,Z7692,Z1331⟩,⟨Z1982,(R Z5529 u124 124),Z1982,Z1982⟩,⟨Z2680,Z6090,Z2680,Z2680⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z2930 121),Z6278,(R u65 Z27 65)⟩,⟨Z882,Z3800,Z7075,Z882⟩,⟨(R u78 Z1546 78),Z5128,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2194,Z5682,Z2194,Z2194⟩⟩,⟨⟨Z225,Z3183,Z6430,Z225⟩,⟨(R u117 Z1067 117),(R Z4254 u91 91),Z7302,(R u117 Z1067 117)⟩,⟨(R u65 Z1698 65),(R Z5289 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2359 48),Z5794,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R Z461 u14 14),Z3415,Z6581,(R Z461 u14 14)⟩,⟨Z1205,Z4476,Z7527,Z1205⟩,⟨Z1871,(R Z5416 u124 124),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5981,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z687 78),Z3595,Z6823,(R u78 Z687 78)⟩,⟨Z1394,(R Z4693 u120 120),Z7744,Z1394⟩,⟨Z2022,Z5575,Z2022,Z2022⟩,⟨(R u53 Z2731 53),Z6126,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z2949 57),Z6317,Z88⟩,⟨Z917,Z3859,Z7120,Z917⟩,⟨Z1583,(R Z5162 u124 124),Z1583,Z1583⟩,⟨Z2233,Z5707,Z2233,Z2233⟩⟩,⟨⟨(R Z302 u15 15),(R u64 (R u48 Z3267 48) 64),Z6466,(R Z302 u15 15)⟩,⟨Z1117,(R Z4320 u91 91),Z7424,Z1117⟩,⟨Z1744,(R Z5326 u91 91),Z1744,Z1744⟩,⟨(R u48 Z2402 48),(R (R Z5832 u120 120) u124 124),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u79 Z532 79),Z3471,Z6633,(R u79 Z532 79)⟩,⟨(R u57 Z1245 57),(R Z4542 u124 124),Z7612,(R u57 Z1245 57)⟩,⟨Z1924,(R Z5453 u91 91),Z1924,Z1924⟩,⟨Z2608,Z6014,Z2608,Z2608⟩⟩,⟨⟨(R u78 Z703 78),Z3641,Z6876,(R u78 Z703 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z4716 u120 120),Z7806,(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2078 u112 112),(R Z5595 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u117 Z2752 117),Z6161,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u57 Z3001 57),Z6354,(R u4 Z156 4)⟩,⟨(R u4 Z978 4),Z4128,Z7161,(R u4 Z978 4)⟩,⟨(R u64 Z1615 64),Z5202,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2270,Z5745,Z2270,Z2270⟩⟩,⟨⟨(R u4 Z346 4),(R u64 (R u48 Z3284 48) 64),Z6505,(R u4 Z346 4)⟩,⟨Z1147,Z4370,Z7454,Z1147⟩,⟨Z1789,Z5350,Z1789,Z1789⟩,⟨(R u79 Z2445 79),(R Z5865 u120 120),(R u79 Z2445 79),(R u79 Z2445 79)⟩⟩,⟨⟨(R u68 Z581 68),Z3506,Z6677,(R u68 Z581 68)⟩,⟨Z1309,Z4582,Z7658,Z1309⟩,⟨Z1961,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1961,Z1961⟩,⟨Z2649,Z6053,Z2649,Z2649⟩⟩,⟨⟨(R u79 Z746 79),Z3707,Z6953,(R u79 Z746 79)⟩,⟨Z1499,(R Z5070 u124 124),Z1499,Z1499⟩,⟨(R u121 Z2125 121),(R Z5629 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2788 117),Z6201,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z2876 64),Z6249,(R u1 Z12 1)⟩,⟨(R u78 Z798 78),Z3780,Z7023,(R u78 Z798 78)⟩,⟨(R u78 Z1534 78),Z5114,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2177,Z5663,Z2177,Z2177⟩⟩,⟨⟨(R u1 Z180 1),(R u57 (R u53 Z3110 53) 57),Z6401,(R u1 Z180 1)⟩,⟨(R u53 Z1027 53),Z4204,Z7246,(R u53 Z1027 53)⟩,⟨Z1649,(R Z5254 u120 120),Z1649,Z1649⟩,⟨Z2342,(R Z5779 u120 120),Z2342,Z2342⟩⟩,⟨⟨(R u1 Z396 1),Z3375,Z6549,(R u1 Z396 1)⟩,⟨Z1182,Z4449,Z7499,Z1182⟩,⟨(R u4 Z1837 4),Z5395,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z5957,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u78 Z635 78),Z3575,Z6762,(R u78 Z635 78)⟩,⟨Z1338,(R Z4640 u124 124),Z7707,Z1338⟩,⟨Z1995,(R Z5538 u120 120),Z1995,Z1995⟩,⟨Z2690,Z6102,Z2690,Z2690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z2936 121),Z6293,(R u65 Z31 65)⟩,⟨Z890,Z3806,Z7080,Z890⟩,⟨Z1555,Z5137,Z1555,Z1555⟩,⟨Z2204,Z5686,Z2204,Z2204⟩⟩,⟨⟨(R Z250 u14 14),(R Z3208 u128 128),Z6441,(R Z250 u14 14)⟩,⟨Z1088,Z4274,Z7337,Z1088⟩,⟨Z1718,Z5302,Z1718,Z1718⟩,⟨Z2379,(R Z5804 u124 124),Z2379,Z2379⟩⟩,⟨⟨(R u78 Z467 78),Z3422,Z6601,(R u78 Z467 78)⟩,⟨Z1213,Z4496,Z7537,Z1213⟩,⟨(R u53 Z1885 53),(R Z5432 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2576,Z5989,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z691 78),Z3603,Z6827,(R u78 Z691 78)⟩,⟨Z1398,(R Z4698 u124 124),Z7755,Z1398⟩,⟨Z2027,(R (R Z5581 u120 120) u124 124),Z2027,Z2027⟩,⟨(R u117 Z2737 117),Z6134,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u57 Z2953 57),Z6326,(R u4 (R u1 Z92 1) 4)⟩,⟨Z940,Z3873,Z7126,Z940⟩,⟨(R u79 Z1593 79),Z5170,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2239,Z5716,Z2239,Z2239⟩⟩,⟨⟨(R Z307 u15 15),(R u64 (R u48 Z3272 48) 64),Z6473,(R Z307 u15 15)⟩,⟨Z1123,(R Z4346 u91 91),Z7431,Z1123⟩,⟨Z1752,(R Z5336 u120 120),Z1752,Z1752⟩,⟨(R u48 Z2407 48),(R Z5836 u124 124),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u4 Z551 4),Z3483,Z6641,(R u4 Z551 4)⟩,⟨(R u121 Z1271 121),Z4554,Z7620,(R u121 Z1271 121)⟩,⟨Z1939,(R Z5476 u91 91),Z1939,Z1939⟩,⟨Z2618,Z6024,Z2618,Z2618⟩⟩,⟨⟨(R u79 Z734 79),Z3647,Z6895,(R u79 Z734 79)⟩,⟨Z1450,(R Z4724 u124 124),Z7834,Z1450⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5605 u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u53 Z2756 53),Z6173,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u57 Z3012 57),Z6362,(R u68 Z161 68)⟩,⟨(R u4 Z986 4),Z4140,Z7182,(R u4 Z986 4)⟩,⟨(R u64 Z1619 64),(R Z5217 u91 91),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R Z2292 u124 124),(R Z5750 u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3323,Z6514,(R u4 Z353 4)⟩,⟨Z1158,Z4398,Z7461,Z1158⟩,⟨Z1805,Z5361,Z1805,Z1805⟩,⟨(R u48 Z2455 48),(R (R Z5869 u120 120) u124 124),(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u68 Z589 68),Z3534,Z6689,(R u68 Z589 68)⟩,⟨Z1313,Z4587,Z7667,Z1313⟩,⟨Z1965,(R (R Z5507 u91 91) u124 124),Z1965,Z1965⟩,⟨Z2662,Z6061,Z2662,Z2662⟩⟩,⟨⟨(R u79 Z750 79),Z3715,Z6972,(R u79 Z750 79)⟩,⟨Z1504,Z5075,Z1504,Z1504⟩,⟨Z2147,(R Z5639 u120 120),Z2147,Z2147⟩,⟨(R u53 Z2808 53),Z6210,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2882,Z6257,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z3787,Z7048,(R u65 Z843 65)⟩,⟨(R u78 Z1538 78),Z5118,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2183,(R Z5668 u120 120),Z2183,Z2183⟩⟩,⟨⟨(R u65 Z206 65),(R u121 (R u117 Z3136 117) 121),Z6409,(R u65 Z206 65)⟩,⟨(R u53 Z1043 53),Z4236,Z7274,(R u53 Z1043 53)⟩,⟨(R Z1656 u128 128),(R Z5264 u120 120),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2347,(R (R Z5783 u120 120) u124 124),Z2347,Z2347⟩⟩,⟨⟨(R u65 Z422 65),Z3382,Z6557,(R u65 Z422 65)⟩,⟨Z1189,(R Z4454 u120 120),Z7510,Z1189⟩,⟨(R u68 Z1853 68),Z5407,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2507,Z5965,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z679 78),Z3582,Z6787,(R u78 Z679 78)⟩,⟨Z1347,Z4674,Z7718,Z1347⟩,⟨Z2007,Z5550,Z2007,Z2007⟩,⟨(R Z2715 u120 120),Z6110,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u121 Z2940 121),Z6301,(R u4 (R u1 Z36 1) 4)⟩,⟨Z901,Z3830,Z7087,Z901⟩,⟨Z1564,Z5146,Z1564,Z1564⟩,⟨Z2212,Z5696,Z2212,Z2212⟩⟩,⟨⟨(R u78 Z256 78),Z3237,Z6450,(R u78 Z256 78)⟩,⟨Z1100,Z4296,Z7383,Z1100⟩,⟨Z1726,(R Z5308 u120 120),Z1726,Z1726⟩,⟨(R u78 Z2383 78),(R Z5813 u120 120),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u78 Z479 78),Z3428,Z6610,(R u78 Z479 78)⟩,⟨(R Z1230 u120 120),Z4508,Z7567,(R Z1230 u120 120)⟩,⟨(R u117 Z1905 117),(R (R Z5439 u91 91) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2585,Z5997,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z695 78),Z3613,Z6845,(R u78 Z695 78)⟩,⟨Z1415,Z4704,Z7777,Z1415⟩,⟨(R u48 Z2032 48),(R Z5585 u124 124),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2741 117),Z6142,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u121 Z2977 121),Z6334,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z964 u91 91),Z3877,Z7139,(R Z964 u91 91)⟩,⟨(R Z1601 u91 91),Z5182,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2245,(R Z5722 u124 124),Z2245,Z2245⟩⟩,⟨⟨(R u79 Z327 79),(R u64 (R u48 Z3276 48) 64),Z6482,(R u79 Z327 79)⟩,⟨Z1127,(R (R Z4354 u91 91) u120 120),Z7439,Z1127⟩,⟨Z1762,Z5340,Z1762,Z1762⟩,⟨Z2415,Z5856,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z560 4),Z3493,Z6653,(R u4 Z560 4)⟩,⟨Z1288,Z4566,Z7638,Z1288⟩,⟨Z1946,(R (R Z5485 u91 91) u124 124),Z1946,Z1946⟩,⟨Z2623,Z6034,Z2623,Z2623⟩⟩,⟨⟨(R u79 Z738 79),Z3674,Z6915,(R u79 Z738 79)⟩,⟨Z1471,Z4730,Z7843,Z1471⟩,⟨(R u57 Z2100 57),(R Z5613 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2760 53),Z6181,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u121 Z3036 121),Z6370,(R u68 Z165 68)⟩,⟨(R u68 Z999 68),(R Z4174 u120 120),Z7195,(R u68 Z999 68)⟩,⟨Z1623,(R Z5231 u120 120),Z1623,Z1623⟩,⟨Z2296,(R Z5757 u120 120),Z2296,Z2296⟩⟩,⟨⟨(R u68 Z367 68),Z3335,Z6521,(R u68 Z367 68)⟩,⟨Z1164,(R Z4410 u124 124),Z7469,Z1164⟩,⟨Z1815,Z5371,Z1815,Z1815⟩,⟨(R u48 Z2459 48),Z5874,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z618,Z3543,Z6702,Z618⟩,⟨Z1319,(R Z4608 u120 120),Z7676,Z1319⟩,⟨Z1971,Z5512,Z1971,Z1971⟩,⟨Z2668,Z6070,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z754 79),Z3722,Z6980,(R u79 Z754 79)⟩,⟨Z1511,Z5080,Z1511,Z1511⟩,⟨Z2157,(R Z5644 u124 124),Z2157,Z2157⟩,⟨(R u53 Z2818 53),Z6218,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2918 57),Z6266,(R u65 Z23 65)⟩,⟨Z859,Z3794,Z7068,Z859⟩,⟨(R u78 Z1542 78),(R Z5123 u120 120),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2187,(R Z5677 u124 124),Z2187,Z2187⟩⟩,⟨⟨(R u65 Z213 65),Z3158,Z6418,(R u65 Z213 65)⟩,⟨(R u117 Z1059 117),Z4246,Z7281,(R u117 Z1059 117)⟩,⟨Z1680,(R Z5274 u124 124),Z1680,Z1680⟩,⟨(R u48 Z2351 48),(R Z5787 u124 124),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z436,Z3388,Z6570,Z436⟩,⟨Z1197,(R Z4460 u124 124),Z7517,Z1197⟩,⟨(R u68 Z1860 68),(R (R Z5412 u120 120) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5973,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),Z3589,Z6800,(R u78 Z683 78)⟩,⟨Z1358,(R Z4684 u124 124),Z7723,Z1358⟩,⟨Z2012,Z5564,Z2012,Z2012⟩,⟨(R u53 Z2722 53),Z6118,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 Z2944 121),Z6309,(R u68 (R u65 Z62 65) 68)⟩,⟨Z913,Z3839,Z7105,Z913⟩,⟨(R Z1574 u15 15),(R Z5153 u120 120),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2222,(R (R Z5702 u120 120) u124 124),Z2222,Z2222⟩⟩,⟨⟨(R u78 Z269 78),(R Z3260 u128 128),Z6458,(R u78 Z269 78)⟩,⟨Z1110,(R Z4304 u124 124),Z7412,Z1110⟩,⟨Z1736,Z5312,Z1736,Z1736⟩,⟨(R u78 Z2393 78),(R Z5824 u120 120),(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R Z514 u15 15),Z3445,Z6618,(R Z514 u15 15)⟩,⟨(R Z1234 u120 120),Z4518,Z7582,(R Z1234 u120 120)⟩,⟨(R u117 Z1913 117),(R Z5445 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2601,Z6006,Z2601,Z2601⟩⟩,⟨⟨(R u78 Z699 78),Z3633,Z6859,(R u78 Z699 78)⟩,⟨Z1432,(R (R Z4710 u120 120) u124 124),Z7797,Z1432⟩,⟨(R u48 Z2047 48),Z5589,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u117 Z2745 117),Z6153,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u121 Z2981 121),Z6342,(R u4 Z152 4)⟩,⟨(R Z969 u91 91),Z3882,Z7152,(R Z969 u91 91)⟩,⟨Z1611,(R Z5189 u120 120),Z1611,Z1611⟩,⟨(R u48 Z2254 48),Z5731,(R u48 Z2254 48),(R u48 Z2254 48)⟩⟩,⟨⟨(R u4 Z339 4),(R u64 (R u48 Z3280 48) 64),Z6494,(R u4 Z339 4)⟩,⟨Z1135,(R Z4362 u91 91),Z7447,Z1135⟩,⟨Z1770,Z5344,Z1770,Z1770⟩,⟨Z2441,(R Z5860 u124 124),Z2441,Z2441⟩⟩,⟨⟨(R u4 Z566 4),Z3500,Z6662,(R u4 Z566 4)⟩,⟨Z1300,(R Z4574 u120 120),Z7644,Z1300⟩,⟨Z1951,(R Z5498 u91 91),Z1951,Z1951⟩,⟨Z2644,Z6042,Z2644,Z2644⟩⟩,⟨⟨(R u79 Z742 79),Z3682,Z6939,(R u79 Z742 79)⟩,⟨Z1495,Z5061,Z1495,Z1495⟩,⟨(R u121 Z2117 121),(R Z5621 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2784 117),Z6189,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3061,Z6381,(R u68 Z169 68)⟩,⟨(R u68 Z1008 68),Z4184,Z7200,(R u68 Z1008 68)⟩,⟨Z1633,Z5238,Z1633,Z1633⟩,⟨Z2310,Z5763,Z2310,Z2310⟩⟩,⟨⟨(R u68 Z377 68),Z3351,Z6533,(R u68 Z377 68)⟩,⟨Z1172,Z4418,Z7476,Z1172⟩,⟨(R u4 Z1822 4),(R Z5378 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u48 Z2463 48),Z5906,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3548,Z6725,(R (R Z622 u14 14) u15 15)⟩,⟨Z1326,Z4614,Z7683,Z1326⟩,⟨Z1975,Z5519,Z1975,Z1975⟩,⟨Z2673,Z6081,Z2673,Z2673⟩⟩,⟨⟨Z758,Z3738,Z6999,Z758⟩,⟨(R Z1526 u14 14),Z5086,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2164,(R Z5649 u120 120),Z2164,Z2164⟩,⟨(R u53 Z2822 53),Z6233,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u117 Z2847 117),Z6242,(R u1 Z8 1)⟩,⟨(R u79 (R u78 Z787 78) 79),Z3775,Z7013,(R u79 (R u78 Z787 78) 79)⟩,⟨Z1531,Z5105,Z1531,Z1531⟩,⟨Z2174,(R Z5659 u120 120),Z2174,Z2174⟩⟩,⟨⟨(R u68 Z174 68),(R u64 Z3071 64),Z6393,(R u68 Z174 68)⟩,⟨(R u68 Z1016 68),Z4192,Z7234,(R u68 Z1016 68)⟩,⟨Z1643,Z5245,Z1643,Z1643⟩,⟨Z2321,(R Z5775 u120 120),Z2321,Z2321⟩⟩,⟨⟨(R u1 Z389 1),Z3359,Z6542,(R u1 Z389 1)⟩,⟨Z1179,Z4432,Z7483,Z1179⟩,⟨(R u4 Z1833 4),Z5388,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z5938,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3569,Z6744,(R u79 (R u78 Z629 78) 79)⟩,⟨Z1335,Z4632,Z7695,Z1335⟩,⟨Z1984,Z5530,Z1984,Z1984⟩,⟨Z2683,Z6093,Z2683,Z2683⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z2932 121),Z6282,(R u65 Z28 65)⟩,⟨Z885,Z3801,Z7076,Z885⟩,⟨Z1548,Z5130,Z1548,Z1548⟩,⟨Z2195,(R Z5683 u120 120),Z2195,Z2195⟩⟩,⟨⟨Z228,(R Z3205 u128 128),Z6433,Z228⟩,⟨(R u117 Z1069 117),Z4262,Z7305,(R u117 Z1069 117)⟩,⟨(R u65 Z1700 65),Z5298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2360 48),Z5795,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R Z462 u14 14),Z3417,Z6582,(R Z462 u14 14)⟩,⟨Z1207,Z4480,Z7528,Z1207⟩,⟨(R u53 Z1874 53),Z5417,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2560,Z5982,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z688 78),Z3596,Z6824,(R u78 Z688 78)⟩,⟨Z1395,(R Z4694 u120 120),Z7746,Z1395⟩,⟨Z2024,Z5576,Z2024,Z2024⟩,⟨(R u53 Z2732 53),Z6129,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 Z2950 57),Z6318,(R u4 (R u1 Z89 1) 4)⟩,⟨Z922,Z3861,Z7122,Z922⟩,⟨(R u79 Z1587 79),Z5164,(R u79 Z1587 79),(R u79 Z1587 79)⟩,⟨Z2234,Z5712,Z2234,Z2234⟩⟩,⟨⟨(R Z303 u15 15),(R u64 Z3269 64),Z6469,(R Z303 u15 15)⟩,⟨Z1119,(R Z4326 u91 91),Z7427,Z1119⟩,⟨Z1746,Z5327,Z1746,Z1746⟩,⟨(R u48 Z2403 48),(R Z5833 u120 120),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z543 u91 91),Z3472,Z6634,(R Z543 u91 91)⟩,⟨(R u57 Z1248 57),(R Z4544 u124 124),Z7613,(R u57 Z1248 57)⟩,⟨Z1933,(R Z5462 u91 91),Z1933,Z1933⟩,⟨Z2609,Z6018,Z2609,Z2609⟩⟩,⟨⟨(R u78 Z704 78),Z3642,Z6879,(R u78 Z704 78)⟩,⟨(R (R Z1445 u91 91) u124 124),(R Z4718 u120 120),Z7812,(R (R Z1445 u91 91) u124 124)⟩,⟨(R Z2079 u120 120),Z5596,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2753,Z6162,Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u57 Z3002 57),Z6357,(R u4 Z157 4)⟩,⟨(R u4 Z980 4),(R Z4130 u91 91),Z7165,(R u4 Z980 4)⟩,⟨(R u64 Z1616 64),(R Z5205 u124 124),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2289 u112 112) u124 124),(R (R Z5747 u120 120) u124 124),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3317,Z6506,(R u4 Z347 4)⟩,⟨Z1151,Z4378,Z7455,Z1151⟩,⟨Z1790,Z5351,Z1790,Z1790⟩,⟨(R u79 Z2446 79),(R Z5866 u124 124),(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u68 Z583 68),Z3527,Z6678,(R u68 Z583 68)⟩,⟨Z1310,Z4584,Z7661,Z1310⟩,⟨Z1962,(R (R Z5504 u91 91) u120 120),Z1962,Z1962⟩,⟨Z2658,Z6054,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z747 79),Z3710,Z6957,(R u79 Z747 79)⟩,⟨Z1500,Z5071,Z1500,Z1500⟩,⟨(R u121 Z2126 121),Z5630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2789 117),Z6202,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z2877 64),Z6250,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z3782,Z7025,(R u1 Z814 1)⟩,⟨Z1535,Z5115,Z1535,Z1535⟩,⟨Z2178,Z5664,Z2178,Z2178⟩⟩,⟨⟨(R u1 Z181 1),(R u57 (R u53 Z3116 53) 57),Z6402,(R u1 Z181 1)⟩,⟨(R u53 Z1032 53),Z4214,Z7255,(R u53 Z1032 53)⟩,⟨Z1653,Z5257,Z1653,Z1653⟩,⟨Z2344,(R Z5780 u124 124),Z2344,Z2344⟩⟩,⟨⟨(R u1 Z398 1),Z3376,Z6550,(R u1 Z398 1)⟩,⟨Z1183,Z4450,Z7502,Z1183⟩,⟨(R u4 Z1838 4),Z5403,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u48 Z2472 48),Z5958,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u79 Z638 79),Z3577,Z6781,(R u79 Z638 79)⟩,⟨Z1339,Z4642,Z7708,Z1339⟩,⟨Z1998,Z5545,Z1998,Z1998⟩,⟨Z2691,Z6105,Z2691,Z2691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2937 121),Z6294,(R u65 Z32 65)⟩,⟨Z895,Z3808,Z7083,Z895⟩,⟨Z1557,Z5142,Z1557,Z1557⟩,⟨Z2206,Z5693,Z2206,Z2206⟩⟩,⟨⟨Z251,Z3209,Z6442,Z251⟩,⟨Z1090,Z4276,Z7341,Z1090⟩,⟨Z1720,(R Z5303 u120 120),Z1720,Z1720⟩,⟨Z2380,(R Z5808 u124 124),Z2380,Z2380⟩⟩,⟨⟨(R u78 Z472 78),Z3424,Z6602,(R u78 Z472 78)⟩,⟨Z1216,(R Z4502 u124 124),Z7540,Z1216⟩,⟨(R u53 Z1891 53),(R Z5434 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2581,Z5990,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z692 78),Z3606,Z6833,(R u78 Z692 78)⟩,⟨Z1401,(R Z4700 u124 124),Z7757,Z1401⟩,⟨Z2028,(R Z5582 u120 120),Z2028,Z2028⟩,⟨(R u117 Z2738 117),Z6137,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u57 Z2954 57),Z6329,(R u68 (R u65 Z115 65) 68)⟩,⟨Z941,Z3874,Z7129,Z941⟩,⟨Z1594,Z5171,Z1594,Z1594⟩,⟨Z2241,Z5717,Z2241,Z2241⟩⟩,⟨⟨(R u79 Z315 79),(R u64 Z3273 64),Z6474,(R u79 Z315 79)⟩,⟨Z1124,(R Z4349 u91 91),Z7432,Z1124⟩,⟨Z1755,(R Z5337 u124 124),Z1755,Z1755⟩,⟨(R u48 Z2409 48),(R Z5853 u120 120),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u4 Z554 4),Z3488,Z6642,(R u4 Z554 4)⟩,⟨(R u121 Z1279 121),Z4556,Z7621,(R u121 Z1279 121)⟩,⟨Z1942,(R (R Z5478 u91 91) u124 124),Z1942,Z1942⟩,⟨Z2620,Z6029,Z2620,Z2620⟩⟩,⟨⟨(R u79 Z735 79),Z3649,Z6899,(R u79 Z735 79)⟩,⟨Z1461,(R Z4726 u124 124),Z7837,Z1461⟩,⟨(R u57 Z2086 57),Z5607,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2757 53),Z6174,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u57 Z3013 57),Z6365,(R u68 Z162 68)⟩,⟨(R u4 Z987 4),Z4142,Z7190,(R u4 Z987 4)⟩,⟨Z1620,(R (R Z5218 u91 91) u120 120),Z1620,Z1620⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z5751 u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3325,Z6517,(R u68 Z361 68)⟩,⟨Z1160,Z4402,Z7462,Z1160⟩,⟨Z1808,Z5362,Z1808,Z1808⟩,⟨(R u48 Z2456 48),(R (R Z5870 u120 120) u124 124),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u68 Z590 68),Z3538,Z6690,(R u68 Z590 68)⟩,⟨Z1315,Z4600,Z7673,Z1315⟩,⟨Z1966,(R Z5508 u91 91),Z1966,Z1966⟩,⟨Z2665,Z6062,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z751 79),Z3718,Z6976,(R u79 Z751 79)⟩,⟨Z1505,Z5076,Z1505,Z1505⟩,⟨Z2149,(R Z5640 u124 124),Z2149,Z2149⟩,⟨(R u53 Z2809 53),Z6213,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z2914 57),Z6258,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z3789,Z7051,(R u65 Z845 65)⟩,⟨Z1539,Z5119,Z1539,Z1539⟩,⟨Z2184,(R Z5669 u124 124),Z2184,Z2184⟩⟩,⟨⟨(R u65 Z207 65),(R u121 (R u117 Z3142 117) 121),Z6410,(R u65 Z207 65)⟩,⟨(R u117 Z1053 117),(R Z4238 u120 120),Z7278,(R u117 Z1053 117)⟩,⟨(R Z1657 u128 128),(R Z5265 u124 124),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2348,(R Z5784 u120 120),Z2348,Z2348⟩⟩,⟨⟨(R u65 Z424 65),Z3384,Z6558,(R u65 Z424 65)⟩,⟨Z1191,(R Z4455 u120 120),Z7512,Z1191⟩,⟨(R u68 Z1854 68),(R Z5408 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5966,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),Z3583,Z6788,(R u78 Z680 78)⟩,⟨Z1348,Z4676,Z7719,Z1348⟩,⟨Z2008,(R Z5555 u120 120),Z2008,Z2008⟩,⟨(R Z2716 u124 124),Z6113,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 Z2941 121),Z6302,(R u4 (R u1 Z37 1) 4)⟩,⟨Z903,Z3833,Z7090,Z903⟩,⟨Z1566,Z5147,Z1566,Z1566⟩,⟨Z2215,(R Z5698 u120 120),Z2215,Z2215⟩⟩,⟨⟨(R u78 Z262 78),Z3256,Z6453,(R u78 Z262 78)⟩,⟨Z1101,(R Z4298 u120 120),Z7386,Z1101⟩,⟨Z1729,(R Z5309 u120 120),Z1729,Z1729⟩,⟨(R u78 Z2384 78),(R Z5814 u124 124),(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u78 Z485 78),Z3430,Z6613,(R u78 Z485 78)⟩,⟨(R Z1231 u120 120),Z4509,Z7568,(R Z1231 u120 120)⟩,⟨(R u117 Z1907 117),(R (R Z5440 u91 91) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2598,Z5998,Z2598,Z2598⟩⟩,⟨⟨(R u78 Z696 78),Z3620,Z6846,(R u78 Z696 78)⟩,⟨Z1419,Z4706,Z7780,Z1419⟩,⟨Z2033,Z5586,Z2033,Z2033⟩,⟨(R u117 Z2742 117),Z6146,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u121 Z2978 121),Z6337,(R u4 Z144 4)⟩,⟨Z966,Z3878,Z7143,Z966⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨(R u48 Z2247 48),Z5724,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩,⟨⟨Z330,(R u64 Z3277 64),Z6485,Z330⟩,⟨Z1128,(R (R Z4356 u91 91) u120 120),Z7440,Z1128⟩,⟨Z1763,Z5341,Z1763,Z1763⟩,⟨Z2438,(R (R Z5857 u120 120) u124 124),Z2438,Z2438⟩⟩,⟨⟨(R u4 Z561 4),Z3495,Z6654,(R u4 Z561 4)⟩,⟨Z1293,Z4568,Z7639,Z1293⟩,⟨Z1948,(R Z5487 u91 91),Z1948,Z1948⟩,⟨Z2634,Z6037,Z2634,Z2634⟩⟩,⟨⟨(R u79 Z739 79),Z3675,Z6934,(R u79 Z739 79)⟩,⟨Z1472,Z4731,Z7849,Z1472⟩,⟨(R u57 Z2102 57),(R Z5614 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2761 53),Z6182,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R u121 Z3037 121),Z6373,(R u68 Z166 68)⟩,⟨(R u68 Z1002 68),(R Z4176 u120 120),Z7196,(R u68 Z1002 68)⟩,⟨(R u64 Z1624 64),Z5234,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2299,(R Z5758 u124 124),Z2299,Z2299⟩⟩,⟨⟨(R u68 Z371 68),Z3337,Z6522,(R u68 Z371 68)⟩,⟨Z1165,(R Z4412 u124 124),Z7472,Z1165⟩,⟨Z1816,Z5373,Z1816,Z1816⟩,⟨(R u64 (R u48 Z2460 48) 64),Z5882,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z619,Z3545,Z6716,Z619⟩,⟨Z1320,(R Z4609 u124 124),Z7678,Z1320⟩,⟨Z1972,Z5513,Z1972,Z1972⟩,⟨Z2669,Z6073,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z755 79),Z3726,Z6986,(R u79 Z755 79)⟩,⟨Z1513,Z5082,Z1513,Z1513⟩,⟨Z2159,Z5646,Z2159,Z2159⟩,⟨(R u53 Z2819 53),Z6222,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z2921 57),Z6270,(R u65 Z24 65)⟩,⟨Z864,Z3795,Z7070,Z864⟩,⟨(R u78 Z1543 78),(R Z5124 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2188,Z5678,Z2188,Z2188⟩⟩,⟨⟨(R u65 Z214 65),(R u64 Z3170 64),Z6422,(R u65 Z214 65)⟩,⟨(R u117 Z1062 117),Z4248,Z7285,(R u117 Z1062 117)⟩,⟨(R u65 Z1689 65),Z5276,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2353,Z5788,Z2353,Z2353⟩⟩,⟨⟨Z440,Z3390,Z6573,Z440⟩,⟨Z1198,Z4462,Z7520,Z1198⟩,⟨(R u68 Z1862 68),(R Z5413 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5974,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),Z3591,Z6803,(R u78 Z684 78)⟩,⟨Z1359,Z4686,Z7727,Z1359⟩,⟨Z2013,Z5572,Z2013,Z2013⟩,⟨(R u53 Z2724 53),Z6121,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 Z2945 121),Z6310,(R u68 (R u65 Z63 65) 68)⟩,⟨Z914,Z3840,Z7112,Z914⟩,⟨(R Z1578 u15 15),(R Z5154 u124 124),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2224,(R Z5703 u120 120),Z2224,Z2224⟩⟩,⟨⟨(R u78 Z274 78),(R Z3261 u128 128),Z6461,(R u78 Z274 78)⟩,⟨Z1113,Z4310,Z7417,Z1113⟩,⟨Z1738,(R Z5314 u91 91),Z1738,Z1738⟩,⟨(R u78 Z2394 78),(R Z5825 u124 124),(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R Z515 u15 15),Z3446,Z6621,(R Z515 u15 15)⟩,⟨Z1235,Z4536,Z7586,Z1235⟩,⟨(R u117 Z1914 117),(R Z5449 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2602,Z6009,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z700 78),Z3635,Z6864,(R u78 Z700 78)⟩,⟨(R Z1441 u91 91),(R (R Z4711 u120 120) u124 124),Z7800,(R Z1441 u91 91)⟩,⟨(R u48 Z2050 48),Z5590,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u117 Z2747 117),Z6154,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u121 Z2982 121),Z6349,(R u4 Z153 4)⟩,⟨Z970,Z3954,Z7153,Z970⟩,⟨Z1612,(R Z5190 u124 124),Z1612,Z1612⟩,⟨(R u48 Z2259 48),(R Z5739 u120 120),(R u48 Z2259 48),(R u48 Z2259 48)⟩⟩,⟨⟨(R u4 Z340 4),(R u64 (R u48 Z3281 48) 64),Z6498,(R u4 Z340 4)⟩,⟨Z1137,(R Z4364 u91 91),Z7448,Z1137⟩,⟨Z1782,Z5346,Z1782,Z1782⟩,⟨(R u79 Z2442 79),(R Z5861 u124 124),(R u79 Z2442 79),(R u79 Z2442 79)⟩⟩,⟨⟨(R u68 Z574 68),Z3501,Z6666,(R u68 Z574 68)⟩,⟨Z1302,(R Z4576 u120 120),Z7646,Z1302⟩,⟨Z1952,(R (R Z5500 u91 91) u124 124),Z1952,Z1952⟩,⟨Z2645,Z6045,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z743 79),Z3683,Z6940,(R u79 Z743 79)⟩,⟨Z1496,Z5064,Z1496,Z1496⟩,⟨(R u121 Z2119 121),(R Z5622 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2785 117),Z6190,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u64 Z3063 64),Z6382,(R u68 Z170 68)⟩,⟨(R u68 Z1010 68),Z4185,Z7209,(R u68 Z1010 68)⟩,⟨Z1634,Z5239,Z1634,Z1634⟩,⟨Z2316,(R Z5764 u120 120),Z2316,Z2316⟩⟩,⟨⟨(R u68 Z378 68),Z3352,Z6534,(R u68 Z378 68)⟩,⟨Z1174,Z4420,Z7477,Z1174⟩,⟨(R u4 Z1825 4),(R Z5379 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z5914,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3550,Z6729,(R (R Z623 u14 14) u15 15)⟩,⟨Z1328,Z4616,Z7685,Z1328⟩,⟨Z1976,Z5520,Z1976,Z1976⟩,⟨Z2677,Z6082,Z2677,Z2677⟩⟩,⟨⟨(R u48 Z778 48),Z3739,Z7003,(R u48 Z778 48)⟩,⟨Z1527,Z5087,Z1527,Z1527⟩,⟨Z2166,(R Z5650 u124 124),Z2166,Z2166⟩,⟨(R u117 Z2843 117),Z6234,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u117 Z2848 117),Z6245,(R u1 Z9 1)⟩,⟨(R u79 Z792 79),Z3776,Z7018,(R u79 Z792 79)⟩,⟨(R u78 Z1532 78),(R Z5111 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2175,(R Z5660 u124 124),Z2175,Z2175⟩⟩,⟨⟨Z175,Z3072,Z6394,Z175⟩,⟨Z1018,(R Z4196 u91 91),Z7236,Z1018⟩,⟨Z1644,Z5246,Z1644,Z1644⟩,⟨Z2325,(R Z5776 u124 124),Z2325,Z2325⟩⟩,⟨⟨(R u1 Z392 1),Z3372,Z6545,(R u1 Z392 1)⟩,⟨Z1180,Z4438,Z7484,Z1180⟩,⟨(R u4 Z1834 4),(R Z5393 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u48 Z2469 48),Z5953,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u78 Z631 78),Z3570,Z6746,(R u78 Z631 78)⟩,⟨Z1336,(R Z4634 u120 120),Z7699,Z1336⟩,⟨Z1986,Z5531,Z1986,Z1986⟩,⟨Z2684,Z6094,Z2684,Z2684⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z2933 121),Z6286,(R u65 Z29 65)⟩,⟨Z887,Z3803,Z7077,Z887⟩,⟨Z1553,(R Z5135 u124 124),Z1553,Z1553⟩,⟨Z2196,(R Z5684 u124 124),Z2196,Z2196⟩⟩,⟨⟨Z244,(R Z3206 u128 128),Z6434,Z244⟩,⟨Z1076,Z4264,Z7318,Z1076⟩,⟨Z1706,(R Z5299 u120 120),Z1706,Z1706⟩,⟨(R u48 Z2362 48),Z5802,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R Z465 u14 14),Z3418,Z6586,(R Z465 u14 14)⟩,⟨Z1208,Z4484,Z7533,Z1208⟩,⟨(R u53 Z1879 53),(R Z5422 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2572,Z5985,Z2572,Z2572⟩⟩,⟨⟨(R u78 Z689 78),Z3601,Z6825,(R u78 Z689 78)⟩,⟨Z1396,(R Z4696 u120 120),Z7752,Z1396⟩,⟨Z2025,(R Z5577 u120 120),Z2025,Z2025⟩,⟨(R u53 Z2735 53),Z6130,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u57 Z2951 57),Z6321,(R u4 (R u1 Z90 1) 4)⟩,⟨Z935,Z3866,Z7123,Z935⟩,⟨Z1588,(R Z5168 u120 120),Z1588,Z1588⟩,⟨Z2236,(R Z5713 u120 120),Z2236,Z2236⟩⟩,⟨⟨Z304,(R u64 (R u48 Z3270 48) 64),Z6470,Z304⟩,⟨Z1120,(R Z4330 u91 91),Z7428,Z1120⟩,⟨Z1749,Z5329,Z1749,Z1749⟩,⟨(R u48 Z2404 48),(R Z5834 u120 120),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z546,Z3477,Z6637,Z546⟩,⟨(R u121 Z1268 121),Z4546,Z7616,(R u121 Z1268 121)⟩,⟨Z1935,(R Z5468 u91 91),Z1935,Z1935⟩,⟨Z2610,Z6021,Z2610,Z2610⟩⟩,⟨⟨(R u79 Z732 79),Z3644,Z6881,(R u79 Z732 79)⟩,⟨(R Z1446 u124 124),(R Z4720 u120 120),Z7821,(R Z1446 u124 124)⟩,⟨(R (R Z2080 u112 112) u120 120),Z5597,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u53 Z2754 53),Z6169,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u57 Z3003 57),Z6358,(R u4 Z158 4)⟩,⟨(R u4 Z982 4),Z4134,Z7168,(R u4 Z982 4)⟩,⟨Z1617,Z5207,Z1617,Z1617⟩,⟨(R Z2290 u112 112),(R Z5748 u120 120),(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3319,Z6510,(R u4 Z351 4)⟩,⟨Z1155,Z4382,Z7456,Z1155⟩,⟨Z1791,Z5355,Z1791,Z1791⟩,⟨(R u79 Z2447 79),(R Z5867 u124 124),(R u79 Z2447 79),(R u79 Z2447 79)⟩⟩,⟨⟨(R u68 Z586 68),Z3530,Z6681,(R u68 Z586 68)⟩,⟨Z1311,Z4585,Z7664,Z1311⟩,⟨Z1963,(R (R Z5505 u91 91) u120 120),Z1963,Z1963⟩,⟨Z2660,Z6057,Z2660,Z2660⟩⟩,⟨⟨(R u79 Z748 79),Z3712,Z6961,(R u79 Z748 79)⟩,⟨Z1501,Z5072,Z1501,Z1501⟩,⟨(R u121 Z2128 121),Z5631,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2806,Z6205,Z2806,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2878,Z6253,(R u1 Z14 1)⟩,⟨Z833,Z3783,Z7038,Z833⟩,⟨(R u78 Z1536 78),Z5116,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2180,Z5666,Z2180,Z2180⟩⟩,⟨⟨(R u1 Z186 1),(R u57 (R u53 Z3122 53) 57),Z6405,(R u1 Z186 1)⟩,⟨(R u53 Z1038 53),Z4224,Z7259,(R u53 Z1038 53)⟩,⟨(R Z1654 u128 128),Z5262,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2345,Z5781,Z2345,Z2345⟩⟩,⟨⟨(R u65 Z415 65),Z3378,Z6553,(R u65 Z415 65)⟩,⟨Z1184,Z4452,Z7506,Z1184⟩,⟨(R u68 Z1848 68),(R Z5404 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z5961,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u79 Z640 79),Z3579,Z6782,(R u79 Z640 79)⟩,⟨Z1340,Z4644,Z7710,Z1340⟩,⟨Z2001,(R Z5547 u120 120),Z2001,Z2001⟩,⟨(R (R Z2713 u120 120) u124 124),Z6106,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2938 121),Z6297,(R u65 Z33 65)⟩,⟨Z897,Z3823,Z7084,Z897⟩,⟨Z1558,Z5143,Z1558,Z1558⟩,⟨Z2207,(R Z5694 u120 120),Z2207,Z2207⟩⟩,⟨⟨(R Z253 u14 14),Z3211,Z6444,(R Z253 u14 14)⟩,⟨Z1093,Z4292,Z7351,Z1093⟩,⟨Z1723,(R Z5304 u124 124),Z1723,Z1723⟩,⟨(R u78 Z2381 78),(R (R Z5811 u120 120) u124 124),(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u78 Z473 78),Z3425,Z6606,(R u78 Z473 78)⟩,⟨Z1222,(R Z4504 u124 124),Z7547,Z1222⟩,⟨(R u117 Z1900 117),(R Z5435 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2582,Z5993,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z693 78),Z3609,Z6837,(R u78 Z693 78)⟩,⟨Z1406,Z4701,Z7759,Z1406⟩,⟨Z2029,(R Z5583 u120 120),Z2029,Z2029⟩,⟨(R u117 Z2739 117),Z6138,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u57 Z2955 57),Z6330,(R u68 (R u65 Z116 65) 68)⟩,⟨Z942,Z3875,Z7133,Z942⟩,⟨(R u79 Z1595 79),(R Z5179 u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2242,Z5719,Z2242,Z2242⟩⟩,⟨⟨(R u79 Z321 79),(R u64 (R u48 Z3274 48) 64),Z6477,(R u79 Z321 79)⟩,⟨Z1125,(R Z4350 u91 91),Z7434,Z1125⟩,⟨Z1760,Z5338,Z1760,Z1760⟩,⟨Z2412,(R Z5854 u124 124),Z2412,Z2412⟩⟩,⟨⟨(R u4 Z555 4),Z3489,Z6645,(R u4 Z555 4)⟩,⟨(R u121 Z1280 121),Z4558,Z7633,(R u121 Z1280 121)⟩,⟨Z1943,(R Z5483 u91 91),Z1943,Z1943⟩,⟨Z2621,Z6030,Z2621,Z2621⟩⟩,⟨⟨(R u79 Z736 79),Z3651,Z6902,(R u79 Z736 79)⟩,⟨Z1469,(R Z4727 u124 124),Z7838,Z1469⟩,⟨(R u57 Z2089 57),Z5608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2758 53),Z6177,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u57 Z3014 57),Z6366,(R u68 Z163 68)⟩,⟨(R u4 Z989 4),Z4150,Z7191,(R u4 Z989 4)⟩,⟨(R u64 Z1621 64),(R Z5221 u91 91),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R (R Z2294 u112 112) u124 124),Z5753,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3327,Z6518,(R u68 Z365 68)⟩,⟨Z1161,(R Z4406 u120 120),Z7466,Z1161⟩,⟨Z1813,Z5368,Z1813,Z1813⟩,⟨(R u64 (R u48 Z2457 48) 64),(R Z5871 u120 120),(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u68 Z592 68),Z3539,Z6693,(R u68 Z592 68)⟩,⟨Z1316,Z4604,Z7674,Z1316⟩,⟨Z1968,Z5509,Z1968,Z1968⟩,⟨Z2666,Z6065,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z752 79),Z3719,Z6977,(R u79 Z752 79)⟩,⟨Z1507,Z5077,Z1507,Z1507⟩,⟨Z2151,Z5642,Z2151,Z2151⟩,⟨(R u53 Z2810 53),Z6214,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2916 57),Z6261,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z3792,Z7062,(R u65 Z849 65)⟩,⟨(R u78 Z1540 78),Z5121,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2185,Z5670,Z2185,Z2185⟩⟩,⟨⟨(R u65 Z208 65),(R u121 (R u117 Z3148 117) 121),Z6414,(R u65 Z208 65)⟩,⟨(R u117 Z1056 117),(R Z4240 u120 120),Z7279,(R u117 Z1056 117)⟩,⟨(R Z1658 u128 128),Z5268,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u48 Z2349 48),(R Z5785 u120 120),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u65 Z427 65),Z3385,Z6561,(R u65 Z427 65)⟩,⟨Z1193,(R Z4456 u120 120),Z7514,Z1193⟩,⟨(R u68 Z1857 68),(R Z5409 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5969,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z3585,Z6789,(R u78 Z681 78)⟩,⟨Z1349,(R Z4678 u120 120),Z7720,Z1349⟩,⟨Z2009,(R Z5562 u120 120),Z2009,Z2009⟩,⟨(R (R Z2717 u120 120) u124 124),Z6114,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 Z2942 121),Z6305,(R u4 (R u1 Z38 1) 4)⟩,⟨Z908,Z3835,Z7093,Z908⟩,⟨Z1568,Z5148,Z1568,Z1568⟩,⟨Z2219,(R Z5699 u124 124),Z2219,Z2219⟩⟩,⟨⟨(R u78 Z263 78),(R Z3258 u128 128),Z6454,(R u78 Z263 78)⟩,⟨Z1104,(R Z4300 u120 120),Z7409,Z1104⟩,⟨Z1734,(R Z5310 u124 124),Z1734,Z1734⟩,⟨Z2391,(R Z5815 u124 124),Z2391,Z2391⟩⟩,⟨⟨Z490,Z3441,Z6614,Z490⟩,⟨(R Z1232 u120 120),Z4511,Z7574,(R Z1232 u120 120)⟩,⟨(R u117 Z1909 117),(R Z5441 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2599,Z6001,Z2599,Z2599⟩⟩,⟨⟨(R u78 Z697 78),Z3621,Z6854,(R u78 Z697 78)⟩,⟨Z1420,Z4708,Z7782,Z1420⟩,⟨(R u48 Z2038 48),Z5587,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2743 117),Z6149,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R u121 Z2979 121),Z6338,(R u4 Z145 4)⟩,⟨(R Z967 u91 91),Z3879,Z7148,(R Z967 u91 91)⟩,⟨Z1608,(R (R Z5187 u120 120) u124 124),Z1608,Z1608⟩,⟨(R u48 Z2248 48),(R Z5728 u120 120),(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩,⟨⟨Z334,(R u64 (R u48 Z3278 48) 64),Z6486,Z334⟩,⟨Z1129,(R (R Z4358 u91 91) u124 124),Z7442,Z1129⟩,⟨Z1764,Z5342,Z1764,Z1764⟩,⟨Z2439,(R Z5858 u120 120),Z2439,Z2439⟩⟩,⟨⟨(R u4 Z563 4),Z3496,Z6657,(R u4 Z563 4)⟩,⟨Z1296,Z4569,Z7641,Z1296⟩,⟨Z1949,(R Z5494 u91 91),Z1949,Z1949⟩,⟨Z2635,Z6038,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z740 79),Z3677,Z6935,(R u79 Z740 79)⟩,⟨Z1473,Z4732,Z1473,Z1473⟩,⟨(R u121 Z2112 121),Z5615,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2762 53),Z6185,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R u121 Z3039 121),Z6374,(R u68 Z167 68)⟩,⟨(R u68 Z1004 68),(R Z4178 u124 124),Z7197,(R u68 Z1004 68)⟩,⟨(R u64 Z1625 64),Z5235,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2302,Z5759,Z2302,Z2302⟩⟩,⟨⟨(R u68 Z372 68),Z3339,Z6525,(R u68 Z372 68)⟩,⟨Z1166,Z4414,Z7474,Z1166⟩,⟨Z1817,Z5374,Z1817,Z1817⟩,⟨(R u48 Z2461 48),Z5894,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3546,Z6719,(R (R Z620 u14 14) u15 15)⟩,⟨Z1322,(R Z4610 u124 124),Z7679,Z1322⟩,⟨Z1973,(R Z5517 u120 120),Z1973,Z1973⟩,⟨Z2671,Z6074,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z756 79),Z3733,Z6990,(R u79 Z756 79)⟩,⟨Z1515,Z5083,Z1515,Z1515⟩,⟨Z2161,(R (R Z5647 u120 120) u124 124),Z2161,Z2161⟩,⟨(R u53 Z2820 53),Z6225,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2927 57),Z6273,(R u65 Z25 65)⟩,⟨Z873,Z3797,Z7071,Z873⟩,⟨Z1544,Z5125,Z1544,Z1544⟩,⟨Z2189,Z5679,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z218 65),(R u64 Z3171 64),Z6426,(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),Z4250,Z7295,(R u117 Z1064 117)⟩,⟨(R u65 Z1692 65),(R Z5282 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2354,(R Z5792 u120 120),Z2354,Z2354⟩⟩,⟨⟨Z450,Z3412,Z6574,Z450⟩,⟨Z1202,Z4466,Z7523,Z1202⟩,⟨(R u68 Z1863 68),(R Z5414 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5977,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z685 78),Z3593,Z6812,(R u78 Z685 78)⟩,⟨Z1363,Z4690,Z7728,Z1363⟩,⟨Z2016,(R Z5573 u120 120),Z2016,Z2016⟩,⟨(R u53 Z2725 53),Z6122,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 Z2947 57),Z6313,(R u68 (R u65 Z64 65) 68)⟩,⟨Z915,Z3841,Z7116,Z915⟩,⟨Z1581,Z5155,Z1581,Z1581⟩,⟨Z2225,(R Z5704 u120 120),Z2225,Z2225⟩⟩,⟨⟨Z277,Z3263,Z6462,Z277⟩,⟨Z1114,Z4312,Z7421,Z1114⟩,⟨Z1740,(R Z5319 u91 91),Z1740,Z1740⟩,⟨(R Z2395 u112 112),Z5826,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨Z517,Z3469,Z6622,Z517⟩,⟨(R u57 Z1239 57),(R Z4538 u120 120),Z7595,(R u57 Z1239 57)⟩,⟨(R u117 Z1917 117),(R (R Z5450 u91 91) u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2605,Z6010,Z2605,Z2605⟩⟩,⟨⟨(R u78 Z701 78),Z3637,Z6867,(R u78 Z701 78)⟩,⟨(R (R Z1442 u91 91) u124 124),(R (R Z4712 u120 120) u124 124),Z7801,(R (R Z1442 u91 91) u124 124)⟩,⟨Z2053,Z5592,Z2053,Z2053⟩,⟨(R u117 Z2748 117),Z6157,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z2999,Z6350,(R u4 Z154 4)⟩,⟨(R u4 Z973 4),Z4124,Z7156,(R u4 Z973 4)⟩,⟨(R u64 Z1613 64),(R Z5191 u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u48 Z2261 48),(R Z5740 u124 124),(R u48 Z2261 48),(R u48 Z2261 48)⟩⟩,⟨⟨(R u4 Z341 4),(R u64 Z3282 64),Z6501,(R u4 Z341 4)⟩,⟨Z1138,(R Z4366 u91 91),Z7449,Z1138⟩,⟨Z1787,(R Z5348 u120 120),Z1787,Z1787⟩,⟨(R u79 Z2443 79),(R (R Z5863 u120 120) u124 124),(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u68 Z577 68),Z3503,Z6673,(R u68 Z577 68)⟩,⟨Z1305,(R Z4578 u124 124),Z7649,Z1305⟩,⟨Z1954,(R Z5501 u91 91),Z1954,Z1954⟩,⟨Z2646,Z6046,Z2646,Z2646⟩⟩,⟨⟨(R u79 Z744 79),Z3684,Z6941,(R u79 Z744 79)⟩,⟨Z1497,Z5065,Z1497,Z1497⟩,⟨(R u121 Z2121 121),Z5624,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2786 117),Z6193,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R u64 Z3064 64),Z6385,(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),Z4186,Z7220,(R u68 Z1012 68)⟩,⟨Z1637,Z5241,Z1637,Z1637⟩,⟨Z2318,(R Z5765 u124 124),Z2318,Z2318⟩⟩,⟨⟨(R u68 Z379 68),Z3353,Z6537,(R u68 Z379 68)⟩,⟨Z1176,Z4422,Z7479,Z1176⟩,⟨(R u4 Z1827 4),Z5380,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u48 Z2465 48),Z5918,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3563,Z6733,(R u79 (R u78 Z626 78) 79)⟩,⟨Z1329,Z4626,Z7689,Z1329⟩,⟨Z1977,Z5523,Z1977,Z1977⟩,⟨Z2678,Z6085,Z2678,Z2678⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z3741,Z7007,(R (R Z779 u14 14) u15 15)⟩,⟨Z1528,(R Z5101 u91 91),Z1528,Z1528⟩,⟨Z2167,(R Z5651 u124 124),Z2167,Z2167⟩,⟨(R u117 Z2844 117),Z6237,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36862 ok36862)
