import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s39344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15906513073) (lf 1098968476816998436) (lf 57349)) (node (lf 10671579275) (lf 13087653934) (lf 10671579275) (lf 10671579275)) (node (lf 102816485367955) (lf 837756396404949022) (lf 102816485367955) (lf 102816485367955)) (node (lf 61028331806735) (lf 130856044576824) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 79791760605869320014209030) (lf 14093884496544902398014) (lf 1098975073886765104) (lf 79791760605869320014209030)) (node (lf 127005338427527) (lf 6641584550441164013584) (lf 127005338427527) (lf 127005338427527)) (node (lf 9076653868811560468630) (lf 7527082325669036064814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 8707610875103090622472) (lf 974937) (lf 974937))) (node (node (lf 43432789811215) (lf 3260721) (lf 1099008059235991612) (lf 43432789811215)) (node (lf 8633913990596238000266) (lf 819738703118647320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 35738356211759) (lf 116556286296128) (lf 35738356211759) (lf 35738356211759)) (node (lf 876647) (lf 8707601870102859120652) (lf 876647) (lf 876647))) (node (node (lf 936845489248256136) (lf 3473751) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 91277957943850287122169870) (lf 109963242962996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15503843527) (lf 950373880517230612) (lf 15503843527) (lf 15503843527)) (node (lf 15638257865) (lf 936826793187803150) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 1204363) (lf 66528306159701) (lf 855775192826708006) (lf 1204363)) (node (lf 104464276209806) (lf 983107) (lf 104464276209806) (lf 104464276209806)) (node (lf 64325255864371) (lf 7527046293573482151976) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071970524325265550) (lf 1098994320306765886) (lf 1071970524325265550) (lf 1071970524325265550))) (node (node (lf 110512261177481) (lf 3227913) (lf 855781789896474674) (lf 110512261177481)) (node (lf 57728185999399) (lf 810727106085814288) (lf 57728185999399) (lf 57728185999399)) (node (lf 66524279119897) (lf 7527109350565335220276) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023575) (lf 801715504489578504) (lf 2023575) (lf 2023575))) (node (node (lf 96217938911371) (lf 3277113) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538393350157) (lf 98966650126366) (lf 33538393350157) (lf 33538393350157)) (node (lf 96111964126363120197550110) (lf 950356287525617672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1925283) (lf 792710504258076684) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190675) (lf 3309929) (lf 99516071190675) (lf 99516071190675)) (node (lf 131404458746027) (lf 112162668904506) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107132035269) (lf 1071972720797663268) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 792714902304587796) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 9463472261) (lf 134706416484532) (lf 7674638261661448142890) (lf 9463472261)) (node (lf 29140078370853) (lf 116559171977280) (lf 29140078370853) (lf 29140078370853)) (node (lf 64324987297813) (lf 900812289283194920) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 6051162634893771505672) (lf 14027448465) (lf 14027448465))) (node (node (lf 10403045515) (lf 3277079) (lf 1062953972912341048) (lf 10403045515)) (node (lf 128104447402149) (lf 94568200896536) (lf 128104447402149) (lf 128104447402149)) (node (lf 94905178124558541550665754) (lf 927841584031465526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007699) (lf 8560145008904202862600) (lf 1007699) (lf 1007699))) (node (node (lf 26939175854093) (lf 3473729) (lf 26939175854093) (lf 26939175854093)) (node (lf 130304007577765) (lf 11274813480) (lf 130304007577765) (lf 130304007577765)) (node (lf 35738222010417) (lf 950357387305697292) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443580645) (lf 855760899175579660) (lf 16443580645) (lf 16443580645))) (node (node (lf 3691241495) (lf 3342709) (lf 3691241495) (lf 3691241495)) (node (lf 26941189333009) (lf 13422788680) (lf 26941189333009) (lf 26941189333009)) (node (lf 15772262603) (lf 116009885696042) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 747687702123823140) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 11208302727) (lf 13872496542763149099064) (lf 8560172049193664806954) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 92368640737296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638307680295) (lf 783720897457799212) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 7674512142180183867400) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 112711552835723) (lf 3260711) (lf 936853181466918972) (lf 112711552835723)) (node (lf 90067113590792198824411146) (lf 6862945483724127797272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 68723839311931) (lf 900822188377571386) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241820749) (lf 7010402336126691033100) (lf 6241820749) (lf 6241820749))) (node (node (lf 44533509398537) (lf 3490125) (lf 44533509398537) (lf 44533509398537)) (node (lf 61026184060967) (lf 11543707692) (lf 61026184060967) (lf 61026184060967)) (node (lf 117111747322053) (lf 116008006680590) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 9002947933666353479692) (lf 16577798375) (lf 16577798375))) (node (node (lf 3825410069) (lf 3359103) (lf 3825410069) (lf 3825410069)) (node (lf 11879702697) (lf 6715371534432717832222) (lf 11879702697) (lf 11879702697)) (node (lf 130305886871693) (lf 1098994319367241776) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407143362735) (lf 801730897383931940) (lf 131407143362735) (lf 131407143362735))))) (node (node (node (node (lf 90119) (lf 1712305) (lf 8560226089090658467876) (lf 90119)) (node (lf 837756402512576650) (lf 13087719478) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 133603213631667) (lf 927828389891932190) (lf 133603213631667) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 116012436029500) (lf 100948774286038799349235726) (lf 100948774286038799349235726))) (node (node (lf 110510650499207) (lf 3187075) (lf 8707718983484380266544) (lf 110510650499207)) (node (lf 8486285992611741450374) (lf 7822176171160722800656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 66524279136309) (lf 837765196658720814) (lf 66524279136309) (lf 66524279136309)) (node (lf 974919) (lf 765686707470549000) (lf 974919) (lf 974919))) (node (node (lf 81605370723237347941498886) (lf 3195187) (lf 8560226103384309628990) (lf 81605370723237347941498886)) (node (lf 33538393350187) (lf 7822257240352062128152) (lf 33538393350187) (lf 33538393350187)) (node (lf 69823350956079) (lf 8456699968) (lf 69823350956079) (lf 69823350956079)) (node (lf 106994141370981130044981282) (lf 747674507984289804) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 97318524510351) (lf 12080611380) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259987013) (lf 1098994317488193556) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638012073) (lf 936826793187835918) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 7158066364012550996100) (lf 66528306045013) (lf 855775192826740774) (lf 7158066364012550996100)) (node (lf 4362330137) (lf 1015875) (lf 4362330137) (lf 4362330137)) (node (lf 29140480991253) (lf 783718698434543656) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523123217) (lf 1071972722945146948) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 7379454313395251101828) (lf 3195149) (lf 1098976173398392882) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 900799095143661584) (lf 57727649128485) (lf 57727649128485)) (node (lf 66524279021593) (lf 98964368523316) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120901717) (lf 882780298319167496) (lf 8120901717) (lf 8120901717))) (node (node (lf 113810124955783) (lf 3506491) (lf 113810124955783) (lf 113810124955783)) (node (lf 59927477723173) (lf 109961766567966) (lf 59927477723173) (lf 59927477723173)) (node (lf 105015642808479) (lf 950363984107126792) (lf 105015642808479) (lf 105015642808479)) (node (lf 1876069) (lf 8560081960708442816524) (lf 1876069) (lf 1876069))) (node (node (lf 117108257235077) (lf 3244397) (lf 117108257235077) (lf 117108257235077)) (node (lf 131403384938639) (lf 12483264570) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 950357389050527782) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 801722101559345172) (lf 1941613) (lf 1941613)))) (node (node (node (lf 10000375941) (lf 8523817079) (lf 8707664936990316838954) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 954873085252239432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 134702322573461) (lf 92367298756648) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432081) (lf 630578718649188360) (lf 14027432081) (lf 14027432081))) (node (node (lf 13624500363) (lf 3440927) (lf 1062957271447273528) (lf 13624500363)) (node (lf 97318121808009) (lf 102264782405656) (lf 97318121808009) (lf 97318121808009)) (node (lf 138001528610995) (lf 7527172402059630149686) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810643) (lf 8707745983091911983112) (lf 1810643) (lf 1810643))) (node (node (lf 44531361898505) (lf 3195205) (lf 44531361898505) (lf 44531361898505)) (node (lf 1062946280693907620) (lf 11275272232) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 11806208975238779568176) (lf 950373879980359692) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 1062926485121630220) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268893319) (lf 3424633) (lf 10268893319) (lf 10268893319)) (node (lf 35737416605713) (lf 13691224140) (lf 35737416605713) (lf 35737416605713)) (node (lf 8634004080183119200394) (lf 950373881993625642) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 6494019616045590200356) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13355835527) (lf 8523833451) (lf 9003074050948594499626) (lf 13355835527)) (node (lf 30239724216359) (lf 100065222246416) (lf 30239724216359) (lf 30239724216359)) (node (lf 93696104730989123407757334) (lf 819749694476828716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771141) (lf 6493992579054663139336) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 112711552835717) (lf 3162411) (lf 1098982770468175932) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 6420241640352802766872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 68723839311925) (lf 918844280247222336) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810637) (lf 6493920523659648335884) (lf 1810637) (lf 1810637))) (node (node (lf 114908697059469) (lf 3457359) (lf 114908697059469) (lf 114908697059469)) (node (lf 34637770743847) (lf 100067235512366) (lf 34637770743847) (lf 34637770743847)) (node (lf 7822338331541218279556) (lf 1062965520066510862) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 8781713105571002810380) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122774184073) (lf 3473791) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879686289) (lf 6715389548831227346974) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323533) (lf 950367285460631602) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960177) (lf 90163980468260) (lf 16040960177) (lf 16040960177))))) (node (node (node (node (lf 1106053) (lf 7986896947) (lf 8781713118765142343716) (lf 1106053)) (node (lf 4228112399) (lf 1597504) (lf 4228112399) (lf 4228112399)) (node (lf 8929061901273753084066) (lf 86869874835486) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405666967695) (lf 129749620613180) (lf 131405666967695) (lf 131405666967695))) (node (node (lf 84122371432581) (lf 3252619) (lf 8707746005082144538672) (lf 84122371432581)) (node (lf 26940786663461) (lf 7527046280379342618640) (lf 26940786663461) (lf 26940786663461)) (node (lf 31339772715033) (lf 95665565204526) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777863) (lf 8707628889501600137224) (lf 1777863) (lf 1777863))) (node (node (lf 96216999387275) (lf 3424565) (lf 8707908152260916215888) (lf 96216999387275)) (node (lf 24741897609229) (lf 927825091357048856) (lf 24741897609229) (lf 24741897609229)) (node (lf 69823216705591) (lf 927853681746493516) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876163) (lf 765688906225369100) (lf 1876163) (lf 1876163))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 109963377180726) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729259970569) (lf 950357388916310052) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 1098956382189092878) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 2483101701) (lf 112434676557187077582389300) (lf 1071947978161750054) (lf 2483101701)) (node (lf 319523) (lf 107213926957100) (lf 319523) (lf 319523)) (node (lf 33538930286613) (lf 6863008542915004121128) (lf 33538930286613) (lf 33538930286613)) (node (lf 1513254010252492816) (lf 1098994321514725456) (lf 1513254010252492816) (lf 1513254010252492816))) (node (node (lf 1138699) (lf 3326221) (lf 107756703416376) (lf 1138699)) (node (lf 31339370061833) (lf 79173159223312) (lf 31339370061833) (lf 31339370061833)) (node (lf 94300641436780481642561560) (lf 954862085371232308) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120901657) (lf 1098953083654176776) (lf 8120901657) (lf 8120901657))) (node (node (lf 7600770206283894702214) (lf 3244349) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 90673421238059478307602444) (lf 10604183582) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 105015844126878) (lf 1062965519663857672) (lf 105015844126878) (lf 105015844126878)) (node (lf 7047258149) (lf 76969840934924) (lf 7047258149) (lf 7047258149))) (node (node (lf 954846693886673028) (lf 3162479) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8781442908838841073806) (lf 13825065024) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7969930299079227113608) (lf 950367284655325222) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788191944845590604) (lf 1062930883168108564) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 13221666949) (lf 16577781943) (lf 855777391849996330) (lf 13221666949)) (node (lf 125905692598437) (lf 13087260796) (lf 125905692598437) (lf 125905692598437)) (node (lf 134152566751380) (lf 900812292907139112) (lf 134152566751380) (lf 134152566751380)) (node (lf 14027399313) (lf 8559919828922833928200) (lf 14027399313) (lf 14027399313))) (node (node (lf 9887652990688889487364) (lf 3195173) (lf 1071971067906097208) (lf 9887652990688889487364)) (node (lf 792726454291169416) (lf 113259898847256) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 138001260109995) (lf 100064014860342) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 9002947931467330224136) (lf 1728715) (lf 1728715))) (node (node (lf 1140957193) (lf 3342661) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 98967589650476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1663171) (lf 1098994316951322636) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 8560145011103226118156) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671546503) (lf 3187075) (lf 10671546503) (lf 10671546503)) (node (lf 11215841098488869093392) (lf 13825441870) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535388872717) (lf 1098994318964588586) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 8560054952304818077732) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1122313) (lf 138004951548090) (lf 1044931877552980016) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 112159850332176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135801968418983) (lf 7527109346167288709164) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 8560027915313891016712) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 918828891648401546) (lf 3309867) (lf 1098986069003108412) (lf 918828891648401546)) (node (lf 102815948431499) (lf 783709902341521432) (lf 102815948431499) (lf 102815948431499)) (node (lf 95509714830349899919687724) (lf 109959484866624) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 778271) (lf 6125057699778824273932) (lf 778271) (lf 778271))) (node (node (lf 97316510998665) (lf 3391829) (lf 97316510998665) (lf 97316510998665)) (node (lf 61027123585067) (lf 112161863598126) (lf 61027123585067) (lf 61027123585067)) (node (lf 1630279) (lf 950350790772703252) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 747675607495917582) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 972861642219094152) (lf 13087408144) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 32439284441139) (lf 6862972508620426952734) (lf 32439284441139) (lf 32439284441139)) (node (lf 130306960629901) (lf 1071972721737187378) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958097) (lf 1071946878650089508) (lf 1958097) (lf 1958097))))) (node (node (node (node (lf 1597573) (lf 16577880243) (lf 792724797909237798) (lf 1597573)) (node (lf 105014032031887) (lf 14228414548) (lf 105014032031887) (lf 105014032031887)) (node (lf 1482805) (lf 6420241649148895789096) (lf 1482805) (lf 1482805)) (node (lf 1071971074416656582) (lf 950373883335802942) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 110511187370117) (lf 3318163) (lf 9002947953457562779696) (lf 110511187370117)) (node (lf 31339370061863) (lf 6715425569931664982032) (lf 31339370061863) (lf 31339370061863)) (node (lf 35737953542169) (lf 7600977388355065577518) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023635) (lf 7674638242969750470664) (lf 2023635) (lf 2023635))) (node (node (lf 113809185431687) (lf 3506487) (lf 113809185431687) (lf 113809185431687)) (node (lf 59926403964941) (lf 7822320290746845429784) (lf 59926403964941) (lf 59926403964941)) (node (lf 34638307647519) (lf 950340894362599432) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 8560054939110678544396) (lf 1892547) (lf 1892547))) (node (node (lf 10182836929063844724740) (lf 3178857) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015105904807) (lf 12214829110) (lf 105015105904807) (lf 105015105904807)) (node (lf 99135754527527676485861384) (lf 950367284521107492) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 738671706776043540) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 4630618117) (lf 134706483601589) (lf 792726996664057898) (lf 4630618117)) (node (lf 1368227) (lf 107214598045750) (lf 1368227) (lf 1368227)) (node (lf 64325255864341) (lf 837761893963087912) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027448525) (lf 1071986467847127148) (lf 14027448525) (lf 14027448525))) (node (node (lf 9597722763) (lf 3178773) (lf 130849266171960) (lf 9597722763)) (node (lf 89464347826477860678582280) (lf 954842293893496848) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 33539064487979) (lf 7822257256844736544822) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777865) (lf 1062924286098374664) (lf 1777865) (lf 1777865))) (node (node (lf 7600842271574514024582) (lf 3162431) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 95119232770189) (lf 95668786282536) (lf 95119232770189) (lf 95119232770189)) (node (lf 4362592317) (lf 950340894631034892) (lf 4362592317) (lf 4362592317)) (node (lf 7852564549) (lf 1044912086343680012) (lf 7852564549) (lf 7852564549))) (node (node (lf 954862087250813060) (lf 3178869) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1450033) (lf 1032256) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443753096) (lf 1071972720931880998) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944442740780) (lf 1062930883168141332) (lf 13429788191944442740780) (lf 13429788191944442740780)))) (node (node (node (lf 2617319431) (lf 13872496543863466164312) (lf 1062942977796046890) (lf 2617319431)) (node (lf 125906229502117) (lf 7822104113566684741648) (lf 125906229502117) (lf 125906229502117)) (node (lf 1499191) (lf 954855488033030184) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 7674485120582419595272) (lf 1728707) (lf 1728707))) (node (node (lf 9887797121270128132100) (lf 3326245) (lf 1071986461069115448) (lf 9887797121270128132100)) (node (lf 1044931881915957384) (lf 10201579544) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1126004372998013082) (lf 102262634971194) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1663131) (lf 6051171644292049518604) (lf 1663131) (lf 1663131))) (node (node (lf 5435957261) (lf 3375437) (lf 5435957261) (lf 5435957261)) (node (lf 26941189349391) (lf 109962706092076) (lf 26941189349391) (lf 26941189349391)) (node (lf 46734412128261) (lf 950352989393338382) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 8707745985290935238668) (lf 7047274535) (lf 7047274535))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 14228111444) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114947084) (lf 950367285326413872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 7674638258362913259556) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 40134926082057) (lf 14020088513050675216444) (lf 936845484885508144) (lf 40134926082057)) (node (lf 127005338443943) (lf 9664692240) (lf 127005338443943) (lf 127005338443943)) (node (lf 1107989974220161190) (lf 7822338316140471222316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9002984002601856041108) (lf 747672308692598792) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 17043571204107) (lf 3457327) (lf 1098992666072973372) (lf 17043571204107)) (node (lf 129205167055019) (lf 810731503863889944) (lf 129205167055019) (lf 129205167055019)) (node (lf 35738356244535) (lf 112158642372672) (lf 35738356244535) (lf 35738356244535)) (node (lf 843877) (lf 738667308729532428) (lf 843877) (lf 843877))) (node (node (lf 792713258540826760) (lf 3539285) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 61026049777679) (lf 11677974574) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181895) (lf 116008409301012) (lf 5302181895) (lf 5302181895)) (node (lf 13282128667113555558440) (lf 792711603769704462) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3959676955) (lf 878301993096364056) (lf 3959676955) (lf 3959676955)) (node (lf 92487031319405306755432466) (lf 810734802667208734) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8707854109071898132620) (lf 116011630624824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709713) (lf 936838887815741476) (lf 15906709713) (lf 15906709713)))))) (node (node (node (node (node (lf 90117) (lf 1908945) (lf 8707718976887310499876) (lf 90117)) (node (lf 12550660251) (lf 12080930868) (lf 12550660251) (lf 12550660251)) (node (lf 133603213615283) (lf 837756400565698590) (lf 133603213615283) (lf 133603213615283)) (node (lf 61028197556295) (lf 134154579509304) (lf 61028197556295) (lf 61028197556295))) (node (node (lf 79791760605869320014209028) (lf 14093884496544365527102) (lf 7231979457584931782704) (lf 79791760605869320014209028)) (node (lf 127005875298439) (lf 756683906530738192) (lf 127005875298439) (lf 127005875298439)) (node (lf 35737953558581) (lf 6863008546213539004462) (lf 35737953558581) (lf 35737953558581)) (node (lf 680007) (lf 8781397851398063046664) (lf 680007) (lf 680007))) (node (node (lf 43433863553039) (lf 3309873) (lf 7674728344649111994430) (lf 43433863553039)) (node (lf 8633913991695749628042) (lf 837753097870065688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 35738356211743) (lf 116556554731584) (lf 35738356211743) (lf 35738356211743)) (node (lf 942183) (lf 8781388846397831544844) (lf 942183) (lf 942183))) (node (node (lf 936845489248239752) (lf 3490135) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 91277957943850287122137102) (lf 112162266251316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165191) (lf 1044951121959649300) (lf 13893165191) (lf 13893165191)) (node (lf 15638257833) (lf 1062927584633225230) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 1335435) (lf 68727329415253) (lf 936839987327336486) (lf 1335435)) (node (lf 104464276177038) (lf 1597560) (lf 104464276177038) (lf 104464276177038)) (node (lf 33538661834789) (lf 774711502937882664) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 950373883738456132) (lf 1712209) (lf 1712209))) (node (node (lf 110512261243017) (lf 3293449) (lf 1098976173398360114) (lf 110512261243017)) (node (lf 57727112241161) (lf 819734301314039824) (lf 57727112241161) (lf 57727112241161)) (node (lf 35737953443865) (lf 918833285130879028) (lf 35737953443865) (lf 35737953443865)) (node (lf 1108004269683425430) (lf 7674647250169005228040) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 113810124955787) (lf 3309881) (lf 113810124955787) (lf 113810124955787)) (node (lf 59927477755949) (lf 100066161770526) (lf 59927477755949) (lf 59927477755949)) (node (lf 105015911309487) (lf 950357387037261832) (lf 105015911309487) (lf 105015911309487)) (node (lf 1990851) (lf 7010555458514021908492) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235091) (lf 3342697) (lf 117108257235091) (lf 117108257235091)) (node (lf 131403384971407) (lf 113262180548666) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455598217) (lf 1098994318561935396) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 7010555462912068419604) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 10000343173) (lf 1103514964915290292) (lf 8560081977201117233194) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 116561319460928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 93091568025198314593222676) (lf 918826688061112360) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448465) (lf 6272523563778688778248) (lf 14027448465) (lf 14027448465))) (node (node (lf 11476787339) (lf 3408153) (lf 1098982770468175928) (lf 11476787339)) (node (lf 97318121824393) (lf 95667712540696) (lf 97318121824393) (lf 97318121824393)) (node (lf 94905178124558541550600218) (lf 100063611715638) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 679963) (lf 9002866866674037407752) (lf 679963) (lf 679963))) (node (node (lf 44531361898509) (lf 3522881) (lf 44531361898509) (lf 44531361898509)) (node (lf 130304007577741) (lf 109962437656616) (lf 130304007577741) (lf 130304007577741)) (node (lf 4362575929) (lf 116007872430092) (lf 4362575929) (lf 4362575929)) (node (lf 15638241477) (lf 882782497342455820) (lf 15638241477) (lf 15638241477))) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416622097) (lf 13422805064) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980235) (lf 116009885728810) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 7674593222366639472676) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 13355786375) (lf 2056315) (lf 8560226092389193351210) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 94567664025616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 93694038668630720082395158) (lf 810742495222071340) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 8707529810309797806088) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 95117487743109) (lf 3309863) (lf 1044939574134423612) (lf 95117487743109)) (node (lf 90068884532267570048622626) (lf 756688304577249304) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 68723570860085) (lf 918836586887086138) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369941) (lf 7674485122781442850828) (lf 8389369941) (lf 8389369941))) (node (node (lf 5436219409) (lf 3359055) (lf 5436219409) (lf 5436219409)) (node (lf 34637904994319) (lf 11543740460) (lf 34637904994319) (lf 34637904994319)) (node (lf 125907840344261) (lf 950363984509779982) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 8707908114877520871436) (lf 15638257863) (lf 15638257863))) (node (node (lf 31337759285257) (lf 3383707) (lf 31337759285257) (lf 31337759285257)) (node (lf 11879702673) (lf 756691603112132638) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323589) (lf 116010422566962) (lf 130306155323589) (lf 130306155323589)) (node (lf 1076488969238724782) (lf 801730897652367396) (lf 1076488969238724782) (lf 1076488969238724782))))) (node (node (node (node (lf 155655) (lf 1071986469257216176) (lf 8707800041680603316260) (lf 155655)) (node (lf 1302559) (lf 12483584058) (lf 1302559) (lf 1302559)) (node (lf 133602945163411) (lf 954849988058808350) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644900102929465358) (lf 127557509644348) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 92919001325703) (lf 3195139) (lf 9002866888664269963312) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 756683910691487760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35737953558569) (lf 918829986595995694) (lf 35737953558569) (lf 35737953558569)) (node (lf 974871) (lf 7231889363602151653384) (lf 974871) (lf 974871))) (node (node (lf 81605370723245044590043146) (lf 3227955) (lf 9002947961154144174142) (lf 81605370723245044590043146)) (node (lf 26941055131661) (lf 837753101628162072) (lf 26941055131661) (lf 26941055131661)) (node (lf 69823350956063) (lf 8456732736) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 8560036924712169029644) (lf 1892581) (lf 1892581))) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221931) (lf 12080627764) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259986953) (lf 950350791846445092) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 1044913185855340558) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1089541) (lf 66528305913909) (lf 936839987327369254) (lf 1089541)) (node (lf 4362330129) (lf 1597564) (lf 4362330129) (lf 4362330129)) (node (lf 64324987412517) (lf 7600842277067709333544) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388905489) (lf 1098994320709419076) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 7379454317793297612932) (lf 3244301) (lf 8707718984583891894322) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 918813493921579024) (lf 31338833158153) (lf 31338833158153)) (node (lf 94298575369917379513745432) (lf 900818889574252596) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973385241) (lf 936823494652919816) (lf 5973385241) (lf 5973385241))) (node (node (lf 113811198697607) (lf 3522875) (lf 113811198697607) (lf 113811198697607)) (node (lf 59926403915789) (lf 112160789856286) (lf 59926403915789) (lf 59926403915789)) (node (lf 860289795624386718) (lf 950367282642059272) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7315726437) (lf 8707655913298387664908) (lf 7315726437) (lf 7315726437))) (node (node (lf 117110136316053) (lf 3260781) (lf 117110136316053) (lf 117110136316053)) (node (lf 131404458745999) (lf 12483280954) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107132035209) (lf 116009617260582) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478797) (lf 7010564470111323176980) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 11074117765) (lf 8121147447) (lf 93462515351594) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 109964250021960) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 134702322458773) (lf 7600959370658021179432) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432081) (lf 7010393326728413020168) (lf 14027432081) (lf 14027432081))) (node (node (lf 7453250302387237781643) (lf 3473695) (lf 1071964470836232248) (lf 7453250302387237781643)) (node (lf 128104984289445) (lf 10201071640) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015911211163) (lf 900819989354315830) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810635) (lf 8560226073697495678984) (lf 1810635) (lf 1810635))) (node (node (lf 3288473615) (lf 3227973) (lf 3288473615) (lf 3288473615)) (node (lf 8707655931444491223180) (lf 11275305000) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 565315) (lf 1044951121422778380) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1071933684510588940) (lf 15906676901) (lf 15906676901))) (node (node (lf 12282175639) (lf 3449251) (lf 12282175639) (lf 12282175639)) (node (lf 35737416572945) (lf 13691240524) (lf 35737416572945) (lf 35737416572945)) (node (lf 1679437) (lf 1044951123436044330) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 765702100364902436) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 11208417415) (lf 8523833403) (lf 96761050234928) (lf 11208417415)) (node (lf 88858040197222780681601030) (lf 102264245534736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015642841255) (lf 819749698234925100) (lf 105015642841255) (lf 105015642841255)) (node (lf 134705007206597) (lf 738665109437841416) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 774698310208405636) (lf 3195179) (lf 936856480001851452) (lf 774698310208405636)) (node (lf 102816082665643) (lf 6862963498122637312024) (lf 102816082665643) (lf 102816082665643)) (node (lf 68723839311917) (lf 927851479636181056) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832804045) (lf 666609714691473420) (lf 14832804045) (lf 14832804045))) (node (node (lf 97316511015049) (lf 3211601) (lf 97316511015049) (lf 97316511015049)) (node (lf 25841409253391) (lf 102266258800686) (lf 25841409253391) (lf 25841409253391)) (node (lf 8412634141899923931268) (lf 1071972719321268238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 9003074034455920082956) (lf 16040911015) (lf 16040911015))) (node (node (lf 84122707067016) (lf 3506559) (lf 84122707067016) (lf 84122707067016)) (node (lf 11879653521) (lf 774706001621647390) (lf 11879653521) (lf 11879653521)) (node (lf 130306960629957) (lf 950373882530496562) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958121) (lf 855774093315080228) (lf 1958121) (lf 1958121))))) (node (node (node (node (lf 1138821) (lf 16577896691) (lf 9003074047650059616292) (lf 1138821)) (node (lf 34636696870935) (lf 13423370312) (lf 34636696870935) (lf 34636696870935)) (node (lf 8929043885775664726162) (lf 954849990474891294) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405532717255) (lf 130856044576828) (lf 131405532717255) (lf 131405532717255))) (node (node (lf 92918464454789) (lf 3260675) (lf 9002893910262034235440) (lf 92918464454789)) (node (lf 31338833174565) (lf 6641611572038928285712) (lf 31338833174565) (lf 31338833174565)) (node (lf 66524279136297) (lf 95665833639982) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023641) (lf 792708304966385672) (lf 2023641) (lf 2023641))) (node (node (lf 113809185431691) (lf 3522869) (lf 113809185431691) (lf 113809185431691)) (node (lf 59926403964965) (lf 954846689523925016) (lf 59926403964965) (lf 59926403964965)) (node (lf 34638576082975) (lf 954875279510765644) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876131) (lf 765688906493804556) (lf 1876131) (lf 1876131))) (node (node (lf 1220629) (lf 3260771) (lf 1220629) (lf 1220629)) (node (lf 105015240155279) (lf 112162400469046) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729796874249) (lf 116009483042852) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 8707908115977032499214) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 4630585349) (lf 112434528969722038816768052) (lf 9002866883166711824422) (lf 4630585349)) (node (lf 352291) (lf 918828892922937388) (lf 352291) (lf 352291)) (node (lf 64325524332597) (lf 819747495453573160) (lf 64325524332597) (lf 64325524332597)) (node (lf 1513254010118275088) (lf 1062977069569114216) (lf 1513254010118275088) (lf 1513254010118275088))) (node (node (lf 1006739467) (lf 3162383) (lf 114354578489400) (lf 1006739467)) (node (lf 57728186064937) (lf 7527172381168909221904) (lf 57728186064937) (lf 57728186064937)) (node (lf 1531963) (lf 837769590544482358) (lf 1531963) (lf 1531963)) (node (lf 1777877) (lf 882780298319200264) (lf 1777877) (lf 1777877))) (node (node (lf 7600842263877932630150) (lf 3277117) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318390292645) (lf 10604216350) (lf 97318390292645) (lf 97318390292645)) (node (lf 105015575691422) (lf 1071972718918615048) (lf 105015575691422) (lf 105015575691422)) (node (lf 7852630117) (lf 855760899175546892) (lf 7852630117) (lf 7852630117))) (node (node (lf 954862087250813074) (lf 3285391) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8781505959783715651726) (lf 14227767360) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8560226109437932765320) (lf 950373881725190182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845590572) (lf 1071938082557067284) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 13221798021) (lf 135805928259766) (lf 882798990016872490) (lf 13221798021)) (node (lf 99517145063557) (lf 83572547584016) (lf 99517145063557) (lf 99517145063557)) (node (lf 1098977826827436180) (lf 918826691014000680) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1712273) (lf 6493893499862860808200) (lf 1712273) (lf 1712273))) (node (node (lf 9887797105876965343236) (lf 3227941) (lf 1098992666072973368) (lf 9887797105876965343236)) (node (lf 1044931881915957412) (lf 116558433779736) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 855786745484361882) (lf 900822184887844922) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056403) (lf 8707908112678497615880) (lf 2056403) (lf 2056403))) (node (node (lf 26939175837705) (lf 3375433) (lf 26939175837705) (lf 26939175837705)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 1613893) (lf 950340894765252622) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 8707718963693170966540) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12282224791) (lf 3219847) (lf 12282224791) (lf 12282224791)) (node (lf 11215908654132681342992) (lf 13825458254) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 59928820162573) (lf 950357389721616432) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503584176538449985582) (lf 8707628904894762926116) (lf 13503584176538449985582) (lf 13503584176538449985582)))) (node (node (node (lf 22541666230281) (lf 68727329366077) (lf 1062946276330897456) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 113259361976336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015642742935) (lf 837764096744439852) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 8707601867903835865096) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 918828891447050372) (lf 3326251) (lf 1044949469739221052) (lf 918828891447050372)) (node (lf 129205167038635) (lf 783709906099617816) (lf 129205167038635) (lf 129205167038635)) (node (lf 11658900734477227950124) (lf 927853678659469376) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1810649) (lf 6272631652368769122316) (lf 1810649) (lf 1810649))) (node (node (lf 114908697043081) (lf 3424597) (lf 114908697043081) (lf 114908697043081)) (node (lf 61026049810447) (lf 116559910174766) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302198343) (lf 950352989795991572) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 765690006005432334) (lf 1908841) (lf 1908841))) (node (node (lf 118757524684936) (lf 878297594512916496) (lf 118757524684936) (lf 118757524684936)) (node (lf 92484965266054652776169490) (lf 783713200876404766) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707854109071898132676) (lf 1098994319501459506) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958065) (lf 1098968476816965668) (lf 1958065) (lf 1958065))))) (node (node (node (node (lf 1138823) (lf 16846315699) (lf 7674638259462424887334) (lf 1138823)) (node (lf 105014031999119) (lf 14228676692) (lf 105014031999119) (lf 105014031999119)) (node (lf 33538930286643) (lf 6641602578033813061672) (lf 33538930286643) (lf 33538930286643)) (node (lf 936862535504150670) (lf 1044951124778221630) (lf 936862535504150670) (lf 936862535504150670))) (node (node (lf 110512261111941) (lf 3350935) (lf 8707908134668730171440) (lf 110512261111941)) (node (lf 26940786663433) (lf 810727102059282448) (lf 26940786663433) (lf 26940786663433)) (node (lf 66524816023605) (lf 819754092523339828) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728663) (lf 8560081958509419560968) (lf 1728663) (lf 1728663))) (node (node (lf 96217938927759) (lf 3522871) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538393350181) (lf 92369580261406) (lf 33538393350181) (lf 33538393350181)) (node (lf 69823216672815) (lf 950349690455752712) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892515) (lf 8707628891700623392780) (lf 1892515) (lf 1892515))) (node (node (lf 83418980840614172431630340) (lf 3211625) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 96218744414351) (lf 12214845494) (lf 96218744414351) (lf 96218744414351)) (node (lf 110514274869385) (lf 950373881590972452) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 7010501419716539875348) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 2483200005) (lf 134705544077493) (lf 792726996932493354) (lf 2483200005)) (node (lf 1400995) (lf 954870335600754742) (lf 1400995) (lf 1400995)) (node (lf 33538661720085) (lf 7822257249148155150376) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448521) (lf 1099008065611399276) (lf 14027448521) (lf 14027448521))) (node (node (lf 10403029131) (lf 3227925) (lf 134148203708472) (lf 10403029131)) (node (lf 89464347826477860678565896) (lf 79173159682064) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 33539064487963) (lf 837769594571014198) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777817) (lf 1071931485487333384) (lf 1777817) (lf 1777817))) (node (node (lf 1187857) (lf 3211583) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 98967321215016) (lf 130303739125925) (lf 130303739125925)) (node (lf 35738356228145) (lf 950350790235832332) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852564517) (lf 1062926485121597452) (lf 7852564517) (lf 7852564517))) (node (node (lf 1237015) (lf 3195253) (lf 1237015) (lf 1237015)) (node (lf 35737416622125) (lf 112163608428616) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663051) (lf 1098994318696153126) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 1098959680723976212) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 2617368583) (lf 13872496543863466164280) (lf 1071950177185005610) (lf 2617368583)) (node (lf 125906229436549) (lf 684626316519211024) (lf 125906229436549) (lf 125906229436549)) (node (lf 34638441930803) (lf 6641611587432091074604) (lf 34638441930803) (lf 34638441930803)) (node (lf 1990867) (lf 6272559592575707807752) (lf 1990867) (lf 1990867))) (node (node (lf 9887797121270329483268) (lf 3162407) (lf 1099008059235991608) (lf 9887797121270329483268)) (node (lf 1044931881915941000) (lf 711652312329994264) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1126002723126591642) (lf 102262903406650) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056347) (lf 6493893502061884063756) (lf 2056347) (lf 2056347))) (node (node (lf 44533509398541) (lf 3391821) (lf 44533509398541) (lf 44533509398541)) (node (lf 61026184060971) (lf 112161729380396) (lf 61026184060971) (lf 61026184060971)) (node (lf 97926681079912863791333380) (lf 950356287928270862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 8560226075896518934540) (lf 7449927751) (lf 7449927751))) (node (node (lf 13745439023113) (lf 3441021) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526737) (lf 1015928) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082829) (lf 950373882396278832) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 8560081973902582349860) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 79790579942186610048679940) (lf 14020088513050138345532) (lf 1044931877553012784) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 9664708624) (lf 127005875314855) (lf 127005875314855)) (node (lf 1107989974220161174) (lf 918828890037256236) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002017000365523092) (lf 747672308961034248) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 25839664226315) (lf 3178801) (lf 1062977062656868412) (lf 25839664226315)) (node (lf 6862972516324592599178) (lf 6863008534118911098904) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 35738356244527) (lf 954876376337989696) (lf 35738356244527) (lf 35738356244527)) (node (lf 876645) (lf 7010501415318493364236) (lf 876645) (lf 876645))) (node (node (lf 936828446616682632) (lf 3359063) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 61027123585039) (lf 100067638165556) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893181639) (lf 116008409333780) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 7010555459613533536270) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3959644179) (lf 107212584779800) (lf 3959644179) (lf 3959644179)) (node (lf 102816619602099) (lf 6863008537417445982238) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854107422429315212) (lf 116012436029496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906709681) (lf 1044925280483246116) (lf 15906709681) (lf 15906709681)))))) (node (node (node (node (node (lf 155653) (lf 1908913) (lf 9002866882067200196644) (lf 155653)) (node (lf 12550627475) (lf 12215148598) (lf 12550627475) (lf 12550627475)) (node (lf 133602810945683) (lf 900806791725056030) (lf 133602810945683) (lf 133602810945683)) (node (lf 61028197523471) (lf 116011227922492) (lf 61028197523471) (lf 61028197523471))) (node (node (lf 84122371432583) (lf 14093884494345342271550) (lf 7674701315354766327856) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 7527028265980833103888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 31339772813353) (lf 819750793988456494) (lf 31339772813353) (lf 31339772813353)) (node (lf 974931) (lf 6494019600652427411464) (lf 974931) (lf 974931))) (node (node (lf 43433863667727) (lf 3326257) (lf 8560172060188781084734) (lf 43433863667727)) (node (lf 1417261) (lf 7379535382582227583000) (lf 1417261) (lf 1417261)) (node (lf 69823350956087) (lf 116556688949312) (lf 69823350956087) (lf 69823350956087)) (node (lf 942187) (lf 9002749775282748817420) (lf 942187) (lf 942187))) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 97318524510375) (lf 116560312827956) (lf 97318524510375) (lf 97318524510375)) (node (lf 8486430125394151096454) (lf 1062965520469164052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241481) (lf 855761998687207438) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1597579) (lf 68727597867093) (lf 1044926379994841126) (lf 1597579)) (node (lf 855771350710796430) (lf 1015843) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 33538661834773) (lf 6715398561528040243240) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523156041) (lf 1044951125180874820) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 6198790635083801870468) (lf 3326217) (lf 855781789896507442) (lf 6198790635083801870468)) (node (lf 31339370061861) (lf 837748699823554576) (lf 31339370061861) (lf 31339370061861)) (node (lf 66524816023593) (lf 954862082686713908) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 74770817679368) (lf 1777753) (lf 1777753))) (node (node (lf 113811198697611) (lf 3326265) (lf 113811198697611) (lf 113811198697611)) (node (lf 59926672416781) (lf 102265185058846) (lf 59926672416781) (lf 59926672416781)) (node (lf 105015911309471) (lf 116007603994632) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990819) (lf 7231916387398939181068) (lf 1990819) (lf 1990819))) (node (node (lf 117110136283283) (lf 3178861) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015105872015) (lf 116560715481146) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906181) (lf 950352991003951142) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 8707655917696434176020) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 11074084997) (lf 134705476960436) (lf 8707655929791062081578) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 13087244352) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99517816152213) (lf 954855485616947240) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 6493884492663606050824) (lf 14027432137) (lf 14027432137))) (node (node (lf 13624270987) (lf 3424537) (lf 936856480001851448) (lf 13624270987)) (node (lf 128104984289447) (lf 98966247473176) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015911276715) (lf 100063880151094) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 7674728314962298044424) (lf 1007643) (lf 1007643))) (node (node (lf 1140973577) (lf 3547567) (lf 1140973577) (lf 1140973577)) (node (lf 130303739076749) (lf 112161460944936) (lf 130303739076749) (lf 130303739076749)) (node (lf 4362575921) (lf 116007872462860) (lf 4362575921) (lf 4362575921)) (node (lf 15638241445) (lf 936825693676208140) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268893331) (lf 3375481) (lf 10268893331) (lf 10268893331)) (node (lf 35737416605737) (lf 116561923440716) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772278987) (lf 950363986388828202) (lf 15772278987) (lf 15772278987)) (node (lf 15906480301) (lf 8560036937906308562980) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 10134610055) (lf 8523849851) (lf 8707800044979138199594) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 95667175669776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 93696104730989123407855654) (lf 7527082324569524437036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 6125057697579801018376) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 112709673787525) (lf 3326247) (lf 1062953972912341052) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 7822176175558769311768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 68723570860077) (lf 954865383906115642) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389369933) (lf 8559928838321111941132) (lf 8389369933) (lf 8389369933))) (node (node (lf 79724190736521) (lf 3408207) (lf 79724190736521) (lf 79724190736521)) (node (lf 61027123601455) (lf 11543756844) (lf 61027123601455) (lf 61027123601455)) (node (lf 125908377247941) (lf 950367283044712462) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 8781695091172493295628) (lf 15638257831) (lf 15638257831))) (node (node (lf 3825410057) (lf 3408255) (lf 3825410057) (lf 3825410057)) (node (lf 97318390276241) (lf 7600815249972386922526) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912724033677) (lf 116010422599730) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 7010564478907416199204) (lf 1958125) (lf 1958125))))) (node (node (node (node (lf 155659) (lf 1990771) (lf 8707908128071660404772) (lf 155659)) (node (lf 4228112411) (lf 13087752250) (lf 4228112411) (lf 4228112411)) (node (lf 133603213598867) (lf 86869472182302) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929432590) (lf 129749620514876) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 110511187370119) (lf 3219847) (lf 7674728336952530599984) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 6641602564839673528336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35737953558553) (lf 927837185984954414) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 7674611221371986198536) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 81605370723245044590043142) (lf 3277107) (lf 9003083069142965534782) (lf 81605370723245044590043142)) (node (lf 59926672416811) (lf 900803493190172696) (lf 59926672416811) (lf 59926672416811)) (node (lf 34638576148527) (lf 918844283200045128) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925349) (lf 8707610877302113878028) (lf 1925349) (lf 1925349))) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (node (lf 105015240155303) (lf 102266795671606) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874309) (lf 950352990869733412) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 1062927584633257998) (lf 1925227) (lf 1925227)))) (node (node (node (lf 872488965) (lf 68727329300565) (lf 1044926379994873894) (lf 872488965)) (node (lf 4362280977) (lf 1335422) (lf 4362280977) (lf 4362280977)) (node (lf 64324987412501) (lf 810740296198815784) (lf 64324987412501) (lf 64324987412501)) (node (lf 1513254010252525640) (lf 1044951125986181200) (lf 1513254010252525640) (lf 1513254010252525640))) (node (node (lf 7379454317793767399558) (lf 3260685) (lf 9002866889763781591090) (lf 7379454317793767399558)) (node (lf 57728185999397) (lf 927820693310537744) (lf 57728185999397) (lf 57728185999397)) (node (lf 94300641436780481776877592) (lf 918833288083767348) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 8120901705) (lf 1044909887320424456) (lf 8120901705) (lf 8120901705))) (node (node (lf 113811198828687) (lf 3178813) (lf 113811198828687) (lf 113811198828687)) (node (lf 59927477723149) (lf 113260301500446) (lf 59927477723149) (lf 59927477723149)) (node (lf 105015844192430) (lf 950373879711924232) (lf 105015844192430) (lf 105015844192430)) (node (lf 7852597349) (lf 9002803818478277361676) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136283269) (lf 3309933) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010555477762724118670) (lf 13422362688) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906121) (lf 116009617293350) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792429645) (lf 81367887446036) (lf 68726792429645) (lf 68726792429645)))) (node (node (node (lf 13221601413) (lf 8523800631) (lf 936842186350592042) (lf 13221601413)) (node (lf 99517413531813) (lf 954875284275494988) (lf 99517413531813) (lf 99517413531813)) (node (lf 99517749035156) (lf 7822320299542938452008) (lf 99517749035156) (lf 99517749035156)) (node (lf 1712329) (lf 7231754255613330292744) (lf 1712329) (lf 1712329))) (node (node (lf 1155085) (lf 3490079) (lf 1044949469739221048) (lf 1155085)) (node (lf 128104447385737) (lf 109961363914776) (lf 128104447385737) (lf 128104447385737)) (node (lf 138001528610987) (lf 918834387863830582) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 8707800026287440527368) (lf 2056413) (lf 2056413))) (node (node (lf 5435957263) (lf 3260741) (lf 5435957263) (lf 5435957263)) (node (lf 1062946280693907596) (lf 11275321384) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1614019) (lf 1062965519932293132) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1098955282677465100) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671546515) (lf 3473785) (lf 10671546515) (lf 10671546515)) (node (lf 91880723694654925561987088) (lf 116562057658446) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 59928551710789) (lf 1062965521945559082) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438094895) (lf 765702100633337892) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 13356032135) (lf 16846315707) (lf 855780690384846896) (lf 13356032135)) (node (lf 88859811120685952419553314) (lf 9664200720) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015642841239) (lf 819749698637578284) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330671253) (lf 738665109706276872) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 918813498284261508) (lf 3244331) (lf 1044942872669356092) (lf 918813498284261508)) (node (lf 96218878664843) (lf 774702703086764056) (lf 96218878664843) (lf 96218878664843)) (node (lf 68723570810925) (lf 954873077803057216) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 8559955859918876213260) (lf 778319) (lf 778319))) (node (node (lf 114908697059465) (lf 3342673) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026049810471) (lf 11677466670) (lf 61026049810471) (lf 61026049810471)) (node (lf 8412670170696942895236) (lf 1098994317085540366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 738668408241160206) (lf 16577781927) (lf 16577781927))) (node (node (lf 972861642219094152) (lf 3539327) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 797232803100295312) (lf 7527046288075924013086) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121509793800333) (lf 1044951123972915250) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927441) (lf 1044925280483213348) (lf 16040927441) (lf 16040927441))))) (node (node (node (node (lf 1204357) (lf 16846332147) (lf 765703200144965670) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 13691805772) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8929061900174174208146) (lf 954849990743326750) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 113813078204559) (lf 134154579509308) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 110510650499205) (lf 3285391) (lf 8560226095687728234544) (lf 110510650499205)) (node (lf 22542605918217) (lf 783705504295010320) (lf 22542605918217) (lf 22542605918217)) (node (lf 66524279136281) (lf 95665967857710) (lf 66524279136281) (lf 66524279136281)) (node (lf 1777815) (lf 792708305234821128) (lf 1777815) (lf 1777815))) (node (node (lf 87420906365063) (lf 3359031) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538124898317) (lf 83570937298968) (lf 33538124898317) (lf 33538124898317)) (node (lf 69823216705583) (lf 950336496316022792) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925351) (lf 7231889365801174908940) (lf 1925351) (lf 1925351))) (node (node (lf 46730922074117) (lf 3309923) (lf 46730922074117) (lf 46730922074117)) (node (lf 131404458762415) (lf 116560447045686) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135164195684672269221896) (lf 116009483075620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 6567779561946705330196) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1409392645) (lf 112434676543674628493180980) (lf 8560226090190170095654) (lf 1409392645)) (node (lf 417827) (lf 107214061666350) (lf 417827) (lf 417827)) (node (lf 31339638464533) (lf 7600878305864728363048) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858317001) (lf 1071984268823871592) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 2885787659) (lf 3293455) (lf 127550328635448) (lf 2885787659)) (node (lf 57727649128457) (lf 7822320286348798918672) (lf 57727649128457) (lf 57727649128457)) (node (lf 34638710399027) (lf 7379535399074901999670) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368585) (lf 936823494652952584) (lf 14564368585) (lf 14564368585))) (node (node (lf 7600842271574581174410) (lf 3309885) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318390292621) (lf 10604232734) (lf 97318390292621) (lf 97318390292621)) (node (lf 35738356260921) (lf 1098994316682887176) (lf 35738356260921) (lf 35738356260921)) (node (lf 7315693637) (lf 882782497342423052) (lf 7315693637) (lf 7315693637))) (node (node (lf 7822230218758660702340) (lf 3342703) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715618958) (lf 983104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262138234951729288) (lf 1044951123167608870) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 1098959680723943444) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1105927) (lf 66528306077753) (lf 936842186350624810) (lf 1105927)) (node (lf 125906229469349) (lf 6346364587667236257808) (lf 125906229469349) (lf 125906229469349)) (node (lf 1098977826827436180) (lf 918826691282436136) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 639585917903945736) (lf 696403) (lf 696403))) (node (node (lf 81000834017446539126980612) (lf 3260709) (lf 1062977062656868408) (lf 81000834017446539126980612)) (node (lf 8560081976655523119240) (lf 10201530392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1126004372998078634) (lf 918836583665762362) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728667) (lf 8781695088973470040072) (lf 1728667) (lf 1728667))) (node (node (lf 44531361882121) (lf 3408201) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189349415) (lf 102266124582956) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734412161093) (lf 950349690858405902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 9002866868873060663308) (lf 1892455) (lf 1892455))) (node (node (lf 12282159239) (lf 3375485) (lf 12282159239) (lf 12282159239)) (node (lf 11215908654132681310224) (lf 14228062292) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 59928551661581) (lf 116010288349232) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538181550126) (lf 792723698129174564) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 40133852274697) (lf 14020088513050675347548) (lf 855780690384879664) (lf 40133852274697)) (node (lf 100617059377319) (lf 116557896908816) (lf 100617059377319) (lf 100617059377319)) (node (lf 135802505322663) (lf 94566053576748) (lf 135802505322663) (lf 135802505322663)) (node (lf 8117540287063797563540) (lf 8781388844198808289288) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 918828891648401540) (lf 3375405) (lf 1062963868517138492) (lf 918828891648401540)) (node (lf 129204227498123) (lf 6715425574329711493144) (lf 129204227498123) (lf 129204227498123)) (node (lf 11658900736126696718380) (lf 112158239719488) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1810641) (lf 6493992581253686394892) (lf 1810641) (lf 1810641))) (node (node (lf 114910844559501) (lf 3473749) (lf 114910844559501) (lf 114910844559501)) (node (lf 34637770711055) (lf 11677925422) (lf 34637770711055) (lf 34637770711055)) (node (lf 6912811079) (lf 950356288330924052) (lf 6912811079) (lf 6912811079)) (node (lf 66527500509225) (lf 8560054940210190172174) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 118757524668552) (lf 810727101253836816) (lf 118757524668552) (lf 118757524668552)) (node (lf 92487031319406406334308386) (lf 7822230222052832739358) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8117504253868195217548) (lf 14160461880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040730801) (lf 855774093315112996) (lf 16040730801) (lf 16040730801))))) (node (node (node (node (lf 1204359) (lf 9224480056519836713138) (lf 8560081975002093977638) (lf 1204359)) (node (lf 87421510402190) (lf 983075) (lf 87421510402190) (lf 87421510402190)) (node (lf 31339638579237) (lf 6862963506918730334248) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071971074416656526) (lf 1062965523287736382) (lf 1071971074416656526) (lf 1071971074416656526))) (node (node (lf 92919001391241) (lf 3178761) (lf 9003074054247129382960) (lf 92919001391241)) (node (lf 57727649128487) (lf 7527082309176361648144) (lf 57727649128487) (lf 57727649128487)) (node (lf 31339638497305) (lf 7527091336166825705524) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023623) (lf 8707655911099364409352) (lf 2023623) (lf 2023623))) (node (node (lf 113810124972175) (lf 3178809) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055082509) (lf 94568603549726) (lf 26941055082509) (lf 26941055082509)) (node (lf 69823216672799) (lf 950350789967396872) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990891) (lf 9002776796880513089548) (lf 1990891) (lf 1990891))) (node (node (lf 10182981059645083369476) (lf 3228009) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 131403384971431) (lf 12482773050) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912455614601) (lf 1044951123033391140) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 9002749779680795328532) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 4630683653) (lf 134706416615636) (lf 7010555475006696325162) (lf 4630683653)) (node (lf 1466531) (lf 107214598537270) (lf 1466531) (lf 1466531)) (node (lf 64325524299813) (lf 837761897721184296) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448521) (lf 1099009165123027054) (lf 14027448521) (lf 14027448521))) (node (node (lf 11476770955) (lf 3277077) (lf 882809985133166648) (lf 11476770955)) (node (lf 97318121824421) (lf 86871619387416) (lf 97318121824421) (lf 97318121824421)) (node (lf 33539064422427) (lf 837769594705231926) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564270233) (lf 7231979435594699227144) (lf 14564270233) (lf 14564270233))) (node (node (lf 9346855575561) (lf 3350935) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739125901) (lf 100066832859176) (lf 130303739125901) (lf 130303739125901)) (node (lf 4362592313) (lf 950352989259120652) (lf 4362592313) (lf 4362592313)) (node (lf 6778560549) (lf 1071933684510556172) (lf 6778560549) (lf 6778560549))) (node (node (lf 2080579607) (lf 3228021) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365777) (lf 116561655005256) (lf 26941189365777) (lf 26941189365777)) (node (lf 5302231115) (lf 950356289807319082) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 6494001601647080685604) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 9597689991) (lf 13872496543863466033208) (lf 1098971775351881770) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 684626316653428752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 31339772796967) (lf 6715398563727063498796) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 666607515399782408) (lf 1728659) (lf 1728659))) (node (node (lf 95117487743115) (lf 3211559) (lf 1099009158747635768) (lf 95117487743115)) (node (lf 1400875) (lf 6641584554839210524696) (lf 1400875) (lf 1400875)) (node (lf 35738222026805) (lf 102263037624378) (lf 35738222026805) (lf 35738222026805)) (node (lf 1126020867216195738) (lf 639588116658765836) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 3288473609) (lf 3440973) (lf 3288473609) (lf 3288473609)) (node (lf 34637904994343) (lf 113261241024556) (lf 34637904994343) (lf 34637904994343)) (node (lf 97926681115941660810297348) (lf 950357387439915022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 8707800028486463782924) (lf 7449927719) (lf 7449927719))) (node (node (lf 31337759301653) (lf 3506557) (lf 31337759301653) (lf 31337759301653)) (node (lf 11879702701) (lf 1032312) (lf 11879702701) (lf 11879702701)) (node (lf 130305886871749) (lf 1062965522348212272) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 8707655926492527198244) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 79791760605864921497911300) (lf 14020088509751603462204) (lf 1062946276330930224) (lf 79791760605864921497911300)) (node (lf 100617059360903) (lf 711647910256951312) (lf 100617059360903) (lf 100617059360903)) (node (lf 1107986125593821334) (lf 918828890439909420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729171) (lf 7674593206973476683784) (lf 729171) (lf 729171))) (node (node (lf 17043571204103) (lf 3211569) (lf 1071984262045827132) (lf 17043571204103)) (node (lf 8633913991695816810658) (lf 819738699360550936) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 35738356244511) (lf 113257751363648) (lf 35738356244511) (lf 35738356244511)) (node (lf 942181) (lf 7674584201973245181964) (lf 942181) (lf 942181))) (node (node (lf 7674638247921714299016) (lf 3408215) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 91276186993368266130636814) (lf 102266661453876) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15503794375) (lf 950363984912433172) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757367775272) (lf 7674638246268285353998) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3959644171) (lf 107212585271320) (lf 3959644171) (lf 3959644171)) (node (lf 100617462112403) (lf 819741997895434270) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898083468) (lf 127557509644344) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941713) (lf 1062939679261163556) (lf 1941713) (lf 1941713)))))) (node (node (node (node (node (lf 286725) (lf 15638077617) (lf 8560172045895129923620) (lf 286725)) (node (lf 12550627467) (lf 12214362166) (lf 12550627467) (lf 12550627467)) (node (lf 102816619585683) (lf 918821190502973470) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465414) (lf 116011630624828) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 92918464454791) (lf 3162371) (lf 8560145030894435418160) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 7600815242275805528080) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 31339772813337) (lf 837765192497971246) (lf 31339772813337) (lf 31339772813337)) (node (lf 679959) (lf 765686707202113544) (lf 679959) (lf 679959))) (node (node (lf 81604190059559036492267526) (lf 3162419) (lf 9002893917958615629886) (lf 81604190059559036492267526)) (node (lf 26941055131685) (lf 7527109335172172431384) (lf 26941055131685) (lf 26941055131685)) (node (lf 35738356146207) (lf 8322482240) (lf 35738356146207) (lf 35738356146207)) (node (lf 942147) (lf 747674507715854348) (lf 942147) (lf 942147))) (node (node (lf 3422724115) (lf 3391835) (lf 3422724115) (lf 3422724115)) (node (lf 105015240155307) (lf 12080578612) (lf 105015240155307) (lf 105015240155307)) (node (lf 1646665) (lf 1071972719723921428) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 882783596854083598) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 1597587) (lf 68727597867061) (lf 1062940778772758566) (lf 1597587)) (node (lf 2080579601) (lf 1335420) (lf 2080579601) (lf 2080579601)) (node (lf 64325524299827) (lf 6862972514117985091624) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523155985) (lf 1062965523690389572) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 7379382255801213173892) (lf 3178765) (lf 1062947375842558002) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 7527109330774125920272) (lf 26940786647049) (lf 26940786647049)) (node (lf 66524816023577) (lf 98964100087860) (lf 66524816023577) (lf 66524816023577)) (node (lf 5973385289) (lf 855758700152291336) (lf 5973385289) (lf 5973385289))) (node (node (lf 96217938911367) (lf 3391803) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538124849165) (lf 10603724830) (lf 33538124849165) (lf 33538124849165)) (node (lf 105015911243935) (lf 116007604027400) (lf 105015911243935) (lf 105015911243935)) (node (lf 8929278100447367282850) (lf 7674638245168773726220) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516071190661) (lf 3195245) (lf 99516071190661) (lf 99516071190661)) (node (lf 131404458746023) (lf 12483231802) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502109321) (lf 950356289538883622) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 801722101290909716) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 13221568645) (lf 2023543) (lf 9002803834970951778346) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 13087260736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 134702322573477) (lf 92367030321192) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712333) (lf 630578718380752904) (lf 1712333) (lf 1712333))) (node (node (lf 11476885643) (lf 3408159) (lf 1044942872669356088) (lf 11476885643)) (node (lf 128104447402121) (lf 100065759117336) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015911276699) (lf 100064014368822) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608356753915930) (lf 8560172030501967134728) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 26939175854089) (lf 3178821) (lf 26939175854089) (lf 26939175854089)) (node (lf 792728653582860428) (lf 116559507521576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4362543153) (lf 950367282910494732) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 1044912086343712780) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671562903) (lf 3408249) (lf 10671562903) (lf 10671562903)) (node (lf 26941055115281) (lf 13691191372) (lf 26941055115281) (lf 26941055115281)) (node (lf 13893197963) (lf 950367284923760682) (lf 13893197963) (lf 13893197963)) (node (lf 1067481769849749676) (lf 8707610890496253411364) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 11208351879) (lf 8389615675) (lf 8707908131370195288106) (lf 11208351879)) (node (lf 1368103) (lf 98965710602256) (lf 1368103) (lf 1368103)) (node (lf 93696104730989123407855638) (lf 6863008545114027376684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 6272631650169745866760) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 112711552868493) (lf 3457321) (lf 1071961172301299772) (lf 112711552868493)) (node (lf 90068884532266470469812234) (lf 756688308335345688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738221977645) (lf 102262903865402) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810645) (lf 8707502790911056789516) (lf 1810645) (lf 1810645))) (node (node (lf 97316511015053) (lf 3440975) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026184060943) (lf 98967723868206) (lf 61026184060943) (lf 61026184060943)) (node (lf 8412670172896167502018) (lf 1044951121556996110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 9003056020057410568204) (lf 16577847527) (lf 16577847527))) (node (node (lf 84628054252196339615170568) (lf 3441023) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11879686313) (lf 6420241643651337650206) (lf 11879686313) (lf 11879686313)) (node (lf 121510062301325) (lf 950363986925699122) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960209) (lf 9002812838871671652388) (lf 16040960209) (lf 16040960209))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7852679219) (lf 8781695104366632828964) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 1335360) (lf 4228112407) (lf 4228112407)) (node (lf 6863008549520194945170) (lf 86869740617758) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858300559) (lf 129756532932668) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 110512261111943) (lf 3227907) (lf 8560172052492199690288) (lf 110512261111943)) (node (lf 1384489) (lf 774698305040252944) (lf 1384489) (lf 1384489)) (node (lf 66524816023607) (lf 954858784151830574) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777875) (lf 8560054936911655288840) (lf 1777875) (lf 1777875))) (node (node (lf 87420906365067) (lf 3309875) (lf 8707908145663846449220) (lf 87420906365067)) (node (lf 33538124898341) (lf 918817891968090136) (lf 33538124898341) (lf 33538124898341)) (node (lf 34638576148511) (lf 954873080487510088) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 6494019602851450667020) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3162467) (lf 12013723795) (lf 12013723795)) (node (lf 97318524477583) (lf 12214337590) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120437257) (lf 950356289404665892) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 1071934784022216718) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1409359877) (lf 68727329169461) (lf 1062940778772791334) (lf 1409359877)) (node (lf 303139) (lf 1597566) (lf 303139) (lf 303139)) (node (lf 33538930286629) (lf 810740299956912168) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396576851988690042896) (lf 1062965524495695952) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 7379454317793767399556) (lf 3293453) (lf 104457765879864) (lf 7379454317793767399556)) (node (lf 57727112224777) (lf 79172890787856) (lf 57727112224777) (lf 57727112224777)) (node (lf 94300641405253634983526424) (lf 918833288352202804) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973286937) (lf 1062924286098341896) (lf 5973286937) (lf 5973286937))) (node (node (lf 6420178585566483398790) (lf 3195197) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238057828838834188) (lf 116558836432926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 105015844192414) (lf 1044951121154342920) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047258181) (lf 8560090967907697573900) (lf 7047258181) (lf 7047258181))) (node (node (lf 810731505810817156) (lf 3342701) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781505959783715651750) (lf 13690830912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769540) (lf 950363986120392742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792233005) (lf 855765297222058004) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 11074183301) (lf 16577880247) (lf 1062942977796014122) (lf 11074183301)) (node (lf 95119098552453) (lf 116561319788628) (lf 95119098552453) (lf 95119098552453)) (node (lf 134152566751396) (lf 900812292504485928) (lf 134152566751396) (lf 134152566751396)) (node (lf 14027399313) (lf 7674476113383164837896) (lf 14027399313) (lf 14027399313))) (node (node (lf 42334217707533) (lf 3178789) (lf 1062963868517138488) (lf 42334217707533)) (node (lf 128104984289417) (lf 112160387203096) (lf 128104984289417) (lf 128104984289417)) (node (lf 102816351084699) (lf 100063880609846) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 8781587002582412951560) (lf 1810587) (lf 1810587))) (node (node (lf 44533509398543) (lf 3293509) (lf 44533509398543) (lf 44533509398543)) (node (lf 1062944631225090188) (lf 95669054717996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1630403) (lf 1071972719187050508) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 7674701295563557027852) (lf 16443547813) (lf 16443547813))) (node (node (lf 12282159251) (lf 3506553) (lf 12282159251) (lf 12282159251)) (node (lf 11215908654132681343016) (lf 13825409102) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 59928820162629) (lf 1071972721200316458) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182190) (lf 7674611236765148987428) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 7305658333200028598407) (lf 16846250171) (lf 936845484885475376) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 109960827043856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100617327796375) (lf 837764092986343468) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 7674584199774221926408) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 7527046280383705464964) (lf 3260715) (lf 1062957271447273532) (lf 7527046280383705464964)) (node (lf 129204361732267) (lf 7822194189957278826520) (lf 129204361732267) (lf 129204361732267)) (node (lf 11658630518499585720364) (lf 109959216431168) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1040479) (lf 8707529812508821061644) (lf 1040479) (lf 1040479))) (node (node (lf 114910844559503) (lf 3375445) (lf 114910844559503) (lf 114910844559503)) (node (lf 34637770743823) (lf 109962840309806) (lf 34637770743823) (lf 34637770743823)) (node (lf 8412670172895966150788) (lf 950349691261059092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 8707601871202370748430) (lf 15503777959) (lf 15503777959))) (node (node (lf 118757524684948) (lf 10939924496) (lf 118757524684948) (lf 118757524684948)) (node (lf 1466419) (lf 6715398556030482104350) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1062965522482430002) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927409) (lf 1062939679261130788) (lf 16040927409) (lf 16040927409))))) (node (node (node (node (lf 1335429) (lf 16443662515) (lf 792724797640802342) (lf 1335429)) (node (lf 87421577519247) (lf 13826023502) (lf 87421577519247) (lf 87421577519247)) (node (lf 8929061901273685835922) (lf 86869741076510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 950367286265937982) (lf 131405532717199) (lf 131405532717199))) (node (node (lf 92919001325701) (lf 3293443) (lf 8707800048277673082928) (lf 92919001325701)) (node (lf 57727112241189) (lf 7600842263873569800208) (lf 57727112241189) (lf 57727112241189)) (node (lf 35737953542185) (lf 7600959373956556062766) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728711) (lf 7010555456314998652936) (lf 1728711) (lf 1728711))) (node (node (lf 96216999387271) (lf 3424567) (lf 96216999387271) (lf 96216999387271)) (node (lf 59927477723179) (lf 83571205734424) (lf 59927477723179) (lf 59927477723179)) (node (lf 69823216705567) (lf 950337595827666952) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 7674611223571009454092) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 3342691) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403519221903) (lf 12214796342) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135754527527676485877768) (lf 950363985986175012) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 738671706507608084) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 2483134469) (lf 112434676557187076642734132) (lf 8781695105466144456742) (lf 2483134469)) (node (lf 1351843) (lf 918841538447507508) (lf 1351843) (lf 1351843)) (node (lf 64325255864357) (lf 819747499211669544) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448525) (lf 1099005866588143720) (lf 14027448525) (lf 14027448525))) (node (node (lf 2885804043) (lf 3326223) (lf 129749620326456) (lf 2885804043)) (node (lf 57728185999369) (lf 7600977371862391160848) (lf 57728185999369) (lf 57728185999369)) (node (lf 34638710399019) (lf 7527109351664846848054) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368537) (lf 1044909887320457224) (lf 14564368537) (lf 14564368537))) (node (node (lf 7600842271574581174406) (lf 3326269) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 130304007577771) (lf 94569274638376) (lf 130304007577771) (lf 130304007577771)) (node (lf 35738356260913) (lf 950337596096102412) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315693605) (lf 936825693676175372) (lf 7315693605) (lf 7315693605))) (node (node (lf 954862087049461892) (lf 3482023) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8781505959233624260750) (lf 1015872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769480) (lf 1062965521677123622) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110016824868412175078228012) (lf 855765297222090772) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 1006706695) (lf 66527500640313) (lf 1044928579018129450) (lf 1006706695)) (node (lf 99517413499013) (lf 684626312492679184) (lf 99517413499013) (lf 99517413499013)) (node (lf 134152566636692) (lf 927833890671411240) (lf 134152566636692) (lf 134152566636692)) (node (lf 1745107) (lf 7010402333927667777544) (lf 1745107) (lf 1745107))) (node (node (lf 9887797121270329483274) (lf 3309861) (lf 1099005860212703288) (lf 9887797121270329483274)) (node (lf 1044928033423917192) (lf 10201563160) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1126004372998078618) (lf 954865381221597242) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056395) (lf 9003056017858387312648) (lf 2056395) (lf 2056395))) (node (node (lf 3288473613) (lf 3424585) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994347) (lf 11543248940) (lf 34637904994347) (lf 34637904994347)) (node (lf 46734143692805) (lf 950350790370050062) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449944167) (lf 8560172032700990390284) (lf 7449944167) (lf 7449944167))) (node (node (lf 6715326495144419672198) (lf 3391869) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11215908654132547092496) (lf 14228095060) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100344237589254090412032012) (lf 116010288382000) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943823) (lf 792723698397610020) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 40134926016521) (lf 14020088513050675347516) (lf 882802288551755824) (lf 40134926016521)) (node (lf 96218610196615) (lf 9664659472) (lf 96218610196615) (lf 96218610196615)) (node (lf 855784546461073558) (lf 94566456229932) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002018649834406036) (lf 6494001586253917896712) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 1171471) (lf 3457325) (lf 1071971067906097212) (lf 1171471)) (node (lf 102816082649227) (lf 810731500105793560) (lf 102816082649227) (lf 102816082649227)) (node (lf 1564735) (lf 112158508154944) (lf 1564735) (lf 1564735)) (node (lf 14765719760) (lf 738667308461096972) (lf 14765719760) (lf 14765719760))) (node (node (lf 114910844559497) (lf 3490133) (lf 114910844559497) (lf 114910844559497)) (node (lf 61027123585063) (lf 11677958190) (lf 61027123585063) (lf 61027123585063)) (node (lf 6912860231) (lf 950357387842568212) (lf 6912860231) (lf 6912860231)) (node (lf 13282196222757368004648) (lf 792711603501269006) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1269787) (lf 13087473688) (lf 1269787) (lf 1269787)) (node (lf 92487031301390908245950482) (lf 810734802398773278) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 116011227922488) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941737) (lf 882795691481989156) (lf 1941737) (lf 1941737))))) (node (node (node (node (lf 1597575) (lf 2007157) (lf 91263492096038) (lf 1597575)) (node (lf 104464276209814) (lf 1335416) (lf 104464276209814) (lf 104464276209814)) (node (lf 31339638579221) (lf 774711499179786280) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071971074416623758) (lf 1071972722542493758) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 110511187435657) (lf 3211529) (lf 97860561862706) (lf 110511187435657)) (node (lf 31338833174537) (lf 810727105817378832) (lf 31338833174537) (lf 31338833174537)) (node (lf 66524279119913) (lf 819754096281436212) (lf 66524279119913) (lf 66524279119913)) (node (lf 1630359) (lf 9002803816279254106120) (lf 1630359) (lf 1630359))) (node (node (lf 113811198713999) (lf 3211577) (lf 113811198713999) (lf 113811198713999)) (node (lf 59926672416805) (lf 95668115193886) (lf 59926672416805) (lf 59926672416805)) (node (lf 69823216607263) (lf 950352988990685192) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925315) (lf 792710503989641228) (lf 1925315) (lf 1925315))) (node (node (lf 10182981059645284720644) (lf 3260777) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015105904783) (lf 109963645616186) (lf 105015105904783) (lf 105015105904783)) (node (lf 128106595147913) (lf 1062965521542905892) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 765693304271880212) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 4630814725) (lf 134706416615604) (lf 7231916403891613597738) (lf 4630814725)) (node (lf 1351717) (lf 107214598553654) (lf 1351717) (lf 1351717)) (node (lf 64325524299797) (lf 837761897989619752) (lf 64325524299797) (lf 64325524299797)) (node (lf 1712335) (lf 5239505895649074839560) (lf 1712335) (lf 1712335))) (node (node (lf 13624254603) (lf 3293461) (lf 936853181466918968) (lf 13624254603)) (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (node (lf 34638576115755) (lf 918834384642506806) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 7674701293364533772296) (lf 1007709) (lf 1007709))) (node (node (lf 1140973581) (lf 3375425) (lf 1140973581) (lf 1140973581)) (node (lf 97318390243469) (lf 102265856147496) (lf 97318390243469) (lf 97318390243469)) (node (lf 4362592305) (lf 950356287794053132) (lf 4362592305) (lf 4362592305)) (node (lf 15906709733) (lf 1098955282677432332) (lf 15906709733) (lf 15906709733))) (node (node (lf 3691192343) (lf 3277173) (lf 3691192343) (lf 3691192343)) (node (lf 35737416622121) (lf 13422755912) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893214411) (lf 950357389318963242) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 747687701855387684) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 10134560903) (lf 13872496543862660726840) (lf 8707718980185845383210) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 86871082516496) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 34638441930791) (lf 6862972516317008347180) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 666607515668217864) (lf 1744981) (lf 1744981))) (node (node (lf 112709673787531) (lf 3227943) (lf 882809985133166652) (lf 112709673787531)) (node (lf 32438747504683) (lf 6715371531134182948888) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738222026797) (lf 900822188109135930) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 639588116927201292) (lf 1810525) (lf 1810525))) (node (node (lf 5435957257) (lf 3457357) (lf 5435957257) (lf 5435957257)) (node (lf 26941189316623) (lf 116559775957036) (lf 26941189316623) (lf 26941189316623)) (node (lf 97926681115943859833552900) (lf 116008006647822) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 8781587004781436207116) (lf 16040927463) (lf 16040927463))) (node (node (lf 1677893641) (lf 3539325) (lf 1677893641) (lf 1677893641)) (node (lf 97318524493969) (lf 1032316) (lf 97318524493969) (lf 97318524493969)) (node (lf 112713566560397) (lf 1071972721602969648) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040714415) (lf 9002803831672416895012) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 79791760605869319544422404) (lf 14093884496544902529118) (lf 1071953475719888944) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 6420223621556246741008) (lf 127005875364007) (lf 127005875364007)) (node (lf 1107989974220062870) (lf 810743594733699118) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729159) (lf 8560036922513145774088) (lf 729159) (lf 729159))) (node (node (lf 25840603766799) (lf 3244337) (lf 1071986461069115452) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 7379517368183718068248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 69823350956091) (lf 113258019799104) (lf 69823350956091) (lf 69823350956091)) (node (lf 827459) (lf 8560027917512914272268) (lf 827459) (lf 827459))) (node (node (lf 936845489248256140) (lf 3424599) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 91277957943850287122169894) (lf 12080119860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13490512007) (lf 950367283447365652) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757233557544) (lf 78069352562702) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10671579283) (lf 13087522846) (lf 10671579283) (lf 10671579283)) (node (lf 133602945179827) (lf 819742002056183838) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 129756532932664) (lf 1695823) (lf 1695823)) (node (lf 1941681) (lf 1071946878650122276) (lf 1941681) (lf 1941681)))))))
set_option maxRecDepth 524288 in
private def p39344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x274447451ad9c9e3b143fd91a59d9a467e2fb85d5065a2d6a8bbc8051d9502fe05f8c7b8ffe3b32610c8dd131f274c48440bf809e22bc7558237131e393c05f8419088a112c75a8ea31da221cc11a880f0e663084130870b0e1a1d147658855106226e444488db120e31ec73e917707ea12cc25c8e8d017a0c028bbc45908b60a1c1c68ebe98f708d4150845d18f530864078235233e3aaa05fc98f1c9e013c4578eab046e099412e870f0e521d143a8874f057a3b2c7688e7d18423a3405f84211d46063488b81b7035e072c35b81f2817f3b4442a828f017e45dc07581671cb20dac5b351778eb202e472c911b919232b646d888913321dda05fc7a907be03ac07a8021017e06dc37585f2984322bc11b804f223609744c78e4f017a0f8417f498f8f52013c4578237019a263c13291770e8a1d443a78ec50bee17547688eab1d962154656498f931e3a3402788af1d561064222844b1d6a3a8c768832d10e608d440787331842463c8cfc28f057a0b2c73e8ecb08ba215441889b91112236c4838c7b8b72002c1fb4c219da203343d488af1d5608dc76285f70baa308413082cb1d96215463d4c21915e3aac11b870b0e1a1d1412a8ecb18420a8473e838523330a248b5c01b05fd263e05a8319131e45ac75a498f819a1ea402788af1d5608dc13287450ea21d3c7658ec51da2175442a85f718f517f634a847e8bef17f436585f6915f08dc1828341067e0ccc7668eb51c9e3a343c880b52332263c7628751233e098c14782bd059639f47558ecb0eb222bc73091a5036e1cac2a6865f0ce23b44439843310aa20dc4dd89bd111a22444cd89a90ef61edc2c385cb0ad546961198185031a3a8c25c845d05ce23b44e1841b12160fca457cecb0e563aac2a68e4f1d6a0c140c98035086222bc2e5856b0ade1ad42db869f2272447c56248af816a1e4411980d9114e22bc444889911d226b417387b709c22dfa8cfc98f1d8a1d441a08ecd1d6a0cfc72783331d1a466405a8791060a10648b58e61233e3a8c2238ed10e663b444398e61006a02d43c883051a5a46948d5c7b701b246a64d691a7931622ba8d2c54d0b9615ac2b786b523471b9c33b51a18a862eda8cfc0350a9a02d411984b9030e0b9c4748889114e22e406c819d0b96197c2b7516b88321e44119844508963aac7518ed109721ccc439880f05ce23a44768889112224b44dc890b09e220c424783f4931f0cfc72783331d1a02d41a08ecd0f2208cc75a83050e6a175401c898f233a3a8c25c82e711d222248b5519d8072152c22284471cc23b4433080d90abe466e455916f9386252a4c7c33f1c9e00e41a08ecd0baa1cd42a58eb506663a348cc80b50f2208cc1828237131e098c387874f1da221cc3db89a51352222444888e912960b9c2af84b309721984751916f1cc1263e19f8e4f06823b342ea873506663a343c88305046e0a3c1ec82bd05960f9473e8eab1d961d644c78889134a1ed24c7cecd1c9e175439a85530a9602d43c882331d6a236c474898f11920b9417387091cb20db425984b9101a3b3c7518415003a00840c681331cc2185c21885f71705466605a879104660c1411b80150056014c12b804f1d8a39842a587350baa036445388ab11122244474894b05ce157c25984b90cc23a8c7689197902e10528cac38705f546460278e610096393c01580150026152c11b870d0e1e1ca43a2874b0e9e096c7658ecd1da21754330855f128e252c444889111b6263c45591911d1a464e05a831901b1464617f835307160e241c28ecf1cb239f43c7875700b608c43848273101e11642098ea2a31f08dc029875104c1463605b8e59016a393c0b380b123170cfc8c4c04b01d5461e4d491859386234a8c1c7370076092a8bbd177230339848bfceab22fb10c475a517b8e9e45e640b8415002a09928bbc04f22eb09943a791739d5645c676884331d6945be0c684149467030c1dc877314660994386874b05fe45b61d1880aa2d7229c06c499191222644384516986be0d848b3ce591d9e030c8b2c7a105fd458e3da916191d227444d2515f8eae1dda548ce4f077239640be814115212b7e37386b30ded2326119805b06d609ba09bc68d1192272c4bf4135826a006c09b4abb894a123c2538ade9573124c2548afc953f2a7c55c882f1575457602c875904dd456e40b91598e8220f28abc0c30f360c0a8aace7d1d320d5474651538d72193c37b5151803e00443a6856ca29f195c35986a2a29b18dc2df861aa29702f419a80eaa293131420b871d0605451e3d182fea28b136c8a1c86f10da1c9a8a0d129044a44fe10080288b731d6413845b38b721a442d9513d8a9a19c43a6856ea2771e7c3ce86dca2731af40f851378d7a07ca3bfc9d912e11df63bf86f90ef944d610080ca8baf16f42eb51338c7644c62bd861ea25f15ec31d861a92d716fc2f946db9cee3a4c1508e9a83eb1e8418141eb83ea1a540f546338b1e156c31984d59292274c4b544d389aa1b6c269512d8f221eca895c7570f261f42894c1cd03fe0892893c3a905194496101821ea2470fc423351218d62125442e4c9fa242327c6618487194d448658a8b0109062be264fc499091a327a88fce6103c23aaa88ec0bb017e1b7288dc7210e1a013c132511984660dc425b82e2a22f06342095115845e091a889c04901d9) (ReplayFast.packedGroup 6 0x393c75a917b1d1a08cc14180bf22fe3a628bdce8d017e3a648aa835922f6019c72c517fa33a1504755517b9d1a02fc74c823706a645541ad82890ed63b3a8bac23722f50a0e75a828323a126be44d89ae85070a0c0c6918c85070a0c8ba84b3083208dc8d85173a3a60f3a8b8c9d111b50a0e20c8237046608d47468ea322e63aac8b882511d6a10c42198e611da206348cb881705e20bcc26284d1099e0a0a8b8ceab083208dc8bf8e61009e09943a79170a31b46347305175a2ea45ca8c0c23700a61d441315173a30245ca548c5d51521460620c82370e9e098c0279180a3a723fc13688df9122237a519c23704ca1d44762874b1d9a02fc74c8e4f0bee17545198a90932f1c2444d8996a2eb45d48e8cea3239f3aac20d8eb4a39b0c8c75a51b98f220b8a8bad17f1cc208dc20c804f237245d28c8d1911d6946e68dc8eaaa39715141e751b9a2fe398420c82372372445c40b9170a39323a444488fb079d471e8e18eb4a38b1e5c3cc86dca37346e474680bf2382222c474888911f63ad4182828f017e3a648e1c541079d222e18280bf11163a628e0ce8d1d3245541ab846b1d7d46e68bf8e61031a106411b8eb5237246c68cb91b0a3733ad412884c509a2133c17882f32372205c8d851bf879e46f646d89d111f546e675a8419050646c6768919188663aaa141c237222e06340278d2d0506154436e866f036d0a0e393802905061c9c014885103aa11fa8c6c4311d5545f601082f1082945e61908eb4937708dc3a7881704ca0054209488b91160b8c7278791068a3b32457c817107d222e05a830b05c116e629d83ce817f3aac05f8e6122fa16e2443c8dd1067274c47545b9915e08dc2dc82bd23323a344438ebf071a20cc1308011050a11ac751888b09723ad2445c8af0b72466474682bd110e3afc1c682371066098400882890ed63b3c3c9828508d63a8c0258e4f016a11644dd80bf1cc21fa44858eb511220c5447682e6910f16e44dd9191111520ce05f8e610e9e3b4445785b9057a463c3a285b323623aac76588550e521c2c8cc8e8d13763b1401e854b046e0a1c144805500ce396405b918d22ce3afc2358ea3030e203c007883322f2221a8c6c459017e39843a78ed1115e16e415e918f0e8a16cc8d88eab1d96215439489bb11163afc235918ca3330af411b8385233e0984385870d233126ee15e89bb115e08dc11982351d1a3a8c1c2919f04c21c2c386828707f631ea8cfc01100260a2438a82fea3230af445782370966459c746838518f60bec386801304c1459e25b8eb498f70e1417e49bb915e463c762823704be464412e488b817e22bc2dc82bd231e3b144458ed11d5608dc63d804b04c21d143a58ecb1d9a21548b389bb1d694636751880f0fd220cc483917993a226e24ddce610cc21ce4755853510e620dc4dd888d123e447c25651678e963b34385888b1da216e415e8eab046e1164145828700ce0d4c1c28e591d1a3ad405b83170a6a21cc8c684f098f722bc2dc82bd231e3ad43ff91a498431fec765488b8b720af405f8e61115e3aac11b874f04c2097c009804b088e393c7518eb5030e12d422d853507e6241c444892d09de0cb418a8ecd1d1a1e6c1c282fe8b7316e475a47e9830e0fca3d8c7930f223b3c3f48ecc86eb0da41ba8e8c8b73222c75f87b11da21d3c45782370b7212cc25a8ea3088e45e22dcc237115e39f44458ebf233e3a341ba8eab0a6a117c11891b91c9e16e48b3838b07123b3c72c875d00b609cc46d8889125a13bc1968c7a8b7339f44578eab11163afc22f87b11da21d3c11880bf1cc208dc00980c304c2099472c828f0596111c02d8ecb1d4616e40c38c20a37722544865167846e3afc1ba82ff0f363b341968b4e86eb0d4c1bb837522cd46e673e88af1d56222c75f845f0f623b443a78231017e398411b804b017a0984132828f0596111c7658ea30eb2061c1f98909111a2374136835306ee46de17f87a11d9d467e4578eab11163afc29a8e7d08be1ec4768874f046202fc730823706d212dc8ce8e4f00960984132828f0596111c7658ea30eb2061c1368c2198420fca8cec0b5062a13bc8c6c2e118cb46bc496488b9cfa08c405f8e61115e3aac3ff8ecd1d6a222c7468317231a00ac02580531c9e3b142fb80b50e6a1754632919d01b23a8c453818708ba12e4444890707e546363d88ed10ffe3ad4766888b1d1a0c5c3c8874f1cfa08c405f8e61115e3aac11b8265088e3a8c0c3845d09720fcc485889111da4634173488b8f623b443ff8eb50e9e39f411880bf1cc222bc7558237070e467c1308265051e0b2c2238ecb1d46061c22e91b70162030c05e8e591c9e016c01a85b911ba22344458909001e1c1c1fb51b79cc23a8c0c38759046234b417f82fb0e3e1e943d084b309963b3c1f98909111a237413685b906f2015472c802903221a7c10d86190271467e766804b00a6393c8cf8ec4a35b447c0cc47b19cfa22bc11b8eb50f623b2c1658745231e098402591aca36b46bc45347b19d6a1ec44398c7a95db150c57647b19d56215439682a10eb21ec43bb51b38a9a014c3a8856aa363197c3308ec5117f153402987510ad91ec675588550e5a02fc730899b111a269c4dd88371062197c33087051d8a153402987510ade172c3ff87b11d99226644c88bea34b393c8d28ec4a35f)) (q (ReplayFast.packedGroup 6 0x241c73e82c1073a202a483c35323c6016c75f91cd04dd225646d89d111f60f32449c013017a28ca230c8171da103f60028283017e3a6411b916918b503e610d812e800f08c41a9826d04de118402d8ebf073e3962002c0bf1d32308c182888b051e0a0c05f8e99046e3ad419083090646393c7468ecd009602f43cd826506020bfc259835323c23b14002854b000e3b4422584471cc23aac7518541046a061c8f28e7d07320e6c75f8e5908b60fcc4838909121a2224446889511f624ec44983d50a4203e407e800ea3cb08d41a9888b051e0a0c22e83f31212223446e91e304da3afc8e6c75d07423b3a003c3051d6a02fc74c83231d9a0c2474683211c9e3aac69680bd0f3608dc18084b305fe012c132888b051e0a0c003888911b6241c8e68ea309a2133c20084c51d7e478c73e82770052154436e85f10f8d478e1a9823108be09b4135875d00b63b3c1d18e58a39b08d440791cd07e9001e05f8e990a8202f43cd823700960bfc1a9888b051e23ec075813b07a90016445828f05060014003803d1cc2112c2228ed11d463aac39c880f07f2241c444899922bf1f943fb8ecf1d9621548af51e1809617bc07951cd88b6117475f83991cf946963d186dca2ff270c4d4517ba37a0f528bcc54d22c717bc2b74ca18a961ce4330855e8bbb17ac2ee86dc911702fc74c823711160c146508261009645e47274ca1911602fc74c8c238e9647347664a9d93a2241a445c88b1d552a4e2e591a4934f458c483492f806a4752445ca9d125e3b4414180bf1d32222c65082b310aa30bc12b8c2291173ad454e874b017e3a642a08283046e2a4c131833b1d1a45ec11989a7088a3a8c25c888b11d2222449684ee934f269c7278a9d15260cec74680b5046645ec05f8e991cc200d48bf82e523bf23a444488a723ab055c06851a58cbe19848c6c56f1d8945fe54e87930fca3b3a8b9c54d0add32863fb8eca990301b43514a9d99024604029854d017e3a6475a8541125e3b44766887322e62a7439989a71c9e0a0c65085cb0ade197c8bf84451d46203c41a89bd112224c427a517f8cbe3b4443987331cc200d427a8b4b1262224445d89bd033e12a441b4ca1817e3a6475a8541125e3b447668873050632844978ed11d6a3b3443987330f71320675a892f1da23b344398733134e393c76285d5190222544d587b899033b344978ed1017e3a6475a854110e60a0c6405173934e3ad48c791a4934f02fc74c8eb50a8224bc7688283046e012c5498339068a3a348bd8ecd046621cc54e8263134e39842228ea30972222c63284f0a2c7274449649a7817e3a6475a854100962a4c1a2892f1da23b344398a9d0e660ce474687910506269c32f86611d8a15342b785cb0f6e32864d58895190324cc27a49a7817e3a6475a854100962a4c1a2892f1da23b34439873306723a343c8823322f60a0c4d387b3134a26a4444889111d222ec4de82e5106e000c00684a90335269e4978ed11d6a3b3443987330f2202fc74c87b3079e475c4d34a9d850602fc74c874504b23b2c1598c2c952702fc74c8eb50a8208dc13087451d960acc60f4a918f2208cc05a85d522c524be75a917f15220cec19c8e4f231a2a4c4978c8105d62a72497c283017e3a6422584471cc23aac75180350a8208d40c384ef125a24bc4988889111a224448388fd11761fa41e7849103312a767278ecd0506460476285f70baa3282549d17f15220ce4727833b1d9a1d3c14180bf1d3208dc2598a9322e646041318ec50bee00542ea91971d4612d475f839f1cb205f40a08a9ca2e7393c05f8e99088e3aac7518541096a3afc1cf83991cb205f473e814105322a0a549d18d017e45fc548833b06723a6411b8a93018607d41818ecf0e2a477473e82310eba32042238eab1d46150414c91d522e532067278ecd0506460476285f70baa32028eec06705112a4e7278283017e3a6472c817d028202cc549844b1cc23aac01a854101a20f4c8edc8a923af274c47e518da2fe02fc74c823706a6463425991db1cfa475c144801b00ce07d472c83671d9d476e1a980bf1d3208dc1b0835f23b33b3c72c80c303e9475e1a980bf1d3208dc38a876b06063b3c06183671cb1475622c845d1cfa474e142828700361c54181518d86a645fc54883391c9e02fc3a7833b05063a6411b918d04c6112c2238e611d563a8c01a8541046a061c277892d125e24c4444888d1122241c4cd88bb0fd20fe40cc845908ba1bf43818491092a39f43bb828723631d94765518d9c9e3b34141805304ae3b142fb85d517052a468bf874f050602fc74c8237231e097c130844b088e004c015804b1cc23aac7518541231a393c76280bf1d3208dc25984b506020bec75f879b073e3b342fb8a90a31b08d40c384ef125a24c44448891120e22ec3f481990922307a8bfc74f050602fc74c82371d1a08cc8bd917f04be0984223804b1d563a8c75a8e4f0a8212e48ce517fa2f63a34119874f050602fc74c823722fe3b343c88eb5069a4634025888b04c623a4476844b088e22244488e611d563a8c47d89a51216061c2a083d30fd20fe41e7813b08b2117437e82b31cfa1ed476585cb0eca03b400d828aa2c7458c172518d9d1a1d3c05f823709720d34751804b088e098a8bfce8d0e9e08dc75a917f096612e47518447232e0054131517f868a) (q (ReplayFast.packedGroup 6 0x1473787370026014476285d50f6e1e343c7830307163b3a8f4c18d060a3ad419b8ecd066a393c90d80051cde08bc39b80371d5610bc12588d3138626a411e919723d23b4290dc0051cde08bc39b80371d5610bc12588d3138624c425984c51d7e14d4277521181864842902c8db11d2481290cc2110a41485e8d788cea42b0044097494f9316253a909c0051cde0c9c75a521187120bfa907c73b1da117c68b888ce8bc317842f886dca41b0a5c73e520b809206ba903c0051cde0c9c19492071c9d4826193830f0652393c74692079d9a02f43cd91fea40b0da425b82e305c21c040048272a40717b436e52018f221eda8ffc335060147a60028e6f0e761fcc3ff91e8a3fb15fc01451e99d9e3b3443991e8a3f7152c330855ca3f308f438a871d051a007420b51f79d9e3afc88cc793223147d646891d7079d224611e8353112247ce00d8021051a1c5c20b489186a608f48f9828d003a019c20b8e590e3a0d6444851f386a61c543b583031d9e0d6c74651f1800a39bc015803f00763b147308671031a06da8b1c747000a39bc015803f007600dc7628e611c9e15343389162a3df08bc39d843d048947a63c787b2a2cf02cc0a080d0913723a446d82e305c21c04004826e91230c0c746488d816a00147378ebf045e22348b382e0911b23b4448890b113639f4475888d11ba233c0028e6f006e3afc0028e6f045e47a488a86f904da117c75551e9800a39bc8e7c2931d55464635a86a29137233c0028e6f006e3afc44d8ecb239e3a8c8f291e9222a46447628a911d9a001473787fb23db3a641528eaaa32310640028e6f23223b4475584351cc247ae0c680510ce206da8f4c419000a39bc394873b0e7a3b447628817108619c475584351cc147963b28239000a39bc117824b0e521cdc39d873d1d9a3b4476288170a9a47863de8726a39f233c0028e6f006e08bc25f91cf04961bf41fa845b1d5544f620e8eaa93831e4439b87b29137233c0028e6f006e1cc488a82ad1d55222e036828a8507014489e40bf902e445a002c88b017e0014126828316fd02fe05f8e990a8e3aaa07ec89b1381001607e8e8d000a1e4c8e4cecf11131e443f28ecc800b222c44482c11d963aac05f8e99000a1d5c7678eb50a8247a48e491eb1d7d001675a888b11120b047658eab000a0a3c05f8e990a8247948f484471da21cb442a91c91d7e11ac8f083cf0eee23fc4cec9c3133947ae444846b23c200141d38c60a3c3222407e8e8d017e3a6411b91e0a39303f474680bf1d320d5c8b391c8a3d3479405f8e991d56150407e8e8d1d4612e48f491c9911602fc74c8eab0a8203f47468233000a0a3c8e451e991160954129888901fa3a3400280bf1d3208dc1ad83591d9e39643b5806718de28c48a291e7840e081401451e5817e3a647558541000a0a0c63151c9a3920b8a8f0c35b06b23b3c72c876b00ce449a8e6c233096e14dc8ce51c780aa00a28afc23311b623a41378a8f80120b92444ca8f1d5603f405f91551cfa3a34119800511160a3c74c91cd1d9e1e4c8e3826f00120b94474888911f6151c8af51c7800a222c14780bf1d32236c44488fb238d473644580bf0fd60b62454c9d3115146de2a383cea2bf222c07e80bf22aa001414783cf1d31316e11384aa951f02fc44582d91cfa1d743f58ece951b3b3c1d58e5893eb23b446f88c8921b055c1e64909a23e12aa07ec0bf1d323aac07e85411d6903f64848005017e3a6448680fd1d7e2a3473e839911160b0448480bf046e27d2546c909000a02fc74c890d046203f475f8eab000a222c14780bf1d322a341a9839f1cb246fc4834a8d9212001405f8e99046e0bfc3d08ecf06c2318251bc39b00ce0bfc38a828c81fb242400280bf1d3203f4486c0bd0186393c0be8e5902822a3a07ec90d1112236c51b888b01fa24247558005051e02fc74c823705fe0d4c8f183cf1cfa23fc1608275073a2244765880b133a31a422d8ea3088e3b44396915e946f3aac445828f017e3a643cd87a11d9e202c1b282c11cfa08c422f875d04d92436484800511160a3c05f8e99046e23ec48683cf06a60d948db490d800a222c14780bf1d3202f40618e4f1cb20d8c449c141079903f6484823701fa224c3a28265009628dc1cf890d1d7d28de7278005050602fc74c8e5902fa0504546490d9116224c1608e7d01fa0d4c7558005051e02fc74c853b1219224e07e89091d5600144458283017e3a6416c83991d7e14ec63140fd9212222c05f823701fa39f41608ecb112627d617f879b0f42202a449c909000a224a484ceab11160a0c05f8e990672093475a8e4f0a82242406189f4921302fc74c8eab1d6a150419c8e4f11160934141890913eb39640be81411535242605f833b111627d473e82c105060ce41268a371212093c12882371016019c3b587a103ea449c62d87270812473251bce4f1d9a153476285f70baa28da8e6c72310da00a48b4c20509ad316e033876b224e07d42928183025d27d648480bf1d563ad4445824d04ce0b643f589f498471c143d94a33846211741fa49f5817e3a642a082831d9e0d8463f4909817e3a647558eb50a820014445828f06a624241cd839f1cfa3afc486c3cf237a478a484c353017e3a647558eb50a820ce4727888b049a0cec002828f050639640be814113ea0f3447d888911b6) (ReplayFast.packedGroup 6 0xe1417d801b051113c60ec84611d7e0bd4755823d243e0bec17e801b0026008401280c30e3a1e8420b8e591d9e11640e5837b0956450462f84fd17cd118675580051cde10d421b8e6115263b421a1c23d08d61d94162838d050d0bd61828eab000a39bc1178eb5085e0d0c7468337066a3b347278737006e092c46989c313521fcc767878f05ea13c476842f5902e0014737822f060a3aac75a842f06863a3419b8ecd0e6e0cd47278037049623544d988bd08c2076411e91191d8a14d475f84c505e9446640b80051cde08bc1828eab1d6a10bc1a18e8d066e3b3439b83351c9e00dc12588d5136622f423081d9047a12cc17aca931cc20bd40cc8185082d2a4e11e8a929d8b3aac1a18e8d000a39bc11783051d6a10bc19b8ecd0e6e0cd47278037049626fe46989c3126213ba446c74d107d13c643987b288db1e4c8c64343868639f488c83051d6a3aac0028e6f085e0a4c41a88cf13a21ec48c6915f1d9e1d648d643439d5600147378eb5085e0c1411e822f07ce11b41568ecb0eca46c46118e591d7e02dc1b78535096e0b8447688e913862744469892d111a26fc2788e4f007e00ec1a18ec51cc23b343a188731da2205c224883e88db3aac0028e6f085e11840ec8305106a233c46889d113a623a448f846d22c60e341c891f6a2c708f40028e6f045e458c143801d00ce1c5c3b584171cb23b3c25980b70f260dcc17451e99d9e39642b7c79306e602dc172446d9d560014737842f08b211ac25585351d7d11862b78e7d08c2019c1c7846d1d1a0c1475a83e722c7458c75580051cde10bc41a88cf13a223a411e8289050a1dac23591f6a3630e3c3b282c523b9458e755823d000a39bc14782ad23620a22578c46b0a5911862b78e7d08da3a3472c846106de0dcc75f8ecf0ed60f9c611446188da3a3405b83051d560014737822f1d6a10bc2308835119e274447487b105c920d60028e6f045e2bc2230ceab000a39bc75a842f0ade39f441a846d1d1a0c1411e822f051e0ab4765876518463afc29a84b705c223b447489c313a2234c496888d137e13c4727803f06863b14766854d0e8621cc23087268adf11b474683051d560014737829322c615bc72c917d232f016c1b5822f232e09bc37c8701048a485c8f25197845e236c46e89d113a6233c47582450df647928b1c0051cde0a4c182822f1d7e117c75a842f240a27444678af1848a47bc12187371da2458c766456f88da3a3457891970add46b63f78ecaa32f3aac0028e6f05260c14117879306da1d748c6826d13a2237446789d311d60b9400189bf22fb10bc75a4af1872615bc75580051cde0a4c2368e8d060a1e4c1b6918d13a2233c8be8af10a863ad28beceab000a39bc1178487091a447c1228c7f0892483a499c9b312652a4e0c68449232d20d61828eab000a39bc41a8e4f06863b3475a8a931cfa0a4c8be84592359479605b836b05c946b60028e6f045e1cdc755842f048a23444e9891f0a8612ac88f818d00922b7c0d8517d860a11b47468a931cfa20d4727834322fa3b328c6c36d235945f60028e6f045e3aac75a8737085e0a4c12288d5136622f43c6871d047a45f42598417030a06348c651ad8eba457a8c6c0051cde398401d8eab085e46b28bec0051cde08bc7558eb50e6e10bc1498245119e274447482e322330db42b74a939d56001473788351c9e3ad421783431d9a1cdc3c6871508da3a34182822f1526092c8c182450056000c730828f031a308c75f8535096e0b9c47489d1125a13c44398ed1089206ba611c23d071a11ac1434a939d6a1e3418280051cde08bc46789d111d2308c17384b31525308e38a823d016e3964033838f07ce0a22549c78d000a39bc11782e705ca12dc1a98a931d7d20d63c6846d1d1a0c1475580051cde08bc01b80b5106a3b343ca8eb51d9e10bc4df88cf13a223a417382e5223212cc1a9836d1d7e39f4549c46b23f126fe1828eab000a39bc117824b04861cc41498ecb23ca39f241ac005019a11b43d4834e8adf1fcc767446d860a3aac11e80051cde08bc19b83351d6a3b34727842f0e6e00dc12588cf11a623544e889c31366236c4d488bd2436487c6118e6108da0bd420b8021002a009c0c28303033a1c343c6865f0f6a172c2ea918c88db0014737822f0e6e00dc755842f049623544d989bf11a6270c455823d0e1e1c74391880d102e0c0c7688013016221cc41a8a9301b10bd622c83351c9e3ad40028e6f045e0c1419b8ecd0e6e00dc755842f0496234c4e188ab119e274446d823d1a5a47a4009802501620bd48be80d908ae172c2ea8ec50e9a15bc2b587270cd21d54428857d0b6e1a8c3b2875f08da39f476792211d7d47a622c83351c9e3ad475580051cde08bc18283371d9a1cdc01b842f0496233c4e888db243e23544d988bd11a2274c48f823d03ea3b3c8f48ebf0a6a4874911c2ad22ed48764848eaaa3d3116473080051cde00dc755822f08d639f4149875d04e2002c8d64c239d560014737822f060a0cdc7668737066a393c01b8eb5085e092c90d88d3138626a411e91e908923b44439921d1845452611e846b082e452438b801b0519308e439818d000a39bc1178737006e3aac217824b11aa26cc4df88d3138626a40d8865f184620d2910c22f05260ddc136521f800a39bc1c283871cfa3afc14991e2a43b)))) (q (q (ReplayFast.packedGroup 6 0x9b422c852c9123131c73e88890686233c4e888db1d56001473780bf1d320a94117835f00b609bc3ae87591d9e1fac76544c781ea22241a188cf13a223a405f8e99047a0014737822f098e3afc2358891121247e4237889b0606396474680b70ade47241724909898e3afc4448343119e274447480051cde08bc1cc83a7074a47a4746489b80ce133c16d8284911302fc74c80051cde132618d8eb4898f3aac05f8e990a7603d423080051cde0a9411e822f09920d4c2638e8d073639644448e4f106a3b3439b831f079e1ec412248899d56001473780bf1d320a9444d48358f3602f419e8300898f13241a98eab017e3a6429d80051cde0a9418384c689933aac05f8e990a76001473782a505ea132474642f59d5602fc74c853b000a39bc15282f51112396441a80bd1c9e226e18e814106861ec41e6483581ea3aac0028e6f017e3a64152823d1069222607a8eab000a39bc05f8e99054a08f4061883585f60c1426347b1a3ae234217ac0f5017e3a6411e836506c6476207aceab000a39bc05f8e99096603d475f853b1d6a10bc18d89bf05e9134622f875d2441133e3b28ec489930c1c1ab84c79d6a47d417a43439d6a0bd675580051cde02fc74c82a5085e20d207ac4b31d56001473780bf1d320a9411784c51d1a3ad4183842f106a233c4e888e901ea3b3c1ad879305c503d675580051cde02fc74c82a51d6a10bc7468307106a233c4e8822f01ea0d4c1d3889b1cf903d675580051cde3ad421780bf1d323a3418382a5106a233c4e888e9111202fc74c80051cde3a34183823d045e0b9c17180b722aa47048af40bf9d560014737917d000a39bc07a8e4f006e0d0c05f822f05ea12cc26292131d1a090c05a88cf13a223a43d882e685eb0d0c11e8eb5223220d446789d111b60bd42638e8c85eb0d0c05f82f5047a0014737822f070e0bec17e802101861c743d084172292396476784591cfa0de402d826a898f0d0c11e8eb5223220d446989c31352233c4e888e901ea393c17a80051cde08bc05a87f3098e3b3c3c982e709c22d5a263c0051cde1ffc4e08ecc85af031c36e40f5847a03d416b91191d690b5e11e82f5017e03d42638e8d08c20d0c0028e6f05ae0e341c98e7d232e396216bc2d709923b3a16bc0bf047a0bd407a84c71d1a11841a180051cde133c73e91971cb2059c1f687ef05ad133e05f80f515e1132605f823d05ea03d42638e8d0f2611841a180051cde08bc3ff8ecd0e6e091446789d1231a2bc473e44c7817a4652237c23d23e503d61a180bf05ea3aac0028e6f045e12cc2628e8d1d6a10bc1878835119e234c4e889c311d226a407a8ecd0e6e1e4417380b1016e396423785cb0f6903d605f84c51d1a00147378eb5061e12cc755842f068620d446789d111d2131c26482f5045e34b42f080f505c202c405b846f1cb10d0e05f8eab000a39bc14982ad1cfa0d0c76540f59a5a02fc26484c70bc2131474682f5047a0d4c07a801b017239641b9836b1d9e39f43b5846b051903d60028e6f1d6a0c3c07a446f9d56059c0778049223e07ac57640f581e6012488f81eb158102fe17a823d000a39bc05f92131c9e03d41a98eb506520c3c7668e8d0f3602f417f40f59d6a11bc05f92131c9e3afc17a8eab047a00147378d2d085e14d4194830f1d9a3a343cd84cf09a202f417f85e1070a03cc73e80490526117c62f890881e303c400980f49277019c036861a86eb06c40ec84b0817f0bd475f80bf06ea3aac75a853518d2307c2498c7486eb02fc23782f51d56001473783fb06ea488c60d4375817e3afc17a8eab0a7a307c24f8c74817f11bc2598ebf05ea3aac11e80051cde08bc147893b1d1a02fc73e845f06ea226c4e888cf14620fec8be80051cde08bc12282430e7647c47684a319d5614f463440bf851e24ec746846f09663aac11e80051cde08bc1628ecb0e6228c41a9827507223b3c3c982e311da270c4698245083210d421b8e61017e3b42518c0051cde3b2c398893b1d1a11bc75f82f51d5628c41fd853d22fa318a518c4b31d7e3aac11e80051cde08bc518828d0ed63b3c3c9837105c6318462e88ed0906270c469824494633afc75580671cb20dbc63085351d6924ee2378ebf05ea3aac0028e6f1d6a10bc29a883518c6233c1fd89d118d2236c90f8c610a3631da278c76b0f4245ac146446f9d7e0bd4755823d000a1184278828f100a0b5c75a8535223220d446789d111b631bc51884b71d1a487c63d82fb18c247e400d80130186144c237914117d513c62788ebf05ea3aac11e80051cde08bc60c8293055a2f9c73e8ecb1d1a46c472c836f016e3ad429a9119096e2bac170849111d6274c49d921898333afc17a823d18323a3475a9119096e307260cc23d1d7e30649038eb49833118417a8eab047a306490f88db13a2233c8b1c8351d69306660c82fb05fa0dd400d8715051239f25f3c2f51d5608f40028e6f05260ab473e8ecb0eca2f9a8afc76b1cb23b16033828c89e308f475a91191d563afc29a846105ea31bc25b8e8d1d8a0a3c41a88cf11a227444e988db123e13c2762ceab0a6a0bd411e911918de12dc74680051cde307c762829305fa39f438a8be6a23300149048e6e9d8b14d40028e6f183e31bc14984b71cfa0e147464c5f845e247449089d11366236c46a826d04d61be4000824897cf) (q (ReplayFast.packedGroup 6 0x98a2b3c54d0acd15b62a6856c903b196c40e41918cba064212fc23704bd098611b826084bb08dc12e428b84720a2a146c23905190bee11d82fa851308e4144428784720a1a142c239050919ee32b867a8ceb195c33a46798cae19e22e4c5510b9115a62a685688ad715342b545858a9e1612181c23b06050bf611d82fc860308ec18042ff84760bfa737c0051cdd02fe05f8ea2882b08f420a4417847a105a209c23d0825103e11e840e882308f42085117847a445a90fc6b9243d4636292918c906b08ec41a51b1847246c28ccc3332331490e0e281eca48315f4351523f8b7e17e291ecbeb005148ee08d92398406149c11052379d8a217291ac041014948ce0df8468a4631d843c5522f887211047f4522d8aa616c2915c52503a611ea914c6611bc1489e30c917f8d961bda4a5d17f1295489604f81c7226d25864ee898d12c1488e4bb89dc92ab15cc2eb859512aa256a4b8c1cb03e1230e4b8868b13b2230c0f35221821e0454014521f8dd2191437b521d88f221e290dc5bf24331ba431b85f2a4270fec226520f938e21628b5c1ab22d531a611b8c68a413064c0f748e991d21522903c6ad0eea217a4abc9cb12ad27860e3809f03d924fe4f083bf127d481642f89c513c61bbc4f088809217270c48551f790d61bbc288884d110147d60e383e30236060410e8085012207fc89f51f3892647c6425885ea3df03342ec51ed92c6254a072c0e50051199632a86648b2f15cc2cb51e9846e113a8ebc44f23ae114244bc00f1316225a8f1c73f0e4d476632a81930ccd475e0278260a3a31af404f8183030202e4079804d009216c4741c69f03d925de4c689769ceb3b5473a82971d05258e4f18962a39f01040754be784762f9a8dbc51b236d47263ba86ad00ee15cc3148596a383071c10e81f303de043c8e046dba03a0adc36d51c1834244f28dbc26908d146b64f488f9936e23e24ebc85d08f311e44eb51a3a292217241dd19508a220e441d8726a32b06b40d28028a31b074c1018224a2fb16fc36e447993b2271a23bc4770d4211e28bbc867104e138c43c48eb91d6475c1e6516b83961adc0f751658d9a1b3c26b51638caa2094333515f8d9e30628aac09f226d45263bf89c6a27b02440428028a24720ac42e511f909226a288cc6bd03dd249e4ec8926a0ff19542aa86629d9f21945754ecd808203ba48ac9e312293b1657889c49d1b15cc4bdc9e312f61a324a1c945128539f64f48969936e25a2730c82710b9396642584892245393e3298ade98eb450c63a4c7b87f6114263bc65b0db931d629184d709b210245474c6f8c86187a634c74504bd318e32b91a298c3080410e4c5f8dd2192437b4c5d88ce245e4e58916918b272c462493f93c624fa474c8e913c124fe49f8548937b270c4de4c5b804203ca610c37320fd19de32b86768ce7195c33940af831a103a056c0ad002202ba60fc3fb09a5307643384e110f1306e1fd84d69833074c10f4beb8402043c10e491b928a246a49cc93912e12f9e3cd82fe95e3278c4f04aed8dde2134282888095d71bbc426851d11012a3e17c8726951b213428289a8946327644eb497392e621e44e589da8b3316644b8895593b225524e0c9cb12e526fe29281d3224926a6377886511b622044eb893993b2279248fc97113b2230a484c1c703dd241e0e581ee919b263446648e993c624fa46dc86510f1234e0e39124848f00fc123489b8b8e44ba448c0bd073a4592445c07d0a43236c4e8889c89931dbc3b686a285eb08e43b7888a800f001473782f51d321324003446d809203ca1a1c2ef0e4d001e448846d06860bd474c80071d7e0d4c05f8ea3000a39bc755845b054a14ec8b188cf11a227444e98939123e316c2904891817e4742444c0bd01d511b617a8e99000e3afc29f846d1d55131e3a68671108911b617a8e9906a602fc75180051cde107415283cd0f62458a230c8d113a623f41e84343800e3afc05f846d1d450bd60028e6f05ea1cdc3988c211d990bd63ff8ecd000e3afc1a980bf1d46001473782f513a62344475834308c23a32236c4b51d6911860028e6f08c20ca475a4461870a39f475580bf1d460014737841d0526458a1a1c22f097e0c4c8dc42f5a2ee23743ff8ecd1d56001c75f8353017e3a8c0028e6f045e107490f82ad1d1a12fc18991b9242e091207ac16701d5001e00380051cde47b400380051cde0e348e78e7c800f02fc75180051cde08bc0038e7d071a0e641d383a51d323a347678e59060e15bc47689c311a603d2003ceb5000e3a3405f8ea3000a39bc211830f000e3a340028e6f22c6465c4678e5913a20eac2368ece800f02fc75180051cde0e1c1d08e991d9e1d7400388db13a2233c26480bf1d46001473780f5a27a458a05fc0051cde08bc75580bf1d320a944448343119e274446d84c71cfa0bd44488ebf01ea3a341cf89071cb103d64488ebf05ea131c73e80f508c222241a188cf13a23aac0028e6f017e3a64152846d232e2a32448c2f506a6131c73e88890686233c4e888e911b63aac0028e6f017e3a64152822f08be478c136826b1d1a1c0454742f5898e22241a18eab000a39bc05f8e99054a0bd48aa88d113a623f48db42f5912239642638e7d01ea22241a188cf13a2236c75580051cde02fc74c82a5047a08bc17a80c31d7e07d476783610eba) (ReplayFast.packedGroup 6 0x4d3617584d293bf1ae44ef45898b12198a929c1d124a54d2e35486ad16314d2642588491735273e4e7885ea68f0d448ab8346a68b1ae432785b69d1b1bb47464e5983823962465c8cb042939662878e58a687212c98a5341a30a22aa99fc7af10f54cf63c486510b653346425884919a14c4e4139312a66f4cdc99f933d20760c9c787533f860e0c7418d8f12a67b0c3c1888f20a66f4cdc7eb8ef5062a3f2299bd3371de60c847e6533b860e0c7c18d9058a6730c3c189907ca66f0c2c1848ef883af06240eb5335a1023cb418a9046a667013c998c74f04c94cbe08f8180a65b1b8433347618ec61d84351532b8e960d14132532990561b8494b53278aaa1992911d22311b52a864158aa0a64b209c991c865246e2202990c01305fd496e2aa925aa63f02dc1ac82e0a63b0cf45f3531b85d6136298cc2f30e4d4c5e48d89eca62b1aa441286e3252d44868908ec59d8a47da989c9d722ed31764268c5d13cd4c4641988fca61f15ec31e85b6a5f3028c0e5913683734be42d741b3837200540d9530d904a2172985c76505194c260618028936b030c4da5307825a1882982c0c31d454c0e3d0839d05fd232e465860ca60321ac28a8880a5ff02f417f52fd8fbe18e430e52fb80c248d297cc04722e54bde2a886dca5eb1d3c41e52f38d221862978c55521d509f613e8028a5df1d7c3a08726a5db012c13252eb84ee0b42974c74725cf1e5439352e5a336156a971c2f909b14b868b7855aa5bf254446c52dd8e9215aa96dc2010246087296cc64715bd4b5e2c286a2a5ab0404932525b8dc2175c92d8662a5a7198c968d14910b14b3e35d92cd8dd24b2e32386f6939f23044e752c9909a4b1e4be89e6a58b1c5c41f49df8f1219342db492b9256277a961c1c901514b0605c80eaa57f122442e52bd8d3a16da95dc57b0c314ae60e581f2a56f027c0f552b58b7a2602959c04d0ad14ac636c85f8a55f1d342b646078ae6181a956c11900514aae2b687490bf14aa611292a78242049c014494580ce25128f9c77523e525ae31c896aa54b02740f552a3813a07ca950c40910393a0e3488e82a53f2134927529d8ea245ca8adc44d22b6115a94dc1c703e54a6603082d28b33155437085990cc94a5e8d18666a52b078442e5293809a15aa948d22310e94a3e37781bf109a23044f5887ea4e749cc4f4528d817203ba945c6e3032e20bc333528984f621443b85287808e029a942c05d014d4a0e00e81aea503279c0df897c919725a446551d9903e476293fc5f3009a15b293ec04901d546e629491b8a4f7213c1ff881ca4f30bdc26c52778e4e49d62e287d70c3149ce4b4860aa4bf2124432897d1182279c4ed89cf24bd49c6432884910fd49be5758ec5224149b632a85b70b6615c42a9888f0efe198a935c043014d49a638b883ca497073c925522da45a198a933c01b014d44ee89d86170b9147c624a91f0a4cb15cc3045263808e15a2930c3eb01421e240c181810b6601344f1c0b901e507560ea89e2a4bf21fc42c88750f921dcc3d4880aa4bb219443a525b92be25d292cc1df1d5d495e3068e7d1105495636389eaa4a7073401452519092493e4328880a49b0874101852ca4970ff40c852498e9a15aa917d1490cc521162df86189083211438788408f6344543d883d6a3ff1cc488a51e5839a06424c1c8971305474e4358880a39b1d0c2b551b984ea11fa8dbc0530ea20992303c5bd0c0d467e22282c108f946761fd8476a30701442b5515d84ea11da893c00f11552ae62bd85ae9523010c0238674946f018c35149e3839e00a2319c54b0c652766119919c93a721348db49d186322a424e5c227159527261ab91cc938710fc91742478e7a091a4dbc23b23a526d611d8a36936708ec8ff49b184624792278c23b09e1268e2528ab88fd308d43f44995854645724c9c2332371263611d919e931708bc8c1426b846209aa4a2c239224d0fde11a83f687eb08d41fa43f9846a0fe21f9c23507e509be118826e84e708c4139426d846209b2172c23305c90b8611982e085cf08cc17342e384660b8a174c23305d1156e2a5855a8abb152c2ae455f8a96157a122c22f0489092e117824a8c131bb430446678caa199a331c6550cc522063778880842b1bc410a48838dde220a43fc6ef10fd1836376860c8c0f1bb4303460b8dda182a124c22f0491090e1178242925725144954913928a244a363c98d0d8d23064c688c0801f270c00748bb938622ea450c9c3114125264e9894891a3274c468495f936e257a47bc9b711ed239e4db88e692fb272c4be498993962722488c9cb122125fe4ec897e92b727644ad498193c6260249ec93d1369261e49e89a292db24f44b64951927a254245ac98b1169228e4c588a2838726cc0e149219366248245ec9b3117926164e889b091672744459470993261c224c1c9950e111b1e4c486c693032614363497f930e1b1a346c9810d1925f64bf868c9183260c346488f92fa1a320e1c8c10385003e447800ea48f1d64138c23104e1491626282fd0e3a0bec0108414a423071c10f48858dde2212890c84b2241278635e89e0815f08f40574ca1807a3282267c239099d15be119856ea3bb08ec908517584724772448c23b1121455e11d9156a28f111c8ba49bb888e26ea751c23b228d07d611d81f484cb08dc1324263846e))) (q (ReplayFast.packedGroup 6 0x4ede3d093b68247171c091538d817a4ee29a5c04527194a2e358934a848f1aac945422f845e091a278c39d09e147c635991f0a667112c99954a190d613fca4fc84911014da630f861d0b064da28c8c6572321527641291a3a346198a89dc0c52275275e42489d711b5526e22b844d102e20f2a4cc2030439525e0e381f317d644f2a4ad0b71e6217548585013a0265254219843d1fdd525685b9101086e3ff2809d0db202610bc8804973905e25cc333521993ca28c443a4ff18a9a154490c4ed58d661b9c3394e759cea3b5415b82af1fe140de4129290a01f0b241304ed59daa40dc14a900ea91f1944a475493847e4e4c19493a68997132c36e53bda77a0d22a48c1971f69523e2a6854f013e1af42d8548d8c4a4bc2a45c2cb23ad521e1659476936702f44d953d5849a113a9c7c1130b8e186a948c6e32522199a55cc63d157139de73b938f27aa3fb41588e70a7ab4e3c7ed51f18dce19d243ec2750a4611fa43bc6710ad91afe43b86bf10f93b1606187a127a931b63588ec523e12fa6636948717d152262b685f2a90f145c6335179803603aa3eec04d0e9245e23ecc7dd0fb21c9aa42c601198134266238c45104a312267ecd090f9a33f298ec0bd2639520e3d38726a79f016c9e7499584622652a40c3fb0a654bee0b892faa8ff0184052547d8e2a0bfa9cdc04b273551ee3868260a8f302f417d54778e8a51d60258260a8e7485c9f454718eca0a1aa37c80f07f151b6154831d166d51ae45088eca8d31d141669467808a0982a27c2c7289d518ea3188d6a8cb174c5ad5463914601eaa30c07d1146235a9efc30b27bd51663008aaca84f0bbc1769459284e0a2aa2fc76b0515517601a9166a8b716ac0545341a682092aa2cc719050200a2a2bc76505155156030805d076109f6176827c980b302c2aa8c04a83f507c60854538a2e32caa28c6fd07ed274639a89d0a89f1d94a26c0610515342e3c882e499ff324c68587cd19fd458689691610add512e3b58286a893469c49a54478342492aa22c0670509510e8b985aea883147c66e4c8d991a040454a543f8f1e1ed2a1ec601225550ee02180a8a84b00d4a12543980c20a22a1bc06105094c4698883d2a86b112c925543380c250c63b28288a85f05041eb542d80ae01f2a15c5f128114ea611e827504ee4ea43918028a853142c28284ff17f54d069a080d0a84f007c3935425a34e0342a11c51d0a223002a10c0592805507e2878cdca83b1dac144541b897e116c1fa541988be09b21b7c36f016e0b92a0bc05904e1505629984c508f9504e02e8138a8231e4c172540f8e621d5c9ae8244a81b1d5c3bc540b827603b2a04c05b06f2500aa03c061005150160f2807aa8071d741375401816e4f629ffc79327ad4ff605c8130a7f7030c0fa53f9914223fa9fbc77927eb261c47253f380ba04c29f8c1e1157d4fbe05b93ed86b24f5e9eb83cca7d71dac8ba53e9806e090a9f3c0670271119621884352001118e232868b08c54f9615482af1d25075e0f481d6a7c7030c1cd82fe81a700e42ad919b01a54f860189114a7bb1cdc9ee91870f694f7e05a93d8a7bb00dc88a53db8b4646ca9ecc79306b60f449ebd31105c94f4602d93d0a7ab0e8c17f53d387a2476c06a53d18eb24f3e1af83d1237a09ba9e6c95111494f2e05a835505c93e9e9e58fa708763f829e5c42508463e5a9e4c6bb18bd4f1e3e68882a78b01040b2937ea26b1f6c2c086188acb1bac2df86390f8215942f94123824644d29e1c5a90e86011c2b640c18316030401453c18c860fa440553bf9e423f5c195907ca77b0bf418180bd06a14eee02387430b5215aa9dcc339009603ca9dbc38b05fd4ed69c78fed1f8a0a7c738538fa71e0a4c1558e7ea71f3ab414a90249cef39dc154829d056a399273bd38f055e0a5c73b538fa71e39a29d9cfdf064e3cb290ad21501d94ec600a80eca75f4ebc82b8ffb060e41ea9d7d3af06120c6c7e853af9fb60c3c82153ad8f424bfa9d5c4572753063420b5393a7524e4c78983131df14e4e18c9392a7533d247fe831120b14e9e9d38315064e3f4a9d3cf1b061e3c029d2c29704890da61b482e2a7470c6487a53a1802600840d8539f852e0a747eb539d808a4e6e3a58260a7330e7414353978e9e097a9cacff91e8a0c7483c539386563f324bcc04b04b9244e4bc891308854e463d082fca71f0a8c7de43f1970e2e9c1f88b96a71b0b2412e538b804206da9c4c74b04bd4e1e02481b6928b1dac4a253858f124c3a8e9c84923a54e0e094812300514e06026937f817203b29bec0bd01d94dee11c823705a94de6027867aa6ef013c0298674a6e71acc3739371102e445c9b95305a60a135a9bac8170e8e20fa9b7c6b30dce19cc9b78676a6e720fc3a68674a6e319dc339818d26df01440d7536d8ca21e242db536b84f21dc29b4c5c700514d9e30f861d0d3e1b6411253658d6a16da9b1c049009a19d2910d2df244244fe96f82230442074489f41118222045c01440938126021c014532b80964caa9b0c86710f14d7e05c8132a6bb1de44c388d8a6b71b5c2f95359840608829abc5830232186a99ec0a126794b7e0ff81cd043d479696f855a9cb307fc8f249198a1e070472c81f91232233410a53558ef201f49a9c8a3134149863289260a6a307fc36e534f808203b2305c5bd0c15) (q (ReplayFast.packedGroup 6 0x52ec5ec424197ae020e4209571246e2e2c91b822b09360904041511983264462041c6e10d7a193453d8b9b013e212c041424189d2126c91b822b03964be41204913813e0f6ca6a81828483209437086a90d7a29ec5a6809f03da064c333891304821dfc5b289c707d2216c15482af1d3d55c637086bd045629e45c4864f013e126c041884917bd2bd6247849b094e2bd2a29c51d28a51c260c3870895471554ab74a9b9536122455152d58b7a4b52ab7c6a90dc2198aab6cdfb1baa053c6af538581464e12920c851248155ae19c86beaad31d242b35567904a48baab2ce830c31558e0519138a67f1b94275933ea35b46b41c055618b7a040496a555f93d225a44a052d38d524b4aaaece77166d556e3ef861ca3df0d241a387a923dd552e8d9954b0ad555663d285c8aaaf189c2eb5555a2861b72aa9c50b24a155461fd93d4a5ab189c30449418c5616f496a48f791ee2502aa7c84b296555363598c628c771ae42bd863b0b6147f62a791fcaa971d241a44c9b8942125464d554984ea4672aa3c6b326c6543a0dcc63b0af61ae40dc930e99cb1554672497f8fbe202a463c97f118d55163209356aa87207c76a554187ba19343c4880aaa7f190456f553d832e25caa9dc84b091e2172a9cc5bd10c153a637294e8aa6f265402c888aa937115c3a3949aaa6b209443c548189b6520426c492b90ce1b944955533912e238a41fc96912e91c963898725107d54c602594faa58b1c2c962443ba17610ec7f94fa79f4e3fa484f84291f5954be3888723107d54b63b582d8aa57132414554d78e321c8c42994d6aa5338ac2ea8e3aa52f1aa494b552781725482a92c6bd0151548e1649500aa4301740974a5995ca01dc52c4ec780ee3b1a94ec05325392c262aa8b08aa3f21244358517240954760278262a7574eac227551b817204baa8cc70d0e1e21c2a8bc18d082954568d98ed4aa2720644295511850a0a1c03584c8aa1f1acc631924923e12a462d18a910ad554360648302a5d71e6c1804087810e4baa7d8c23704760d1a731ce631f6147362d091ccaa171aa48b155098e96098aa83c81510e1023e2bf808f0b69541602e80a4a433219490c55038e1a1c7441e55018e9e0cfca3a4e6383c2079473154ff83c23ee24d3c9a709dd53f62358416a55b11dc23f81cf082949660269172a43348649285037902e538a7d8d2591f61182e3e681030c1524463a582648f5b42ac42e46bf817a03ba120c4ed04821afa221c1132559090612089db1222110a3adc86510921b940de86b10de219544129163262a40dc4b7877f138212a43d687af0f562bc44bd89c713b6494443f875b10b2236c28f84ef126224b44ce89850ef215cc3e846bf8f5e13b435f54fb8e9e098a992c849264953e63a3883ca9ef0bac1d954f58fbe047c30e4adb89422b6a917c7750dc2155491754f381860ed2a78c12b00514a6694c82da925753a427282df125553a643394e8a9df095c1a845fd8d2617f294cd299014d162e2c5885ea9db5364833492b9256130a94ac825252a458aa75c51723a509f61da827d076553a6272933ea4bb20943d7925c8bb31ebc06785d8a57f212c95f54e78586539603080a88b9b28c43bf86e50d52209433185cd10c1538e3a7883e8b9b173443a54e1846e113243ec6930d2a21f2a14ca9103d932f628184fd19792ffea148bff1805537e274882710f153760088013025d4c3e35c930ea33b148c8ce54db90b242ae23c88749a073f7499c90449953212c4248cc6994b32a44138825194932a6654882b1a054126824905f215612e48725049a9b6416425a9048a9b712fc25b90a6a9b3413c42a9068a9af153c32c86a2a9ab03740718028a4871adc0d19242a45f1aa491754d388020642996c68f0d3607b2489c91326593ba679686611dd1534638687150f1506460e28190a99f1a3c34d81eea65f0f8c321932ea99b08f411c847ca1071a6432d841508f93e8e7d1853f0a723e8683b90810cc23e827d1d4cd0a8a422c7d18661210553367db90df0cc243a2a65d4cb0a8614f42a39074a997532c8368545215d532e29f853920d52ffe27e8bfea99316dc2d893298e8645ca916c05d008202a2891c6a9224546ee6af86a2940b193437b48618caa1b844bf48299432286c0144821941228140144709905220841fc91bb0e11020e354882b265221740c989c703da1dfc34f922c81030204000808290b7216c3408860a98f2124372882709d226a2a62c885298739f4305522fa45e2182951c1cb254540de3549036a983115c2268817082d52fe0e4808d03d9468e35686e10aaa20ac8d154b989fe1384a5c54bd8a4e4492a5dc8490a1626a291bc8250d52212428594b924a2150c91b54b990921b8441289a8a96f1ae431d86f6a96b13a441389d6a9671b942aa949c95b71ac40cb932894b72b6c1158a5aa963088c1108695295f1b3c37b54ad89fe13e45cd54ab83a614a411154a98d221bdaa53c6ef15e225ec360949ea94b190437b86910d2a186c36c821ca9471b849934bff89f213fc5ff540f8552503a9eec32b27b94f4614e93d0a2771b2c89d45998d4e1662a11c50528454f2e18593caa7cb0ab49f253b9839a08729d2c7312749119621c8464a6730c1c99c49cb8456272a43bc74d10ed2bb64328aeca5f70b0c97d53998ed64e620ebc05f03ad) (ReplayFast.packedGroup 6 0x134a041c08301222eda106c11f0fbe31ba048c09127920832410c7c50f5b0fa41a8409181062ebc10686e51c9e020c32980911766209435487ad175a1554331896f15e22e3c7678bb88f5b1aec372809f0d52209465486f1171e2ee40e08ecf24da279c3b988208123083435d86e51c9e020c0e592a3012245543d68bac8b2b15cc31285948f5b2ecc5a08bb90aaa1dd42cbc84925a5024610686bb2546072c32986f70d96393c041820b104a32945218a411a0a311495c890700e20244042809f034233b401486ad0eea1eb467d85bd0ae618942cb895312c62bc4304821124a11eb69c781132ab644d434e828908fa11fc1fd8530841b020c1068aca8eb7019c14543b785ee0eda106c083041a2eda301c049036116ee432884929b5083635881bd01061bc4329875b0dd2317c489885f0caa1b8c4128bb910ca2124434925110fe13dc106851f0f9255fc2dd84a1095207848b1896f130225ec3d6926f0c0633023d6c6950d2611ec1fd8c7f10fa30b22ddc8250dc61954a4e87ad10ba154c3d489c50be616ec4c0485f8ca62b7c0418bb28eb7194c56f8083176620943ad8bb910ca49bc5c7475b8106194c56f8bb3104a1ac40de86f1122612cc5dc8865109221a4928887f041a147c48a885d094212a40f0885f0eb6322a48ac7c90dc619544e289c712f626042e685710b76180c30c8cf290d31b8c35888689227020c3298adf17661b8c3588b9d10ce2ee44248517110221a64f289e70efe262494a485f968255245bf48598a26325241cc9e71043262442c458b813a162a384d25112724b2a2c5c3eb030515d6371953c848320e493d4083845611a453c846904522b5c35d8083094a123c1204083845611a4114958115ae020c38481ab17ae1b843548655034e064c35d85cb0de2194c5ef88490a1620845cc81c10aea027ca648571294e273c4b7877325f219922bac1c110922f5c37086a90caa172c5148a2508321bc45e08ce50ad215d49938b4b12de1dfc04e897b138e162c75448218dc21aa40e592a322aa2d2c5e08775264e452442f470988d208a456b86bb045656042e58a29144a020c20c92a5120e2d2cad28b990a06393c5ef8bd70aea4d145e045758dc21aa432a81c110961bc43ba922f23e6547c4e789c5138e15d448a8af10efe119ca4f932710d21c222bfc05d005111a6114822b01062084aa989e7131211a452986bb259e29c491b8a750dce45ac0d58c63140a29a440f8a6f0d5a54ea234c8212aa6279c48b898913ca28c43bf88650a16212411480831c9e474435d92cf1226064c0d381a125962f1499f8b5f240e2e5424781c108d2099c2bf8b47013a09341f282d08aff2e548f989d3177a2dcc1ed857ea40f072c9519155168e481c5de49138d76554c4f3898910924a9448395a51226286e354930c9227569435d955313ce245c4c489e5146221942858849172a286450d8bc5168e070423389d3267e47cc1f78b7316be2ef48a9864f297e1b3c0c88912a3a3554c4f28a3115a61b8c4129213183a2b22410c22b14f655c49e486bb2aea020cad181a70356553c327809f29921a7c8aa457fa7921aec327809f2992060c8e8857f01ba20849a18828ab4755d4ab893c90d76568caa793458c9e027c74193450b625324026880503055696252848f1679553e5cd848f2a9d568e9e486bb15be1b9c8f886770e9a2a440f554b38d5a52caaa7cbd92a9e2f2a8f9c6ad23e556863258182aaeb08ac041957114f61aec95c81cb22d64f248aa809d17b22f2c5a68825094a55d2acfc2eb068d56761b982e8a9a7160c8a64ce597ae2f042aa8bc899c333846728ce2840b0814a69559b8dee1b3426d52aba55617d2985c09d07ca07cc16d82d103924c2aaccc097034e07aaacbc5e5256556563248adea8f7012c05e833928f60bfaac9c08529aa05faac8c8251839563e32585f6a35346a43da558d8a0e320aac5c64b02fd542e34f81f2a40f12949035213aaa6279c4c489e50efe212435486e3104a542c42e94bb2a76064c25284eb158e484cac4cac1049a2afaac3c5d5159d560e425848f2b055616291934c8b9344742e4558383264c5296cc0a103052976033812e94b74d8c07646078c4a181a041c08314b6297435d92cd17054b2e371950a94bb296c1148ac494b7561c37492cb14ba5614105822914b52976ac295870dd22974965c6bb2595297696c921f2516560c115822914b9561eac28083045629c2ac2c083027656141149580ab0b393c41384e92b0e4f24ac255838936560aac2c22915a6561456c55879c9e020c274882717962f14ac2c6e32975560e2859324ab032f2453c93c915ad55fe374863729522112abec6370ded55ee35d86f6aaf302e40c155739056216a446c675111a19da041c0832ae608ac7278a66aae755cc3728083104e13a4a5d822b1c9e29eaabbcb3907962992ab9c083045652d67278a788107020cab98bbd170a2f5c356849b0dca52d45ec55738d521b84ab98229158a2b5c24d94b515b155ce041822b2ae648dc5c592370456126cabb954f8d522e6caa78bc2aaef1aec24d88252aeb2f0c53d922f25462d32ab9ca7917822e2424d882b0d76468c917884b04832d2c9518b988107020c120822915a509060418241246e55c61148ad8a5f3154c2d9424184522b5a041c08304821b945c2882709d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3fac810829120d957be3a784d3088e22ba060c1c7018154763a7951cabdb08f411c8476a9c31cbca7055eb801a002422e83f72bd31c0c13855e782a25012ad7c75d0f260db4ad75137a2e246bc464870113613f0e89b8fc30546402289bc23f055e4022656ccad04dd447e42488849057126c424882b252d31ce3718825223d305e0519136982b4cdc1a38b56982720ac250929697f702ec0764bef89c213ac63945018a022fba5fcc6e1252d2fde0e3821c97eb14045fb4bef97ea2fe2280c501182e20bc6094501904e20ac60a44fd8e3a105a27cc4fd09f22fec27d8bee89f313e42808bf0abcb466c06c55e3828a04fc7224bf5904a2fd2281c1c9146d13f627e85028b93172436e534186561cdc9a04aa186323f2254fca9f154229d2680cca51a0e34044178ca6abc316740318584abbf08e411d83b0990b394c0a88eda8a1f321c5f9850f190914ae0e581c70a552a864128aa0a2472124891533982ce08727e6cfcd26764ce481d4fcd9fae3ff41868fcc9f2f005420b49c385560a7c7e0443b9f2e270c21d4fe1887a3f82aeec4271fcd576eaed8421086e3f8aaedcfe90856427aaecc2cb18d148163eb92ba8abb00bc39685910cc21574902877aabaf071ca4c52738f9a040c939887eaafb1ba4abe55d5858a50c2ae9d21f0ad9030635d80c1044557460368288ab9f07240469136a9071f043934b1981c203a401449f593ea26c255ac39b0eca45d2544c6590cb61b44369948294b32964544807900e62ad252cca59163157363a1856c86df1e441b755cb8b9e163c2ad55c98b42159aae3d1af132549663a19258a483072c35e9240ab8b1e4417355c390e62e22ae0c7c50bed0bd617a828b00d61a8a8c3d187049550aea158248952f053c3008a96a49b493429955bf8036004c05455bd867651a255bc601156d4e9e00d801301494e4e9c993a7065a0c5c77955bb8e76110401d8248ab7302dc2b78109116a23c2adbc01b00260a241768260ab6b1cc4124541788ba505aad9c293049156c647288f32b5f09bc00482e4ab5b4e049e285b0a3fb1af48fe8029011a16c2ad5c05d26bd1b060a58f7e8c83190436055a98392045410e52c383de4b0c0f54a9183d62a4456f55a7830e0662ad2c57d0b69568e3a692928413062c104559f846e08e4168558da302098c3a285b4ab0b030c1815417a2e22a74a0b870307ed4f36397859101024f342ad40c1843e07cc0f7805d00860302ac0c0452aeb1d14131557181860beaab5c65d0cae06daa14c6b7035250a210ac1f90382143c10a551d88965472a79c057005a04f403e52fd8e5e26542ad894911b94b5e97e92d6a83301dc854c62b0009428e17e94f306013fce14c94188f471e8c1804fe79fe63f9c854842f21453fce7f99001083a42ea7f9c41b08463fcaaadd0b708ba429a42ec6b1094e2172aaac6190c3a160c097554f80360a22a9ec03501a1547e05980d4aa1b016c1af826ea94b018415f80aaa77f3f547f6829d1f7d4bf697e93bf06360c747a453bfa5fa3cac19393bea5fb0ca4195831f1e414b5e96b92fd1dea0cb49df52fd86464bf296bcfdd1e020c847fe48cd89924b5a421caf5193d1b163d182fc8d87195c32d88428d830474a5286cb0d9e186c34f821c826f04dc44089e713d625f446686c3042904de36286c1026e0852111c1c704450dc63c9837105c553de00a801108261c5c14554f1805a1cac2ea94e18b22156aa6dc31713253e5e7d68fb5087a3e5aa4bc22d16ad47068e081ff292d25ce417868192e61a044d447a58f4a0bfa94ad29508a12ffe0d5954c90fb21f45ff513b8db244ea950c84f2541528e35394a2a45b059491654bf8d7a52fa9dcc1ff277147e63d2950c88df11ac1cc84c508de47e4181525f8dde497aa13c239284d4ea60c693a892ab18944aa4633806618caa53c5c10f4d4d16223881710854c9e26b84db073e14ca986c8030fee17da97ec3251df12a26544807518993b8e027826490f7219443d4c9b9dc6054c7be48cb8cba196c20943df91062214362868b0d12232a043c3df010d2bf664d8af709122bf297ac78525e94be6025956a8a27144c65952f7878603fc7bd52f58f021c9a968c65925ed4b2e3e285f8a52b4bd42265279a20241741869080a4db08f4a7052498b7e187257dc4a715f5398624d8e608c731e242d745658cae16fc31c91350ac948de2df8639226a25ac3e087bb18ed48be2df92fc824b0494a78521384fe0ed2903c7790ab648164a4899a8c6b16fc31a92baa3a344d463b45658aca55522b1c6390b7e44d42bd927518ee1f042b1896a98ef1c9c8a18c76a37b1604637516b8af60832804cecb20120a5481a516387be04440bc44c3898627928a4d2d10ccd3aa68f39279005134160e281a103d9244e0668912924f447407946778cee19ec35a91b28987249c2614cfb8e9245ca616cc2d15c6127c57b4c2d894212a46164cbd809e06da654c6bb254521de028887698ff123c2538ac68a07140cac64c638aaa2e4a4d5c9331355317e1e891bd04d5311649e88e4961319d49248676960f148ca7b4a4189fa142c5d54a2990924812512c04f04b928165848b06939f126c25284a715b908160d08204938f123c24d8b7a922b0f6cacf491382f2060c07b86230c1121f62858cbc90d30fecac2485f85365082048c23d0476) (ReplayFast.packedGroup 6 0x280436d82b3056239fa500c9ff1cf2405c15a902493ff27fc500829b053a3ab2500c9ff1d260a8c83849ff85320a8414f8e9a93fb27fc4fe93bf05320a847ed49ff93fe58a415282ad203927fe7df8fbd05663f124fec291052e58fa4fcc6dd0d36087a4fbc23b00260094061913e93e7097c12e870d00260c02110d57105f6080411045d98c4e17624f0c6bd013207b246dc15d02a23c9a463c29102960f3447f918511be445437c950c911f0e8c9fd471f83c212aa38ccc0f181620946064679ab2a1ba490f94888c73064c4f0454d903e2094b1a8a7484371aa432a86ed0ae6231a077ca1101de288c2348a2a81df236c4ff89bf1422288c50689f913fe285c447869513e6086c07788090dee2b7c31c40efa59a27cc2a68019004a1c6400f871f0dce2b7c33c867525a2194c32688032532532c05380ed051613341a880ee8e3f18e437b86532cae27da31cc7230e2220f496689f90a9a0064013854f0dea06c4517871f0c7216bc91d87eb140243747d990cb21a219842e78a4c8e3f27e400c8027004a007c38f49f393f2153400c80270a9e009400f87fd0fee2b7c2d78a2f0e3f4a2c5048a2b10521414991421b94461a542a687230a9e1c44864821b1012201456f90cf0b5e435441e858d1492436a10dca170e3e1c644fd852704361f8c8398f832cb643640a583670ca627ca4fdc9fb0a7a151c84449fba0e614fc86049f9894e123c4fc488f93fe283451194d70d4a1acc4fe912513f6291451c8a43148e13dc44749fd944627fca6b86b30d721a945068a17297a449427b89fd146a28ec4fc8a3f094e4c8a51ac4f7145e123c00c8027004a007c991882893fb1bb44fe8a4f147a28d46688a4b14a219540df87cd0ae625f44f3911e941b27fc0e388db0d76557246dc8db141919d6339844b0ce919e62a68019004e06bca978678910b1f34284888494031f345004a49a9262922b30c50918e5596637184e92cb1597604f9138ab230acc1568e68960f0f74583528f8caa15cc3e6928eaabb26fca6b554389ee4842077c019004a1c440778261266e5572a49c8251495523e82a904106363f3a4f8d4932b21236e51189f111b6284243cc82510f1236e46d948e8c73153400c854f003e1ae431c864d2cb9523e2a680190a9e007c35c86390c9a16c405291530dd2550c50a48dba91e236aa49c479143527c65088a1313e2288c46dd49311b628524f8c9f12a87288c46dca2f145652844f28a310a9a00640138025003e1384a5c86e511b6550c41449f1827600640138025003e27c44fb86af142a288c51784a709fe28ac99195951051597e08d8bf6a927153400c8551004a524aae0c64b01ce5702b2ec0a50b61483e8f893331da921e643c8a31241d524e37486470be6524c2fa46398a9a153c35c864d0c71524e3e280eaa727524c9c9565b9f06436430090ce9fc33f9cb2d8fe12bb5596e7f384332bb527c650a93c913e159664178a8cacaf08b44f852c9837e4b248fb45758d5613a42ba56558d6e19d2968c20325a158d635b9634ab030b34ac047d58f364f8a3e9c7d30e021f528f0c7c323c1594e1c79174aca324f447948b78f1e22dab27c15f0b2602029a2c74f26895936199900eac971e449e551ed8bca03b24a9ce951227052c72a46098ae615542de859523da1822447c49526451a3637686250ae619543708555111e25ec346895b12a625a448951d7a3d2475ab24c1e10e11265e118875d132d591e736829b1f815916b228fad03ca397ab22c1e103be3a92b21c0450155590635d81f28c0f27a44b48606a45f04b4917563f852641c2b1ec529018158ee36c85f2ac73213c204847aac6b06ac33c52258236088a8afcb5922be58d45ab922504562c7446989bf16ca13dc5a9864d16c22d8c56f848f2bfa2d7a912d22514c6020c5b05225963a4894531563596c22d645b18b57243e2d94b1a96378c9a2b7ab1acb5b16aa52e45af515fa2be2d62b19c12d2471316e0248c5b0361457e35c8b570c9a2d8456f86f715822d8c5b284a70d622d7c2349323163a13dc282915f16a5244e2ca80711225231e4bd896f154508560fc88c7042932061168ac0919b32044665631871255c29a8c65d26a158be0e481f2951f2a3c1d9548ba916113ab16c0b9222558ae2aa8b5aa9c300cca705629a04a0aa480b5627938639ea1b5d0191ef20dac81d49558aaa2552b12c0510ad115963758564a57718f495d56238e8220f4b10c7170f15247e48f81e6ac3f555409a51cd8bca4732b0ec61b0fc5586e0ba85e501e14fde3a19292a2371d64150911aa7eb0e44a0e48c98eb21de49fa88c8916f1d7430081090fa224f445b499585461d642c8873527ee26528fdc03d23f5505e0c39416937345c44dc561980b21d641518270ac2f116420b561588b61fa2a37c18728dd03d605c80f4ac272544452807eac2322944c38778ac1f1d64656500f808a403ab06c5d102aa2acab05c77b26a601fab04c71d0f8d581e4ce88ecac0b294c0678aceac070e3c52e537980a64de2b00c11b295557fe92986a2922715cc2de89130bad18362b986290c19495e3e692568bb316f42ec55fd8d524c8e4128849264557ee6ea8dd308ba369aafccdd710e63782484c6bb121157de29388d2abeb010405395f3803603b292dc6ad104a496aaf8c09703e142362aa908ca043)) (q (ReplayFast.packedGroup 6 0x1f2c68f82ab14211f2e3e58c291b8a002c6d2806128721d946e582ad1b8608fc62b88090ffe37249ae8601166e35641f4935f069d30a60058da5058a372c14782c314231d5c50847cb8f921b4434b93f11b8a370c0058da5100a372c15687570f964fac161854318514fae1568a118e6200ac9f547cb900a372c3ab82ad0e6200ac0058da50f9a1f2c50882c327d7347c01895b511b2261c3bc859327d5284615687311b8600ac40487ff1b924d746e68b37048a0fa446c8a87135e261c5088778a7e3202430c4dc59b86002c6d2838d1b8a14d436a86d309b21a6c1c782251ab2196c32e93f1082e09d41088be3055a4fd64028dcaa7e3371429a86990d3636fc23d84b508b632ca9f5c8091b914f3642a8b48a77f533c9f8539b8b0e16442c98dc72b2e3722926c03100560a9412188d71146002c6d2940f21a2373c1d48d58a1a3015c0a3807c918f16446274051809255aa005c00b005710bc6e1400b8526195c01588d71146002c39e87370e761cc46e38dcd1ba2372c3ee93c31a7a347c01b805902a201f403d858703c621dc6b9400b8056235c451829300a2371c01f90d11a7a4e6c22e8dbf047a002c2bf8d1f00b24efc46381e502be01fc6e48591100e372a463c02b11ae228c0288dc7007e434469e939b08ba36fc11e800b0afe347c02c93bf02ba36f2005c293005601446e3803f1ab250ac6e7800b273611646e18543249a36f418d835f118d493634d839524994efe1499404a737370c8688d3d0056235449082930cae19742a1871f095635cc0ec8602a1a300ac0288dc7007e235c8d388d51242233c54e9171052608fc8688dc3064e4e6c6df93bf08b2195c2a1871f095635cc0ec804321954efe11f82930056233c8b88a9d11ae469c0288dc7007e434446a8dc3064e4e6c6df89330cb6197420b84b30a8613ba38fc5430e3d4e6e22e82670d321a6c1f7847d0da61b5426d939b1ae6010caf586570cba036459e8b950362028c2aa8b90a73719740c994c116f54bf60f08661033d434601580511b8e00fc46b88a30526434468f48cb8b0e1de22b4c87316c5014646b88a3119634f402888d9130e0a4c32b856925fa347c9e185a31b964abc3ac8dd126db21543bb52fd806e0a4c868c0592bcd014602380511a3e35cc02c815125f915a64658d3d006e0a4c6e48569008e014468f8d7300b2055497e45699b9234f446c898711ae228c36886570d9243446e587590ef2161c9558568a1a3195c9e195cd1a3e161c02c90d0919723644c388d711460a4c32b804d1196372c9e195cd1a3e161c018805903ca01fa465c657009a1d643bc87770b0e21549578dd080570a4c32b86c90d1e00acad98245007e00dc1828dc71a7a1f746e6831f1b7a586c37b402b8526195c9b6400b8526099c32b86990d3611fc465800b11ba2344015936d8e7a1cdc3988dc71b9a372c3ee8d3d27d20c743fd8dbc8057002c470892111ba234434c869b04ce11fc4658dc508be0a4c32b865d2b6600ac01d8d730a7a12ac0ec81b080171a6434d826708fe232c6e2845f0526195c0058a9d119e4db492382711b961be4ad9803f0062371c9e18d1ea6db0a4c32b800100b256ccada8d1f0e7a4d966e593c31b8d232e20c841d119636fa005cdc31b8a117c34c869b04ce11fc14986d50da6196c32e842f09b2105c6df84b507e60fd400595e88aff010432c865d017215fa9aec329061e37329a0cd7d03c634a2991cd7b03c6349a985cd7503c6348297ec295006210d40f194632b6518be2ad84d50c5d22de0a188b6a5a31d74a048c45988a1f42951d41711394a863008ab3a812238c45a8108950b163c2e88a850f122aca94cc3091e914a2e94592991e1e0c5c7905299865a0c6481d528b9e56411418a907c9de73bcc18e832506163f4a779cef31e020c1c78d4ef3861a0c7c779525d863a0c946cf5205a366547433951fb894a2cea8f2c75700620abc2c9935d222945262ea8e2297c312942478be0985f128c617513b8ba6389a88fc62b09c243aa83fc6a720fd43760c994a2a1b71b2c30c4b818aaa2e027f3c58f2c193eee061812e88cb3cdc86d8f3a887710ec7ce84651f3210dc7dd4fe19fc2576c7f350db8b9e3cd27f0d5dd1fc13e7621d8465085e10cc7ce50d9935e1eda443c79306da508444382e48997133426550d182aa01f245bc05b116d285e1618a16916f0de405988b6a19706340d84ee99dd23c92551c8251545420e1b995b88a1f13e42875025806e4d0254bc367152d067601a819ca03b00cc97e4ff180664f32525c6e3149528d601f8a3491b7057c46d45d98dca17627e2c7352b95292632e8a488abf1cf42af4a09861a2822216c42d28dd3efe0b295269f7b17149024fb38e7247ea73fc045294939f6368913a9a170cfca434c2d868a4e6a064c0c92ab11e9606487a4981b3fc40774c0b873645d438a93e284fb577c13e4a51a5464c2a527c6a922912936372925c94971aa4a4e4a498d36420a410c0e71041291e050936c939f273c6164a458dce551a521c50b28a5157e01f855e90ff21fc73e860c947f01049604a3d90da4a8251dc1e300fd28e605a95e4946b1cf48f2822e942f01849fa4a118c561ed2506c04d0fba17bc9b292dc87530ea49f548eb8f260d6c47582e294130d6405b8d0a94033fb41518fbe93ff046cab846db93fe) (q (ReplayFast.packedGroup 6 0x2d5c1268923846236f40058d8d046e196432e8c4905660a641588dcb1b4a347c030857f29aa35646e28ab09133172c94e4837915a002c6c68c2d079a370c1188dbd0d321a6c6e08541106e111c6df8899057e369423e845d198922666b98dc3046236f46e085410d361a3c68f81f103c62c5a41bcdc3046236f46e08541115a195c3ee8dc70016363461683451ae61a6c3478dd11492198439c8b1303e20a3c45683cd083208c46de800b1b1a08dc2bf9469057e35646e58da510aa4b9c4dc8836896322b40058d8d1b8621cc6e686570fba371c330803d185a0a3c1e68419033e226449184b118b321543fb8dca949307846e049a788b612d44d387e8947708c46de800b1b1a51a459b82b31b9528466e58da51b82002c6c686990d36112c2228dd11b7e11f442a845d18d5281e8b8885e912b217c1b0829b112926f60ef9588937715046e048c78532117461948ad9b8634f41188dbd06420f340058d8d046e196c32c8dc10a822d5c1a6824d16820acc14c8dcb1b4a1d948f043cd8016363432b865d0d361a3c45683cd0cae197402281b6915b370c1188dbd1b8215046b9843116fd178e34d868f03e5157632b86970d1e16d42db85e5253910563308cb0879b013c0dac1f3036908c60058d8d0cb619741188d1f0aba0cfc69e8dc3079a0af41f2824d1b4a37042f18415149236fc20d845d02a22a622f1c2311a3e002c6c683cd057a369402c82cb1b961574126828f067e34f401683411b9a1b54369865b0cae197426d81510826116492388dd11c6252445194f100fa371c2c388be879b002c6c6855d068237346e18dc10bc6374443983cd0a8631221e6c00b1b1a37041188d1f046e0f322f1cdc10462347c0058d8d0aba0cfc69e802d1b860c1434d868f2a3a35cc0f8843103c62b14ac48447053e0adc6df8da51b96569c8d888bd1ab222b409e8dce8abb08c468f800b1b1a1b54369869b0d1e15749998d730bc64e5c6e1844709b637040f881e315822b2426f8aca8bc708c468f800b1b1a15749998d73005e0a3c15e82cb1b4a37046e580590eb2178c6e38591147622748b8827108b211744dd8dbe8bc701640058d8d266635cc0178657117e46dc2c38419088e28ec9518dbe8abb08c40058d8d0cae1a5c3478dd10aba1fec14782bd059636946e08dcb0e5a2154463929d117e16dc2f185e51b86373469e832d0ad1231e6e587591a3e01640058d8d0d2e1a3c6e385b5006616443bd8999134245c4451827100fe121c22e8cab088a36fa3fdc00b1b1a013c6e88d1f0d2e1a3c8c782611b8e37043a28dcb0b6a215415b88c68abb37041188d1f1ae600bc0058d8d0cae1a6c34781e303e21fec14782bd059636946e580590eb21cb442a855d1b8e22fc2c3960a8ff708c468f81e30016363411b8657231e371c3308ae5079b0a7c15b8da51b961d143b287fa846308c402e800b1b1a0114164816b014a533c0058d8d008a08c402e82c902d602a411b857f1a7a3704a8e8dd1079a0c141a08dc31b9a10cc43985432ad61ccc27a8a79088a24c40ac8dbf137a372440785ab142220c21e6c00b1b1a0b24118951d1ba208dc2bf8d3d1b821b44364900f28d2463c3a58dcb1b8e17ec6e688550baa2f1a118cdc10016363416486d50da608c4a8e8dd1079a403c9a594690e9611146e58dc31b9a136c42a887319ce2d8c26f8d06879b002c6c682c9046254746e88dc1008a08dc36a86d10cb2195c32e86c9067e0d040658dc31b9a00a4219887300c24e6c6d28dcd1a7a37040058d8d0da21a6434d86c91b8e17ec2ea8caf088a11f46df845d199908c66ac8dc10016363402282c9046e1b5436886590cae197434c869b1ae60f34182833f068234f40658dcd016600d4014805500c236941188c5929f6111c23e8dbf08ba061c59e8a07001e0a844558dcb01b24f0c2ea8dc698b337346e186571ba221cc5a58bd7054219849b243cd9ae637040058d8d008a0b2432b900f28d2463c3a78dcb1b8e3744330885518b20a846d294cf07994e6e94e88bf0b4617e2973c7592a1949360238cfaa03b1cc414b87590ef1373e059953c8ff71fec3f78a8890bf0d8442f4c298ebe4b9a005c00b1b811f2e32b939a895719842ea8c78879b196432e823900c200a436a86d125f602940b580ca81a3164480e402b8a8a2d5a005c23f0016369411c802b1b861f2c6de854106360a94068876518522354468892111fa49341e68353095635641b38dcf25ce4d761a48b56a5cf196c32c873f25cd12ae3b28dc31b7a1504267917508b20b1c25581e51a3d49366de82391b8a35640ae81571a3e15fc69e4dc5827605040a3814f1a7a347c6e4804100c20b1ca2d4c298f9636f41528dc3063600ac12182451b8a1cdc6e640d18f9636f41528dc306361504015800b1b4a08e411f8dcb0e62091446888fd18520d2459b83d705b6052c6ac857f1a7a00dc0684c298f9636f4152802b1b860c6c6e58731048a234447e85410016369411c8c291a3e3714068857f1ab2052c1eb40d18f9636f4152802b1b860c6c398824511ae469c0058da5047208fc32c865d1a7a0d1c0ab946d14c6034405880929b8b195c01f80371b8e1f7469e4c299b961f2c6de82a51b860c6c11f865700e20b6c59b924d068e16443ee8dc68f971f2c3f98dce942321546e547cb8d2e1b443e493f127ea) (ReplayFast.packedGroup 6 0x2a7417382e1263e1c141aa83f507f211640c38d53128a35c2229c4531c2522b648784cfa34e4752229c30b016a0d6c3fd88ed235e23ec22988eb099e35ea41bc037054a090a267c90b230a0c2c05a8233083200d40c387e907f2116422e845b0dfa1c1c125800f00aa133c1478836899f224c4568d551b16365c1d284ce91d70c2c1ad80b50ff646bc47d84531c16232e15983ce88a7114c6bd47038cb6195c8ac4453816a0c2c3fd88ed133a242c8c283ef0466106432d8657006a061c3f483f908b21174245848f0dfa1c1c3818249001e01543bb88cb1b3a456422948cb9c1622b641b82c11b5920dea2b8dac8abb150434d868f03e21574699835b13b11576185815305622b8447581e31b0d12c66fa932315a509ae1e68553019a1d1400586d10cae1b241dc830b096217ec135855d1a62175441b826118f2013c3308d18906f03341a6455d819a002c18583b9069a033436485530da217ec32b8261166e013c1588d79095637fa135c4b100160c2c1e68039016a0b0441b815304d637fc6d585d52c9646d406a426b80160f3425882c1049a20dc18586570d361a3c13581930cc2078c0f88aee84d7002c3a282c1049a20dc147830b0e7200e42a582370cb619642ae875f0e4e1e341358db70ad236b2135c153061602d402c835527964f5c47688df114209ac246807a906f0c2c39c8d311a3a17543c8964b11e626bc3db87cb90e6349a258c00b06160f3439c854b016a08dc32b869b0d1e30a4258828f058209343e5855d032619840f881e115dd1576160828f00160c2c05a855d0f261fec47988371a3234742228997101e348a41bc30b016a054c41b455d849a0b0400586d50da61a6434d8d871c2636e48cf844509b637c425c855c906f221c49185411b591f2e6928e01110e36aa258c2371852002c18583cd0e72152c05a87450466196c32c88370f9635e4700804f088a1e4c3fd82610962378a3e5c3cd00160c2c11b8c29106e02d445688cb02a61f2c2228d7b1b0e150449147cb879a08dc614800b106e0c2c45688cb02a62cdc39c854b016a1b5436984db124a15043e549258e8a08dc32d86590d321a6c4918e131be212e440789250f1a1c9c3b2847d1b7211746184925924608cc17393d727da23b41a983551ad626446dc875522e9248e1ad93fe9197002c18580b508321b543698d331a32349c1ad87930ff611142a093d711da136c6918141121612e44078d17283628cc6138d29074a3472456c2370e8a196c32c82b10532346468e804f0eca47841304837903e1984347869b032607c418580b50832195c228883713922d1c56988ad1a4a38040a987fb236a54f2456c65705624d0414c84911a3a11ac5ca48378d1e1a6c0f886571bea349c99182b115c920c63308039001602d432b883112a23ecc2c388372a7a22ac45388bb235e1fec97e8e00906f2d1c09d83c1015251545b94831816a22c48ea47fb86b650421e6c7f707991f2e11b8c2906820c1439c854b0466196c32c8d7b1bae384c222835b0f26379417284b1901e23b44c8875523c10f36a3482cd008a154c066800b0da21a6434d86c9069a17ec25887cb0baa1fec6fa8d7b088a37941e6847d1b5a11745c947fb8f2217541828739007202d443991aa8f97033436485530da217ec00586d50da6195c34c869b1c1e36146ff844509b60f346f7847d1b6e12e422e8cb9196e15542e88cb50b5638ba258c6c9019a154c36885fb0cae1a3c0c9866109622f142e88e2f02ee16ac96180ac8963198432b85d517890f361668745046e1a6434d87652872513c5448231874e11ea07ec5d51fe1002e45680fd001636341e684b11b8209346e182311b7a150422583451ba23734439892281fb002c6c683cd0962112c6e887fb1b8231643e580fd1b8620c42728bda9063002c6c684b1115a012c32b865d0d361a3c41881f3036120c63e5800b1b1a0f342589469057e28423fdc00b1b1a0f34258844b1ba2370c1188dbd1b9a0c8c2b447cb801636341e684b11b82112c4568dc3046236f461687fb1b9a0c8c51d40fd8f96002c6c683cd096211146df8dc10da61b5426d86990d3603f4160919f1b4a0dd622e8cba81fb0a3c6e182311b7a002c6c683cd096237042a0844b1ba211146df880f115a012c20c86570cba372c3968855106203f449283748f97002c6c683cd096237042258dd10f96372c42a800b1b1a0f3425886d30daa111426d8ba68f97002c6c683cd0962112c6e88dc310e61fdc6e6455d88ba319a258cdc3046236f44dd8dc3106e002c6c683cd137209345ab84e51ae61b54369869b0d1e37042ae8dcb28d2347c0f881e309621f2c581455d915a195c1188dbd1b86002c6c683cd137209345ab83231b9a1f746e3828f046e1cbc2ae857f057e35646d2875925ce23944c388cb13720a3c1188dbd0016363411b88ad0afe356415f8da525ce23744a486571b860f341268b57064637343ee8dc7149216343fe8dc8949322b432b82311b7a370c0058d8d079a26e41268b57064637343ee8dc7106e13946b986d50da6334c7d987cb89b6111c6e8455d8ee637046b9800b1b1a1a6c3478d1f03e215740f187cb161926e641b800b1b1a22b41e68dc3046236f432d8657185a3734191887316ae374412c883c906f22b41e68dc3046236f40058d8d106e37341918dc10a82)))) (q (q (ReplayFast.packedGroup 6 0xd341708d8481fb1b2406686d106ae17e416e83b9069a0c2c5ad80fd1c12174c70740fd8616033436482dd07720d5c1a686d10bf22d6c07e84190cae0f342ae8447253a20c47168e3104d6388a418c5d12275157601a830b016a195c2ae815b0ba2174ca9e8d9f1c4e38cc45593c3230a34c415382428abb195c7168e2f1b3640942ea81531c464f0c69643cd8832272418580cd0d920b741dc8357069a1b442fc8b5b01fa0f342ae8dff0ba637ea2aec77301fa03643e4830b07720acc22b8b3705a60b6c030855d1376174c70c455d88d628ea1e6c77316b6195c5af86970d1e111c94e85af0e022d845ac88550aaa38aa1abc7e501b103f606c80fd06160b741dc826d0fca37ac06686d10d9237bc1a682e18bf25192136c7f101b303f418580b501b237c41e68d7681b30b841ab830b016a0b741dc84190cae111c449824d04ae09b46bc8e011b56380c01a87fb11da23c446f91a710be036469285cb10624a746fc426d86ae0b842ae8893049a15041368db905322d02136c35705c215742a08447061602d416e865706b61fec47891af234e23ec465826d1ae236ec6da803504d6226406c426d86160d5c170855d0a820d6c05a87fb11da237c20c865b0cba1d7414c826d08b2105c25989d88abb111c18580b505ba195c6d68e131c2a37d414c855d110e382c693826b2786381a449c2e1088e0d5c18580b5112636b47098e151bea0a642ae8b37110e382c1668d2691270c2c170844706ae02d44498d871af235c41ad87930a820a640ab93d691270c2c449878d1c01224e32b830b16be00d405a87fb11e2469c06c85cb253a1c043c6c54116ad1c0670186611bf10b8618580b505c235bc6d083cd806a22b2170c357083203f4170830b016a37c46d48d910ff60a44a3942e1861600dc17088cf106e295412142e1861602d432d865d22e246bc3fd8e011b720a941aa93cb05c21c04259961704d90d5e1e68d7b01fa0f346f2841906ae1bfc18580b51c2637d46ca87fb242e20da37fc4471c290d5e1e6823905ba196c32c86570dfe0d5c705876505821d141358a890e4e381c94e87bf231d0d5e07e83cd0dfe00d418580b5083222b411c830b016a196c32c8e011b4238d441b8765119e46bc1ab878d0f221c9c39f8e388dff0c2c05a855c86af0b9c17284b306ae1bfa2aec72d1c2637d43fd96070ab9133e3ab872d099d15763ab84cf85664db21e6c54501fa0c2c05a855d0eca0f346c38d8306b61fec8d788fb119635e21e6c30b016a10644e484cf09661bfc1ad87fb079a46bc6f688fb1196378a37fc65b0cba224a267c035061602d416e84190daa1b4c27784cf13b224c4496893509b60fec1a9835b06b246148d791a71ad60b9ca9e94450df6054c1258d33057e36822aec6d501fa0b7420c86d30aba1bfc25984db07f627641a9835b06b20a340338d6a8dff10644e4865b0cba1bfc1ad88939be253f470f46ff8832272401a830b016a0b741dc80cd079a37c46f387fb11e2469ca9e916702a6357469183a5169e28cc1a343cd8832272401a830b016a0b7432d86570cba105c2358df71c3e1fec47688f1235e46148d388fb106e54f406c88cb1b2e054c2e58e1b088e34a494e8e21079a385a2aec0fd061602d432d865d1aee361c1ad87fb235e23ec37f84170aba11ac25b8d7c8dff03f46bb83fb05ba1b5436984d906160ee40668b57182a0934143828b1af20e940308d531a320ac4449455d816a0c2c6c387fb235e23ec476918506b603f46bb82dd0832195c6bc8837119635bc6c18447058236242ae826b278635fa07ec30b016a0b7420c86d50da6196c32c83ef01fa12e426d84cf1af21134228926d0a821d3c37f8d8706b61fec47691af11be23ec4dc88cb1ae2360c3b282c1151215748f094688dff03f425c830b016a1064475892d08a5133e18580b505ba0ee4066841916aa0d1c1268b3f099e0f041df953d289213ba267c30b016a0b844ec88f107965092229c54509dd03f66bd80fd006e0c2c05a82330832061c52484530ff623b447891851216090c125828f05520a4437e86ff07ee225c22c80551b56515c6fe4453949203f42298037061602d420c84cf14ab0a446d544539492114c25f8df7149203f401b830b016a10647008a55099f133c9f44a55874e1dac14782a728723492524c0fd006e0c2c05a8419106e133e26788d694771dac1d3828c937708e470f8e1d0ed6249632d865925d103f66ca8df508a612fc1f7830b05ba0ee4066865b0cb21a6c3478237124a26ec07e84511c0a384c3a783a70ed61c9c519879503e24c8c1a68ae894670afca1c40fd87de0c2c1ac82370cb6196432b86970d1e11447098d610e9e1dac1d48727051e0b0412682bf0f2a382c9968d272646383c0a980fd14aa381c52388be937737d418580b5083226ec1aa8d71006a47540f088ab142322ecad349bb9bea0fbc34c869b08fa24946d689bb08ba0c2c16e83b9019a0d345a949bb88ba08dc20c865b0cb21d2c70987950e4e1d5449788dd131e20cc9e5870507ee061c6bd4899913236c24dcc29908ba26463ae826c925f0a6422e826c924b02d418587fb11e2469c49248ada3be1fea229c4531af20c2c05a8035115a061c01a830b016a10641fc870523be0b9a229c30b016a106422988eb114e24964978d7a92471dac39348eba35e) (q (ReplayFast.packedGroup 6 0x36846aa8899135a367c3c788ab1b324f0c25a48ab91561cd43da43578476196c32c83569133050405980350476196c32c91a7129e22646cc88ab194203546d1925d0e8e1e6c39348ab8ba217546cd87f91b3d226645a91a706ce0504059823b0cb6196432b93c30e86346c39380570f36042492e860101aa366c2e595c881fb08d444c80fd1b39226615282a91bf912d668d82b11b2512ae1b28b6c88b72d4c5b2851d163908d6125828f01b2002c11d80cd0da2195c364845b09e208d425a8a3311560bb4adb918f0e9e17ec7078e151c0e0c9425544b5846a349c11a82b11be908d606c800b08b613c4125828f04e208ec06684190da21b241908235096a111c3a795b7115634cc6988d231a4a0acc2a08d2f134e2ad441b8d291a2e17ec695839906ce17545b844b5864213c411d865b0cb2226439395b7115634cc6988d35096a21cc177917516ee0d9c68b48ab8cb21974022940691331b2406686d10cae1d4412c85fb16be2d8c5ad95290cc221cc71348939c661c064398e36846b13c414782b1056a1c041908035019a111c6f18dfd046a061c55a88371abe224c6fc47018e02380a449c0b300ae459c2a591268e031b2406686d10cae37f441b85fb1bf237fc38088730baa344a41bc6d10cae1b2494e88bf0b4217e2278c23b0cb619643cd874b0e4d116e3b2845b05620ad46fe445b8eca116c69782b31a4912d632b918f16be1984695445b81b2002c02286590cba08ec030802901861d9422d8d670566357a22dc28f01b2002c385804504c2196432e823b00c200a417882ed136e0cec3b2827107721a3c0a0845b1c6a0d9c532880b0ca2241c73f445b82820a3c06c800b0e16011413086590cba08ec030802905da0cec3b2827107720acc700836714ca202c328835da99e39fa125c24b0eca360c1598d788497106406c800b04960a3c1ae8d19056235e21aec23b019a1b5436886590cba1a6c364804514660184014839b07320bdc17695b7044a35f48c7874b1b0a13c42fd832518e22fb428b8c7c84970a3c11d865b0cb2195c1708d6f063a0aa41538d831a322ad43b293c31aa635fc05981410e7a092c46b91a701aa13c41abc79b23c509c6138835d01b2002c76283b9019a1f941a8427188b612d4138835d01b2002c1dc80cd106e0d441ab4837847630a422b89250ed6362c1548db484e30c841ae82e104e210646af9167115646149f48d92896b09c41ae82e106420364005823b0f4212d414884190486235c8d391671abd12d619083b9019a35548b388ab11be12d46ce8569853a4b9a25acc2911260d446cf85691b45116e1388df4879b469c487435d84e237d413883cd1bee036400583210a6e2d5c11d87a108b637f432d8659049a0964393876b1b560a741ae87d916710f3606c800b04761e8422d82711bfa35e432d86590cba1a6c34783a11bea0c841e6824d04b2095c393876b1b560a7459c835f1abe030c014805d1a4a07c44de43cd87421e8411d865b0cb23b149c88b4f1abe13141af84511b561d3c491427184e20c9419083cc88b7196c32c875f0e8a1c9a1e6c7e51c1d09c61e680d900161e8411d865b0cb209c43b5839d0e4e095412c874f273231ec9c84271879a036400587a10476196c32c82710e4e095412c874511522cda138c3cd01b2002c11d84190cb219743af88a908b612cc1388dad1ae222b42a08035126a24cc8d3890122ce355c0618ec504ae00a402e83d702a63472138c45b0ebe1d541e680d9001609c4762878d139109c645480d9001608ec20c86590cba093412b82f105d600a402a827100ba1a3c34d81f10d322ce455f835d2682131423e8b3d08ba35dc0f18d2284e312cc4e48899126224d459c88df234e0d74138871f08b2131441b445b8ebe22a41e680d90016223c22d83a12722093425a89bb16720d7c1368d66939335842ae8e0a9377354c2ae8d82906f2cf459c845d06be357225ac8a91b5a35c46ab8541006a459c8ed942e88b70364005888f0ebe1d541e686d50cb6197434c869b08fe089420b8837049a26ec6d48dad1b5e116c25a8c669377196c32e84171376117c5f449bb9bce11745a948378d321a6c23f88a901b2002c59b8257137620dc6b1855d1c3520de59b823b0cb2197422f835d184a20dc17691c69377196c32e86990d3611fc20b8da91b5a36bc22d84b5186122a614c82b31b6920de13788dd1152272438fcd7d28ba358a1e6c0d900161e8411d83b9019a19741ab830508ae0d4444989250eaa1dac16989fd106e53041e6871e906f113406c800b083212cc1fd84c5137620dc6c58d971393117c59e49bb919e23548b88933115a23ac44c8e0491d70d747f948ad9b5a22662a084ee8e3f0ee406c800b04761e8422b889306ae03341a889250ed627f4169830505c2106432e888f2982116444c883711ae469c8b3883711aa24846b0871f1aa522666aa8d8b06be2ce21e6c6990d360f322aec14127a113c66c285d51afd0d5e06c800b0f4208ec1dc844d08ae15741fd84f111260d5c44bc31d06423652449c65b0cb24bba2aec65b0cba1a6434d9391082e0f361ce83a108fd0d5e16989fd166d09b615993be81b309b406c42e1806e00d46b7426b8cae1a5c34782e081fb0acc6c940d981b203f43f2826a85c333ecab480470b6d09ae6c080cd0d920c2c16e83b90da2) (ReplayFast.packedGroup 6 0x1b8c43284a71092209490e8a1a8a1b06cc865844e840f0bfc3d282fd040e1b7227cc4f90a1e144c28685191801144e2898bfc95632cf42528b9694ab26ec55d8a5488db44742364a558946122c5804a49877e152251dced5230655321d1c3a300ba18440b689bc93b3111ca7d49c98e6a00e42ad49bd818604ca4ddc9bb15c62aec57349bb937630cc24a8c469377123455d8c3693731fbc3fa85b68a4301ec2909420936f10640db49ad8e620abc88a42e58f260db417249a785460db44c549918d461b240b786f6931700b4a9b49358bda4e02498c40510392496375923e81f3019407c490f8dae1b34486d2f30ded22b61cd817891574b04008935e9133004494145f98bf239ea44bd4e32a29224e0e395a9247922360cb8bb29063007400a81ef2a4a07aa339c7430e8219ca3dcc4351fc91ed600a80a88ed3016c3ac835f195917e62fc902c8e7f1c9c13f92ac8e6f1acc446471f8ed21612381c04f2ae91bfe599822b0cb3020c53c45f9855e3f0229bc22b14f113be1e58a78895713745d4445389c22df21b2c6370b7e49fc91f436391d24a7a170c22b163909c629392a884db20c48a48e2e84971cdc8c387b4846b0e7cab840fd873655c206cc6990d3611ea015c24b04e20364005823b0cb6196434b8699046a1e6c255802b089a11bc3b885f8805708d420c80fd04960b84136802b0486234447e88d7234e235449980d900160d8c702871f239638141a991570966114a1b1c235083203f412582e104da00ac12188d5126609c406c800b0dfe0d4c1b183651c2635ac29b9157096613ba37fc41901fa092c170826d0056090c46888fd0772532c48645f98e4e1d1c22b44ab846a092c39f84570cb6195c41e4235883203f412582e104da00ac12188d9135e09c41dc80cd06a22cdc11a84ab0dfe1c0c3c385f88e07174c2ea88ac8dff2cdc32b87430bf2172c3c485668bf31cdc32d865727ba1ee43c7883d126112ae1dc80cd06a2033436886570d92200c3c387891c5e17e42b3883116b508d607e826d0772092c0668351166e1b2420c82e10056090c46b91a704e20364005823b0da2196432b865d046a361471c8e3328ba503c6b48b5f01860b6c02e8029008e17ecb158e26846b03f413683b9049603341a8841905c200ac12188d111fa23644d788d7234e09c406c800b095608d45ab44ab828251741e883671b0d08d620c85450e6e2cdc1dc86571c26382c6b0878f046a503c9ee8e070b0e172c2b392630e1a4f8c16a426b86c22642015c24b0dfe03f41dc80cd005612ac1a887fd0f8a366c1358b450ba23662255c24b04e2368437f826d05c203f406c800b0e0635546ca83b9089a0b4c6c9846f073615042558d968057092c136802b1b291f560a0878d86ce0f42381c14112491bfe125826d0fee09c46cf82e11b421e3c38188031b46366c399815b0ba646a406d445b986a315c28e8be484db092c44b425580b654ca125c27101b2002c34b869904960954136824d08b60c844878e1309e21dc413c87d5057e22ac6b0932d26460d9c579445b84da093412a8b6084db03f45a48255849603f413880d900161b5436986570d2e1a64347825504da0c14190890f231e35ec705874b09e2381c1308771002601144c692eb1a4e56941cc859109ae313433086fe84db03f412a8b3704b20364005833b0496196c32b883d04da360c6c488551af109b632b865b107a22645a38b4b104a224c1368e0284ab116c487824d16c6116c487824d04aa092c32d8657107a226425a88730f1a380a498ce131c7221cc71e492586ce459c8ed83d0924705049e7490f864224061928e0e915738046fa8d5f06420d9c5a7445b849a0954125827101b2002c32d86570d2e1a64278877125121f5441e86d504960364005869b08a211bc112889906421e3422d8df69133382c6fa88551c2912d625a8e32906f361471d86611c4d12d671d88551bfd0d5e1b089b884970d5c16680cd049620dc07e84b5106222b432b8b470baa155471785ab168512d6a34830509690d5e066824b106e09c41ab80cd049620dc44c8831115622b64018e229157033441b88310baa200c7174899864212d606686c904961b4441b85fb01fa2d141268b5a86af383c6938e131c0e0c940a9802d0e6a175411a89ad234e036a125c74501b2002c06686d10d921e6c278833b0f061fe48c785f50f8d03f606c800b051e03f414c829b06ae12d419d824a896b03f414882991b250d5e07e82910532364c1ab80fd053a0a6c14c827101b2002c11d80cd0da2196432e86c91af238046ff8d251bfa00d41b0804528d220dc2fd8df90e6a175411a8b71135a0bb48d3802922ce01746af435781fa0a641928dff060a03f414d829105320a3c6c9824ba73a349207ec0fd04960c846d6424b849603f406686d10cae1b241ab84b5253a22fc41b85f91b6a168c15a8d1c896b03f41ab8db71ae200d41388db91b621cd42ea8235135a469c0ab80da86af092c07e827101b2002c34b869909e21fdc3b8424b81fa362c1528daa846b1e3c2ea87b481fb0a3c13880d90016106432b824b006a08d407e8ab50eca0d5c92e84b5054a0a9c69293c31bfe262c44c88d71ad638a48d380b30282175406a48998cae4f0c20c873713161e3c46b88d9234e26bc3da85d528ba359225ac76506ae49741478ab50cae))) (q (ReplayFast.packedGroup 6 0x30166028c06a2cf2f8c2498bfca2c7335c66c882519b52a468f886b30dce2a428accf311fd20cac85b51498082499c075513b96720974893c04f03d5432e3879608a1433ff420e90a6a10306349c34f9f87d2039cac54c418cae3e7a541cc41150601e45544c4180ea01cc6204bf5a2862fd283fc9e7122e274a838c5151e4941164278409245540fe3e686270206531281dc1030e4540de31f8adea04b09341f382d4a02f06841fe8e5884e3080c138500190aa41ea7f9d2dd06a13fc613484629fdb0fa407395a09fbf064c2894d978a5257b46cb4fdd877641aa7e9d2632c4a144a57dc48f15f5365e1118d9701813f3640f8193252d3f26ac981809f8b09e468d4a49894a29225fad31909b12a6e02691ec93e31b8c4f845018a022fd2376c6ed1535188666293688957153c8fa44538956114a2a7c54f0c412a4e2228a92935b00c44d649c98baa272251fc165147d3f0e22390369f7b00cc7e24ea9809a473231ec63d1f7919e60488ea8826f1bbc09b46498c9219e27dbc37328793ebe0388fc29f57189492d4c13832e304a779c6e70d660d441a48a5b817a296a428c8511de53e7e88e8a5a951f01d4314800690db1f649098a8e848321b41204f9b8992346a779c69d109e49da54cc60111030de496846ed891e126c54c4685a36e483a303c7cd0c0e2212200c4011cb1183634286ec8b8b1f3430642f38fae0bcc2e247238b7a3e6a310c7110e463bca2a8c54f0aa218820d1c1a329551a1634288809c5f38bc8f38d7c951f1f645474f9b8c4a4992795c39d0fc5068e0d181a9254d3c963e68607278d0eb611c823b0759379e6f386f68c131a9c31286089e371aecb2f8653295d3bfead48efe9b33570490f8d989b9b1ba46e64f13a54a06841f1809d2b32567c99781811e1f03bc0884a5194a202741f595990b16278c0c04eff838e2fac32080ef1dfd1bb637692b49dff44f401481a70a253bd635e9384922b069c12b844c822f045c08894d504ae2452779c7d90aa24c1c0774503838e4b6c6e7850300513a1e3be9353010139e60dd94bc9cb709a46ea9511202d38f6716847c9c73072404281f28a0737dc28143658dd20d9271ac24d27aa476422646378c6e2112717c12b29a538b635184c92ba138a61018527263530662948c189c47488c333424b807e092a710c6bb14a1387e0d395f09c3b1ba470dc637247d386617f801304c130867bc8c212075385e02095bf01d930960fa888f1849176e2ed85e70db938161a48d69069937de36a821c9bcf1b3c10e4dd182ee17da6e7d2db025200a24efc0a113bd373632392ca9b971f343138dc9a98649c2306c1030c19021e12692a5013a021cacc81a129aa458a2e2c5c50f4d371e427847a9b8b4df41a44dc3aaf206026e0c64329e929461268a509b7f0044af94dbd8c56001a6dcc33501e136be36b86d909ad369685b831f1fd1368e32591f49b3b094c6ce4da18f76520a6cfc0e929dd367604b82d09b3757048c088208c4318840774d99917e2082072c0df01c9365e09680ee9b271f3443f4d91813a4a6a4b0c5d912c24cfa6c6c3a522e919de33a86769b17362c6c68ffb065a3bfa6c6c32906563d1a6c5cf63201a0c9c87d4d87852e39e26c0c0c9099519d68d986748cef4ddc90294fb0ced144e35d85129afb1ba48be4d739416289c2708a0e9ae3114c5bf4d6f8fb646f26b5c9fd0db60114a844d69809655d2255c4e90955114e2298b889ac70a5c80f488d911a2b2a573cae715f1357e0c0804102fd313662683eb012606026acc5d308c9329e7d78feb08524282573c9cf0932125c5734c2f939e327a57cc9cf15f230bc6534d138d9e136a18ecd131ab20c6c18e8f4c9ab34ecc8404d13a0023f7c1908f049a07523c689830f1a05344e6898ff89aaf1c3cb104d55853a0d7c8bd92e69aa7004400d80f29a7b01643ac93549a673a541878e849a5f1a4434987709a5b416c1b38f72989b15446264d29a0ee3c9418a903e9a3f0b043b2875a9a371f641d74d19a26e23ea68bc8b512051be637c86fb0fa1344ea4783091fb1340e82a830720f133162a785510c3203ba65dcfcd1976331418483231fa533167ee83171f9132ee7e6933b0652340a65cccb919763c7c1918f3a99770cb41909072997341ac7988325216d32d6200916898cf02f46334caf817a0c02656c61919573b143ef87a50c353286370907e940b28145824c7d8e7a50aa626c54f189a03ba3ecc7df01de1f6263dc6ed2a7131e699a8c791e9a0c2c82e4c7986420c2478e4c71a51631c463c830b253131e6638905906423c6a638c323064a0c347894c6b804200540794c67808203ca62cc35f2029315e2058480989b190c30d4c35a54e44fa0f0cc3503be07847434c359cb607947cf43119de60c42613c2fb2ae23096063821c9543011415f825c86230c44612832b1541309677a83131e1d30563b0878a97db008400a80ea97d3004c9c54be5864a37525acc74f25d91ee65ac87b91f552d6620e841f1f352ce6022825c96270ee40b0814719352c06385926895e701cc5664aef899250e2574c02127612a4e02795170e1e098a21bd0af1fea2ba421b843521d22a4c7db4ae9a15e3fd420e90a495cb2b9415582b11fb52b9683882a71fd92aee08192568a331aec94d4513838e07b2188cef31fba41141888f2a8a1f) (q (ReplayFast.packedGroup 6 0x1b945e254a58d522094711c6e31c4552760a7815b1c7d524e0aa8eda89931324b29548f934626eaa44cadf15a5521e2858b1ea9071bdc34f90daa8ff2b5ca3ec469157951e634a86f6a8e71b8ca9a546fabfa50baa36c22b1661519653b9463845a2b528bfcad918e62b4a67ac62b178533be8bf861e955f2abc677862b19e951865d88a6d0c4e2eba8bfc61d0d2245faa29d45316dd51765ba8bdd0f9a2f3a67eccfd1921516e5df807915a9514e5e18bbf178259845de534194ee401e9a08a788627443c803831320c151260a4860114e5275e37188250d52275aa1ec6a910f150be56f8a74a81f164ca3089aca4bb228c92e54058b0e1e2a062c38f026a580c06286189d433acca024e5f8e960d143e34e198f360cec3a58e18885339b472f84291d414ac6a078159256150960b295aaa83701140c1540f9e8a054475a5405a1e63ad42c890eaa8075014a01940ea82f018c2d7541186163d12a02d4051dbd503e7bc814320f15016790814f1e89500e0ad81411f113b3605e8ecca6cb121c03d52e9a5d2375a775ceeb1e8619847a646eb8dd63a54790815520f139ee9b28e7b20314ffeb2887d09027204ca714d2d867251e2610cd2d18414ab6956907b20d60adc74a52a3a5463f5c74a82af20f54d4e93f93531d294fee16085ab008a53929fac9bf14b94c0e3b5954f26054fae9f590b6a483011403092f3248202a29f8c2b7216d4fbe15690b6a7db59447db5179802245e28bdc36122f6217a9f5c1e31f714fa605e83392311254e36e84cb018e07d2489c91312a54d4e9a990789227244c0a28f78a74741549d18f44a7bb057c87a48ab82ea0e5c30888aaa7af051c9f74c59815628de02f8a3686d731641b553d5808a53ea9e7c29d053242d29e5c8b71efd03ae18280eaa77f1b3cb1d53659cf64d947eb52ef80b24bba9d9c29f216d4c8612f825d0e1a4c82958c15f1c91480e36792b08bbf177c90153b19b5a37d422e8de4a6474c8c6fa539d82e20104a724add852642da540ca8100ea2b729cdd04b216e0c4c7f4538ba05641541b690f69387270cb13901e93874e2c14a89c31fd14e2e73682931d4943b603389bc9d674e2c87685931d654e2e2c6858f1d6d3f8e9c590fa9f5339b475c83131d113e6620e8fe3083e3e6220ec41d086a3ea29bed37d21e94e1e9c38ffb1cda0adc7f45387a70e0aac1568eb6893b273c573849d16294e1e85a82af1d4917e69c385f89edb3e3476f832b1ed94e661958f40a72f0a14143801b28f94e2e7fd831320ad4e1e9c38297054639b29c3cffb1d6e0a548165385a1ea3fe41958f44a7035344ac2537da0aa0c4c7fc46778d6619da9b4cb4b26d22dda9b6c57b2b594da61348b98a6cb0a5474a535382923de297fc01b002602aa492d1b3124a22fa277c4ef176d4b969a9957707860efc53046eba5fe4b92339c6eb0ce54d5602082d0a6a72db45a083c114d9460e8c18bb6a68311a452f47d9846e1f6299dc8712a0e546440d845125d94cd698d817e85fb0c1417e52f18c564bc298dc339275908969298224a60f1d9c3f14c5998b23dcc1aa8f7098b30d6462c52ff82c2054c7a252fd8ebe1d143c551f9911e1e848fc961ca4ff49fc75a814f1ca93cae3d0876b1e554bce022947e81b7075423e40d781ae000c06d52ef805a01f252ec0c314b94ba60158d44a5cf3d1487a85d521d54b96724815b00094b763c78a98a5a3237c94b413180ca04c2965ce151c0e19846bd52c3a35e56ba95ac85f06c246fa956d2ad1d6e0ac485a52ad856a0acc752491382ba244a696cd2d06b60d647c752a9863e43ea951d2a31cda0ad47fd52a385520a9c75b4e7bac8e0a9c1488e7aa533058c87a529786c2500a47ec8d111fa052c1e8528b8eae1d7481652838b0e15aa915c591245529761cd8a5ca4ff05840a38f88988b1d7462294208f4708ec8a187a2a4ef078cad35269828e0f42933c22f21dd498e01893e111ae228c02c925d82be501292dc38b0f42495a084c0570292042292bc33525fd266e1678765070a50e2137c999133645c44a4826f0002156a163c2c715691f663a787d8a3b301748ec524780c20b1c90b523d868a05cc07845a18b4246ca915c0330e5e434490ed3532819485e020817328b528d62e78a34a4270d543ac8779130e56c23c6c1470f194816b0894f2a3eb1d2c1a0900e81a702cc06951ed8072056c2e892e501b5034e0a180d2a3c70a5c8efd137119e08ba8edc0392bca156a8cdc039064a17544e4919b01b547660b680a881a716342e8872f01a547563a492929687298455f8075168511e623c94de8d1b1a9c34651b5a36a2b4a52cc66114b14736397940ca3970104a8245118a2252b45d58505171914465ce8bb90a222e3a8cfc22d15b132360818bb09813467c5b5cb6b09f614245d54b6b96d613fc5bc4b0d81062b52556ca57161a01dc57141059812323407f81051559302653e8c0902062fca8e3cb492bfa2d2a8decbc92bfa2f1a8dacad515b257f456b51ab979615545e151a98f3647e416b8302948329045ce85171771469653d80cf1795467e5b68b9d0a2a2ee28c3ca6d02022ec28c1cbb5104a2eca8bec4ff164945a6372887a9397272c5938a5f045a2af24e5c9cb14da08a45294d07a3f2469266cc72b2c1d21e6424886510f1303e66c80831801301e6838083181d) (ReplayFast.packedGroup 6 0x2e5c5d391f717b9006600c903701dd00666068a150e2203bc31f8cc50f9230345158019004e009400f8a2314262854517882916b749c45abc93915451c46077863f198a172c38887eb03712d56284925096a7215484e4b5196a215142a390b696a341f42a19072969f16347604b3798e20d361a6821a963b107421b4ac199ae334c2aa8cd4869f0d3c9c9821a94c717048e285f294a329445f88c890a16321a528ca510a0e5102528cc030a12300243fcc730a8657f243cc8252241130e7f5843d21850b8628b84c323a5086e5ab8b650436141428584ff16a62c744df8b548437086c5ab8b6316c22d7c35486e30ca60b845b295fd08f2129c2528b5115822cdc35d8a5085c3086c5b08b5f16c62d5c9e48ac1094e57f45b2421b96ae2d945b1821b16aa13fc2708b6116c631cc5af421b843621e458e8b6316c22d7c1709633169d0b8635486e308f22d441a985091b8e5494afe421b94c62d5c170887f169e2d74531915f16ae2d8c5b28b6116be086c5ad92cf1901086e42488252972086c73c8b5490ff2d945ae8b6310ca457c53187cd020621fc4248b609127224c10c922096bf2d7c56f865314c64d7458e949716ae457c35685870dce071ca148b630d664b3c5b28b5b16121b940d5847916a1525ea4b8ac0a6bb2d5c2348b62a6330c8c186905720ba21548254f9199764d727bfcf7f1f1621547c85009a0122cea906c23b263140265a084dd167d3e067c08141029e3cda7c0cf8102b63b727d7cfaf20124834737555985463bc2aa7c7751ca13dbe24b849b16913b665b68bb90a3e2c9a731ce631db20cb47b74e6386520c9c77341e183c2398c18b9644aa8f20944178b86aa73030c3d28ea30db936966d2906a91134b5c4448cba9f2b008432181131f91036e00a8027031a036a787c11f1e1d38f632e81cf1c7910767d3841d0862106c7ca5363a6ee4d8c1a8473fabda1cfa86bc49f21ad54de28d903ea19b5924afe4eaba04643341518eaa9a0f341c18140af9fc202bc21d5535917e17cc1a292aaaa67209490c4bf5a286479c01484d7081a2fd2045c08b2c5d54be22b818d089d226e44d934eaa171a44a8548399092209441c9250a2cf1c341289166857309a41e082b8aa53008c00b823704763ec407687c50691547e5bc82691735045e08f80ef022d4e764249314a60b1ae4a6451c797122e1cafe8b8aa157471c5a646678d56199a143c287050a1c5c00e841298bb212443288252156286a0e0c1c10a3a3174767507f838241fc767493b8fe23cac49d941c879b547c1e683f6a6070c9483c434386a20d3412c83428f6b00743da4e5b8782396a979c1a703d64ad6022804308ad15662ac866485e7478417992b481e30c1407851e9847a47a26e2cdc506a137dea228df72a21388e40f8e22a56b09443934ff3a3663fca6e3c5251b8d48f61f192d69b8f080c60f918d07f64c121ffc3ff1b8d459e3e193bc832f12840cb4be197c2459a70dc6e91c3548ce14d92b4893b0a3c24e51b983a646e257ec49524651246251849095eb2bd457e49a39086268a33bc6e70ced1076217841ca4570ad4915486f8bd248f2179c86f05e547ee1ce9302a3ab0b0c9ce50ed873643b28e5c2bf25e52a160b291ca90db17bc8ea43ad875a21b2528cf1314a115460aa8a8484fb154413e4d3d854634f26e5c49b23f528e618c8a389b3356546cc4da38206372a6b5c28f1ad5153e2a78da293170a8c4c54769853a1da239bc6e70e6d4a9e09680ef254d4b8e43792e29fe3124c7f8552785be2dd2a92c48f16a554663d78bae97e713fc5f951ad8f9a46b49e35091974e26fc5984fa59f4a4244330909c9b9f071c72c89e11b9d0ae624991f30eea01dc4e688e70571545e5bf822d158954561168ace95632ac4245848f1691541e1df8b4aa99b53345a18077159953f668a802b1a4149de017927692ab1a9c4aa46638dca198aa66c1d900e62d0a911c86510d62ea2331c5550d4e20bc9118662a95b1b9423c540784562cca9b5cb77207e2f42521c1f9173921f643e8a4291871b8ca5641978d621b8c0cb4247a99a501c06d4197832e091c4618c128a032a7c11585009c37386c3f286368fc31f849b554f5877623a2a79c22d15ad53c62348b2ea8e72b54a11c2291661507e1e5848b0a914b2634f9124994757dc53249dd84562cba4bbc90921ba2efa088c3db02223f2243cc22b14c5162632a86e313ae2094a52947310f207744ea89dd12f625dc2c444879946121c65f50718dde4b2264fc0e50bed268e57e8c9e892307644d1849119852f8e623808317c538fe4359070990b38fcaf18c849c7f05740a581571c7d2fce28b851517e54f9e061839b27cd3d3e0a981611e9d3a4e749815702ba392a749cf2302a23a5a663ce9302ae057472344c390d6130a521ca43283e331a521ca4328453a4e74981511e3d30d696f8c34a847508c5fe54ef93b64cfa919c84b246551b6a368a76a9c71aec95c547fa8fe2b52a6bc50b0a0a2c8aa69c229163d35f66be8b349c4307644e54d7d845629ea2e1cd7d1791021e0438e2081c3170c0708dcca5031ebc90c4c0d8c8e30343f28cc4a10b2b7c5d949558dc2255274cc6ef109a4a0457648db91b63a640ac8e449cc3421479181551d2d11e6432884908f2398271ec3fd1c79531656f86531395530e3728a8ca95b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54a410d520fa68e086a179c2f304352c6658c821a9b3f367c10d4dc59b8a086a89dc30522753fce7f9821a9b8f0c146e3520d860a4a328a4c30522910446088821a81c3038410d51fb860a47ea8fec3052641319e1828c66a2f30c148bc4ecd860a3b328f7c30528cd479e182947491570c1445551e1860a4e5a512c30514493b8e1828ee2a3bb0c1493e51d7860a4cea3d1c3050f45316e1828c5a9f3f3e7c10d4685860a1a12812d02504353fb67f6821a922b245410d4b07960e086a7e4cfc904353bce779821aa3a3554410d4e299c52086a6cccd990435045e08b821a97cf0c145f34dcd9b9a086a702ce050435021e043821a924f0c1449349e3860a278a59cc305167131ae1828c6a9b37366c10d4d53860a354a655c305195532b61828cac88db0c1423651cf860a483a5acc30516b146261829188840f0c141034c27860a309a550c305154128fe1828a3e97db0c145f64221860a08828e2c3052c6108d6182823481fb0c1407e4c0b860a302a4ffc30513fd470618292ea93e70c144f95073a0e6086a8dbd3bd043531a61828c68a32b570410d40f5860a03d2807c305201d463e182961aa2d30c148db515f860a522a5f7c30517dd451e8f7821aa1470c14aec5047860a4bb2362c3050d89410e18295708f4b0c143d248219042086a81ec305266121a6434821aa073550410d5035aa96086a488c30512211afe18286be84fb09f410d4ef79dee086a800c30528d13b1618294769d47509c10d4e8d860a4eb271ac3052721365618293e2951b0c149db49b5860a3b124c6d3c10435260e18292c092bb0c149a54959860a4e22448c305266521861829260905b0c149224823860a26d23e3c30523b91f1618288908f870c148c747bf860a26323dec305228d1eae1828ea28c1b1efc10d4345868a086a1a0c3410435093e127821a84af095c10d4265860a099219cc33904350cfe19f821a867b0cf410d40e981d2086a19dc33b04350cce199821a866f0cdc10d4335866a086a177c2ef04350bb6176821a849b093410d425f860a097a130c30504c10976182825c87db0c141f642fb860a0bea2ebc7bd04350fa61f4821a87cf0f9c10d43dd87ba086a2bcc7c504350f6e1ed821a8aef0c143e340f3860a03ca180c30506010bfe18282fe86a30d4410d434b8696086a128c251043515663e1821a84b3096410d4347868e086a1f2c3e504350f661ec821a85d70bac10d40dd81ba086a071c0e304350bc6178821a83fb38d410d41fb95e218320cac5bd0d56195437284e110ca1bbc5768a8d1d32279441688230aee15e43bf8a3110c245a40fd81fd0f56260c0ca855881cf039c10d43438686086a0edc6250aaa1b8432a89550bae25644ae8e8d1382076ca514d8f808201249f58eb89577428c1d746818dc620bc28588650d011a26313903f0d122aea045c1c71c3e07bc04581a1254e31866308028860f002c6c78309060e36526c7cdd7061e363a7acc171239d0d8eafe8b97176a0f1427583629d0b0fec2274e439d0a0c841848e429d0b391418a8e849ddf42dc42a90fa9dd70c5c81e4ee99dd63ba419083231eb23dac3308eee9dd33e941968ee896a72d4c81a831724f240048355035a08e40e442a90429d573aac14f82b720694516999874f28ce07aa8a1c4770bfa11144835141a2e24b0a7d0c24d08993bae7d08eeb064a3ee48778661220144fe87a8ff9063e41e2170c1f905c1224e3d08726803300644494f9580323e5289ec01924191cfe00c873e97eb00645fa434380320d0a092c01902490bce00c82f29633006458c50c380324e0a6e7c0191b9d091e00c8246986b006461a4111803204423d1c0190f45427600c95fe844b00641124851803221421d6c01907593f2600c8fc8834700640d14e2f803238ba281c0190a05426e00c963c810f006404340e5803203926d0c0191b4109c600c8270a0e700648f040938032024a221c0190885030600c80c09fb700649294679803219e27e8c01923f93ec600c92f49f33006491b45638032158a63bc01918ed3e5e00c91d08acb00642b24ef7803253520eac01903a939e600c91e69ba300649104d63803244fa669c0192279331600c91949077006441d4c75803231d2661c019238132ee00c9142993f00648a04c8980324512393c0190e4d00a600c80289903494498b8afc98e3079485b4c11977e57f45e04c0d8dc654ca601c4952bf9300618494ec96a7426c5a9907297e72fcc806830f20cd2fce19483171fa12fc65f882ad1ac52fc67e082a11fd1282e505938496cb43cc1968f5a9417282c194832d1df92d8e0e281f296c305c46e84b5f96be3fec954907a96bf2d7c18d832921352d7e80683231fb52d761848e6695cf006464f4a2f87320a22242c485093e330a3d6c34f0f5a086c91e82fe89db13b42738bb694570ca41968ef690b32ccc3d78b2a89872fcc42c8c10885f10dc2618433085e40124e7c9cf15ce311a4fccdd9245235d210bd35913f2085c8924a23867e463a50ac33f057a51d2505d00b064e3d72474d0431e320c8482b44dd89ba126c47494a0940708ec11e84f709a613fc5054725940608f411b87251fc1107620e8f98942713a4a614829847608dc7d8933704350d261a48cbb04351c46426953681df1b349ad4027803208ec9844025a756475c7cb8260803f) (ReplayFast.packedGroup 6 0x48cc84546eb8672095ca3c86eb0e7f1a4c37b46eb8d46453c35c86bb253a02ac2b18e93299626ec2488a568903102c18282ef0c7e0e243ef80c304ca0be4405879f07360e7c095823b10a21bac12b802703aa0ff424046eba302560431d8d570e7d102e3ef863f0256047c1cf839b025a0e243cf826501860be440583050aca186436583391c3a0bbc11d9039049a093c3c182cd124a009c39386eb081611da375c87d0ac655ec4d145639e663a9c2b190be8acb0ce4348869f0d3a1a5c2bd8c15059a11fc43e94cb1d2629b22b1cfe721790c1631f83890fbe030c13282f9101604b41cd839f023e0c14800863d24ea1a7c34e847f10fa158cabf92f88ac7030c17c8e1d124a473ca658e9309ca2aa486f42f9a3820cea132c63f0fbe0e243cf811f0256030c17582f90ac615942bb812b023e158c17c82eb0c7e1f7c1c4879f073e08ec405900104ca1b2c3679165226a18643938c75080632e4a8589a284cb0bac3ef83890c7e202c80080c30256047c2b18565073e1e8c36b8daf1f861bac0138cb504c91bae027805326f23ba431d8a75178a1bac0678e2f0c56343c2758cec9c5f3d741918f268f471f7c31f890c8f3f1d2c3cf426584ca24443cf4565847621143748e1d0b7e1a5c2c0874b0bea1e8c0298e2e8ac708ec02592f91cf21ba42b28563117e3e62316c5cf0b1e18b21fad1af153a0fcc1fa800d0e0a0b9a828c793016e5672823c0b900ce00a27f6c0591116217a710ce7909b52c4e3af8b1300092f962418b968dbb345436e4acd9c661b72449cd4317ca37fa3afcb13293917163af889289f72b2427d84e115b22d5463989e915a625a456f863f0c9a194c5688acd0b8a294a591c8250d5212947108b232a7627145788aed1669388659a86e30d5221244eb95fd08f227c4275850916422c944348b1e84370fec10d4c13894e1ac45999047163e38846098b2f20a22c843598feca0a311e437295951655304e42484a70dc6143cafe8c1313e213aca6b8b2110d22c92823c4a703b22ccc28495fd298a2cba7f6c65315be4b3437b86cd0d9e020c5958b33165e2cd4a5c95fd164a13dc60d94d69fab194c35d93c90106393c37b8b1b16562cd45978b330d9a1b3c25289d7297257f42748b2509ee535c60d8b20994f126c24c8ad4939f26d40bf449d883212744e740d582b203523dcc7b9194d0a1e23582869f3f161c055462f8b1a00e439785d10c5d2aa653a8aa90aaa2aaa7cdc2a51d353bae2d990951e52423c7f38e9a81af056c2e8822f11ae469c06b4e5d8b1a1cbc8f64e4593fa54440e98e2c9263053c0a18e44829305244984c9b99360584a494a518ab241cc65d881c8987130c52844419cd639742208eb097df2b945f782af1fa932460ab93de97df0ad45724ae78ab23e6c839483f8ca24b620efc6ab0dc218242aa872303be20fc3324a63958a08b453349319626326c09e8f26880b101449890890612417a498c3231dd510168729051061a41d2200c7a105fd074639a9200839b1004925852c81bf101406f8f9e81cb2e3c5dc8acb176a44845ce40df8c96037c1f587c301ca073499c8c2d277d073606f840507d61f0c32588712b1d039606f83eb0f861014325823703a2073457380e510e347d40bd40df8c96101443880df02fd21c63258237080a218c7ed817f0f3a087461687c3277d1e76325817f01be1e72431c04b008a05f23cfc74510151e769dc8c4c8d4b0b340c044058dd21012324c7a10fc510166cc84050c92005435281ff0cba047408d864b0f8609842fb8a630e161d140b387e310151a963a582610af1192608781150c9608dc01480e500a617dc3ff864b046e0454072810f283600a2202c10f022a192c11b84050c9200a40298ae68c9310141f5864b0d4a202c3a28649059a00541328fec8c93045408783eb080a1a94325880b0e8a1e0c1268253046e00a40ff811b0cba491433d86490f3a1a4c966464984a61b5c324479da94e24c439346a5880a0fac08e811b0c961a943ce824d136a2cdc51f87e30f0654b23cec64b0d4a10146cc811d0236192c8b485f7208e1c2c3f146a5821e04543cf879d24f913969308b9d09ca2eda202c57907d6192c202932b28362442202c7f7021e045411b8253005207fc966868f0f7615e41f584050bde28fc2f0933d10c621c4352840123ad1a9634a81ff043e13dc352811b021e15e45f387a9023a192c0c981a50fca2fbc4df8c9119fb2ecc5da8bb7181a2ee2648ccfd09d62f445eb8bc116ee2f7c56b928f17312fbe5f78c9119fb514c75990b30a8e41e2648cbb3176e4a44412916319fa324416f905a90e30684952440587d6192c96c92cd046e043c08a8253005219ec1f5864b080a0afc0c1467b88963f0c72c4405821e045401481ff0d1e1eec9468cc51cb2100433d840510e21772946c6930d22192c95586d70fca1dc44988da0a4fb4d4411b802901ca014c2fa4bef97de49845db8bb30e122ee2930c4eb09be2ea25f7cbdb17de2ed2903c72f0b1a1d5c90352538e5e164469e5145853e406255dc52918690c161828aba9eb30c147ac4fa1860a4512657c305195d086e7d0821a804b0c1401250cb860a432a4bcc30512f149161829538a47b4d8c10d4f959f2a086a89ed13d04352226182888897eb2fd410d5167a2ce086a91bd535043548a69a6821aa443)) (q (ReplayFast.packedGroup 6 0x13345c38bdb17ba2f1c4ee8bbe8cb30fa408c80af05f2031c061863f0476483c1a8865903061bdc36587e5226a1864839869d0c5a334c102840d108229423c7c4a509462b5239fc411177913ee5a48abf094e13ea32cc2f90d7618b2205c0c70232030c31f86b90c7a2b7ca5b86cb25761fac3f28ab9253a1eb208cc0c70232102c17c85c3a59a153635d89ca8817039c4da957e823318fc06380af05f2030c90a8fbf0232038c02487a5195a3a0c3164119818e02bc17c80c3242a04647df8027081618b2266cbd729e22f52200d1c717090dfe114824b8a9a2cd207fc78f0b9e092a063c0af0cb218fc3d2861d0fe61964057837f16ee1e948978bc105f22ccc31f861d0c363a342838401018e38d434b817f14f24bdc07f84cd0b850dfe16e80af05f2196431f87a50c3a186c34e8e8d0e7e141c71a87c90d3e2194275888313ca27a451888f9267e1fcca01891907760dfc83a826728292466a698b7114ca4f24561465985f2196439fcb3517ba11a45ef46598cb2249448c80af05f21e8c39f857b0c7e08ec5ed8b31178e2efc07f8a7713023f24a9f8f9519de2f540fa8205170e2776274866293030be4a394659924a246417c87a30e7e15ec31f898116662f245e080ff0cb1260617c8981139611a460986ea930302bc17c85070e7e1a7c348863f15be18dca7849319262394a07fc3c301fd249639f86912af9246605782f916ea2ddc2348b1e8a0f141ca438b78906b541c5bb40ff81fe18ac7be47c18fe618723d1c7f30c7e33ba39fc63f0c361b2c39f86f68ebf093c1a8473f8d760be44e5862d8dd618b459a808317b91bae5868abc8c5b08a42a6cc131661141e2838509166913ee8558b4685f31904057863f0a9a13ec35d81c7259e379c37b8adf25b61b2c367921109ee18b43758c2522ae4aec17c8fd30e7e18dc53d8bab17962f0c8d5911e8e7f29d45d28bc5177a138431592e68dd713dc09481c70d7608ec4df84c50dd62dcc5ec8b95178a2d54a6389e7170a26241028027034e387c4f08b4723e62ef2375d349038e18dc5cd848f2686292c0c98dcf235518de90487088c5b18fc35d86f70d9e484427b81c71bce04a407b8adf0c8202bc16e8b7517ba29dc5ea83c30c5a26fc5cb8aed2cb227a45c388f9040a0df401382691c3e2d22316c63f15be2f545e3864114ee1aec37b86cb038e02bc5d38c2509c24aec5df8fd325e113ee32094650a9a1904057863f09f629945298a7b094e1424a3744fb8a9a02bc31684fb045a2b0a27dc0af16d618fc8cf8637094e13ea31bd5fd045a5222316c54d015e18fc4df8c7f15be18b48cf85090c6b08b48da462d96e62de45b485052bf915965bc8ac316e22d9c35894ac8a9b190453c94f30c7e2f6c3208a79015e2ddc2a686bb259e2b7c37b8bc917ae1b2c36792110aca26fc5cc848f0bfa4aec77a87f31cb62d2a2fecadf17922f047e98ce50c5643122b2cbdf1752561429694a10c7a27945e0877f21ba241a2a6c22d15ae1aec0e38de684271ab442488650dde1b9432a8aa312de2bc44c0897b04264942280ca6d175e2eb45a084d580ee36f224eca6f14c229dc53d8a790d5a1dd44328a28890346f45e5441198222f0a18ec149000e24c43af8e52815f18fc3ef80af19dd04ae09590968293052464d4305893a2be206bc305063a035c734431d863e0c8c73643059d3a39cc18d8eb884cb18b426a8fbc82570ca47ec40d786523a52057c7df2afe035c057811f07120994096839f0256272c07880c3060a47043cd863f040a009c0d38adf0aee1d1c3a4831d2306104453b854d14f110467d189dc81af047c1c48265015e0c143cd87df025a035c3e087470e9203c418e8ed50a010c1696b888901e2013490d40d7aafe03c42bb92d6815f0bbc1c4839b0fbe18fc11d80af01ae0c142c08783226a1dc4365873e81af0bac0968411015e09941c4839b073e047c3ef80d72afe272c6ce82d30fee371206bc4812afe1c3c43e828f018618fc4878adf10822074207801501da45cc06b85018a023402240c63f0d261a749134411815e0bbc1c487df0c7e08ec2088305109e120206bcf552116401488380d722151206095839f073608ec31f87df07120bbc0578411060a17f4132848126aa15922fec0c30476009c0ea8c568acb1fdc1a84481815e0e24132839b05a510462c0815a860b41cc39387871015056e3c19288815f09941c4812d07360e7c08f87df047602bc0ad863f0ab221442fe948308fd056e061835105f2272a057c2650712047c3ef863f015e056c405835115be55fcb16915a85f318fc35d92cd0dee4f1488986cb2ac9056e1758265071204b41cd839f023e20d43fb887d0c7e27f40ad8ab11681056e799906d217e056c53040af85d604b443e826507120e6c1cf811f025603dc3ef863f015e202c6b58b4916762cf459f8919163502be061863f0fee0d4405782f90d7218d49b642f986a2355c3c584110b020be431b80ec815f1fdc1a8863f0e1e1e143a08743082248b405782f9004e0c14205c6bb16c50c166178feb20423a9c86090bf217a2a0451a42f986a201240208b1d1ae2270c59d4265871204b41cd839f023e04ac06187df0c7e1e7c13282f910160c1419c8e1d0aca186436586d10816120443e86eb2aea4604ac0804f23e218ec4208563156234047619033221a) (q (ReplayFast.packedGroup 6 0x4b3c09d86e912f21ffc40280eb240602b427d918b270d25e6489940312f201042bc92370be60d249e1856d10160e848b389ba915f2e945d58ba71592129cafe40eb8db21ffc1f392030be60134075470193ba28d44578701000d28d62708b9f17462a3c56449dd97a22f04314800700ea2b5a4ddc13b015a19cc93f8e94923334cc73441498af2367c48c814892f304eca01914926a5254e6468b6c9263002c492c92506120c5c6ee49259bae0c34707491981d21d7a457cacb00ea2eb244ccbd10c522f02410c5410fc612a656584a917691f8e2a08b408ce704eca6646598e2e1c2c1f08fc48c674cdc30bc7ff069d162642488650dde1abc2c445c38276170a2b0cbad17622ee42b08b6c8b8351fc234824a8ac321944248d928aa701bc0144539a32a22fc41044c7a43e191c56f84c7169a2b645e1807917ba1dd42538ead17b22f7c5ee8b4d17862b64253882500f2588c75844c795b22f7c90f80ad0aa6366224ec64706fe037c26384a3093a519206fc56101bd12761168adf243e29d424e83c58a72143a06fc6e90c82393c8a980df09d60f145a4850f168d0f1627583c50b82143c5de80790eea3a542fbc8051d6d1706a2d8e950fe60f8ca2e8eba8ac3154c06f921f0159037e06f88208aa7191c275855316922d342878adf168d154e27583c509461ba4323906b1bea20143ff90b5216e154c3e185f701de2d8488e91888aa73fa45f8832b25f63cc2263c22d14c1110621d91f11081052630b8647104215e418281490bee06bc22084c70e9a22bc7d3444188763f840d9818d26dd06bea8b8a668293185c18281af0aa611042b081b3108210ec5c38b89170a05245c544418c2e208422085c11686294c03c8a6e8b83185c41094cd0883185c41080ad0c8e0c142bc8ea51d5e2b7c0d988410882570c75841af8c2e208490f80ad060a191c2e581af21663fa48588ea50e7a18cc5a1858f15e506be90f85790c8e1ba42f986d912d603bc0748617104219cc2e083dd066a06bc0d98658835f02b48f88ed5035e22640c692c509b60a2480484531f5e29b4380cbad0c522ec22e0c5790c8e1ba42f985c112d6185c410834910161c0479581b313fa3b5480492c505d61f8a339c5790c8e1ba42f986d10c2e208438081af03660624359867318291c068f8865990821c047ce8a628c2f1ba432391810f6a15e40708d9b0bee17cc077896b2316012c6b495310da2170440582631daa1c2c3f186590d72185a32cc1b3060a1c0432c84531c52272a3dad18112f225642fb4701860a21040568d011d622a0c55646eda7361bb47e58329209d1bb618783171fdd196605690b11d4a42ec52c8fac8c5b148c60f46178b6616bc91a869d146d0cde4dd8a55291e0cda2c5cdb71b7621cc6d645638da61b4456687011c1515365e2862b19d9102e67b862b19e1099681b884103920194057863f1a0229b413286910d2a1aec93a92db03660c0c4df840b27d21532132c06514da40dc6808841039202bc31f85ff259a1bdc36586cf04ca1ffc3f98cef0c32030c34f821f1b72158c61382ff0a4a1c3420581ef1dc6282c0ac8f6b1e9a0ca47824563a59a17fc31f80af00ca072481b88411a0229b413286f70d961fcc677812925760ccc1f38563036650ec94d45639082153621d8b7e84cb124405e931d269e03b4889804d176609940b1815d1da112462488f2d02c63d82248c15902ae4262205c9a321a6056479f433789222c5217ccf811e3e3ddc0a1906e839318fc05789cb0d761bdc36581c915be01945d98bb9176e2ed476c863683931a7c0e48fbb0c3507ce02e802682932124525412fa2621ed43104119829200145898930818f2ebc5d68a6d28322d02032c617296e031c20581f30c7e030c17c80af0b161facb0f86d90dae1b4419b812f00d249d417f94dd100a37143a2958500ca2974a9081190ac644f42a687608ac753747f985071aae093432c8a3d0a6618b42b186ed14ed19667e188130cb1185e2c580c7015e18fc17c80c3081607cc36587eb2aa9162e06380af05f2030c20581f32a42141c2c593410dce4c3ca36822b166a2ccc5958b2f16522d5c928458b818e030c17c80af081607cca90930f066e18fc097806924ea561417f94dd0232141c11d89191b8a202c7f987db0c2e162c12882f31976196c4a9946d200e18b673083c31e9e2dbc8548b708b17141c33b92e51dd624942c5862d13031dd4a0c8bc6923318fc06380c305f202bc20581f32a424c3c097806924ea0bfc52e83e706662b7c48c892596962c6c2348b489233141c7d7858b0c5a18ac1158b2a8c5b2efc5de84a50821162e53b84a509390cde05780c7018618fc17c840b03e604bc034927505fe2974a9085070f520cdc19d85590fee4c3c16a8e770b162d345a58b45169228ec372881f2431162e16a8e77169a2d2c5a38c0d1691102e08c80c7018602bc31f86e90b7e37345f3923e83e7046405782f9018e030c31f823b081607cc81b892507d218b42c58919270118b617c862c84cb3e948498e9f04ca4262492c1f3100a02bc06380c32086102c81b811905f208ec48c465988fa4c9a0f9c63f15be02bc17c80c7018618fc32c87a5136a2f9c656880b0d221a7c0b581f30c591966205811905f2031c061823b07d2196419d898d111e246631f81830c5a334c2c582051faa) (ReplayFast.packedGroup 6 0x2b1443286e509d2329c41394c7142611e4a6f89d7297613fc2848ac70cfe27545698abd15922b0c8c689631c9e58cc07b8a5325aa2b42075c0eb037f2b7c0cac6b30dce02fc32987fd0c9a202433a83491de6296c96b4127845a52d208ec50504e22e62075c0e501d606540f386e103fa2b5c0df8b4b0452092c0e9821b024e2f6c114824b094e1aa4072886b145208b43ba8a790822194c35c811c84372d2c277960110690476a5089ed128627a447c89e5094e15241168de714f203dc08e811b17a22ddc3e68c7b097a0e020dfcbdb15ae129c354884904362ea491194a11452279c4f687731312250c42e8229103e092c0df84df215e152429483bb16ed086e25388492a92086c6e382291825086e10d8fcd23a107f607281e70dc206540758865078a13ec22a8ad50d560d9445784eb07f655241f3824d03fa47444b789c1103e2bc44ed887511061ea4a2e806506910d9607280eb032a079c1e284fb08aa2b5443286e108ce2e9c1b2933f183a21ec1f3824d103e1ea4a9784570c060d421b2cad510ca2754578822911062cc41b2946488cf1aacaa484671b8e508a233c21b23a2064c711445581be303463981930f5e086c45743c581d60f1456a84a523690f1643281e7032a03ac25195fd28ca08a48488b3109c20d94b008883127e2dd21b2d6010c8251720f3c19501d603945ea8bd715a621249288865094e1ac44f289e713da28a4518898912861dcc99f885d103e06fc27d8775177a193435c82290496074c5698bd5045a26fc6f38a75115e046c5248b72837f0f9c12682db08ae4ad4286419581d603940ca8bd517ae2b4c5ca884918fe494443286b1037e32044f289e71452099c5188989118a245c3b9933f10ba119c40f83ef08a2064c0f38071054640945a3419581d6065456b8b99037e2f6c63f86a919a2195407286ef045a08a453c824b0c822f441b2923b16ee221430389e70822245c4be86b915fa15c4523936886cb2b5c114824b045a29e43208bd10ca62e640df8bdb18fe1aa4668865501ca02fc5d49223294241c463689e513ce15c42b9877318f6245c2088afd08ce1ae45238267097616bc5a5929d17e1065607580e510ca0d9456a8a1d14422e5c94f89e5146208a4598933f078a2e9c0ca94650c822f3a1e2c0eb06ca2e5c56a822916624a7c4f6891b0d56195474c857115aa123442681bf01ca519432083e924762f3c5ba868d13a610444ef8b4886cb31fcafe40eb8a0a03ac5638b99172e0f145ca40eb89fe142c13880eb165e26fc5d242719666049e4df8ba881d713fc285909109fe03ac1e28ac881d7037c0c9850b07f603ac275850f157a411494a40eb90d226fc28340e5817e03945e28bc9178e230c42486a908f22e0c0758acf094e143c24089f109d614242828ba116e221a45c940eb97922f1c35d80df032611a44838b2b1726071c282863681cb58dc35986e7017e2f245e38adf0ca629c4a8a846916562eec35681c728522c240d58b8309364c9427b84ff11a62e82070c86509d225ca06fc709294a14d49ce40bf81c2037c05f8a6c81c3038404180ea81c3037c323908501be2edc07580e101be03940938b27259a1a54892814989ee4332093c0e101d61ba406f80e522a6197c29c84e50b122eb2075c0df176903a60418b3481c32ee406fc0e501d2037c5ee80e10106092a070c0e901ca076406f84c707d62f7425380e117be13ac516879d02363f745bc40df81d2038407281d90dd2037c50f8bdb10ca12741f580eb0416454caca86410f3a2efc5ea8bcf01ee046c35385730caa2dd474c850907762e5c8d69527212103ae1bf80e481bf03941bf80e50d6203a407086e922a6565432080df17822f5c5e885730caa03ac5bb923b2c022ea48388b9881d719045e888490d62129c3778509077622144f389ed12fa250c0df8549173226fc27240df81d2565407284a701c2076427580df0a1e0fac50c879d02362dcc28494f516a903a607080e5017e191c53b8a7914f613ac287942e81c302fc6cc80e101ca07643238a7714f227bc53d85c1094e12741f381491fb651bc4f784f709fe14242828a6b14ca29a41388407245103960728d99259e03a2072d2cf01ca03a456b8ad909d61bacaca92cd01d61a5427b84ff224a2b22074c0bf14a503969678aca817f4b3c05f8acb017e4b3434a864715be170c0748bb3024e03942728bb51772449429284f718062e3a072c0bf259a1a44347921f0c8e2b7c2e186e90af203942df922f229a55fc70d927512d60d9409487f3117e1c4c58c8f91236e132c96f40e5824e191c56f85c3259e02fc966869501d2487c349813b176a460c22a94bd0e0203948dc80ac88ab254c2b04127817e2eda074c0bf243e191c5d68adf17662edc5da8589177102fe96686950c8e2b7c2e192cf01d202fca79822d15b22b2427f80eba2fe2b52074d1250a4a13dca318c7f0c6902fe07592cd0d2a487c3238adf0b864b3c37492611ae6114c2bc8979043e4b7c36c92030c062c642f980e90252049c02e806722a222fcae68b6b08aa409445783ef0ce6226405f49798c8e2b7c96784f729e622be27088ae81d74b3434a921f0c8e2b7c2e192cf0dd24ee4a4c821d0db203ac93084530af2373407485f30c0648dc957845681d7170c9668695043a080436c8647296213dca4c921f15be)))) (q (q (ReplayFast.packedGroup 6 0x8ec2e2423d86220d2a114d337068d086e8f48724842b49b439240918a46024465d84d725c6102439341fd847a205c39341fb8dce2cba0f3c29d242506fe3788214835f09ec92041a98a460eb2093d1e922bd0476ab4929d2566037a070c15d01c1045e4ba895f12de258c2aa86e12aae04f439140ebaad24a7495985670e1a1eb2072c24b15790386304814112a9037e96b835081830f7413a86591a3641cc1288348810f019c0c0401f81be06fc06f80eb0d76007c5ed8a27010e0814060865301061bdc59986cf1dfd030607580df010e0814259801f17b6212451380e5017e29e40608b33023a071cafb89bf29322ddc5cc903f091e2f4431f90c3034e27842fe40c1803e14da043c01f17b62f5c3548a2701be03ac0728ba9294227944f389e912b6255c4b4808714f20384060940681c32f5c37080bf0c4618fc3268bd1178233942de92650b2a04f4aab40c181d6071c00f80df144e021c53c8bdb175213fc42486bb01ca379c28c89090086068486192a726d5021e5ed86bb0106330c599401f81be03ac35d80e50dde219437280c1143e079c5ea865501c22cc40438b49022e2e9c27081f928da194c37b86cb0d9e049c6e08bcf0b7a31ec0fd86c713ca2754494801f267e1304a23811107de2452093cb31174e07e42708b750a620efc49583e920e9045e07080eb10ca037c0728117024e51b20d1c6cd1a25049e1fd81cb040a287c35d865322aa38e495c89070dee2efc0218cd303261b34a518e21138253bc178411781d6037c1028b4901c22cc40f38a1f172e2ac483f836316ea0f74a368653022e3f22043c0c117aa038407581e7143e219406f80e5024e2e5c94f89e514624cfc043946c824f32a4a3640e181d6079c0728127174e13840d4801f034627943bf80e0835303ac0f38a1f10ca037c35d901729c6241c84d81a9008627949278883108e140ca2e41a9943e037c07586bb198629dc48381932136538c80b8127174e13840e380e50dca219405f877f14624cfc9b0887b103e1ea497994a3177e1934ae78de7278a430c013834d179e51743f9862721ed068e5a4801f172e2ac44f68943283e152453b83bf1e362dd2093c0eb038e079c07295f7137e52641018b75172e03dc94f89e513ce27a43bf891711f203845a48ab104d20efc231837d07060fbc16e87c928ba136c31f890e81c3071c60b89768183037c07586bb01ca03840e3812724a221fc4f389e91432262448b88f901820814afb89bf2932080c5b98b9501ee068c5a38d912b3229d48618da31799068e24791f304d23fc41df873f06fa0fbc32682dd2b35030607580df01c2049c92889ed1286279451880e510fe28643728ba509c24d8440f81a3172a123c2a486bb0182330c48492f30a5a29d40d092a70d81068e07286e501d6037c070812724a22794518887f174a13849b0881f10ca4cfc4f6894314321aec80b94e32136330c9798b7314ea29246d18b47179a0f9c8b3863f10a2140a093c4f714060302070c0df01c2142c28394d7165e2c8c58d954922f9038643f94f081bf03ac35d80e5024e1b940d181fd01c206a4aa386a901be11e40c98b7d035e2c842859553238e27944e38dcb0efe25c40518b812add06be35d81c711a613dc31b41a98dca2e145d284e9104e531ca5d84f711a62cba070c1fd0346038409d812701d61aec07280bf0cae1b9c23486f70c7e1ff43268809045206a413881af1de63b5444b8fc310264b1440a821b1882071c35195e10b0a01a464242718d0a2222114c6e723e22914a8791b325ae48f210dcb21164a531c27b92290a0d07f60d1884901c204ec07281270dca219407594b909c213fca5094c7135227945c2881f1462553476a933f10f606a43d48adf035f02fc3268809236637120d1c0e10276039409388650e4a03ac35d80bf170e13a40d786e703ce07f41158b31038e1bdca14863f0ffa19344048b09179e2efc4b08f251b8a2dd48d9889703463b5440b8be507e2427a0fec0eb035e1b9c070813b01ca51b435d95f7137e1bdc5ba8b970c7e2134a9b8bce83cf142c27f850916622e9cafb8b74835f049c5c384e901c20394075884117aa551c3318bbf0c9a43e43138bcf1dea3dbc85d40e181ca049c37280eb035e2e1c53b84e91c9e2f54b2c8663172e2efc95b81930d02038427f9090835f1aec0d78a6708d2194c7278b210dee2e140e386cf2a8618da0d7c6e509d2209c24d94c713ae52ec27b84ff0a1206bc7278a5f194629aa0d7cb7314ea4894597412781d603945ed8b891092126c0938a791c9e020c5eb8b330dc2468c41586391781049e5c4812716ee14245ed849b109203ac35d80e5017e08ac81f8b3317a2071c31f86f715be1b7c5eb882b223217f2093cbdb093603ac0938bd72246271457894a1175257dc37f4127824e40dc5e8412781d6393c53c8bdb01ca049c5d484ff294213744f4814b12d22b7c391864d1781049eafb940681d7039407581e7035e2f6c5c4884915b6049c5eb41af83ce03ac432821b03fa039437281e701d602fc35884a70aca11e428481af1c9e10020fec0e50dca079c07581fd134608a4358847916f614142008e4f14c508a643281e701d6086a0fec86503ce03ac0fe821b970e15d45ea8e4f28c907f60f3837f01ca1b940f386b108f203acb008a6283cf03ac0728ad715aa) (q (ReplayFast.packedGroup 6 0x12e415881e315c10ef60058309001a1a3c34b85b10b6a06763a78237068a17d2006c3bd033a0034192800b1bc2014470a8309049a362434d842d1a6a44e470182b103c61504571442d877a0674715800d064a002c6f08e1506120d1471d87351b1200f42c382370afe35b41ac8a0911da46bc8b788fb0ab6173c71885ab1c6e380c15991c2877b00342df86970d1e342c19f85b502e203c20cec00d064a16fc2c3819d13f235d46ec8fb3007a254445283bd126203c4616813b078e0a3c05081691a4250b46ad43bd9bae195c1a28ddd10e62f5a0cec00d064a002c02882370d2e1a3c0ce8e0706120d1412c8e270e6621cc89689a5235e28246b2857f0b621a5c347857f0bea16d20cec00d0b0e1b5434d819d1af64b2c7d9803d128e25448d788a5077a0f1c0b98169265a18e21e3c2370cba1a5c34785b10b5e400403943bd846e195c34b868f14ea0ef42d88e090afe053c6b043bd8cae29d4192804b0b7e161c34d842d126248341e483bd078e30b43f38d61191e4344ab183b12396349a216c00b00a208dc34b868f068a09647078a090bea35842bf85b4833b0034192800b06120672192c5bf271906760068237068a0ce4326819c833f533c8e5419d8da61b4432d86970d1e16bc7d887eb0f4d01ce0448ef6801b01442df85870d2e1a3c21c85b50b620c942f494fd0bfa00343fc848c801b17f497484190cae00ac0168d751bb23ecc4a68951176610b445e88b1174a06740cf84df001a0934a9e8073168d17f66a8802b1bc117a63478697087217a2246c6571a9a17145eb43258d1e1a5c21c85b50b620144192880713f10c961dc8324887301442c3843923ea12344fc8325864a00ac6a8448da3ea4ba432b8bb3091a2e942708bd6891b195c5d991f525d210b401585411a8510b625986571766106469f8de11aea37647d98035128e253454e88bd085a067c6e983fb1baa12345ca432593f200ac19245c58cae170c43992cb178910e602885bf0cae10e45e28bd70b863534015826d101237722e1c4b10baa162671588731c0d12c66a288731aa110e62df805106fa161c41b8439064a01442df92cb106e161c1be843910e62f24326826c887338ac6a88039139217540158a3913f20ccc005437d88724b2c41b837d065a354221cc657178a2f5c5d987af09d6383a1bed2cb106e0cb4192cd390cc2351a028c0510b861624258804506fa40f448883ad112617f41928d39087235421bec37d0e9e1b0a1bec5890962011432b85c52a12028c1be8bb3087f18d4965437d86fa329c21f8df48b8b01442e185890c0e12c402282370cba2cdc2e280a3013e023401482ed25c9171625895810daa1a5c34785af008a1a6c32385c5043a05b4a8246478b86014459b86d50d2e1a3c25895810b5e011432e869b011e009c31cc21d0b8912c634786970b6a1d143618589265a12c431ac3ad087f10fc6c484311c0510fe219843f1af112c632b92cb0961181e32b8d751bae27e46f0843f170917f64498d85087238ea192c7a9064a224c6ba84391bc117d63f687811511170e32b865d197a170c2f9c68f0d2e17a62d888070b69171632789ca8b871b5434b869b0d1e0114ac082c90b5e05dca679505082b08744e540518d2e1a3c02884151a160cfc4ae85b4882b012c34b868f082a16d43c4958c882b4cac2df8587046e1a5c34795810afe16bc0b992f9001603c42f4828f04a2028c15f86c30cae1a5c34c869b0d1e10542e285c30e5a34041be8ca7237623246d545c39c5638ec39a85c28bd31a5c34795810b5e05cc2df804b01da533c9d345c58cae35d46eb8ddd2bf227e42e244158d921b5432b8e0b1b0638dc7128563087e10522e1ce3b0b8635b22e2cde1087e32c22e1c7910daa1b2450488f3135e1ecc2c58563053a23222dfc6450b7d17066a88d471a8634fc69d8d4b1a6e1ce442a876886170c2c6a283091a7d0c2e18a830b1bad16fe36886970d921a3c2f985f50b6216bc80083448b2b0df457b4589809e55aa2bac8e9062a0c2c83d45679a520c2c19090528acb34a41848f1488233c642088f46864f41e41938fd88ac310eca97818d1fc20eb22a9d055282241e229cc91906362d74734453783565952296c2b72b2110ee22b843b075908868018f53064e439210bc7a5044227dc3d582168a53164c2c78f568a1f42dc18c8f308a131644a7080332c25141e7698eb7062e3a3a282cf6310aa3daa281d12513ee3f6a27fc0ad1d5913ee6fa93cd1c2913be6ff82a11b6d137685b82a1205d0096180870d0e3a0092263c69b0d2e19742a944c1a6fa130418b83291f9d1306832830f201512f673383171ce512ee87d93f11d7112767ae831520c9123e8ea94e5008a0d3a240c74b009e098223cc4791e320cb48334479862e0c547b142fb85f64562233cf0105263c32231cf6921fe0c9c80842d78f4a132c16b445597e63f8a220d0cb29f1107e3cd874b0aed10461848f28880303c46a293232c090fc622083ac85f728ac79d83271fdd0b5e3d286c505ae0bea09ad61f0c7e04d21e2ce631ed90eee2f480f0875b0df45bf438381862f9a1c0c13b01e10dfe05f80f086fb007c5c543659cb200a21b1c0711d55076e35781da81b7008406d43518a0e3b621a5c49b17c90d1e019925286230fac41f427b8dc63172138c41f24ed09a611c90468497) (ReplayFast.packedGroup 6 0xf1c21c8d3a891b1b4c36a82dd09b6374cafd84b9171910e636986d505ba136c2a083c71b5236c46d984b90ba233521e3c2990fc50e466eb8df51a8a36b4709829919210dd61e383751bae35146d68d270722384a1e3cd431baa36ac6928e01072302d414d888686eb0e441ba8d4087231b4c36a82dd09b612e41c885412bf62e321c8cc39196657ec22e82b11a390dd66e98d231b5237c40a9854111290c96028802b04b2093400684450896013c2df8587046e1b5436986990d360cfc19983410016136c192837508fa01cc7078dff1bde35346db84b908ba32dc618826d053e16ac69843758cae1974347876515120e4450b9471257206c2039c3751c0e351439a807286eb1a6434d847d077a0f1c4398401033e35041ba8d3a880337a46d8837589720dd21e3ce2b033e35421decd43033e37e2192c6970d1e0c2e32685ae84971a6434d847d1c5637e46f48db11c4a21cc0cec45d10aa333a01ece071c2a37d47058d451b5a175442a82a118a500ae028800d088a112c34b868f007a049c2da91f5007a1a3c34b8051001a112c22281270b6a0b242df819d00560cb418c8e071c2a37d4705800b0baa21548cc8c53054236b2015c051001a112c222803d024e00ac707824b04e2466400541278e8a049a125c051001a37fc2228def1b6e117434c869b08fa112c34b868f0b6a12d471982c909de30da0cec051001a112c01e802b088a16fc34c869b1aa235146a08d431a8e353413888730016466423e8d3b08ba33342e78ccf1a9221544038d4a807b00ac006803d0902023e0ce8d451a9a0c8c69f403d8d321a3c028800d089600f434b85af0b6a00ac185800b009e197404782bf004e17040ce83bd09e106760ce89011bad0676190832d1bb900f6006804f0cae197434d874504c2305c0d8402b801a013c2df82370d2e1a3c015803d12624be405e83c702d205cc26385b505823b1201ec5bf0d2e1a3c68585b50b5e05cc078402b8d2e1a3c01585b510de16ba015c00d0f121202006c0510daa1b4c34b86990d361a3c006874f088e00ac01e85b5227206741258401064a342c8f3800b09b637546e982c1261612e423e8b0b15f62c0a200c24b033a1a3c34b803d0b6216d401584011a7e0cb43fc8ddc880300f42f94271862e0c546a6424b833a1a6c01e91390d1e1a5c2d885bf0c9e10020cec03d005606742f98dd6833b0144126800d0d3600f489c802b088e106436a86d3033a0c94a80800b09b637546ba8dd31a424c2c25c8b0315c2122c1258270833b1a6c01e9139005616fc0ce8333067637546ec8ddd1a7e4c2cac3419d8daa0144006869b007a44e401584470da6002c26d85f31baa374c98584b9159100f60158051001a111c20c86d50da606748fa8dd51aea37646eb8dd3007a10e4126833b0016136c216443980a20034223802b033a47d46e98dd70e9e08dc36a86970d321a6c34791ef20020afc2d78da708fa57ec3f38ddf0ee213c4644800b061612e41b6857f0762320a0cec02b001a1d3c0ce900f1bae3774498832d064a34fa0cec02b00a2003422384190b7e161c126819d00160ccc1928dd51aea37646e98ddd1a7e00d42ea89c9168a2ebc4a684a3117a569a0cec58700a200343a7802b049a067422384190daa1b4c16e84db087254046ea8d751bb209546e944398da61b5416e84db0832161c21c8d411a8634e46a38255897200f412a44398daa1b4c16e84db083202d421c8d7f1c4e37e46f480350f2212e41738b9d167e23b42518a1088731b5436982dd09b6106401c819f1b0a37fc6f7842d897209565ce8b3f0946122cad3824b87ea22e20cfc0390baa28e44e4419d9c0e375c707833f2c9a1cd46a2800b00e7175405a91da8057014400684470832161c11b86d50da619741dc819d0496002c26d802b0afe0954492824d00e6067c2d5842d1af6381c6b08e0f1c1200f439a8a090b9e4b84476442d80a2002c22385bf085a12e46f48def1aba37ac6f185cf029e1504555442d80a2002c1dc8925049a1b4c36a844709b616fc21685411bf237ecab68dff0b9e2a9a216c2370da61b4432d8c39154a0f046438fb10fb21e9a0cfc3b904aa249411b857f085a067c6c18d791aee12e421c419f846e15fc0cf848d1bd237b46f78da90e5e1e440f3448d8d2e1a6434d868f097212346b384392375123625c931f11da242c46f87e9091a10e42b48daa891b37f422e8db4887315041598c38885b0ee44928d7b1c0e382c6f28d611c1e00f43958a090f22079c4768dad1176472c0ec95a684ab08dc2bf8233068a30b41849001057e35ec7038e0b1bca35846d6803d0a96061c05b82550ad100ae36986d500a20034223824b09b6002c01583b91a82350c97484b90a822e72125c19d00a200ac1dc800d0e9e1a5c34c868f064a350c9748d3904963534278833b2b7a47bc2d782bf077b1f9c3b8424b9a8e00f402885870cb61a5c34783230e6a09341de85af1a92092c2e78d4f0ab6252ca1f43bd8a8216ac6a582b316810676028802b07721b5436986d10d2e1a6c364868f0b6a16c489c819d064a350c9748d390dba0ac42a081e30ff23534191824d15c50676028800d0d1e1a5c2d885b507720ef40ce87f912610676015819d1a890ef636986d500a2003422384db00161a6c89c802b0da21b24184824d077a35046a18d390dba))) (q (ReplayFast.packedGroup 6 0x195c00688bf1a8e12c46668555199500ae03c86990d3611f436886c90cae003445f806f0bf60b24a8e824b20020c9401e8051065a21cc015424b8592092ca8e8657001a22fc36a86d30666002c26d80730aae155412a81d11a8212c425c8ce284ab1a6434d847d04e1074605a9193114e22c48d789af2b8a074425c88731be5092ea8e807103261a6434d847d0cae003445f8d471c0e37a47158db11bf2092c439845d0ee62f2466585d30b3101e636886c90cae003445f806f0bf61b543698079059206743a793d523de593420c800b09b609546a38e07006b35fc6f48df9006a10b212ac6990d3611f40cf85d504aa09c60f18df484ab1a6434d847d03c609c46f141e3968a2ebc2458b92833f350c6a28d3904aa350203cc6d10d92195c00688bf00de17ec36a86d3265a0d34199800b09b601e46a38d431a8a34e46a086dd0972078c502407980de1b443648657001a22fc2fd834d033a1b54369833309b6002c99686990d3611f41df80791afe34ac0f18df880f30ccc0058657001a22fc2ea819f00f2093416583bd1086121a03ccb45175e2e4c03c848b1a490efe364932d0da2195c00688bf0bf60dd42ca824d2b0e381c6f48d2b1b6237e425c829f15c10ef66fc8d251bfa16441de43758e9e1064361434da65a1a6434d847d0daa1b4c36886c905be0c2c192845d158e4c8c1968d3903c61b72192cd43065a37d2185cde5065a350216fcdad065a34ea037c2df067e012c11b86d50da6197434b869b09b60c2c8cc80bd0e1a00a480780f500dd0b7e19f8d0b0cae003445f834d00160c944488375062e37d47038e0b1c2a21541df82df078e0fd46938591132a313c15e8dac87eb00346fa8d0b1c160f1c19f8891059213ea1e3c2b70542349c8ea8dac877f0cfc1a6800b062e37d46858e0b10aa195c00688bf1c0e337c2c688091c110dd6685834d00160cfc32b8def096a383c71d84b919ce13ac8b14325869a002c6858657001a22fc1ba932d077e389c6ff8d851bde38cc698859103c60c9425c8b04877f0cfc18b832486eb0cfca91845112b90d3619f804b046e466405e89b3238a1c3480784c6864b342c32b800d117e1a6434d8df52596381c6f28e0b0e9e548c50a932d1a4e4c8c23e8dad0b22117457f430b8daa1b4c26d84d7070e495a123c9590681067636486d50cae003445f86d30da217ec1be83330016136c0ce82470b86171470a8df304e312e45d042478cae383c6f7883709722e920cec657001a22fc5eb8ce517524b2c25c8de881b309c470783191a8901466a8832d1c7500360068657243e4a72015cd511a82352c0ce8d3a801b161c36a86d30b7e014420c800d08961114015824d064a091c1ba80d91bb2375c6e995f91792175469f83390016136c25c8cdb187e13cc24583f5125903662c385bf00a21064006844b088a00ac1268325048e0dd43d48259046e1b5432d86c906160d3415982b10532158c2c587650e4e0e4451980d905de2a221c8c7cb1a6903663b2944f14660e9c06c434d8616091c028802b049a0034222844b0b7e1b543698657069a310c2e183390016136c6848c391c2a12e46f9434d8b0e16fc0288419001a112c222802b049a0c94123854706e90c2e2c385bf00a21064006844b088a00ac1268325048e0dd41a6833900160c2c2a38c4886170acc158854719ee0e441858de91bda348c2e785ab1bd50e4670383c71a4e173c2d58e08869b161c1c885411c0e35142ea834c87231ea467b8c4905660ac41c88d471c4a34ac2d5826c8723173c2ea8d491a9616ac68a43759bea37546fc8e031bc621cc185800b0672350c2ea8cf7069b31541e5919a86171b5436982dd0972136c66d8c3f09e60efcae3892c848f0c94028802b049a0034222844b0cae1a6434d830b01b211f4123800b06760e647078e3b1bba37fc2a08d0905660ac471994331a61091e028800d088a0c2c22c83250056112c20c85870daa1b4c16e84db06ea091c6fa8de309720d321bacde11bb2375c6e98ddd0e7212e41a283f51a7e251c01c855b0ba21ff46ed42478da61b54028800d088a0b7426d830b00560934225804f083216fc2c3823706ea383c1a282471c160acc27d424785ba1a6434d847d01b21b54368865d18521d946c680cb048e0e421e3ce150cae10e4705437581b213dc22c804f046e195c2a083751be637bc1a283c71bda10e61598d08878f0b7434c869b08fa036436a86d10cba30a43b28df11b1a1e4c0658247078d0dd62a086570cba12e466d8cd707ea230c48e81b103b212b4412921919b90c2e192805100560034222844b0daa1b4c32b83750016136c18583451c1e38ec6ee8dff1bde150425c916286eb0c94028802b04b209340068445009e0cec7078ddd1bfe37bc2a08375118e36da1bac65b0cba1a5c3478ea328e250dc2da434d9c06195c2a29162861708dc2df8051001a112c222802b049a0c941ba82dd069a1a5c347830b046e196c3b29072878f348c6ae82b127ad0e467038d451a4e384c6b08039016a0ac43fd946b21a10dd61ba839115620f1c2468dd6878f22a432b87e31a1238521c8c6d30daa0b7426d86571bea37547018dfd1bc636ac25c829d187630fc4128c3c86eb0b741a68c2906ea16ac1c88d431baa37e47018de31b56380405a854b0e72203c3c9899711e61fea1c8c391091a) (q (ReplayFast.packedGroup 6 0xf743e180250e8a078c8e7874f0e9602fc0788353040203441c2827081a30cdc068420187c20f740da87c3239e00943a2874f0e9602fc1f180f106a60e24138412d8fbe04b430f41e3808a02b4052864d0d72505a0dac7ff017e0f741f1800101e20d3c1c381e30712009438681b5002648e418041b580020e1c1c49129070a0e2c01287130a22080c29392a7076e08920d6c1c7043a0e4c90841218402048410e400187c60f7405f80f1036a185c0da8809017e00041f183dd07c20e2c1c48385015e1ffc17d8a0b03c60f14110825b05463c2477c829303590a8e0a1832b0ba62adc7ff425b88c640bc7fe86010526116a110c53504420cb40a1945908c5088629a82210652118c233860108b508867788f0308be52120dac809017e00941ee83e106a61f0c3a5874f0e8a473c3f981e104e20e241c280af036a088412d8f3f08ca3cdc76e8f3b1e7a21cc3008d1084b70cb486490d51f06034c8674221a1663cc485c90b72796407a0dac35307c20f741f180250e1602fc40487c300161d2c3a78745239e1c3c42980010fe60784138838507121c4c0da8337075a1aec12d8ab104420bdc1028fd1005228dc280427181b22ac412f918300e744048788f4d13a24172000c387071a0e4c1ca852f0ffe202401283e307ba09c4000874f00e509c63a2807386fe0d3a000c4b3004a1ca438983e307ba0f841a98073036a0cdc1d6837f040a2ffc1a78ab104b61884000825f88f2460c5da825f065a0c54a6c425f8a0a0c5c78e4001869e1f0c0008be1230e3dfa039c3e307ba0dfc06c40018496000480a90571ee6016c1508cd88003092c3c8800121e601cc87e928b20a218049ff40018f22097c7b88f891f1e3e1c15085cf2c1e0004903425fa23602dc815903127da0ba2125d02f20b23e3488d90fa84472024abd4025901200941c4838703c21ffc12583e307ba0f8411191ef224e0982111c2231416078c1e2814d0422297a110c87d09ca40a47c290e521ce3d0445b90e0804b07843ff83dd07c20d3c12f8025044109b6349869d0b6248c2125c3e1066e1ffc12542558f360742125c80507ba0f841a9822107120e140f082fb0f8647bc068c2550496407c85a94951d4a034485842559e76409c7c190d51d5e432409e834684970cb47238f071e72265479a42218dda479c06c41f9855e0a5c74041ad9e123d2c96e8f48804b0f741f0802523de098402781eb066d009605f87ff07c60f741f081e1069e08ec1c38389070a0f140f182110a7a07e491c8c3513ee4b7ca608025060206b4a8141f994fa2c6c42c813f08cd078e11081e3065a0ca477d41e3a7323fd20f0c3dd07c60dfa0e8c0bf0aed06de22783ac836b06d424b849b090630da0dac485188e1224619419f85420adc732419d9f8e40341518e7281b303640ce8319065a412a0cecf11062e143a06cd04f1e760c5485b40cba05643ac4ca90f280f302f407940739f263e2c18b8f7480df10747d340519d2a4514835403d8f421e541a4403589c62e72015c05d005100360fc886b24aa53aa005c00d0056002c16481712b7e462a005c6c90d1e1bdc2f1802b0cae19740ba860300560cfc02587ff0016178c32b8ad322960782015c7ff0016195c00688bf0cae1b4436485fb178a20241368d471a9a173c6a4400b8ffe195c32e802b006a00f40158657001a22fc36886c900de111c96580730bf60df4199800b00f201444398ce5234237e2028cd5100a238aa03cc24d0cae003445f84472596106425983fb00f235447018e2b0baa078a03cc7910cae003445f88730e6613cc5e0892d126e46bc4d795c50f6e02d42aa8d4680e7195c00688bf005601bc22392cb007a08dc025833f062e002c8cc80bd00e6403c263816727d101ce05e9199067e012c11b870d0f8e3d64263406f8cae003445f843f268a00aa01ec02b0cae003445f803d268a20da01ec6570cba00d60278445036d00ae0158def1bfe195c00688bf1c4e1b44364806f0bf61a6434d80350016466423e8db708ba318c5c840359c1e37bc6ff8657001a22fc71386d10d9217ec36a86d305ba12e426d8543158100ae36886c90cae003445f806f0bf608dc36a86d30cba1a5c34c869b0d1e00ac15e91990016136c06c80352a3a00f405a807900e6123c73f89910196334a03cc7911c0e37a46fc85890972106c1738c6509e501ce15e951d2332002c01c85d503a2349c5e48e15001a20944028e0b0b22343201ec657001a22fc0da4035a332002c15e80d90da61b5426d86d10d92195c00688bf0bf600f40398035033e351a039c00d06b900d632b800d117e4cb401a8e072646561a01ac03500a31e4439a80390baa464c5d78ba11162138486c403d86ea0672015c02b00f21b443648657001a22fc03785fb0daa1b4c01e83330016136c0398051036b351c6a28d41096212e46704073809e195c32e869b0d1e112c0da40518da61b5419984db00161a6434d847d0da21b2432b800d117e17ec02880731c0e10046fc40738d321a6c23e80390baa07449d88ccc80a31b4c36a833309b6195c00688bf001601cc2e183910b1200b436486d50666002c2c8858f03a2158c4038e08807b00ac03c86990d3611f436886c90cae003445f806f0bf61b5416f830b064a224422e803d065a381c70a8d270baa10846648ccd193a16440938562807b) (ReplayFast.packedGroup 6 0x5a47a4907d051e02fc09d835907ae23fc4ce88a1216e020487d8789058246cc81790ef25de0ef6329858f21e9020624b808109421df21acc3eb05d241f405f813b216e09341d68251051e126424d848321f6125c743416987d605a45a883be82d30fac83e813b094643ec0b48eb902ca0afc7c6902f16a235520b4c4a321f604ec0b490ef068e12c48174169895a128c1f580bf027646cc2c38651101605a487d907d051e355481787c520b212341ac802f07aa3ee447f8891133a0ef43be44b18ca600cc25190fb0b2212b41f5907d051e04ec40587c520b212340b4c1691f1912361ac848c895b0fac5a844a387d641f414780bf02761e2480082c127ee3ae481790ef00b200cc3f5880321fe43d442f858f11150efe05f8493271a41641f5907d051e04ec1eb824d11fe0eb445083bf0f120b3416093f71d7240bc85b90ef06aa0164019936518bd0efe1f5907d02760a3c1eb88ff11422674249824d075a094402580bf21f60efc75c84970efa020424ec4a1216d125e2c385910ad643ba1dfc17302ca0afc1df449387d641f414780bf02763ff406f849321f61cc424b87b1007e00c401d90ef1d723ee40b980a115be589224bc49321f60fac1a480df017a41f405f8c6701e605a475c82d5009a3e343e290ef245643fa249c3eb0692037c7fe907d051e02fc09d87870f124a4c877873d007e1ec46338eb902d23e343f5880321fe43d41b3858f091b0f549fc90d082d30fac83e828f017e04ec24683d711fe46140b48ffd01be08bc9e290ef1d7226b487d878927ed05a624683eb20fa04ec14783d711fe22840b480bf271a0c461f5907d02760a3c1eb88ff133a0ba405f83111fe643bc24988030fe205b487d90ff1d7216448e644939e9243d40c185d1059a33a42c690fa82d30fac83e828f017e04ec59b8349278a05a41268eb921ea0eb424190fb091f31c4b27448d87d602fc2468b370692012c4f1448d87d641f414780bf027626d487f848d205e45ec75c8c6702da037c166838a891b26d41f5882301fa36543298adf2a06202c88082c11d0a3402244c03121ea43ec40585930e6234f43e2902e890f0a6c15a902f156a43ea241c28f0fd60b0487f90b7205e22541b080590906317a0d4c04503520afc3858260863713a441790f881a303449ca42559122074412a822881a3034418d83211df90c1e32d830704761e6c39341d184aa2244183874703a21d1c38e87970f7611b4337883c88a726d40c040359ae2114c01a448580e20a3c11292ac877f0efc87a426f8eb209bc3bc447d87d605c468587c30b6508061bf834f01be00043f988090402119e05f87a5035a40dc032861d018e410c27b8462835b02fc0d644638f4a07249648cac826b1e9406189b50269117e26284fd05f9116e7f081b6833f067c22d434b97de0d2a22dd3b508b6361c735445b855e2802227c5dd19f511367ed9498887f1d9ca89402b808202e4015443d97f64f145fb443982e20892216c0612ba900d601a8bb6884700c4a0744218d264af220ec5e5009a1afa208cbdf003e2eda203c0bd017e03ca12ac74704a9100651e872684b71acc37382eb24524dcc204840726e21cdc9ba920b04b50fd6859906f061241321f6d3a3093a0cb418b8f1687c72d042498b8e86c73ab42c790c6800b0d8c00243dd97722e3c28e8b26821b04341ee8ebe87c3043400283dda2061644884410d821a3af42c99104821b163c5a7410b8216002408643d9a806055c0b183231eb90f1e38691e6878b0d2459b91e71d8a1d3c1de43bfa0fa43ec7c6902f02c635521decb53077a4c646008eee877b49e4191830920d10c5682083151e4d0ede2ba84108743019ca8d4391a53a487c45f438b939e202a1aeccc706b90e1e0f28a5286fb11942e88d5921910dd674583191c99067e9da82ad033d0d764208a53153e524453a434d8b0639e21a5cead27ca39aa198c38511590cae19888f70a910c9e0a881591cdd0c9602c888b2c310c3e5218b26861702749a7430182c6236a17dcca7176a128456542f786962ed42448b8e85d3038c3af42e7803e29ea16fc88f27ea2512151c3a11d1908f606180b9047909c65ac8b3684b70d3c59b889107b25472112c00107d9078e3008379193107860f09005084e3f920f0c43d084642b20dac23704760d220d4c2bf289904ae89f812b06460c6c80540d1864e3c9a039c0010351001e2b3856480031ffc0688073070a0e1c1f083dd036a001c4f991430001001e0008073070a46741ee81b507c22ce485183ad00e60e143e183e3017e02bc2768809035a001a068c00107c601cc1c494ab139501ce3f98072818f2edc8c18baf17722ed4461928080e70f8c1ee837f018e201440483e107ba06d43e183e3274601cc0f185b325623acc537407387ba202406393a3000206d41f087c3239e08dc1f183531f4255ec03986cf2276511c979812501a2460a063c805101206d41f183dd07c2031c1ee81e10001049609286208447012c90640c78f860eb43da8b3909ce16cc06341e18c5a1392037c06f019711341d6400786a643d40658006836b07840da42219f5212f4194830f1d21080640487ff141506d61ee87ff0c66202450583e3017e02bc0d6d46101a302fc00f8bd314f6189c5e5402594da033c5d74001800200940d686cf044500961f083e3036a))))) (q (q (q (ReplayFast.packedGroup 6 0x172c877828f058642dc01f873d205e5024a1588dd083210d485089491f72420432f855e853708c47c68ffd0066015c018829b044a2fb4078828f0b960ba415a918f21f643bc39887570b221424a70894f11ae2684ada849d0ef50ad614782c5205e502446e88d112923aa415a90ef1f721cf42af80490492197c4db42e99f1a1f2401990f52492512214dc33520b202dc1b9856f11da23c48c288b5135a43ec14d822f21de3aa487a860102110ad614782c51d5242dc81790ef086a31f2118cffd01be0d3c118880901bd0a8e43b8fb8846308ec7c68f4901661f2401990f5028618041518eb9046243ec31790ef008e42dc156816d205e0b0c155c12f150d08c61518eb91f1a3d2487a81430166266c118902e85473e3487a8f490546201487d42a38e621d5c157859324090a6e15590b684632b740b6421180b60de4559416d80b60de49504169854643ba083c4dd21f5034e9d9902e810f3b1419c4081853601641b0852080db13148534033817e034c0b48eb9010e43bc036865321ea163c019907d000257542d9808102ce3d242e88bba8103034c040806d006641f4000941d21fe0a2438a808702d2194caea85b321f63ae487790f50b1e04ec7c68d6f0c0218bc64b8f4906e6495c82c403382d23ae404390ef0ca643d42c7806d0066034c040813b02da3e341088eb900ae0ee487790f50b1e00cc87d85b310160ad4a0e90d106a60e9c1ce889d21ca416462888b3016e1234285810684231fac87f8601053a4344452896d0c6105b61dc865300da05a4069823901020ea44058765042250c4a2b8ab51b1a02e408d834921ca1d147628d69009614fc77b8bf507fa4124607406d8ca6034c0338169030205a475c808721de43d42c780d300ce3e34036808102760ee400083e9100a1fcc87d85b321fe31bc300862f1896325c67582af056e0dec195408782d23ae40698081017e04ec0b6808721f608c400083e91446059c0ba8ffd1f1a43d401882af0e62015c2c9807d114a261c3bc87551aa60a22118c1691d72021c87d907d056a05b40698081017e04ec85b823100aa01b4035865321ea0a8c7fe83490912108a151d1b3253a10848c84231809a08c4a2f828b10161c2c328856a8463013411c8231069202f401481d50ac20a0cad1806f2cba0ff41824231809a08e43e191b323024a7406e8ef70ca210841fe86b503aa202c1188e3c810f05a475c80d301021d94402907d010e50c485b82b10546363408d89fb17c50a8e0b48653100a0602043c653100a05a404380d2853b0ac485b416d82d2034c040865302da43ec4028211966e2ad40be416d8ee6034c040816d1f1a0ea440583e90f86302c1a7416d82d23ae487a85931e9200b40698081027603dc02b817d07d21f0c7fe834f055e1cc48fd807d243a43fa0b4c0d3010202fc09d806102d200040b883e902d6285caea817705123d247c690ff21f643d43858601201e0d3c3df862f21de2b7c8b941698ca605b406980610472020405f813b21ea202c3b293bb2862513c877845902d23d2406f8b370ba200e4022879f200256045178ab505de1c9c13e841907fa3e344068185079a429a0b4c0d300c202040b6880b28620d4c3b290f521fe41f405f813b02ca3e343008169053a28bc872853f04220f4c68b810a853b3e341a990ff20fa41642b78b51262105a6800816882db41f40698061047202041d4941d28be3e341d3839d21ca2cdc1a4804b157605b20f1c2b3216d05b6108853f164d034e04080bf027640bc1748eb901a643bc9dd90fb02da41f40f1880b053a05947c693d11aaa1f0c29f83490546439214ec0bf205e0ba475c80d321de05b40f180df15be4a720f1c17327b6037a0b6c0bf205e0ba475c80d321de4eec87d8081000205c41f4816b02ee1f0c7c690f51ffa0d3c14b87a50fe643fc30e860106f230aa069d02f05d23ae40f190fb02da05c40b581771e923e3406990f482db43ec1748eb920fa0a747c6816502da3d2459b838b1cba43d214ec29d0e5e1d642b488e5130e1de42c6835483c740bc1748eb9017e04ec1de8ffd03c641f41a480df052205947c68c6706be118411741e38ca643d41748eb9017e00040b8816b0fde3d247c690ff0ba233bc0f143bd8ca640bc1748eb9027640041f4907d077a3d240b283391f1a0dac82c90b716a20a6468c83ce877b400487a85d100721fac87f831106b30a6485b431186c24f4c1e8800925a223fa174d3b3010202fc09d831105d2161c1de90ef06b243ec2c9835486b302fc8d993f7100a037a1aac65321e90c4602c8033006200bc01690ef1ffa3ee47a491810f8611149c68a23216e429c82c907d08ba0d5462f42e980b2020409d807d114a261c17490fb068e407469e832521de3ff4396805322022764aad42e982761fac40290ff1fda41f2040c3eb01022d44249416998ce0d2207ec53f21c9020604080fd21f502061748eb901020fac0b48b371e9241f414780bf02761e2416091b3205e43bc32990f502fa163c4da92ef21fe281c44e40fd85d202041f58169166e1dcc16c80fd0ca605f207ec3eb136a208c07e880b137e190c9f342e981020fac0b48b3720fa04ec15f82cd205e43ec5a88d551f1a26d40b6880a81030fac0b48f4920fa020475c82bf059a40bc87d855d1f1a2d441884081849a0eb412883eb05d2) (ReplayFast.packedGroup 6 0x3ae402c807b20fa121c59b407b806e3ae403d91b101a501ee01b84ba80b300cc14e907d1a16121419f4037851e00c4019805d008a02a401b803920fa078c87d85ab00620a3c01b803920fa078c87d8087007700c401980452a0a08dc01581c500ba02a435e87c91c1e1d146b4859f0b521d840d086a32b5a4efc0778191294e2064393403988720cfa01bc28f006200cc707805900763d24018803700b20a3c01982250666416405a90f5008a0174054902f05ca23c48d384dd21f616a487780390ba2035202cc033051e0114a82805d01521af4707907d166e009c0e2803f06b240ba01fc39b15dd00de019828f0062011402e80a90b5643ec01b81e320f900de14780310066383c01b803b871e594c0d79444806f00c4147803300ba011405485ab020d00c60198ffd046200c401f80371d72017402c80df00760d3a02cc28f242e4fbc87d4037855e0a9c14a8036807f01ec06f834920fa06d401882310066383c02c803f205e0e84040802b04d23ae40248d8f02ba144c5294081a1da183c1d092df08de01fc72c85e72c5900fe02c803f00f6037c11881991d7202047df419980f6037c83e80311ffa217c2f882c2810301ec01f8059046206d483e80df0102439411e8349006200cc70794250c1e01fc2f3934e810313dc29f92331d7200ac96f8fbe80b300fc03d834920fa08c41a9839b073e40bc872853f237e41f43ae88eb216d00fe118807b01be0d2483e803f07360e7c81790e50a7e28fc75c815d22f500fe7fe8033046200c406f805921de00fc11e834920fa383c82187ab22f2546c10189bf0bb6208c9068ecd205e363c75c815d010101fe06182190996341a03dc809006101662f2804d241900ee1c4863f137900c61188ffd216e00c415282ad052600de83e90fb236240ba018c23100623ae485b815500ba3ff401980371f72085401d805900f601fcadd824922021cf487785a92786011c9438669004e06160e281ee80ff00c475c82311ffa3ee401d815521ea00cc46a88bd29fe01fc0158f4901be05641678a6080ff3ee40c2819880f701647fe80371f7200ec11880311d7242dc0aa805d21ea00cc87d87310eae56d41d688d511b2115c45e89870ef2161c2c690ef008e1d342b69287004e197c0ec8185033501667fe80371f7200ec10a823100623ae485b815521ea00cc1a780410056061402c90fb0e621d5cada83ad11aa236422b88bd130e1de42c3858d250a43bc0ec874d0ada197c0cd4059869200cc0f282cf119e089402c4037a16e08c40188eb900ba3ff4019804300f643ec03f88cf006e0d2416780a9044a16a4933403780623ae4021823102aa01741638027205e06140c690a708ba086c83e826b11ba00dc4c7945084370174021802700660b3c05281a1075901fe03d90fb00623ae40218231216e055402e917103ca0b1c013902f075a010c85b8231006601fc22490a703420d5ca8282cf20f907968d79171046200cc82c834923620b3c81782252b5d01fe02e821b2a5e01fa03dc23100623ae485b815521ea3ff43b987310eae00dc46c89870eee1de4777807b220100de7fe8245049200dc51f8f4882ab01747fe8419214210d43928fb90086063403fc02700560d3a03dc5870b1a21dc8774059a16e3ff411791ff048643bc87d9013086a16a41514031a1ea08c47fe807100620ba483e807b00fe46c481790b71386498c39e873b21de440402c82430832428421a91eb1f71016602c8ffd0062497446b407fa1ea43ec39891e480f70ba483e90f504621f24019832b00f6030c1c487a52c3e01fc7a48155216e01c40198519070d01fe87a82e920fa0cac03d82310712383c8e287c90066030c3d2961f040649148d8902f00b23ff414a8031126a43bc39e858f216e079403f889d113e45c446884d10492439420c882d214101ee7fe8231236240bc14a803120b231c41b6942111c6228c3c9805900fe01ec3148c4486573ff487a90fb0e621d5c15785930ef22684451848e85d343d40b082c587720ad60198b5114d90a6e0198a6484633ff47c68231053641f41a48367056a3ae401882a7058a43d4300810b0f1a23fc47d9185130a1be49f0410ba0fa3e3405e8c7121ea18040a3805706ce1f24019808100f640bc44e88a311662614481810b0fa60f54105850b21ca0e6454b87a52aa90b167c6829b20fa0ad475c81471ffa0a9c018805704620d2405e8033058a076403d889f11a20b0c20e90ef216e1cf4124843523ba3ee2162cf8d053641f415a8eb9028e00cc6388a52858726b411790fb1d5243ba15acffd053641f41618061205e0a4402a929711ba2344162823100820d2405e803305690b0e162823100820a6c1a480bd1f1a41f41b381b51ffa00cc014880321f60aa454d90ef17da0b0a162c23105360d2483e8f8d0f9200cc87a814f0c020b149248a72858b02f4019934e858723f411742b5911200cc1178a9b21dd0a6e1188f8d1ffa00cc14d8eb900820ad419a90590ade23b48c288df058a43d4161902f248e539c87d85a3216e1cc487782ad007e4452162c2b51f1a08c419a90590ade23cc49e83730f260a6c75c86011f6e43ec00087d1085a1d7481742c395ba502215ac29b1d7208c40208f8d006610e415a828f058643d48178a990f26452c82c42b585363ae41188f8d1ffa00cc078918f0872)) (q (ReplayFast.packedGroup 6 0x41f400190ff1e922cdc0a083a31f1900de0ae8eb88063002494c907c805b052c7c64009800643fc3fa80091e92056487a4009800643fc0048f8d029a00b2004c009000643fc45590f502be28fc75c4009801240bc00190ff00623ae401b90f5029a3e343f790fb0eb20cfc7fe8397007200cc02e935f216e05549d288d9130e00ec87790f5029a3e340208033126a52dcabd928480771cc42c687788073000c87f82970fde43ea01bc33f1ffa000c87f925b20b200cc01b8f8d007200ecadf8a9b21de2b748ef403b8b56168c87d91e321dd00e67fe828f226e465c85b88cf202610d41178fb921de168c43b403780ba0e5c308935e8063000c87f815f005b1fd487a4009800643fc3fa800321fe285c9ee8eb88007000c0048031006600b415e8224805b000c004803f21ea00dc01887c90066202c80082c11d8a3ae43e18f49261a15448774003806e40bc016907d007200ec75c917b01fa000c817802d20fa00e41b08009006200cc02b8b370096260a02bc39f14c9000e01d8eb9205e00b401c803f21ea002401b8f8d153205b43c98003016641640858f48807740bc016803f001200c43e49001101500e683e803f253100b60048033044a00ec01c8eb9007e43d401b8031059643ec2c9802d1f1a2a640b686fb000634f2016c03f21ea00e475c8031059643ec2c990b70076002401b80571e9200b44c589a7064a0d4c1bb905908ba410c03690e480af0024018803b00723ae416590fb068e43bc02980f4807700e475c803f27b900e6004803100660162004c03f21ea00247a48159007600c40198e0f00723ae40228057205e0b1415f91cb29ca41f4b2986bd071e06bca884057806200e475c80370066015c1648a6080af00247a4803720fa2cdc1b083d111fe237c05a403980123d2401f90f5006e00c4038802d00ae40bc01c907d1fda0c442c3858f0b9646cc877403980620ccc01c905880af00ec0048f49007e00dc01887c900660b1483e82bd23620e3cb298a7f288a1dbc06281d300ae1f345454057807e43d487d803700621f240198a870c5e21140b4403b80123d2401f90f5006e00c43e480331f1a02cc3008143042240bc01d8eb900ae420c82c833320fa0d9c9348d17021100ee11b8045057e0aaa004c03f21ea00dc018833f067241f482c80091f1a053ca00400980620cfc19c803f0f92002475c880b006200fc166803a801300c419f907d067241641ad8793007e43d4025803702c20a6c9ec83d10006002447f88fb114246bc8a0807d05c640bc2c983a504d243ec82482c11ad20ff468f403f807e3ae4404907d02ba0ad201fc031101241f401b8033007e416459b835b00f602e4040902f0eba021c16690fb216e2a6c877872f01a6450412688fb13320eb4465849b0eed034e0188809007e2cdc03d8033008a260a043c081205e01ec02e880920fa00fc82c835b0f262cdc0188045006e00cc8ec92170b0e168c87d90ef0e5e09bc0f385cb044502060188237101200fc59b807b00560174022907d006e00cc70782bf2396539435e81c50b3a42dca958aef0d460e9423890e509a6412429d8c3880f7202401f90590062011483e803700663e3405b807b205e0afc8e594e527f607642c385a321f642dc877872f281a26644cf91af12421fec0d48aa1078a116420c84ae80f73e3483e905906b61e4c01b80310f92383470882670eba543402d83b113ea237447088e52002263c4198987127a43ec828912b216e1f3c2598605099e440444882710f7a3ee420c90a7209211740c384bf0a620fdc10586fd10220204464824b0d5a4b1c8e9403f80f600fc043902e807f00c419c8f49008a202483e80370066383c15f8061239653949fd86bd0b0e168c87d90ef0e5e50344c389050faa3e3401381c5007d021e018807b06723d24404907d006e1d7404389231f19021e404803100f60ce47a480b522e223ec83e8361216e00dc04385b921c9021e83e8033010d02d683e83610eba42dc01b803311d650248728f8d010f0e7c5a88157152901ee16e8031008a202483e900121f61d5c03d82bf216e40bc0438f8d016a4404267899922e223ac1ab90e5214e131411a40b58062011416e900121f642dc15f902f010e3e34061805d004e0d843ab8033112240f47dc8419088e429c72c892f08ba3eec9f988dd11ca0e7c2ff898f127a43948ae87d30fd214ec28b8bfc810f0d843ab8037006208fc7068e110ad2016c46e88e111ca45c44c78987127a23ec2679101112240f47dc8419088e429c22e81870fd20fdc37e870510221da4a0688810f9e215c2b982e1010225ec46088f513d60cbca50814107a902060ee81c280f7202483e807b02ae052c7a48a3f1f1901ee01b803314c101661648224807300dc018833f110e02d47a44037851e016403d8033006e3e3401880391e9204fc1128333010e416203dc0590062020403d833320b101ee0188059051e00dc7c6807b1d723d2409e8033010f0dcc0008a6481030a3c019822480f700cc112833e80b342dc0188059009641f401b828f0f9200cc70782b305620a6487d8eb9205e021c8e5944f0eca5394a1c83b30d7a072c2cf84750d45016683e828f006208dc0198b3700b23ae485b82b3053243ec8179581200201848e5944f0eca28bca1c81cb07fe0d0a02cc29d20f900de1478031006e) (q (ReplayFast.packedGroup 6 0x507202bc4db09b210242994007817e18fc06a930f0ffe03f400387e502aa06a408586cb0dae1b642e3816d0e9646cc2bb8ea10676082c38b858100b21db4096824d02b6015c1d68035112e136c26c91170a66190428c8af506b904b63b6863f0b02187c9878155017e46cc750812d04fe06bc01a84db08d613620d7c63f261e055405f91b30c3e04b40d480310eea019c750882904ae06bc0e7944707fa11ec71085310c8200247758821198d04b6a2283a5025a136443e83e080b318fc02c420b82da02fc31f80d5261e1ffc07e80070e9615dc19d815523663a8408585c70db21b5c41487e520e6082c16c86db0061082e105824d04ae06bc00e828b286a49ea105c0351912102420681af049e53da0d7c02900ce18820b6c63f01aa1ffc07e822902da060c132416d81aa1ffc0d1810b0d961b4407e8229015e1b5c8d4863f0fca05b42c0861f035e0b6ca2241af8c7e1b5c0d781830391068e73b82d5006105b608586cb0ffe18fc06a86d90fca1bdc31f86910d2a1aec0b6861e82171ffc07e88290fca035498781550c7e02fc89a86190c3a1a4434f869d0d2e042c2ac90730346205465d8a3b2ad23a8401a820b045202bc907420b849a08d401841a38c7e44d43ff80fd10521f9430e810b20e618642c186970d3a1a7c34881a901aa4c3c0aa80bf04160cec8d98ea1041a068c33b80310eea08c411ac6db1c5a1d6c1d283fe846300c40d483ad1082329486b41a3849a093c01a81a31cf2102420684d9024a430c29942158eea3b1a106c01f17be13a427083ad1756095c2018e208347207471081a326ee2102105c7e50c7e187489a87ff01fa035411480af04160b6c018420b851e45d473b410b817e18fc06a930f0ffe03f400385770e961d24105810a800f05543cd85d704520edc8d98ea11c86164400340fd8fca1ffc06a930f0c7e02fc43680fd041a042c0258e5f0f32278c30e420d815e4c7207ec7e50c7e03f430c86cb0dee03541a28215261e21b435986bb29f20834024850c821b00fc086420d8d661aec22b820c842b1f9431f80fd0c321b6436580d50ffe0d1410a87170dee1a5435d816d85b605b2106c1b307e105b60188e771b1a45d410f820d139503f606a87ff068a08c410a833d0ab218fc348858120e652bc30a85810d2e1a7434f869105b606a498781550c7e02fc01880fd1cee1dd46c68e2d1b820244004807709aa05b40628cd4846308e49bd8e770061085631f87e519dd035631f80bf01aa01043ff87e5037208549e28ae92442188210ac63f06fe06e60b28cee81df03cc348938e81ab18fc56f8215008a1ffc41487e501de156407480090c7e02fc0dc822f049a0eb44208231003e03545ef831b17b108c631f81a904360022117c0a900ba04ba10dc04519de0174054824d194a210424842158ffe1f94077855901d21ea431f80bf045201940578adf19de06e402e91571f76080c13282152422085e27b8cfc842b49aca4d421199f209ec67b40ef8c7e1ffc3f28cef01de1d2c114820b815e0e0a077c63f0fca03a400480bf15be11043ff84910aee1e6c1db81a901de21541fa40e98c8206a4105801f01d1082e0d480830c822c9a0fcc0f107ce385a0cecd8b0bf2067419481f8833b17e46c5819d065a55647204205847254440ea8e2c83cf0884260859308a90796298803f0809078e04f815483bb089419941c5853e0ac480d410b8216070e2d981548313063c0c4806e8147028c0aa41af8406149460d41a983522ed20d6c9fd006106a600f8bdc8337093416d4199a9a2355c3b287450e4d06466d080f082db3b0475b84b71d1d05a603b8030829f13ac0a7415582aa2eb20b0d3571cf105661f5803082ab007c5e1414f8f5e000a018c0311681050e83c8e950b1e41da09ac041008a037a091c02b20320aa47e0410b9a064ebc2c985391d41021e0438c6b0451021e8658417010e432c20b845a810f09540374039807211ac043410981be32bc1a440fd8cb61c5c17a8e7681eb4eec2d0818280fb037c59b818320020e2a03dc07d00f6000a040c0f50012020407e87f3136a01f41ec9096810302fc40486f5011e0b5c10b8135020e00940828080820f007c6be40fd817e03f400f91a517be13ac7a240fd804a3d747af951919fd03d61f68809166d00ce0d68623001202fc07a863301de08dc3ff8805044a0b2415e930f2366473c06a802501a6041c06380fd0c3213dc9a288410b8e11dc01982530cf600a4094861e820f160c34e869f046e009406980c709ee11fc07e9345108200cc12981230cf600a207ec0d904be3d3207ac62308cd03be3118009017e2cdc319879f0aee18f48d991cf2a0631e406980d5818a007c67a40d388162abc412854c818b02fc00f8bca816b431486785d508c902ce48f8666810f095422d40819db63b9c1918ede80fb01f49818f4480fb0cb4717407ba12e0c847ae406d878e32ba02ccd2f0ded015e2c087e0807f2dac261403b8f1e12a201cc46b00dd00de4d584f2806713dc26984f88063007c5a6402d840a334a015d39f20f60a447fd4003800600cc536800300660b9a004c2e714d9000e004907d006e00c4004907d000643fc0158611005900ae01c8041006200240da800321fe00cc01d8f8d00ba00ac9e2942527fa07fc32283ab24224a1201dc009029641f201cc0310012) (ReplayFast.packedGroup 6 0x13040b385930b1e33bc3f783128017015c0538155007e002c36f863f017e06a435680250c82060c04183eb07d22cd459981fb0062216441287750b75009600581a900ae029c0aa803f0c7e1b2c89a8007017e00240128b37015e0994072824d04b200c43c5877502c10396180807a804b00240058057014e055401f80bf0dce4a7436786cb047e001c31f8001100a1fcc30c869f01ca087c27b80e900620f9cb20808f00660194737802500ea3d7458b87af161d03a60538155001606a435680570dce18fc05f94190eea06645e58bc5107233da072c805000200240538155001606a43568057007e02fc373929d000e18fc0e4808f07ce00c4a0c877503322f2c5e28c8b19ee2cac28f883880af00fc00586cf0d96001c31f80570c3a186c34f87f3043a2cdc0bf81c880af011401f863f00161b2c89a86e7046e001c02e80e9059a0b24072880b00ae2cdc3eb8251049a030c447872704ca21045fa8641147a14ca074c00b0352011405381550dce1b7c05f803101521dd40cc80830c821c646028b350b2e07ea053c0bf00161b9c94e86cb0c7e15ec35c92bb0fd616ba01fc0bf00161b9c94e86cb007e44bc9e2863a807f02fc31f800b0d96055401f93c50c3a1f2405386410352020c5958b3516662d6c0fd40a78c7e002c36580bf009600fc9e2861b0b061a7c34886e701e203b470b80a7049a2fa40f7403f81d200fa089c1a901062cd400f8b26807f002c05f804b0d9618fc07680b90c361a7cb20863f00161b2c30d869f0d9e1052005c0bf007e04640ad800a81cb00044bf400b80160394003863f0226202c1f38119001208fcabd8031035252dc0aa8673015a0c9caa74113823200fc003812d0252049405f803f1cfa1f6c3eb81190016223c0898264825b001c0e481258fe62cda08cc00b01ca18fc00380bf131a1f2408681a8822708dc12c82571cf231da086c64115be52dc041815516562cd45998b5b165d03be49c9270801700fc05f800b022604b4005803f01ca001c31f805707d605ac3e1930f0dee0554348808f24ea1f1a005c03f01ca001c31f80bf0446015c11282c9261e18fc00380e5007e02fc1118057044a0b24005800102aa46cc04790430f4a132c231408f9d420fb423c858d0b260dd47644057901626d459b403f80ae03bc1bf80ef0012015c07280070c7e043440587df007e08dc59b8119011e32ac3d284cb008a1a7c2c18c9f039103be02b863f021a02fc0bf886301de1bda02bc0e5000e18fc086880b0fbe00fc05f80570c82575c8c68009024a00c419b944b05f21b6ca5b8e16824b00fc02b82030c820394003863f021a202c3ed87d7046e02fc128824d049e31dc13285c701da2cda02bc0e5000e18fc086880b0fae00fc11b812504a2093c02b861b069a3e5a02bd4b7007e0394003863f021a202c3ed8237024a0bcc1288cbb049e09343eb87df017e1b642e3861300ae019498d816d1082340451e853309ae10346268491001105b611b8a3b102607f48a78daf03aa14ca092c0e5000e18fc086880b0fb61f5c3ef803f046e02fc092857b0d7244bc2d7929d0ea246043938241080614cc6d7412581ca001c31f810d101600fc0b6957b02aa02fc33b87df035200c40cc81af0fb61f5c11b863f024a590c12c954519761c9c36c933500ad06be31f81808333007c06284a517be559c5ec416d82aa0434072863f017e00240b68199130200c20ccc00902aa001c31f880b0fbe02fc0b0803082db001c05f80452b7e03b40e48b3682c301dc74d941907820f2c645410d807e039431f823f017e0ee4000810d02aa05b40b083e906660f9c0048677035200c43ba8077033206bca4086d90f8106beaeb918d015a0cdc756419982aa0024018807703521dd41d6849f0576239c4e681992bae13fa0ccc1a910b655cc2668d0082c318fc0b08007000206643f9861d00661e941f64161833218fc01f800102da02fc08691b302aa002c07280070c820fac0b08013008a3a840d480310eea11e454687a50c39058611b826104ba1c3410394810db205820ccc63f02da002c05f804b124e0cfa0b6c6d70f8100fe3d1803e821b1fcc899403f81ca18fc003880b0fbe1f6c01f8b37295247e201fc0e5000e18fc40587df017e34b401f80f10c82079201fc0e5000e18fc40587df017e05b4a5b8155236619dc0d480310eea043470b86410a6200fc04190e3220a421c2a28c04821b001c31f880b0fbe0664320853102190666018800900ee4b9474d416da96e093407280070c7e202c3ef8d2d0fb602fc0aa91b3006a3a84519836b16da03f600f8b7881cb18fc05f94b701ca03f42e3816d0012066416682cb0232012c07641998e8a1e2c97e87630c3d05b607294b70e8a18fc6b7878b07d61a9207ec63f0fd61872072c7eb296e03f431f80e5001205b40cc806501862b7c37b957b100a1a4493a82ff2b0a072413281a9137e093410d8337198d06660b68007100a2cda0b6c0e5017e056e025937e81cb18fc320957b0352020c0728b26825b012c079412583522ee442483ad017e19dc18284111766223498a40fd800e18fc05f80010fbe02bc59b80fd226615ec35c916b2b5903f605787df000208dc07e810b87620b040cc40fd817e001c00080af166e1f7c31f823700960494010811f01d9001e3fb800681ab07f4037405985b6)))) (q (q (ReplayFast.packedGroup 6 0x322007c90b04661e447a380371ece54747768425030e1fa41fc84590e0e50dca2282851ca23b9402a802f016e003a07acf470972106407788ed11de242c49984f310e63d9c2258f392c2a3bb2077c37106de3d941d48ee48193089419f8f4703ba3c641a08f6313b23d9c439873301923d4425b84f3126e034e4d7912c819308941c68c2308d61daca228f6522c23b9205ac225015f0cfc04ecf39053e00c204dc4331e71011647989af044a0cfc0ee8f1906823d8c022805d2a0a02a435e8097013601fe477893311da242c7a3841909e621cc7b3844708963cbc79c8eed030e01fa04dc0451e8e4f541318f670e5221cc89640979e8e12cc25b84b91ea23cbc1c9852b152607ba049c7911e8e0d4c4c989b1096e3b941c98f5080ff11741f9407dab021c0c0f840658af60552031c6b902a900de213873310e600dc3d94027a0a641542c7858d1d12415c80087f700b1002e0d4800b00c6194c0038027013e02740aa85850e3e00c438587630eea0194405817107d2403c6c540658016018c0038027013e16143b1809d00621a7c34886970d3a23343ff8e1913f9009e329800b0d222b7c031869f00e2001c0898beb1bce03dc0b5802702aa161438f87150ec6202c18187a9137e01f2013c16b0d2e1a74348859f014215f4018864910163864722400b847602fc0138c6702ca002c04480651ded002e329802700164c740b8880b02ca010405e823b022611349dc830301265342032d3b90225009e32980710476001c05f8adf004e1ea43ff87f7249a05fc07b805d0186455c09c89bf00ca055403e809d005a00c4a228d6a80fb01f45d9801f17b101f60d48007017e01f400f884900fe18245878cbf092a084203fccf317a22c446608495296501f65e5860917a5019635c85ae804f002c32981a915be001c05f80c9047601941f4817f01be04d4405805d018603d41669581004e1dcc09c80310cba07fc96f81cd00fe064c36f86f3213a211c03e80c5094a015a03ec1a91766460c52740658ca606a456f80bf00fa05ac1f588050062025c38682fd00ca575c0894097a01e362c3ba81550d720254a21406595be02fc17f801327424bfc35c85af072245cc3a6843a80af0df405a400b80161e84329823b000e02fc3f287f3022604d4983817f022a009c6e880c3111e19746c086f3213900960d4801f17be4d2498a8bd8801708ec05e804102ca07d42268112800f02fc31f80070016009402b800900b2019404b83e901be05940dc87c90352026c30d86cb0219026e0d48adf0c8215ec0aa8c0701062cac59a8b2f0e3203bc65040978c7e015c00480070016009402c80af017e319c3d280df02d61f0202cc34902e20d3a02bc05702aa15ec09d80250016001c31f80bf012e037c1a780592af61fcc86d40978d7215ecad6889a80b304ec012800b000e02fc02c93a7269e037c4028007001602fc09d802500b24e9c9a780df0476015c0aa86b90af618fc2d780472a0a1fcc097405980ae055409d80250016001c05f809b0402034a02bc13b0b0e0164032805680b300940058007017e0d240fc834e80af161c09d805703b20094056800b000e02fc02c95f507ce037a02bc5870276009400580070c7e02fc02b8059012e385c06f834f047607243f9822f0086242204bc09701a70f9c6e240598016001c31f837f1416037c00087f30065015e2c3813b2bea02b458780df0c56034a012c0ff02aa40dc0128065017e06a45d980570ee60162053cbb3035201665dc80a7176d015e02b863f004a016434880af0fb647e40d4811d0d2a1f2400580bf03461bcc08681c905be5262053c8c3104a2124053405980ae1fcc02c411983521ab43ba88391765016602b80590d2e1a7434f8025015e002c3f581a305b638b202cc0070016047406f80570c7e0094655805901c6190408c80af0fb647e417887d7206e08ec3f581a3024a04a44208753080104a63f582db07f624ec3688daf08ea0812092c533128a0a3430d806b0da236bc21f86a280b3001c005811d01be015c01280af017e36fc3f58059034504763f980568233015c07f9037017e1fcc08e40ff80ae40dc00580070c7e02fc2bd86b90c7653244dc80e5809a037a02bc0ff00ae52dc0aa4057804a40dc31f806500ae07245d981a9015e001c05f8bb910922edc46180e5104a13dc05393670ee61dd4405803107ce118c82140ff804a015c0e4903700ca001c31f80bf0d961b3c30c92bb0d3e05545da821f09ee03945db40e98a2634140d3802881cb1ab45d98bb91072031c3b9877510160f9c01840d394160f9a053d2d30aaa2eba02bc0570d964aec0aa86df0c8240dc0128065000e02fc0d48083180e2cac59a81fb180a1c64551884913824b4c4ed8773149a263202bc0070c7e0094057890d0f4a26343b981a90c8240dc03280bf296e020c6038bb3166a301438c88c30b2d009631f8adf0016001c1a7863f017e0094959804d0af64c12012c00b000e0d2431f863b02aa20143f9802510822c040f384190c7605540058007069200041a7863f017e0fa41f38009007e06a46df803105121dd410a8faf1cea39c407f8ed2804b002c0038349100a18ec0aa863f017e00941f483e7001200fc0d4803103321dd476b80d31d9500fe004816902a9009631d81550016001c110800b000e0d3c1a4863f0402) (q (ReplayFast.packedGroup 6 0x50a02ad0530b1e4152019c0550ca600ca02ac1830067002402a815d0066002202ace951c920f2406780bf175d00fe74a809d20f500ce0a88f20805b056400380bf00021fcc3ff803107ce03c4019808080573a5c791813d1ef500660bc8018803b0cc41cd8019990a0022009c013015e004c00e8067036a00c405a801902ca02140898027838e00da00cc031255a009c0338013006200aca3d80b5036a00744018ec51c0a370c0c080e7005a0064014844304d201a40d48083165a00fc35e94c9035652fa01fcb2b047e055431280a8805b06840f5402b805a0d22013c0310026019c0138349005600b69518803016d009e009802701ba039c01880b500ce06d400e8339005a200c3f58e05095604440d48083007e059404f810a807f2cac9978d0524862cb435c80eb165e52340aa402d80624ab4015c01300ce06d400e81730956044a013c013006202d403381b5003a000c0158ec504ba1f0c01f8173013e055402a830d004e02f4016806c807f00c40158ec5255900ae0098031016a019c1a480bd01e6192c01580b700ce00c400980b5069202f4079864b005600740da854f02ca334c04f8da50ac21d040d494d11aae020c5f08073021100ae1a4802b23f6202a009c01d0026010401f80bf087900fe0098009017e4f1470b864d007e016c03f907880b7058c0a68f78807f041c00380bf00020414a308f88802700c4004801d00b6004c026804900de071c0038061035204c40aa803f0eea17dc489406f93c2055403b81a90eea3adc4028803012d016e018801d001202fc00380f117f603b405c891317ee20240008805067e041c02d81051ca9007605f801d001200c44e580ad01e236fc0378013004602e448980370002201419f81d3050a17e2037c1a9001203b4889804d23e201840aa81990eea029a030c64d0b66024c402809a80b7057c7fc82af21e50146049809a804b04ac18f858f1fed007601880af003a05cc40192ac803b02fc00e938d006202bc05a807900ce06d40128113255a03747ed8a85006e02240308155206a01549e7805b016240b2012c0bf003a00c405780b500f2019c0da87731ad201bc0c080ab1ba2046c08a821928623bdc02887450fd62b7c01781cd04da064c06d83371d4a407c0129233217102ae56f81a901062cbc5958b3516661b94a1e406f806202bc05a807901ba019c0da806f1fb6044a037c0bf003a4e3405787eb150a308401880b500ce06d406480ab28aa044c0aa8a850062358c27b81a91c9e06646498119192900760378803003901be01880af016a01e406e8067036a4a8c0158113150a018402fcfdb006d00760578067069200c405a807901ba06d405b801d00be07547ed81d71dee063c037401d806202bc03381b5016a0d2405b8a85019202ac00e8adf0c06588c21d40c98ee602242d680370352020c56f86f7165e2ccc59a86df287902de73d8ab5030102d6033813500964a8c73d834910062ad46af407980ce02fc05780791aa606d407989e3017a0d244988ec5022600dc34a869f0d42194c6e185af18b101e63e1804d00f20d22057c03102e2202440280ae81630acc150901880a3014468589c2815b48d4056921f1b7d02be0228a23270d02a685981c51cdd02762c89076805700ac091902c813741e40af8e94812f050c049c16302ba3ad203fc14b1f11019e3fb87ff00fe019c018407f985a3f5c83d8031055a41aa033c7f700ce1fdc6168ffb05663fa2033c031054a0aa485a405ba16242cc2c690b480ab41e483d858d20ed01162d98ea102a900de9dc8c60805f2b7c1c8400f801e08943e1802f02ea05c461685b302aa3a8402280550b1e443c18b803720c1015600787c3044a00bc0b881750b6605547508c2d22220c5c01b9062808b003c112802f02e230b42838037800251ea017c00f0f8608947a38f57005e3c6401b8e512c9a47d45b081770e9e3d8c5b28f670b9e21cc5e44037805e3c648cc809d1e1500be7a3800f0f860b7423c91f51ca200dc7ad85b3005d00de0078f4705ba200423c400f867e003c7a38045006e53ec0334045801e0eb201bc04f1dda00dc7a3402f8a520552007c33f005e3c2c1f4800e805f095c199833f1e320d047b187911e8e00bc25c8f2f13b23d9c4398733008a3b944d880d311e5011619f8419008a05ac0578e50805f10640228333067e3c641a08f630f2201fc4d88ee502d600ba022c3ad04ae0ccc19f8f1906823d8c3c88237016a3944022805500fe26c41b495c51dca3d44058805d2a0a03e401481a11061015619f80b51ca20ccc78c83411ec61e447a384b91e5e27647b388730e6644b44d291af13623b9402e950501521af404b4045867e0eb412b80b51ca20ccc78c83411ec63d1c1a9809311da23bc03f804511be24cc25b84b91dca3d44797805b072a27647b28f671e721d74a04887304e6122c27a402f813a3942007c225067e3d1c0ee8f1906823d8c0078f51096e03bc4778933005e3cbc02a80c909e6095c4398b7d2bde3d9a02acf4700aa019e04d8f6680ab3d1ca8e8eed006f10c479c402f9ec63c647a38f51096e0fbc07a84d316fa106c79c400f844a0cfc0ee8f1906823d8c3c88f47046e00241c6802f1e5e12e401b800f1ece23b4a8e94db2b8a3bb405880fb084a3b941d680672c06095c1b2402f871a0894143841904ae) (ReplayFast.packedGroup 6 0x2c1688047278607cc2b086710071002e0118053001500ae011810b022600d401580472786025c8b9880b0bd60152015c053034600ac92c804d2ba500ae085805301be08a419e839f005500d60858ade8047042c029803300460e640324033809a011c114839b0055008e01180ed0472042c0898053004e00c413c82770e4e196c01e803500ca0bb4175802900a2062c2ef8029031a45cc0198cc50759019656f810e806b014c013823904f21c9c32d827701be08a417682eb00a208249d48065075a00d421b40659076113a028c43b03fa1ee4065402b863a0142011c0ed0472042c0898053004e00c413c872700560e6411480e7004602840328815022901961d283990452013408980e725060194087823904f21c9c32d81110175045611c82790e4e206c22d4023809a4a0c11c810b2816008a015c10b00a60454026804704520e6c0158050822b08e461a403d80a6206c40a803d036d03b611c810b022603b4018827504f2144465d8e2881db03b413c803081db13dc11c810b0226014c0138727006209d413b887d05d6134c65d840d01da08a2089c7490e86202a05dc04d281602ec2e441118cd619b421d410f86921f74114401d803a08a2086ca41164d042e40480b1017e014c3fe80bd81be0d2402680bc819f030c02e80ce8213089c59340538ea2014c08480bf25050426022802e820f06a441382fb1f6a42ec274888c820b39e46444023804602b405093b9016e01dc01440ff800e03ec062801f0c4e2f4a07dcbaf0c4e2ec207ccab107c503d60038bb081e700b435b809681670214051819a8157020c04280aa804702cc05680c8802f008c00b940b105103c617580d681c726fc06b4019838e048401680e31a0a07b40d3940b254e0062071c1c7024200b4037807301c600a2077c86901ad03b6026867881d72ebc3128bb081cf0d242f78228817b02f4a0540e38342061206ec0410396075405280a080ab018c02a86f681b702b4a5540ab8156066a06cc0610385035e5d5801f1739035601680b503d90196032861e81a70254994808e814b04ec05240cf827604ca004c183001103260bf8008816f0604004408981120022041c083001101de03b8008816b078c00440b387b60022058c653001102be08f8008815b046c00440ab87ca0022054c1150011029e087800881430374004409f81c60022002c00500110036378800c813b07fc0e6401d870a007204dc23b0a05026620f833a812f161c2b640958b6e0552049c5af02a9023e2d88154811b16940aa4089812a0552043c59b02a902163c48154810702840aa40818f02055203fc78502a901e62d3815480ef02240aa4073811a0552037c09902a901b635a8154804b13ac012406982aa454c00440678d7606a431b841080c30554327800880b7219420840598c4e182a02ac64502a900ae0158055028e054c77040559c96050472b405182fa0022027c553062a0c841848f16807b07848748ff508564292013c2ef004d00e63c1878701aa158201bc00122da2cda019c7b9050610ba016c6bd02a9009e1a485d70e1a1c5418387210e3a36840138797045200b48f8883d087500b63ee804d0dce249a013c721004e08a41a487970316197438e87150bc231ac8394027805a00cc39083490e3a1c54839803d04520124390802d1e1e0ec401383490f2e1c7438a870d060e354c23680870516388432986e708263c4c62d4033845201241a480e70bde074476a93c9036100b61a482290e3a1c8438a81910bad009e01e82290692009c01683b107660d2401c85d6805b4f1451f860c804f0d243fb801b85b600c4007c34b0a5a2b947cd8e7080170b4c0d6400582261ffc00283eb006200041f4800f100a006c00583eb07d20004007801b100a00140188439033d006e60591e1231a074c613400b80160672008c6ab0165003e00283e900b208841f58031100a115415b86ec800b0fac01883e9000a03340ba8d0b08fa003c0aa8775035100161f483eb0f8600040028247167247f4634880900a10016402801102d600b40f587ff022a05bc1f483eb0f8600c400080550b661c540aa8289011e00144ff89bf03520cdc3ba836280230044400887080230fac1f480110e1a006a008c3e907d600443a7801ba3de009a008c02d046e00041f483eb08a200cc13087450022006a019d2b5004f194c0bd401ba772374401b802703a6117c19b80d880230fa41f587c3046e0004008801a805b0fa41f587c3046e00045128481088a013c4488261024e1c3402a805b0037006c17f844d09ca00940018653011200b401983ed0b1a055202dd3b9009e1f0c11b8027239e06c202ac16f02d61f1c028c5b3011e0552022c64d02a900ce7a1831920a500b682b83191e8d00960168025006620240224033900a0092016c02500660894147802c80670094019805107d61f0c1a7865302f6302c0188805033901461f5801280671ffc012c033004a014402685ef01e203cc6e18033004a0144326886c80a3014432980250fee0112028c00900a200941dd8032804b00cc1bf80bf0ca600cc012805510161e24009405580aa0d24329845280ab0094329803300aa21843e14055808a4cf476240258ca6000c0198155004a012c8d98143061a101c02a8e88804b055401980d7025600942c993f716bd009606b8003004a))) (q (ReplayFast.packedGroup 6 0x16c004802d12ca25a44ad89e9228e3b3ca4f879f171e13dc0e580ef0022017400a826300da01f40258ae7006d00365dc8849164e025c00686870cfa1a0c09b4019802e002400d89e5146202fc0008003141e0014abd8055082206a400c86df22ee0eb200dc00900062ee4abd80550d9e47dc60c8b8e802f02fc00280010026000c5d780071762005c84280e12119005e05f8001000a002c02987e50179004e05f8381009d002605f8003175e00140038bb10b7a2ee402d8acb15be089c5d981a9164e21249398b6d0012018c37b84110d9a1b3c60c8b8f00f621e413d87af00f100260ef813f03b5000e00f81a9017e2f2c002822d15b210443728003000e2f4c081822b166a004c022810b20760024356896512ce2f6451889890dce14dc76a83ad103e45dc95f80e31735004e05f8013000a2f2c0038bd30c4e000c1e1803320f1004e05f8005045a2b6435d841104562cd40e38003000e2f4c5e5862706a61ffc0a783e70062129400984e101c6547c5cd8df7057201148114013802e071c35d800706a600144048e090fe6004c26492b1019e4e2a00bc1c70d7620246f34009817e2f2c37086090d4e15540388075022e19947ef8ad8800703f40018005045608b400b80550035000e2088005045608b4270800302ae05741e585470062005c79880090037007c59a4017803e2b62004c0bf000a002400080170d76071c6cb808b024200d41d6940b0616012c0248428800702fc0008005003e031407f8b3515b241e40e3804502161ff4401812120ee000c01f85d5026a502c79040158da61b5401e401181e200ac0e5806d0181002605f8021002a502a002c0bf007203dc01180050162001c56f801f03522f2c2088bd317b228b441286e508d22cd405380ad0152006c00480710c1202d40448ad9003a00a42538197075a02740c980110d162fe200dc0bf0072008c00f81a9082202c456f8bd9000e2f4c5e58005019a4f147d580250026021406c802f0035009605f80390046007c0d4841108d22cd40538a2d278a009404f8fdb01622b7c5ec800717a62f2c0668fab00d21b3c10f80a9005202b427084e901c60eb45cd9583013900e605f8023000a01045168bcb0162001c56f80c9035210445e98bd9019a11a47d58b35007200ec27580128083007c011403b800a018406480b70082028403b805e807300140308083016d00ce2a1906e804702fc01180cd00662e3c5d780b1000e2b7c0d4841117622ecc8c18fab00d21b345dc805b00722b2c03d887924de57f413d8b270a361ebc03c8b6c807302fc019841101622b7c5d988c3000e2ec401180cd03522ebc7d5806300720eb45dc8a0f000a02d405b80b900760f74afe80c701660f8a01dc0a901d100e605f8bb903521aa45c7884b175e0bdc56d9313264a2b2c27b804707b9008e05f8baf000a00e41d680b1000e2b7c00480c908222ec45d9884100e203dc30480b5004500e601c80bf175e10443d78033000a02c40038adf0012013c0d48bb301d6020c04c803a807302fc5d780330072014c12680b115be06a404c84111766015c3d4803b84f62ee201cc005007202c406f8adf293500e605880050822037c3d4822900662e3c00480c9008607cc0d28bb30caa00e400380f10186504c10b8086807302fc07b8baf0dca219c03580ad015e2c9c5d885bd037d00ce05f8baf0066038c0e98bb901b62db403280b1000e2b7c2088bb111862ecc03381a910924c044f289e714622624a7491771c7e286c1d6803b015600c2019c0bf17722c9c04781a9175e02c40038adf08222ec45d99183014a02fc03486cf0d9a018c3548655082202c456f88c3000a02ec92f85710066026c05a81cb01aa002402480d28067212456d83ad0066052401c40bb8376083c0de8067013502962de85730425023e0d480bf011e2c9c3788baf177221aca7589e501622b7c20885cd1765026607c81a880f731fc5658495171d013e05f804f01a2026403d409ba8fa2b2a049c0630125025e259810c812b041406b409184b6035a047c4b3061d023604880d6810f026c06b40799c52035a036d63901ad01ae259920e80cb12cc604405d960e035a02ad5f701ad014691c80d6809b39e406b404791a6035a01ec4d901ad00e626b80d6806b12cc207403387f6035a015c52301ad009e29380d6804706cc083401d80ba029c96f8028801f018c047400b8002042c029800b0046003c02380331ced003e08580231016002c029800f004e1dbc0158a0d003900ae0058023001e009c140828f0216044c015807901e63e7a015c10b0046044c005828f001e1c5c029802704fe00ac3b682810ede1c6c3518035007208a407381890052028405281e9152100e602981891d4500d60858023101615e4926402b80a6197432b8ea3021d009e02989fc801f008c005805313fa042c0898053004e08e439380231016002c147857922e64a0c036800f0d3a213ca268094801f042c011880b0af200ac0899173250601b4029802704721c9c32d800b0d46021c007402b8216044c8b9928300da014c01382390e4e196c011800b051e1a7c350806b05ea025423980dd039e08a40f9827c804702fc011810b0226014c04087f701ca4a0a011c00b051e042c0899405011a014c3fb80df009a1bdc2f686e722e5002e0298027004600ac1d783b50062) (q (ReplayFast.packedGroup 4 0x2e3c02d8045001a2c9caaf8aea801b02fc0048001008a00140018baf1772001c5d8800b171e1c445b6800d00aa2b2c03a8411004e014407b87230c1225945d9895b032a1764048400d817e002400080450006001c5d88baf1772002c5c791f713d225a439189e51462001409f814512aa2ecc0ca81a908220eb43729176801702fc0018baf000e2ec40048bb9000a002c5b6895300b225a44f4800d001e0194071400f817e000c5dc800717622ebc002805b0d1100365dc8b6d0f9a2c9c1a883de801702fc0018007176200240008bb9175e002c07194ab183221ac07b81f7008a1c8c20881a912ca1b945188c7b22ee2ecc0ca83ac801702fc0018baf08221b940038bb1000a2c9c08085bd001200045078045128225944b3895b12ae17640078acb035200348e4800a801f00140018108801700440184009817e000c002800701f5000600180090002001c5d880bf00062db45d78bb9000a01644b489e900b64f1c27b8515008e0d42000c00301ea02fc00b80050002004c00480031772283c5d785bd00322c9c08084110352372437287c90016003407880152ac215c4007809300de028c039807f0102013404a808d07de2e3c1f181c0802b02fc00280010026000c5d785bd00322c9c0808a0f002e06a420886e5001a03c45dc8dc90f92) (ReplayFast.packedGroup 0 0xbf000a000c5d78bb9001200040038bb10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39344 : (runProg 6 (evenMask 217) (s39344,get4 s39344 0) p39344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h14 h16 h78 h92 h94 h112 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u112 Z3298 112) 120) 128)
  have u126 := (R u128 (R u120 (R u112 Z3304 112) 120) 128)
  have u124 := (R u128 (R u120 (R u112 Z3307 112) 120) 128)
  have u96 := (R u128 (R u120 (R u112 Z3310 112) 120) 128)
  have good : Claims4 f s39344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z2882 120),(R Z7459 u94 94),(R u1 Z3 1)⟩,⟨(R u109 Z659 109),(R (R Z4136 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1286,(R Z5258 u96 96),Z1286,Z1286⟩,⟨Z2006,(R Z6558 u92 92),Z2006,Z2006⟩⟩,⟨⟨Z166,(R Z3234 u64 64),(R Z7658 u94 94),Z166⟩,⟨Z981,Z4786,Z981,Z981⟩,⟨Z1412,Z5513,Z1412,Z1412⟩,⟨(R u43 Z2213 43),Z6802,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z309,Z3548,(R Z7792 u94 94),Z309⟩,⟨Z1093,(R Z4999 u124 124),Z1093,Z1093⟩,⟨Z1577,(R (R Z5776 u96 96) u124 124),Z1577,Z1577⟩,⟨(R u49 Z2495 49),Z6942,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3721,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1172,(R (R Z5118 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u107 Z1827 107),Z6210,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u120 Z2660 120),(R Z7131 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2949,(R Z7523 u92 92),(R u65 Z28 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R (R Z4179 u14 14) u78 78) u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1311,Z5319,Z1311,Z1311⟩,⟨(R Z2048 u111 111),Z6622,(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨Z186,Z3353,(R Z7689 u92 92),Z186⟩,⟨Z998,(R Z4836 u126 126),Z998,Z998⟩,⟨Z1429,Z5600,Z1429,Z1429⟩,⟨(R u107 Z2240 107),(R Z6830 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z340,Z3585,Z340,Z340⟩,⟨Z1109,(R (R Z5060 u14 14) u78 78),Z1109,Z1109⟩,⟨Z1593,Z5982,Z1593,Z1593⟩,⟨(R u113 Z2517 113),(R Z6973 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z488,Z3799,Z488,Z488⟩,⟨Z1189,(R (R Z5140 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1875,Z6338,Z1875,Z1875⟩,⟨(R u113 Z2720 113),(R Z7229 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z2995 u124 124) u126 126),Z7572,(R u65 Z62 65)⟩,⟨Z894,(R Z4566 u96 96),Z894,Z894⟩,⟨Z1327,(R Z5373 u96 96),Z1327,Z1327⟩,⟨(R u112 Z2084 112),Z6716,(R u112 Z2084 112),(R u112 Z2084 112)⟩⟩,⟨⟨(R u65 Z231 65),Z3427,(R Z7744 u92 92),(R u65 Z231 65)⟩,⟨Z1019,(R (R Z4906 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1489,(R Z5665 u96 96),Z1489,Z1489⟩,⟨(R u45 Z2307 45),Z6858,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z356,Z3617,Z356,Z356⟩,⟨Z1134,(R (R (R Z5078 u14 14) u78 78) u96 96),Z1134,Z1134⟩,⟨Z1636,Z6058,Z1636,Z1636⟩,⟨(R u113 Z2550 113),(R Z7001 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3849,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1207,(R (R (R Z5163 u14 14) u78 78) u126 126),Z1207,Z1207⟩,⟨(R u109 Z1924 109),(R Z6410 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2772 120),(R Z7402 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3078 u64 64),Z7613,(R u65 Z117 65)⟩,⟨Z932,(R (R Z4752 u14 14) u78 78),Z932,Z932⟩,⟨Z1371,(R Z5421 u96 96),Z1371,Z1371⟩,⟨Z2175,Z6758,Z2175,Z2175⟩⟩,⟨⟨Z283,Z3503,(R Z7770 u94 94),Z283⟩,⟨Z1063,Z4941,Z1063,Z1063⟩,⟨Z1523,(R Z5723 u126 126),Z1523,Z1523⟩,⟨(R u45 Z2334 45),Z6893,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z372,Z3677,Z372,Z372⟩,⟨Z1155,(R (R (R Z5099 u14 14) u78 78) u124 124),Z1155,Z1155⟩,⟨Z1768,(R Z6134 u94 94),Z1768,Z1768⟩,⟨(R u113 Z2603 113),Z7025,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3880,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u120 Z1234 120),Z5196,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1979,Z6486,Z1979,Z1979⟩,⟨Z2832,(R Z7434 u92 92),Z2832,Z2832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u120 Z2886 120) 128),Z7474,(R u1 Z8 1)⟩,⟨(R Z665 u78 78),(R (R Z4144 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1293,(R Z5270 u96 96),Z1293,Z1293⟩,⟨Z2018,(R Z6578 u94 94),Z2018,Z2018⟩⟩,⟨⟨Z174,Z3318,Z7663,Z174⟩,⟨Z985,Z4793,Z985,Z985⟩,⟨Z1417,(R Z5541 u127 127),Z1417,Z1417⟩,⟨(R u43 Z2222 43),(R Z6809 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z323,Z3555,Z7803,Z323⟩,⟨Z1097,Z5006,Z1097,Z1097⟩,⟨Z1581,(R (R (R Z5787 u96 96) u124 124) u127 127),Z1581,Z1581⟩,⟨(R u49 Z2505 49),(R Z6950 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1177,(R (R (R Z5125 u14 14) u78 78) u126 126),Z1177,Z1177⟩,⟨Z1840,Z6226,Z1840,Z1840⟩,⟨(R u120 Z2673 120),(R Z7139 u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2960,(R Z7531 u94 94),(R u65 Z34 65)⟩,⟨(R u16 Z783 16),(R (R (R Z4183 u14 14) u78 78) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1315,(R Z5330 u96 96),Z1315,Z1315⟩,⟨Z2056,Z6642,Z2056,Z2056⟩⟩,⟨⟨Z190,Z3373,(R Z7703 u94 94),Z190⟩,⟨Z1002,(R Z4859 u96 96),Z1002,Z1002⟩,⟨Z1433,(R (R Z5615 u96 96) u126 126),Z1433,Z1433⟩,⟨(R u43 Z2245 43),(R Z6841 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z344,Z3595,Z344,Z344⟩,⟨Z1113,(R (R Z5064 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1615,Z5998,Z1615,Z1615⟩,⟨Z2522,Z6977,Z2522,Z2522⟩⟩,⟨⟨Z500,Z3813,Z500,Z500⟩,⟨Z1193,(R (R (R Z5146 u14 14) u78 78) u126 126),Z1193,Z1193⟩,⟨Z1879,Z6358,Z1879,Z1879⟩,⟨Z2734,(R Z7239 u94 94),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u43 Z3005 43),Z7584,(R u65 Z66 65)⟩,⟨Z907,Z4600,Z907,Z907⟩,⟨Z1343,(R (R Z5380 u96 96) u126 126),Z1343,Z1343⟩,⟨(R u112 Z2090 112),(R Z6722 u94 94),(R u112 Z2090 112),(R u112 Z2090 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3463,(R Z7750 u92 92),(R u65 Z239 65)⟩,⟨Z1027,(R (R Z4910 u14 14) u78 78),Z1027,Z1027⟩,⟨Z1505,Z5672,Z1505,Z1505⟩,⟨(R u109 Z2314 109),Z6865,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z360,Z3633,Z360,Z360⟩,⟨(R Z1143 u94 94),(R (R (R Z5085 u14 14) u78 78) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1647 u64 64),Z6078,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2554 113),(R Z7005 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3860,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1215,(R (R (R Z5170 u14 14) u78 78) u126 126),Z1215,Z1215⟩,⟨Z1939,Z6426,Z1939,Z1939⟩,⟨Z2787,Z7411,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u45 Z3119 45),Z7628,(R u65 Z127 65)⟩,⟨Z941,(R (R Z4756 u14 14) u78 78),Z941,Z941⟩,⟨Z1385,(R Z5444 u96 96),Z1385,Z1385⟩,⟨Z2195,Z6781,Z2195,Z2195⟩⟩,⟨⟨Z292,Z3517,(R Z7774 u94 94),Z292⟩,⟨Z1068,Z4952,Z1068,Z1068⟩,⟨Z1532,(R Z5753 u96 96),Z1532,Z1532⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6905,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩⟩,⟨⟨Z383,Z3684,Z383,Z383⟩,⟨Z1159,(R (R Z5103 u14 14) u78 78),Z1159,Z1159⟩,⟨Z1779,Z6154,Z1779,Z1779⟩,⟨(R u113 Z2613 113),Z7031,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z593,Z3884,Z593,Z593⟩,⟨(R u120 Z1243 120),Z5210,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1985,Z6506,Z1985,Z1985⟩,⟨(R u120 Z2870 120),(R (R Z7444 u92 92) u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2908 49),Z7483,(R u65 Z19 65)⟩,⟨(R u16 Z732 16),(R (R (R Z4152 u14 14) u78 78) u96 96),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1302,(R (R Z5276 u96 96) u127 127),Z1302,Z1302⟩,⟨Z2032,(R Z6587 u94 94),Z2032,Z2032⟩⟩,⟨⟨Z178,Z3322,Z7669,Z178⟩,⟨Z990,Z4805,Z990,Z990⟩,⟨Z1421,(R (R Z5548 u96 96) u124 124),Z1421,Z1421⟩,⟨(R u107 Z2228 107),Z6814,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z329,Z3566,Z7833,Z329⟩,⟨Z1101,(R Z5014 u96 96),Z1101,Z1101⟩,⟨Z1585,(R Z5821 u126 126),Z1585,Z1585⟩,⟨(R u113 Z2509 113),(R Z6961 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,⟨Z1181,(R (R Z5129 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1853,Z6306,Z1853,Z1853⟩,⟨(R u49 Z2688 49),(R Z7143 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2968,(R Z7536 u94 94),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4332 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1319,Z5352,Z1319,Z1319⟩,⟨(R (R Z2074 u48 48) u56 56),Z6666,(R (R Z2074 u48 48) u56 56),(R (R Z2074 u48 48) u56 56)⟩⟩,⟨⟨Z194,Z3380,(R (R Z7734 u92 92) u94 94),Z194⟩,⟨Z1006,(R (R Z4866 u96 96) u126 126),Z1006,Z1006⟩,⟨Z1439,(R Z5641 u126 126),Z1439,Z1439⟩,⟨(R u43 Z2252 43),(R Z6846 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z348,Z3601,Z348,Z348⟩,⟨Z1121,(R (R (R Z5070 u14 14) u78 78) u124 124),Z1121,Z1121⟩,⟨(R (R Z1622 u96 96) u127 127),Z6014,(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u49 Z2526 49),(R (R Z6992 u92 92) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3818,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1197,(R (R (R Z5150 u14 14) u78 78) u96 96),Z1197,Z1197⟩,⟨Z1885,Z6374,Z1885,Z1885⟩,⟨(R Z2755 u56 56),(R Z7253 u92 92),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u107 Z3045 107),(R Z7597 u94 94),(R u65 Z70 65)⟩,⟨Z922,(R (R Z4732 u126 126) u127 127),Z922,Z922⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5389 u127 127),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u120 Z2094 120),Z6726,(R u120 Z2094 120),(R u120 Z2094 120)⟩⟩,⟨⟨(R Z268 u14 14),Z3489,(R Z7756 u92 92),(R Z268 u14 14)⟩,⟨(R Z1036 u92 92),(R (R Z4914 u14 14) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1510,(R (R Z5707 u126 126) u127 127),Z1510,Z1510⟩,⟨(R u109 Z2322 109),Z6872,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u16 Z364 16),Z3641,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1147 u94 94),(R (R Z5089 u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6094,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),Z7011,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3866,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1224 u56 56),(R (R (R Z5176 u14 14) u78 78) u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1956,Z6442,Z1956,Z1956⟩,⟨(R Z2810 u56 56),Z7418,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3153 u126 126) u127 127),(R Z7647 u92 92),Z141⟩,⟨Z960,(R (R Z4760 u14 14) u78 78),Z960,Z960⟩,⟨Z1401,Z5456,Z1401,Z1401⟩,⟨Z2201,Z6788,Z2201,Z2201⟩⟩,⟨⟨(R Z297 u78 78),Z3524,(R Z7780 u94 94),(R Z297 u78 78)⟩,⟨Z1076,(R Z4969 u96 96),Z1076,Z1076⟩,⟨Z1541,(R (R Z5759 u96 96) u126 126),Z1541,Z1541⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6932,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z391,Z3708,Z391,Z391⟩,⟨Z1163,(R (R Z5107 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1784,Z6178,Z1784,Z1784⟩,⟨Z2626,(R Z7086 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z3980 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1255,Z5224,Z1255,Z1255⟩,⟨Z1989,Z6522,Z1989,Z1989⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z7450 u92 92),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u113 Z2934 113),(R Z7503 u94 94),(R u65 Z23 65)⟩,⟨Z764,(R (R Z4166 u14 14) u78 78),Z764,Z764⟩,⟨Z1307,Z5313,Z1307,Z1307⟩,⟨(R Z2043 u111 111),Z6606,(R Z2043 u111 111),(R Z2043 u111 111)⟩⟩,⟨⟨Z182,Z3326,Z7676,Z182⟩,⟨Z994,Z4826,Z994,Z994⟩,⟨Z1425,Z5559,Z1425,Z1425⟩,⟨(R u107 Z2233 107),Z6823,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z333,Z3578,Z333,Z333⟩,⟨Z1105,Z5023,Z1105,Z1105⟩,⟨Z1589,Z5962,Z1589,Z1589⟩,⟨(R u113 Z2513 113),Z6966,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3793,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1185,(R (R (R Z5136 u14 14) u78 78) u126 126),Z1185,Z1185⟩,⟨Z1863,Z6322,Z1863,Z1863⟩,⟨(R u113 Z2713 113),(R Z7193 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2982,(R Z7568 u92 92),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4476 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1323,(R Z5363 u96 96),Z1323,Z1323⟩,⟨(R u120 Z2078 120),Z6690,(R u120 Z2078 120),(R u120 Z2078 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3412,(R (R Z7738 u92 92) u94 94),(R u65 Z221 65)⟩,⟨Z1014,(R Z4891 u124 124),Z1014,Z1014⟩,⟨Z1471,Z5657,Z1471,Z1471⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6852 u94 94),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨Z352,Z3606,Z352,Z352⟩,⟨Z1127,(R (R Z5074 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u16 Z1628 16),Z6034,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2530 49),(R Z6996 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3842,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1201,(R (R (R (R Z5156 u14 14) u78 78) u96 96) u127 127),Z1201,Z1201⟩,⟨Z1889,Z6390,Z1889,Z1889⟩,⟨(R Z2760 u56 56),(R Z7261 u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3073 u64 64),(R Z7601 u94 94),(R u1 Z91 1)⟩,⟨Z927,Z4745,Z927,Z927⟩,⟨Z1360,(R Z5405 u124 124),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6742,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3496,(R Z7763 u92 92),(R Z272 u14 14)⟩,⟨(R Z1040 u92 92),(R (R (R Z4920 u14 14) u78 78) u127 127),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1516 u94 94),(R (R Z5714 u96 96) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2326 109),Z6886,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u16 Z368 16),Z3671,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1151,(R (R Z5093 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1749,Z6118,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z7018,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨Z1228,(R (R (R Z5182 u14 14) u78 78) u127 127),Z1228,Z1228⟩,⟨Z1967,Z6466,Z1967,Z1967⟩,⟨(R u120 Z2817 120),Z7428,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨Z161,(R Z3181 u64 64),(R Z7654 u94 94),Z161⟩,⟨Z969,(R (R (R Z4766 u14 14) u78 78) u126 126),Z969,Z969⟩,⟨(R Z1408 u92 92),Z5482,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2205,(R Z6796 u92 92),Z2205,Z2205⟩⟩,⟨⟨Z302,Z3540,(R Z7785 u94 94),Z302⟩,⟨Z1083,(R Z4988 u124 124),Z1083,Z1083⟩,⟨Z1573,(R (R Z5767 u96 96) u127 127),Z1573,Z1573⟩,⟨(R u49 Z2490 49),(R Z6937 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3715,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1167,(R (R (R Z5114 u14 14) u78 78) u127 127),Z1167,Z1167⟩,⟨(R u43 Z1802 43),(R Z6194 u92 92),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2651 u56 56),(R Z7109 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4076,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1279,(R Z5245 u126 126),Z1279,Z1279⟩,⟨Z1993,(R Z6542 u92 92),Z1993,Z1993⟩,⟨(R u120 Z2878 120),(R Z7455 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u120 Z2883 120) 128),Z7464,(R u1 Z4 1)⟩,⟨(R u109 Z660 109),(R (R Z4138 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1287,(R Z5267 u127 127),Z1287,Z1287⟩,⟨Z2008,(R Z6562 u92 92),Z2008,Z2008⟩⟩,⟨⟨Z167,(R Z3235 u64 64),Z7660,Z167⟩,⟨Z982,(R Z4789 u96 96),Z982,Z982⟩,⟨Z1414,Z5521,Z1414,Z1414⟩,⟨(R u43 Z2216 43),Z6803,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z310,Z3550,Z7797,Z310⟩,⟨Z1094,(R Z5002 u96 96),Z1094,Z1094⟩,⟨Z1578,(R (R Z5777 u96 96) u126 126),Z1578,Z1578⟩,⟨(R u49 Z2496 49),Z6943,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3722,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1173,(R (R Z5119 u14 14) u78 78),Z1173,Z1173⟩,⟨(R u107 Z1828 107),Z6214,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2661 120),(R Z7133 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2952,(R Z7525 u92 92),(R u65 Z29 65)⟩,⟨(R (R Z775 u80 80) u111 111),(R (R (R Z4180 u14 14) u78 78) u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1312,(R Z5324 u124 124),Z1312,Z1312⟩,⟨Z2049,Z6630,Z2049,Z2049⟩⟩,⟨⟨Z187,Z3357,(R Z7695 u92 92),Z187⟩,⟨Z999,(R Z4839 u96 96),Z999,Z999⟩,⟨Z1430,(R Z5609 u96 96),Z1430,Z1430⟩,⟨(R (R u107 Z2241 107) u111 111),Z6833,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z341,Z3586,Z341,Z341⟩,⟨Z1110,(R (R Z5061 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1609,Z5986,Z1609,Z1609⟩,⟨(R u113 Z2518 113),Z6974,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z489,Z3800,Z489,Z489⟩,⟨Z1190,(R (R Z5141 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1876,Z6342,Z1876,Z1876⟩,⟨(R u113 Z2725 113),Z7230,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2997 u126 126),Z7573,(R u65 Z63 65)⟩,⟨Z904,(R Z4568 u96 96),Z904,Z904⟩,⟨Z1333,(R Z5374 u96 96),Z1333,Z1333⟩,⟨(R u120 Z2085 120),Z6718,(R u120 Z2085 120),(R u120 Z2085 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3433,(R Z7746 u92 92),(R u65 Z232 65)⟩,⟨Z1021,(R (R Z4907 u14 14) u78 78),Z1021,Z1021⟩,⟨Z1490,(R (R Z5669 u96 96) u124 124),Z1490,Z1490⟩,⟨(R u45 Z2308 45),Z6861,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z357,Z3619,Z357,Z357⟩,⟨Z1137,(R (R Z5079 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u16 Z1637 16),(R Z6062 u92 92),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2551 113),(R Z7002 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z533,Z3854,Z533,Z533⟩,⟨Z1209,(R (R (R Z5164 u14 14) u78 78) u127 127),Z1209,Z1209⟩,⟨(R u109 Z1925 109),(R Z6414 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2773 120),Z7405,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3105,Z7618,(R u65 Z118 65)⟩,⟨Z933,(R (R Z4753 u14 14) u78 78),Z933,Z933⟩,⟨Z1381,(R Z5433 u96 96),Z1381,Z1381⟩,⟨Z2176,Z6760,Z2176,Z2176⟩⟩,⟨⟨Z285,Z3505,(R Z7771 u94 94),Z285⟩,⟨Z1064,(R Z4942 u96 96),Z1064,Z1064⟩,⟨Z1526,(R Z5730 u126 126),Z1526,Z1526⟩,⟨(R u45 Z2335 45),Z6895,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u16 Z373 16),Z3680,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1156,(R (R (R Z5100 u14 14) u78 78) u126 126),Z1156,Z1156⟩,⟨Z1769,Z6138,Z1769,Z1769⟩,⟨(R u113 Z2604 113),Z7027,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,⟨(R u120 Z1237 120),(R Z5198 u96 96),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1981,(R Z6494 u92 92),Z1981,Z1981⟩,⟨(R Z2839 u127 127),(R Z7435 u94 94),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2889 120),Z7475,(R u1 Z9 1)⟩,⟨Z724,(R (R Z4146 u14 14) u78 78),Z724,Z724⟩,⟨Z1296,(R Z5271 u96 96),Z1296,Z1296⟩,⟨Z2020,(R Z6582 u94 94),Z2020,Z2020⟩⟩,⟨⟨Z175,Z3319,Z7665,Z175⟩,⟨Z986,(R Z4798 u127 127),Z986,Z986⟩,⟨Z1418,(R Z5543 u96 96),Z1418,Z1418⟩,⟨(R u43 Z2224 43),Z6811,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z324,Z3557,Z7806,Z324⟩,⟨Z1098,(R Z5009 u124 124),Z1098,Z1098⟩,⟨Z1582,(R (R (R Z5788 u96 96) u126 126) u127 127),Z1582,Z1582⟩,⟨(R u113 Z2506 113),Z6954,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1178,(R (R (R Z5126 u14 14) u78 78) u127 127),Z1178,Z1178⟩,⟨Z1847,Z6294,Z1847,Z1847⟩,⟨(R Z2678 u124 124),(R Z7140 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z2962,(R Z7533 u94 94),Z35⟩,⟨(R u16 Z785 16),(R (R (R Z4184 u14 14) u78 78) u126 126),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1316,Z5333,Z1316,Z1316⟩,⟨Z2062,Z6646,Z2062,Z2062⟩⟩,⟨⟨Z191,Z3375,Z7708,Z191⟩,⟨Z1003,(R Z4860 u96 96),Z1003,Z1003⟩,⟨Z1434,(R Z5622 u124 124),Z1434,Z1434⟩,⟨(R u43 Z2246 43),(R Z6842 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z345,Z3596,Z345,Z345⟩,⟨Z1114,(R (R Z5065 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1619 u96 96),Z6002,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u49 Z2523 49),Z6978,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z501,Z3814,Z501,Z501⟩,⟨Z1194,(R (R (R Z5147 u14 14) u78 78) u127 127),Z1194,Z1194⟩,⟨Z1882,(R Z6362 u92 92),Z1882,Z1882⟩,⟨Z2742,Z7240,Z2742,Z2742⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u43 Z3009 43),(R (R Z7588 u92 92) u94 94),(R u65 Z67 65)⟩,⟨Z908,(R Z4616 u126 126),Z908,Z908⟩,⟨Z1353,Z5383,Z1353,Z1353⟩,⟨(R u120 Z2091 120),Z6723,(R u120 Z2091 120),(R u120 Z2091 120)⟩⟩,⟨⟨Z244,Z3464,(R Z7751 u92 92),Z244⟩,⟨Z1028,(R (R (R Z4911 u14 14) u78 78) u96 96),Z1028,Z1028⟩,⟨Z1506,(R Z5678 u126 126),Z1506,Z1506⟩,⟨(R u109 Z2315 109),Z6869,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u16 Z361 16),Z3635,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1144,(R (R (R Z5086 u14 14) u78 78) u126 126),Z1144,Z1144⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6082,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7006 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3861,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1218,(R (R (R Z5171 u14 14) u78 78) u127 127),Z1218,Z1218⟩,⟨Z1943,Z6430,Z1943,Z1943⟩,⟨Z2802,(R Z7413 u92 92),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u45 Z3121 45),(R (R Z7643 u92 92) u94 94),(R u65 Z128 65)⟩,⟨Z957,(R (R Z4757 u14 14) u78 78),Z957,Z957⟩,⟨Z1397,(R Z5451 u124 124),Z1397,Z1397⟩,⟨Z2198,(R Z6783 u92 92),Z2198,Z2198⟩⟩,⟨⟨(R Z294 u78 78),Z3519,(R Z7776 u94 94),(R Z294 u78 78)⟩,⟨Z1070,Z4955,Z1070,Z1070⟩,⟨Z1534,(R Z5754 u96 96),Z1534,Z1534⟩,⟨(R u109 Z2360 109),(R Z6908 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z385,Z3690,Z385,Z385⟩,⟨Z1160,(R (R Z5104 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1780,Z6158,Z1780,Z1780⟩,⟨(R u113 Z2614 113),Z7032,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3885,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u120 Z1246 120),(R Z5212 u96 96),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1986,Z6510,Z1986,Z1986⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z7445 u92 92),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2921 113),Z7484,(R u65 Z20 65)⟩,⟨Z736,(R (R Z4156 u14 14) u78 78),Z736,Z736⟩,⟨Z1304,(R Z5300 u124 124),Z1304,Z1304⟩,⟨Z2034,(R Z6590 u94 94),Z2034,Z2034⟩⟩,⟨⟨Z179,Z3323,Z7671,Z179⟩,⟨Z991,Z4813,Z991,Z991⟩,⟨Z1422,(R (R Z5549 u96 96) u126 126),Z1422,Z1422⟩,⟨(R u107 Z2229 107),(R Z6819 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z330,Z3570,Z330,Z330⟩,⟨Z1102,(R Z5015 u96 96),Z1102,Z1102⟩,⟨Z1586,(R Z5826 u126 126),Z1586,Z1586⟩,⟨(R u113 Z2510 113),(R Z6962 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z459,Z3771,Z459,Z459⟩,⟨Z1182,(R (R Z5130 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1856,(R Z6310 u92 92),Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z7163,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2970,Z7544,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4338,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1320,(R Z5353 u96 96),Z1320,Z1320⟩,⟨(R (R Z2075 u48 48) u56 56),Z6674,(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3382,(R (R Z7735 u92 92) u94 94),(R u1 Z195 1)⟩,⟨Z1007,Z4868,Z1007,Z1007⟩,⟨Z1466,(R Z5653 u96 96),Z1466,Z1466⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6849 u94 94),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z349,Z3602,Z349,Z349⟩,⟨Z1122,(R (R (R Z5071 u14 14) u78 78) u126 126),Z1122,Z1122⟩,⟨(R (R Z1623 u96 96) u127 127),Z6018,(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u49 Z2527 49),(R Z6993 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3823,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1198,(R (R (R Z5151 u14 14) u78 78) u96 96),Z1198,Z1198⟩,⟨Z1886,Z6378,Z1886,Z1886⟩,⟨(R Z2756 u56 56),(R Z7254 u92 92),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3047 u124 124) u127 127),(R Z7598 u94 94),(R u65 Z71 65)⟩,⟨Z923,(R (R Z4733 u14 14) u78 78),Z923,Z923⟩,⟨(R Z1357 u92 92),(R Z5394 u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u120 (R u112 Z2095 112) 120),Z6736,(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩⟩,⟨⟨(R Z269 u14 14),Z3491,(R Z7757 u92 92),(R Z269 u14 14)⟩,⟨(R Z1037 u92 92),(R (R Z4915 u14 14) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1513 u94 94),(R Z5708 u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2323 109),Z6874,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z365,Z3652,Z365,Z365⟩,⟨Z1148,(R (R Z5090 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1731,Z6102,Z1731,Z1731⟩,⟨Z2574,Z7012,Z2574,Z2574⟩⟩,⟨⟨(R u107 Z557 107),Z3868,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1225 u56 56),(R (R (R Z5177 u14 14) u78 78) u127 127),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1959,Z6450,Z1959,Z1959⟩,⟨(R Z2811 u56 56),Z7419,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩,⟨⟨⟨Z158,Z3176,(R Z7648 u92 92),Z158⟩,⟨Z962,(R (R Z4761 u14 14) u78 78),Z962,Z962⟩,⟨Z1403,(R Z5461 u124 124),Z1403,Z1403⟩,⟨Z2202,Z6789,Z2202,Z2202⟩⟩,⟨⟨(R Z298 u78 78),Z3525,(R Z7782 u94 94),(R Z298 u78 78)⟩,⟨Z1077,(R Z4976 u124 124),Z1077,Z1077⟩,⟨(R Z1544 u14 14),(R Z5761 u96 96),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u128 (R u112 Z2473 112) 128),Z6933,(R u128 (R u112 Z2473 112) 128),(R u128 (R u112 Z2473 112) 128)⟩⟩,⟨⟨Z392,Z3710,Z392,Z392⟩,⟨Z1164,(R (R Z5109 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u43 Z1789 43),Z6182,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R Z7098 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3996,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1275,(R Z5225 u96 96),Z1275,Z1275⟩,⟨Z1990,Z6526,Z1990,Z1990⟩,⟨(R u128 (R u120 Z2875 120) 128),(R Z7451 u92 92),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u113 Z2937 113),Z7506,(R u65 Z24 65)⟩,⟨Z767,(R (R Z4168 u14 14) u78 78),Z767,Z767⟩,⟨Z1308,Z5314,Z1308,Z1308⟩,⟨(R Z2044 u111 111),Z6610,(R Z2044 u111 111),(R Z2044 u111 111)⟩⟩,⟨⟨Z183,Z3328,Z7678,Z183⟩,⟨Z995,(R Z4828 u96 96),Z995,Z995⟩,⟨Z1426,(R Z5588 u96 96),Z1426,Z1426⟩,⟨(R u107 Z2234 107),Z6824,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z334,Z3579,Z334,Z334⟩,⟨Z1106,(R (R Z5057 u14 14) u78 78),Z1106,Z1106⟩,⟨Z1590,Z5970,Z1590,Z1590⟩,⟨(R u113 Z2514 113),Z6967,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z483,Z3794,Z483,Z483⟩,⟨Z1186,(R (R (R Z5137 u14 14) u78 78) u127 127),Z1186,Z1186⟩,⟨Z1867,Z6326,Z1867,Z1867⟩,⟨(R u113 Z2714 113),Z7194,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2992,(R Z7569 u94 94),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1324,Z5367,Z1324,Z1324⟩,⟨(R u112 Z2080 112),Z6694,(R u112 Z2080 112),(R u112 Z2080 112)⟩⟩,⟨⟨(R u65 Z225 65),Z3415,(R (R Z7739 u92 92) u94 94),(R u65 Z225 65)⟩,⟨Z1015,(R (R Z4901 u124 124) u126 126),Z1015,Z1015⟩,⟨Z1472,(R Z5661 u126 126),Z1472,Z1472⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6853 u94 94),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨Z353,Z3608,Z353,Z353⟩,⟨Z1128,(R (R Z5075 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1630,Z6046,Z1630,Z1630⟩,⟨(R u49 Z2531 49),(R Z6997 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z512,Z3843,Z512,Z512⟩,⟨Z1203,(R (R Z5157 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1890,Z6394,Z1890,Z1890⟩,⟨(R u120 Z2763 120),(R Z7263 u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3074 u64 64),(R Z7602 u94 94),(R u1 Z100 1)⟩,⟨Z929,(R Z4749 u126 126),Z929,Z929⟩,⟨Z1361,Z5418,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6751,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3498,(R Z7764 u92 92),(R Z273 u14 14)⟩,⟨(R Z1041 u92 92),(R Z4935 u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1517 u94 94),(R (R Z5715 u96 96) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2327 109),Z6889,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z369,Z3672,Z369,Z369⟩,⟨Z1152,(R (R Z5094 u14 14) u78 78),Z1152,Z1152⟩,⟨Z1754,Z6122,Z1754,Z1754⟩,⟨(R u49 Z2587 49),Z7022,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z567,Z3876,Z567,Z567⟩,⟨Z1230,(R (R (R (R Z5190 u14 14) u78 78) u124 124) u126 126),Z1230,Z1230⟩,⟨Z1973,Z6470,Z1973,Z1973⟩,⟨(R u120 Z2819 120),Z7429,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨Z162,(R Z3182 u64 64),(R Z7655 u94 94),Z162⟩,⟨Z971,(R (R (R Z4767 u14 14) u78 78) u127 127),Z971,Z971⟩,⟨(R Z1409 u92 92),(R Z5485 u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2206,(R Z6797 u94 94),Z2206,Z2206⟩⟩,⟨⟨Z303,Z3545,(R Z7787 u94 94),Z303⟩,⟨Z1089,Z4991,Z1089,Z1089⟩,⟨Z1574,(R Z5768 u96 96),Z1574,Z1574⟩,⟨(R u49 Z2491 49),Z6938,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3716,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1168,(R (R Z5115 u14 14) u78 78),Z1168,Z1168⟩,⟨(R u107 Z1815 107),(R Z6198 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,Z7110,Z2652,Z2652⟩⟩,⟨⟨(R u45 Z637 45),(R Z4084 u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1281,Z5247,Z1281,Z1281⟩,⟨Z1994,(R Z6546 u92 92),Z1994,Z1994⟩,⟨(R u120 Z2879 120),(R Z7456 u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u120 Z2884 120) 128),Z7466,(R u1 Z5 1)⟩,⟨(R u109 Z663 109),(R (R Z4142 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1290,(R Z5268 u96 96),Z1290,Z1290⟩,⟨Z2015,(R Z6570 u94 94),Z2015,Z2015⟩⟩,⟨⟨Z172,(R Z3236 u64 64),Z7661,Z172⟩,⟨Z983,Z4791,Z983,Z983⟩,⟨Z1415,(R Z5522 u96 96),Z1415,Z1415⟩,⟨(R u43 Z2217 43),Z6806,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z320,Z3551,Z7798,Z320⟩,⟨Z1095,Z5003,Z1095,Z1095⟩,⟨Z1579,(R (R Z5778 u96 96) u127 127),Z1579,Z1579⟩,⟨(R u49 Z2499 49),Z6944,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z406,Z3733,Z406,Z406⟩,⟨Z1175,(R (R Z5121 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1833,Z6218,Z1833,Z1833⟩,⟨(R u120 Z2666 120),(R Z7137 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2958,(R Z7526 u92 92),(R u65 Z30 65)⟩,⟨(R Z776 u111 111),(R (R (R Z4181 u14 14) u78 78) u126 126),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1313,Z5328,Z1313,Z1313⟩,⟨Z2050,Z6634,Z2050,Z2050⟩⟩,⟨⟨Z188,Z3359,(R Z7697 u94 94),Z188⟩,⟨Z1000,(R Z4849 u96 96),Z1000,Z1000⟩,⟨Z1431,(R Z5611 u96 96),Z1431,Z1431⟩,⟨Z2242,(R (R Z6839 u92 92) u94 94),Z2242,Z2242⟩⟩,⟨⟨Z342,Z3587,Z342,Z342⟩,⟨Z1111,(R (R Z5062 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1610,(R Z5990 u92 92),Z1610,Z1610⟩,⟨(R u113 Z2519 113),Z6975,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z495,Z3810,Z495,Z495⟩,⟨Z1191,(R (R Z5142 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1877,Z6350,Z1877,Z1877⟩,⟨(R u113 Z2726 113),Z7234,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z2998 u124 124) u126 126),Z7574,(R u65 Z64 65)⟩,⟨Z905,(R (R Z4584 u96 96) u126 126),Z905,Z905⟩,⟨Z1341,(R Z5376 u96 96),Z1341,Z1341⟩,⟨(R u112 Z2086 112),Z6719,(R u112 Z2086 112),(R u112 Z2086 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3434,(R Z7748 u92 92),(R u65 Z233 65)⟩,⟨Z1022,(R (R Z4908 u14 14) u78 78),Z1022,Z1022⟩,⟨Z1503,(R (R Z5670 u96 96) u126 126),Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z6863,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u16 Z358 16),Z3620,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1140,(R (R Z5080 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u16 Z1639 16),(R Z6066 u94 94),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2552 113),(R Z7003 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3858,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1212,(R (R Z5166 u14 14) u78 78),Z1212,Z1212⟩,⟨(R u109 Z1930 109),Z6418,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2776 120),Z7406,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 Z3108 45),Z7619,(R u65 Z125 65)⟩,⟨Z934,(R (R Z4754 u14 14) u78 78),Z934,Z934⟩,⟨Z1382,Z5435,Z1382,Z1382⟩,⟨Z2177,Z6779,Z2177,Z2177⟩⟩,⟨⟨Z286,Z3506,(R Z7772 u94 94),Z286⟩,⟨Z1065,Z4946,Z1065,Z1065⟩,⟨Z1528,(R Z5741 u126 126),Z1528,Z1528⟩,⟨(R u45 Z2337 45),Z6896,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z380,Z3682,Z380,Z380⟩,⟨Z1157,(R (R (R Z5101 u14 14) u78 78) u127 127),Z1157,Z1157⟩,⟨Z1774,Z6142,Z1774,Z1774⟩,⟨(R u113 Z2605 113),Z7028,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3882,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1239,Z5201,Z1239,Z1239⟩,⟨Z1982,(R Z6498 u94 94),Z1982,Z1982⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7436,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2893,Z7479,(R u1 Z12 1)⟩,⟨(R u16 Z727 16),(R (R Z4148 u14 14) u78 78),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1299,(R (R Z5274 u96 96) u124 124),Z1299,Z1299⟩,⟨Z2021,(R Z6585 u94 94),Z2021,Z2021⟩⟩,⟨⟨Z176,Z3320,Z7667,Z176⟩,⟨Z988,Z4800,Z988,Z988⟩,⟨Z1419,(R Z5544 u96 96),Z1419,Z1419⟩,⟨(R u43 Z2225 43),Z6812,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z325,Z3559,Z7815,Z325⟩,⟨Z1099,(R Z5012 u96 96),Z1099,Z1099⟩,⟨Z1583,(R Z5793 u124 124),Z1583,Z1583⟩,⟨(R u113 Z2507 113),Z6955,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1179,(R (R Z5127 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1849,Z6298,Z1849,Z1849⟩,⟨Z2681,(R Z7141 u94 94),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2963,(R Z7534 u94 94),(R u1 Z36 1)⟩,⟨(R u16 Z794 16),(R (R (R Z4186 u14 14) u78 78) u127 127),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1317,(R Z5342 u96 96),Z1317,Z1317⟩,⟨(R (R Z2070 u48 48) u56 56),Z6654,(R (R Z2070 u48 48) u56 56),(R (R Z2070 u48 48) u56 56)⟩⟩,⟨⟨Z192,Z3376,Z7710,Z192⟩,⟨Z1004,(R Z4861 u96 96),Z1004,Z1004⟩,⟨Z1436,(R Z5629 u124 124),Z1436,Z1436⟩,⟨(R u43 Z2250 43),(R Z6843 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z346,Z3598,Z346,Z346⟩,⟨Z1115,(R (R Z5066 u14 14) u78 78),Z1115,Z1115⟩,⟨(R (R Z1620 u96 96) u127 127),Z6006,(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R u49 Z2524 49),Z6980,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z505,Z3816,Z505,Z505⟩,⟨Z1195,(R (R (R Z5148 u14 14) u78 78) u96 96),Z1195,Z1195⟩,⟨Z1883,(R Z6366 u94 94),Z1883,Z1883⟩,⟨Z2751,(R (R Z7248 u92 92) u94 94),Z2751,Z2751⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u43 Z3018 43),(R Z7591 u92 92),(R u65 Z68 65)⟩,⟨Z920,Z4628,Z920,Z920⟩,⟨(R (R Z1354 u92 92) u94 94),Z5384,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u120 (R u112 Z2092 112) 120),Z6724,(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩⟩,⟨⟨Z247,Z3465,(R Z7754 u92 92),Z247⟩,⟨Z1031,(R (R Z4912 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1507,(R Z5685 u126 126),Z1507,Z1507⟩,⟨(R u109 Z2316 109),Z6870,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u16 Z362 16),Z3637,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1145 u94 94),(R (R (R Z5087 u14 14) u78 78) u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6086,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7007 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3862,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1222,(R (R Z5172 u14 14) u78 78),Z1222,Z1222⟩,⟨Z1949,Z6434,Z1949,Z1949⟩,⟨Z2807,(R Z7414 u94 94),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 Z3150 109),(R Z7644 u92 92),(R u65 Z130 65)⟩,⟨Z958,(R (R (R Z4758 u14 14) u78 78) u96 96),Z958,Z958⟩,⟨Z1398,(R Z5453 u127 127),Z1398,Z1398⟩,⟨Z2199,(R Z6784 u94 94),Z2199,Z2199⟩⟩,⟨⟨(R Z295 u78 78),Z3521,(R Z7777 u94 94),(R Z295 u78 78)⟩,⟨Z1071,(R Z4956 u96 96),Z1071,Z1071⟩,⟨Z1537,(R Z5755 u96 96),Z1537,Z1537⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6912,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z386,Z3696,Z386,Z386⟩,⟨Z1161,(R (R (R Z5105 u14 14) u78 78) u96 96),Z1161,Z1161⟩,⟨Z1781,Z6162,Z1781,Z1781⟩,⟨(R u113 Z2616 113),(R Z7073 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3886,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1248 u96 96),Z5214,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z1987,Z6514,Z1987,Z1987⟩,⟨(R u120 Z2872 120),(R Z7448 u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2924 113),(R Z7492 u94 94),(R u65 Z21 65)⟩,⟨Z750,(R (R Z4160 u14 14) u78 78),Z750,Z750⟩,⟨Z1305,(R Z5301 u126 126),Z1305,Z1305⟩,⟨Z2035,(R Z6594 u94 94),Z2035,Z2035⟩⟩,⟨⟨Z180,Z3324,Z7673,Z180⟩,⟨Z992,(R Z4816 u96 96),Z992,Z992⟩,⟨Z1423,(R (R Z5550 u96 96) u127 127),Z1423,Z1423⟩,⟨(R u107 Z2230 107),(R Z6820 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z331,Z3572,Z331,Z331⟩,⟨Z1103,(R (R Z5018 u96 96) u124 124),Z1103,Z1103⟩,⟨Z1587,Z5954,Z1587,Z1587⟩,⟨(R u113 Z2511 113),Z6964,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z474,Z3773,Z474,Z474⟩,⟨Z1183,(R (R Z5132 u14 14) u78 78),Z1183,Z1183⟩,⟨Z1859,(R Z6314 u94 94),Z1859,Z1859⟩,⟨(R u113 Z2708 113),Z7191,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2971,Z7552,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4416 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1321,Z5356,Z1321,Z1321⟩,⟨Z2076,Z6678,Z2076,Z2076⟩⟩,⟨⟨(R u1 Z200 1),Z3388,(R (R Z7736 u92 92) u94 94),(R u1 Z200 1)⟩,⟨Z1008,Z4870,Z1008,Z1008⟩,⟨Z1467,Z5654,Z1467,Z1467⟩,⟨(R u107 Z2270 107),(R Z6850 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z350,Z3603,Z350,Z350⟩,⟨Z1124,(R (R (R Z5072 u14 14) u78 78) u127 127),Z1124,Z1124⟩,⟨Z1626,Z6022,Z1626,Z1626⟩,⟨(R u49 Z2528 49),(R Z6994 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z509,Z3825,Z509,Z509⟩,⟨Z1199,(R (R (R (R Z5154 u14 14) u78 78) u96 96) u124 124),Z1199,Z1199⟩,⟨Z1887,Z6382,Z1887,Z1887⟩,⟨(R Z2757 u56 56),(R Z7255 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨Z88,Z3067,(R Z7599 u94 94),Z88⟩,⟨Z924,Z4736,Z924,Z924⟩,⟨(R Z1358 u94 94),(R Z5395 u126 126),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6739 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z270,Z3493,(R Z7759 u92 92),Z270⟩,⟨Z1038,(R (R (R Z4918 u14 14) u78 78) u124 124),Z1038,Z1038⟩,⟨(R Z1514 u94 94),(R Z5709 u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2324 109),Z6875,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z366,Z3653,Z366,Z366⟩,⟨Z1149,(R (R Z5091 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1742,Z6110,Z1742,Z1742⟩,⟨Z2575,Z7014,Z2575,Z2575⟩⟩,⟨⟨(R u107 Z558 107),Z3873,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1226 u56 56),(R (R (R Z5180 u14 14) u78 78) u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1962,(R Z6454 u92 92),Z1962,Z1962⟩,⟨(R Z2812 u56 56),(R Z7424 u92 92),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨Z159,(R Z3179 u64 64),(R Z7652 u94 94),Z159⟩,⟨Z967,(R (R Z4762 u14 14) u78 78),Z967,Z967⟩,⟨Z1404,(R (R Z5470 u96 96) u124 124),Z1404,Z1404⟩,⟨Z2203,Z6790,Z2203,Z2203⟩⟩,⟨⟨(R Z299 u78 78),Z3527,(R Z7783 u94 94),(R Z299 u78 78)⟩,⟨Z1078,Z4979,Z1078,Z1078⟩,⟨(R Z1545 u14 14),(R (R Z5765 u96 96) u124 124),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u128 (R u112 Z2475 112) 128),Z6934,(R u128 (R u112 Z2475 112) 128),(R u128 (R u112 Z2475 112) 128)⟩⟩,⟨⟨Z395,Z3712,Z395,Z395⟩,⟨Z1165,(R (R (R Z5112 u14 14) u78 78) u124 124),Z1165,Z1165⟩,⟨(R u43 Z1792 43),Z6186,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2648,Z7102,Z2648,Z2648⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3997,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1276,Z5241,Z1276,Z1276⟩,⟨Z1991,(R (R Z6534 u92 92) u94 94),Z1991,Z1991⟩,⟨(R u120 Z2876 120),(R Z7453 u94 94),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2942,Z7507,(R u65 Z25 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R (R Z4177 u14 14) u78 78) u124 124),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1309,Z5316,Z1309,Z1309⟩,⟨(R Z2046 u111 111),Z6614,(R Z2046 u111 111),(R Z2046 u111 111)⟩⟩,⟨⟨Z184,Z3351,Z7683,Z184⟩,⟨Z996,Z4830,Z996,Z996⟩,⟨Z1427,Z5590,Z1427,Z1427⟩,⟨(R u107 Z2238 107),Z6825,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z335,Z3581,Z335,Z335⟩,⟨Z1107,(R (R Z5058 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1591,Z5974,Z1591,Z1591⟩,⟨(R u113 Z2515 113),Z6969,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z484 u14 14),Z3795,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1187,(R (R (R Z5138 u14 14) u78 78) u96 96),Z1187,Z1187⟩,⟨Z1870,Z6330,Z1870,Z1870⟩,⟨(R u113 Z2718 113),Z7200,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2993 u124 124) u126 126),Z7570,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4508 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1325,(R Z5370 u124 124),Z1325,Z1325⟩,⟨(R u120 Z2081 120),Z6702,(R u120 Z2081 120),(R u120 Z2081 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3417,(R Z7741 u92 92),(R u65 Z226 65)⟩,⟨Z1016,(R (R Z4904 u14 14) u78 78),Z1016,Z1016⟩,⟨Z1474,(R Z5662 u127 127),Z1474,Z1474⟩,⟨(R u107 Z2277 107),Z6856,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z354,Z3613,Z354,Z354⟩,⟨Z1131,(R (R Z5076 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u16 Z1631 16),Z6050,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2532 49),(R Z6998 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3845,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1204,(R (R Z5159 u14 14) u78 78),Z1204,Z1204⟩,⟨(R u45 Z1892 45),Z6402,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2764 120),Z7399,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3075 u64 64),(R Z7603 u94 94),(R u65 Z115 65)⟩,⟨Z930,(R Z4750 u127 127),Z930,Z930⟩,⟨Z1362,Z5419,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6754 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z276,Z3500,(R Z7766 u92 92),Z276⟩,⟨Z1042,Z4939,Z1042,Z1042⟩,⟨Z1520,(R (R Z5716 u96 96) u127 127),Z1520,Z1520⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6891 u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u16 Z370 16),Z3674,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1153,(R (R Z5095 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1755,Z6126,Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z7023,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z568,Z3878,Z568,Z568⟩,⟨(R u120 Z1231 120),(R (R (R (R Z5191 u14 14) u78 78) u124 124) u127 127),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1975,Z6478,Z1975,Z1975⟩,⟨(R u120 Z2820 120),Z7430,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨Z164,(R Z3184 u64 64),(R Z7656 u94 94),Z164⟩,⟨Z979,(R Z4774 u96 96),Z979,Z979⟩,⟨(R Z1410 u92 92),(R Z5487 u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2210 43),Z6800,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z305,Z3546,(R Z7788 u94 94),Z305⟩,⟨Z1090,(R Z4992 u96 96),Z1090,Z1090⟩,⟨Z1575,(R (R Z5771 u96 96) u124 124),Z1575,Z1575⟩,⟨(R u49 Z2492 49),Z6940,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z402,Z3718,Z402,Z402⟩,⟨Z1169,(R (R Z5116 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u107 Z1818 107),Z6202,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2653 u56 56),Z7112,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4116 u126 126),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1283,(R Z5248 u96 96),Z1283,Z1283⟩,⟨Z1995,(R Z6550 u92 92),Z1995,Z1995⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z7457 u94 94),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2885 120),Z7469,(R u1 Z6 1)⟩,⟨(R u109 Z664 109),(R (R Z4143 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1292,(R Z5269 u96 96),Z1292,Z1292⟩,⟨Z2017,(R Z6574 u94 94),Z2017,Z2017⟩⟩,⟨⟨Z173,Z3317,Z7662,Z173⟩,⟨Z984,Z4792,Z984,Z984⟩,⟨Z1416,(R Z5532 u96 96),Z1416,Z1416⟩,⟨(R u43 Z2218 43),(R Z6808 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z321,Z3553,Z7801,Z321⟩,⟨Z1096,Z5004,Z1096,Z1096⟩,⟨Z1580,(R (R (R Z5786 u96 96) u124 124) u126 126),Z1580,Z1580⟩,⟨(R u49 Z2502 49),(R Z6949 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3735,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1176,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1176,Z1176⟩,⟨Z1837,Z6222,Z1837,Z1837⟩,⟨(R u120 Z2667 120),(R Z7138 u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2959,(R Z7527 u92 92),(R u65 Z32 65)⟩,⟨(R u16 Z782 16),(R (R (R Z4182 u14 14) u78 78) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1314,Z5329,Z1314,Z1314⟩,⟨Z2053,Z6638,Z2053,Z2053⟩⟩,⟨⟨Z189,Z3372,(R Z7701 u94 94),Z189⟩,⟨Z1001,Z4851,Z1001,Z1001⟩,⟨Z1432,(R (R Z5614 u96 96) u124 124),Z1432,Z1432⟩,⟨(R u43 Z2244 43),(R Z6840 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z343,Z3591,Z343,Z343⟩,⟨Z1112,(R (R (R Z5063 u14 14) u78 78) u96 96),Z1112,Z1112⟩,⟨Z1612,(R Z5994 u94 94),Z1612,Z1612⟩,⟨(R u113 Z2521 113),Z6976,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z499,Z3811,Z499,Z499⟩,⟨Z1192,(R (R (R Z5145 u14 14) u78 78) u124 124),Z1192,Z1192⟩,⟨Z1878,Z6354,Z1878,Z1878⟩,⟨Z2731,(R Z7238 u92 92),Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2999,Z7576,(R u65 Z65 65)⟩,⟨Z906,(R (R Z4588 u96 96) u127 127),Z906,Z906⟩,⟨Z1342,(R (R Z5379 u96 96) u124 124),Z1342,Z1342⟩,⟨(R u120 (R u112 Z2089 112) 120),(R Z6721 u92 92),(R u120 (R u112 Z2089 112) 120),(R u120 (R u112 Z2089 112) 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3462,(R Z7749 u92 92),(R u65 Z237 65)⟩,⟨Z1025,(R (R Z4909 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1504,(R (R Z5671 u96 96) u127 127),Z1504,Z1504⟩,⟨(R u45 Z2312 45),Z6864,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z359,Z3632,Z359,Z359⟩,⟨(R Z1142 u94 94),(R (R Z5082 u14 14) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u16 Z1642 16),Z6074,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2553 113),(R Z7004 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3859,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1213,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1213,Z1213⟩,⟨(R u109 Z1931 109),Z6422,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2785 u126 126),Z7407,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u45 Z3115 45),Z7623,(R u65 Z126 65)⟩,⟨Z936,(R (R Z4755 u14 14) u78 78),Z936,Z936⟩,⟨Z1383,Z5443,Z1383,Z1383⟩,⟨Z2178,Z6780,Z2178,Z2178⟩⟩,⟨⟨Z289,Z3512,(R Z7773 u94 94),Z289⟩,⟨Z1067,(R Z4949 u124 124),Z1067,Z1067⟩,⟨Z1530,(R (R Z5750 u124 124) u126 126),Z1530,Z1530⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6897,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨Z382,Z3683,Z382,Z382⟩,⟨Z1158,(R (R Z5102 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1778,Z6150,Z1778,Z1778⟩,⟨(R u113 Z2612 113),Z7029,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z589,Z3883,Z589,Z589⟩,⟨(R u120 Z1240 120),Z5208,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1984,Z6502,Z1984,Z1984⟩,⟨(R u120 Z2869 120),Z7442,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u49 Z2902 49),Z7480,(R u1 Z18 1)⟩,⟨(R u16 Z730 16),(R (R (R Z4150 u14 14) u78 78) u96 96),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1301,(R (R Z5275 u96 96) u126 126),Z1301,Z1301⟩,⟨Z2026,(R Z6586 u94 94),Z2026,Z2026⟩⟩,⟨⟨Z177,Z3321,Z7668,Z177⟩,⟨Z989,(R Z4803 u96 96),Z989,Z989⟩,⟨Z1420,(R Z5545 u96 96),Z1420,Z1420⟩,⟨(R u107 Z2226 107),Z6813,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z328,Z3560,Z7823,Z328⟩,⟨Z1100,(R Z5013 u96 96),Z1100,Z1100⟩,⟨Z1584,(R Z5805 u126 126),Z1584,Z1584⟩,⟨(R u113 Z2508 113),Z6959,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1180,(R (R (R Z5128 u14 14) u78 78) u96 96),Z1180,Z1180⟩,⟨Z1850,Z6302,Z1850,Z1850⟩,⟨(R u49 Z2682 49),(R Z7142 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2965,(R Z7535 u94 94),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4188 u14 14) u78 78) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1318,(R Z5349 u124 124),Z1318,Z1318⟩,⟨(R Z2072 u56 56),Z6658,(R Z2072 u56 56),(R Z2072 u56 56)⟩⟩,⟨⟨Z193,Z3378,(R (R Z7733 u92 92) u94 94),Z193⟩,⟨Z1005,(R (R Z4865 u96 96) u124 124),Z1005,Z1005⟩,⟨Z1437,(R Z5630 u126 126),Z1437,Z1437⟩,⟨(R u43 Z2251 43),(R Z6844 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z347,Z3599,Z347,Z347⟩,⟨Z1120,(R (R Z5067 u14 14) u78 78),Z1120,Z1120⟩,⟨(R (R Z1621 u96 96) u127 127),Z6010,(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u49 Z2525 49),Z6987,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3817,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1196,(R (R (R Z5149 u14 14) u78 78) u96 96),Z1196,Z1196⟩,⟨Z1884,Z6370,Z1884,Z1884⟩,⟨Z2754,(R Z7249 u92 92),Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u107 Z3041 107),(R Z7593 u92 92),(R u65 Z69 65)⟩,⟨Z921,(R Z4688 u126 126),Z921,Z921⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5387 u124 124),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u112 Z2093 112),Z6725,(R u112 Z2093 112),(R u112 Z2093 112)⟩⟩,⟨⟨Z263,Z3488,(R Z7755 u92 92),Z263⟩,⟨Z1034,(R (R Z4913 u14 14) u78 78),Z1034,Z1034⟩,⟨Z1509,(R (R Z5705 u124 124) u126 126),Z1509,Z1509⟩,⟨(R u109 Z2317 109),Z6871,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z363,Z3639,Z363,Z363⟩,⟨(R Z1146 u94 94),(R (R Z5088 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6090,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),Z7010,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3863,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1223 u56 56),(R (R (R Z5175 u14 14) u78 78) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1955,Z6438,Z1955,Z1955⟩,⟨(R Z2809 u56 56),Z7417,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨Z139,(R u109 Z3151 109),(R Z7646 u92 92),Z139⟩,⟨Z959,(R (R Z4759 u14 14) u78 78),Z959,Z959⟩,⟨Z1400,(R Z5454 u96 96),Z1400,Z1400⟩,⟨Z2200,Z6787,Z2200,Z2200⟩⟩,⟨⟨Z296,Z3522,(R Z7778 u94 94),Z296⟩,⟨Z1072,Z4960,Z1072,Z1072⟩,⟨(R Z1540 u14 14),(R (R Z5758 u96 96) u124 124),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6913,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z389,Z3707,Z389,Z389⟩,⟨Z1162,(R (R Z5106 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1782,Z6174,Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z7078,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z3978 u14 14) u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1254,Z5223,Z1254,Z1254⟩,⟨Z1988,Z6518,Z1988,Z1988⟩,⟨(R u120 Z2873 120),(R Z7449 u92 92),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2928 113),(R Z7502 u92 92),(R u65 Z22 65)⟩,⟨Z761,(R (R Z4164 u14 14) u78 78),Z761,Z761⟩,⟨Z1306,(R (R Z5310 u124 124) u126 126),Z1306,Z1306⟩,⟨Z2038,Z6602,Z2038,Z2038⟩⟩,⟨⟨Z181,Z3325,Z7674,Z181⟩,⟨Z993,Z4819,Z993,Z993⟩,⟨Z1424,Z5552,Z1424,Z1424⟩,⟨(R u107 Z2232 107),Z6821,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z332,Z3575,Z332,Z332⟩,⟨Z1104,(R (R Z5019 u96 96) u126 126),Z1104,Z1104⟩,⟨Z1588,Z5958,Z1588,Z1588⟩,⟨(R u113 Z2512 113),Z6965,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z3774,Z475,Z475⟩,⟨Z1184,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1184,Z1184⟩,⟨Z1862,Z6318,Z1862,Z1862⟩,⟨(R u113 Z2712 113),(R Z7192 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2972,Z7558,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4440,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1322,(R Z5360 u124 124),Z1322,Z1322⟩,⟨(R u112 Z2077 112),Z6682,(R u112 Z2077 112),(R u112 Z2077 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3390,(R (R Z7737 u92 92) u94 94),(R u1 Z206 1)⟩,⟨Z1009,Z4876,Z1009,Z1009⟩,⟨Z1468,Z5655,Z1468,Z1468⟩,⟨(R u107 Z2272 107),(R Z6851 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z351,Z3604,Z351,Z351⟩,⟨Z1125,(R (R Z5073 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1627,Z6030,Z1627,Z1627⟩,⟨(R u49 Z2529 49),(R Z6995 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3830,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1200,(R (R (R (R Z5155 u14 14) u78 78) u96 96) u126 126),Z1200,Z1200⟩,⟨Z1888,Z6386,Z1888,Z1888⟩,⟨Z2759,(R Z7257 u94 94),Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3072,(R Z7600 u94 94),(R u1 Z89 1)⟩,⟨Z926,(R Z4741 u96 96),Z926,Z926⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5402 u127 127),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6740,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R Z271 u14 14),Z3495,(R Z7761 u92 92),(R Z271 u14 14)⟩,⟨(R Z1039 u92 92),(R (R (R Z4919 u14 14) u78 78) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1515 u94 94),(R Z5711 u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2325 109),Z6876,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u16 Z367 16),Z3654,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1150,(R (R (R Z5092 u14 14) u78 78) u96 96),Z1150,Z1150⟩,⟨Z1746,Z6114,Z1746,Z1746⟩,⟨(R u49 Z2576 49),Z7017,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z559,Z3874,Z559,Z559⟩,⟨(R Z1227 u56 56),(R (R (R Z5181 u14 14) u78 78) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1965,(R Z6458 u94 94),Z1965,Z1965⟩,⟨(R u120 Z2816 120),(R Z7425 u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨Z160,(R Z3180 u64 64),(R Z7653 u94 94),Z160⟩,⟨Z968,(R (R (R Z4765 u14 14) u78 78) u124 124),Z968,Z968⟩,⟨(R Z1407 u92 92),(R (R Z5472 u96 96) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2204,Z6794,Z2204,Z2204⟩⟩,⟨⟨Z300,Z3531,(R Z7784 u94 94),Z300⟩,⟨Z1082,(R Z4981 u96 96),Z1082,Z1082⟩,⟨Z1572,(R (R Z5766 u96 96) u126 126),Z1572,Z1572⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R Z6936 u92 92),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z398,Z3713,Z398,Z398⟩,⟨Z1166,(R (R (R Z5113 u14 14) u78 78) u126 126),Z1166,Z1166⟩,⟨(R u43 Z1801 43),Z6190,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2650 u56 56),(R Z7108 u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z618,(R (R Z4052 u14 14) u78 78),Z618,Z618⟩,⟨Z1278,(R Z5244 u124 124),Z1278,Z1278⟩,⟨Z1992,(R Z6538 u92 92),Z1992,Z1992⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7454 u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2946,(R (R Z7522 u92 92) u94 94),(R u65 Z27 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R (R Z4178 u14 14) u78 78) u124 124),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1310,(R Z5317 u96 96),Z1310,Z1310⟩,⟨(R Z2047 u111 111),Z6618,(R Z2047 u111 111),(R Z2047 u111 111)⟩⟩,⟨⟨Z185,Z3352,(R (R Z7688 u92 92) u94 94),Z185⟩,⟨Z997,(R Z4835 u124 124),Z997,Z997⟩,⟨Z1428,(R Z5595 u124 124),Z1428,Z1428⟩,⟨(R u107 Z2239 107),Z6827,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z336,Z3582,Z336,Z336⟩,⟨Z1108,(R (R Z5059 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1592,Z5978,Z1592,Z1592⟩,⟨(R u113 Z2516 113),(R Z6972 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3797,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1188,(R (R Z5139 u14 14) u78 78),Z1188,Z1188⟩,⟨Z1873,Z6334,Z1873,Z1873⟩,⟨(R u113 Z2719 113),(R Z7217 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2994 u124 124) u126 126),Z7571,(R u1 Z45 1)⟩,⟨Z883,(R Z4512 u127 127),Z883,Z883⟩,⟨Z1326,(R Z5371 u126 126),Z1326,Z1326⟩,⟨(R u120 (R u112 Z2083 112) 120),Z6713,(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3418,(R Z7742 u92 92),(R u65 Z227 65)⟩,⟨Z1018,(R (R Z4905 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1477,(R Z5664 u96 96),Z1477,Z1477⟩,⟨(R u45 Z2300 45),Z6857,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u16 Z355 16),Z3614,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1133,(R (R Z5077 u14 14) u78 78),Z1133,Z1133⟩,⟨(R u16 Z1633 16),Z6054,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2549 113),(R Z6999 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3847,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1206,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1206,Z1206⟩,⟨(R u109 Z1918 109),Z6406,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,(R Z7401 u92 92),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3077 u64 64),Z7608,(R u65 Z116 65)⟩,⟨Z931,(R (R Z4751 u14 14) u78 78),Z931,Z931⟩,⟨Z1365,Z5420,Z1365,Z1365⟩,⟨Z2155,(R Z6755 u94 94),Z2155,Z2155⟩⟩,⟨⟨Z277,Z3501,(R Z7769 u94 94),Z277⟩,⟨Z1044,Z4940,Z1044,Z1044⟩,⟨Z1521,(R Z5722 u124 124),Z1521,Z1521⟩,⟨Z2329,(R Z6892 u94 94),Z2329,Z2329⟩⟩,⟨⟨(R u16 Z371 16),Z3675,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1154,(R (R Z5096 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1756,(R Z6130 u92 92),Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z7024,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3879,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1233,(R (R (R (R Z5192 u14 14) u78 78) u126 126) u127 127),Z1233,Z1233⟩,⟨Z1976,Z6482,Z1976,Z1976⟩,⟨(R u120 Z2823 120),Z7432,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩⟩,⟨⟨⟨Z165,(R Z3232 u64 64),(R Z7657 u94 94),Z165⟩,⟨Z980,Z4785,Z980,Z980⟩,⟨(R Z1411 u92 92),(R Z5511 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2212 43),Z6801,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z308,Z3547,(R Z7791 u94 94),Z308⟩,⟨Z1091,Z4993,Z1091,Z1091⟩,⟨Z1576,(R (R Z5772 u96 96) u126 126),Z1576,Z1576⟩,⟨(R u49 Z2493 49),Z6941,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3719,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1170,(R (R (R Z5117 u14 14) u78 78) u96 96),Z1170,Z1170⟩,⟨(R u107 Z1819 107),Z6206,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2654 u56 56),(R (R Z7128 u92 92) u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4124 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1284,(R Z5257 u127 127),Z1284,Z1284⟩,⟨Z1996,(R Z6554 u92 92),Z1996,Z1996⟩,⟨(R u128 (R u120 Z2881 120) 128),(R Z7458 u94 94),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39344 ok39344)
