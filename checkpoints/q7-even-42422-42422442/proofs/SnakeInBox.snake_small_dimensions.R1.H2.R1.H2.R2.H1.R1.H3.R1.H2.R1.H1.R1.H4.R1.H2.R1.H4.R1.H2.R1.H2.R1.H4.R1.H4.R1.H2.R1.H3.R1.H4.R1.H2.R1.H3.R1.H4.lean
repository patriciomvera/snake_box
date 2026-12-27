import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s38753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880243) (lf 7674728318260832927758) (lf 57349)) (node (lf 6510092313) (lf 918841536971112478) (lf 7231979464182001549372) (lf 6510092313)) (node (lf 64325524332597) (lf 7600815249972386922526) (lf 64325524332597) (lf 64325524332597)) (node (lf 8781650092566125297862) (lf 954875276826345536) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 79791760605869320014209030) (lf 3293449) (lf 7010510435711887654948) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 112163273048140) (lf 31338833158153) (lf 31338833158153)) (node (lf 94298575369917379513745432) (lf 7379472340983537303592) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1826967) (lf 950367283447365652) (lf 1826967) (lf 1826967))) (node (node (lf 113809185431687) (lf 3244351) (lf 6789167522324991524902) (lf 113809185431687)) (node (lf 59926672416805) (lf 783705508053106704) (lf 59926672416805) (lf 59926672416805)) (node (lf 69823350956063) (lf 7527109346167288709164) (lf 69823350956063) (lf 69823350956063)) (node (lf 1089999768121016514) (lf 1098994319367241776) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 1677910023) (lf 3211631) (lf 8707664940288851722288) (lf 1677910023)) (node (lf 7010555477762724118670) (lf 756688304577249304) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1646665) (lf 927843783054671924) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 9002776794681489833992) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1204359) (lf 2023543) (lf 7231871355800711905300) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 8781713131959281877052) (lf 88255274378863047984037892)) (node (lf 34638307680295) (lf 783713200876404766) (lf 34638307680295) (lf 34638307680295)) (node (lf 12396576851988690042896) (lf 927851480844189768) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 6198790635083801870468) (lf 3195173) (lf 6567833613938326896676) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 6862873421732043227152) (lf 128105521160359) (lf 128105521160359)) (node (lf 67624059232299) (lf 92367432876072) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368537) (lf 1004406082002976804) (lf 14564368537) (lf 14564368537))) (node (node (lf 7600842271574514024582) (lf 3375433) (lf 8560136018197622521894) (lf 7600842271574514024582)) (node (lf 15906250925) (lf 819734305072136208) (lf 15906250925) (lf 15906250925)) (node (lf 860289795624386718) (lf 918828888426643500) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16443613413) (lf 1044957721847988286) (lf 16443613413) (lf 16443613413))) (node (node (lf 3825410069) (lf 3187075) (lf 7231979457584931782704) (lf 3825410069)) (node (lf 35737416572945) (lf 7379481339386699038744) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311039013061) (lf 112156629106740) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726061) (lf 8707691939896383438856) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 13221568645) (lf 8523833403) (lf 9002803822876323872788) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 13086752820) (lf 9003074071839315427408) (lf 88859811120685952419553314)) (node (lf 105015642841239) (lf 819742000042917918) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990867) (lf 116556286394452) (lf 1990867) (lf 1990867))) (node (node (lf 1187979) (lf 3309867) (lf 7010591500505180471332) (lf 1187979)) (node (lf 8560118009301034123400) (lf 7379409277394614468624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 138001528610987) (lf 900812290893873192) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 1004406082137194534) (lf 1728667) (lf 1728667))) (node (node (lf 97316511015049) (lf 3473749) (lf 6789203553321033809962) (lf 97316511015049)) (node (lf 34637770743847) (lf 7527172381168909221904) (lf 34637770743847) (lf 34637770743847)) (node (lf 1597507) (lf 954858784151732270) (lf 1597507) (lf 1597507)) (node (lf 16577798375) (lf 8781289765007005958152) (lf 16577798375) (lf 16577798375))) (node (node (lf 3959676955) (lf 79169333919760) (lf 7674674294856513683506) (lf 3959676955)) (node (lf 1466419) (lf 7379535382582227583000) (lf 1466419) (lf 1466419)) (node (lf 5302231115) (lf 918834384642506806) (lf 5302231115) (lf 5302231115)) (node (lf 13503584176538449985582) (lf 8560226073697495678984) (lf 13503584176538449985582) (lf 13503584176538449985582)))) (node (node (node (lf 10134610055) (lf 14093884496544902529118) (lf 7674692292762348781588) (lf 10134610055)) (node (lf 1035927981128999046) (lf 109964249595968) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35737953558569) (lf 7600959365160463040542) (lf 35737953558569) (lf 35737953558569)) (node (lf 974937) (lf 1044951121154342920) (lf 974937) (lf 974937))) (node (node (lf 43431850270731) (lf 3522869) (lf 8707718976887310499876) (lf 43431850270731)) (node (lf 102816082649227) (lf 756683910288834576) (lf 102816082649227) (lf 102816082649227)) (node (lf 1423171021246464044) (lf 783720897457799212) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 876645) (lf 1062965521945559082) (lf 876645) (lf 876645))) (node (node (lf 46732801155093) (lf 3162467) (lf 7674701312056231444522) (lf 46732801155093)) (node (lf 105015240155303) (lf 954842294296150032) (lf 105015240155303) (lf 105015240155303)) (node (lf 117111747289221) (lf 7600959373956556062766) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757367775272) (lf 8560027915313891016712) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 86441664369572064459407374) (lf 878294296514854936) (lf 7010609525898806263864) (lf 86441664369572064459407374)) (node (lf 133053390700723) (lf 900803496814116888) (lf 133053390700723) (lf 133053390700723)) (node (lf 15906480331) (lf 102262634971194) (lf 15906480331) (lf 15906480331)) (node (lf 1958097) (lf 9002749776382260445198) (lf 1958097) (lf 1958097))))) (node (node (node (node (lf 90119) (lf 66528306159701) (lf 9003074035555431710734) (lf 90119)) (node (lf 319523) (lf 107212987891742) (lf 7674728343549600366652) (lf 319523)) (node (lf 33538661720085) (lf 756691607272882206) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092016033906830) (lf 113256140750912) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 110510650499207) (lf 3326223) (lf 9002758795676143108132) (lf 110510650499207)) (node (lf 57728186064937) (lf 113262784675918) (lf 57728186064937) (lf 57728186064937)) (node (lf 101717040758936) (lf 774711501327269928) (lf 101717040758936) (lf 101717040758936)) (node (lf 9076798002143725928598) (lf 1099000914557960212) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 96217938911371) (lf 3408193) (lf 6936768496512700645414) (lf 96217938911371)) (node (lf 97318390292645) (lf 900799095143563280) (lf 97318390292645) (lf 97318390292645)) (node (lf 34638576082975) (lf 918828887084367916) (lf 34638576082975) (lf 34638576082975)) (node (lf 7047258181) (lf 1062972119552196658) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268893331) (lf 3482023) (lf 7231952435987167510576) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 6420241640352802766872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535120437257) (lf 113254932676660) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250155) (lf 7674638242969750470664) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1597587) (lf 16577880247) (lf 6789167512429386874900) (lf 1597587)) (node (lf 125905692598437) (lf 107213927465004) (lf 8560172060188781084734) (lf 125905692598437)) (node (lf 93696104730989123407757334) (lf 783713205037154334) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027448525) (lf 109959619280968) (lf 14027448525) (lf 14027448525))) (node (node (lf 7379454317793767399558) (lf 3326245) (lf 7231916400593078714404) (lf 7379454317793767399558)) (node (lf 128104984289445) (lf 7600743184681767469072) (lf 128104984289445) (lf 128104984289445)) (node (lf 94902964506261946789871642) (lf 819747499211669544) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007709) (lf 1044951123033391140) (lf 1007709) (lf 1007709))) (node (node (lf 44531361898505) (lf 3391821) (lf 9002866883166711824422) (lf 44531361898505)) (node (lf 8707709976289488486564) (lf 7600896307069098344464) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 105015575691422) (lf 927836087681400876) (lf 105015575691422) (lf 105015575691422)) (node (lf 16443547813) (lf 950373883738456132) (lf 16443547813) (lf 16443547813))) (node (node (lf 101715094462613) (lf 3383707) (lf 7674728336952530599984) (lf 101715094462613)) (node (lf 11215908654132681342992) (lf 83567179104280) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119310502109321) (lf 113256140750900) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 7674692286165279014920) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 11074183301) (lf 16846315707) (lf 7674647256766074994708) (lf 11074183301)) (node (lf 100617059377319) (lf 116561319460916) (lf 100617059377319) (lf 100617059377319)) (node (lf 135802505322663) (lf 7379535385880762466334) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 950349690455752712) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 13758734475) (lf 3457327) (lf 8781478931584518651940) (lf 13758734475)) (node (lf 32438613270539) (lf 711647912404434960) (lf 32438613270539) (lf 32438613270539)) (node (lf 9224227824150620029098) (lf 918826691014000680) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021966727823514) (lf 950356289807319082) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 14027202705) (lf 3490135) (lf 6936804527508742930474) (lf 14027202705)) (node (lf 61027123585067) (lf 900799098364952592) (lf 61027123585067) (lf 61027123585067)) (node (lf 1663171) (lf 6863008546213539004462) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 6789068426640514777096) (lf 16040911047) (lf 16040911047))) (node (node (lf 1532059) (lf 79169334018064) (lf 9002839868166017318962) (lf 1532059)) (node (lf 63225878454323) (lf 900803493190172696) (lf 63225878454323) (lf 63225878454323)) (node (lf 15772278987) (lf 100064014368822) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 8707908112678497615880) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 13356032135) (lf 115457101795695841518534718) (lf 9002866873271107174420) (lf 13356032135)) (node (lf 31338833174565) (lf 6442975267) (lf 31338833174565) (lf 31338833174565)) (node (lf 66524279136297) (lf 900806795349000222) (lf 66524279136297) (lf 66524279136297)) (node (lf 974871) (lf 950352989393338382) (lf 974871) (lf 974871))) (node (node (lf 43433863553039) (lf 3522871) (lf 8707745998485074772004) (lf 43433863553039)) (node (lf 1053944579064430763) (lf 774698305040252944) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1548475) (lf 94562295382060) (lf 1548475) (lf 1548475)) (node (lf 942187) (lf 1098994318964588586) (lf 942187) (lf 942187))) (node (node (lf 10182981059645083369476) (lf 3342691) (lf 7674728333653995716650) (lf 10182981059645083369476)) (node (lf 131404458762415) (lf 6198817661073102192664) (lf 131404458762415) (lf 131404458762415)) (node (lf 8412670170696942895236) (lf 918829987938271278) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608430249) (lf 6789149491433807593480) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 999903581552459926) (lf 878304192119652376) (lf 8707709980683172020280) (lf 999903581552459926)) (node (lf 33538930286643) (lf 918817895323631640) (lf 33538930286643) (lf 33538930286643)) (node (lf 1062963875027697860) (lf 918836585008037946) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906709681) (lf 6789194530728616263694) (lf 15906709681) (lf 15906709681))))) (node (node (node (node (lf 548875) (lf 66528306044981) (lf 6789140490831622602772) (lf 548875)) (node (lf 29140078370853) (lf 92363272028195) (lf 9002893916859104002108) (lf 29140078370853)) (node (lf 93089501971846011145191444) (lf 774706001621647390) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523155985) (lf 116556688949312) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 84122371432581) (lf 3293461) (lf 6936741473815424745508) (lf 84122371432581)) (node (lf 97318121824421) (lf 13087211616) (lf 97318121824421) (lf 97318121824421)) (node (lf 101717040758936) (lf 7379481348182792060968) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901717) (lf 1004396186398179364) (lf 8120901717) (lf 8120901717))) (node (node (lf 113810124955783) (lf 3522881) (lf 6936777503711955402790) (lf 113810124955783)) (node (lf 11611234469) (lf 79171280076816) (lf 11611234469) (lf 11611234469)) (node (lf 69823216672815) (lf 94566053576748) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693605) (lf 936849883133509688) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671546515) (lf 3252619) (lf 9002839867066505691184) (lf 10671546515)) (node (lf 35737416622125) (lf 774702703086764056) (lf 35737416622125) (lf 35737416622125)) (node (lf 99135164195684672269221896) (lf 8456241204) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 59930564993069) (lf 7674647250169005228040) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 2483101701) (lf 13872496543863466164312) (lf 8707628896098669903892) (lf 2483101701)) (node (lf 125355869667493) (lf 107214061174830) (lf 8707908142365311565886) (lf 125355869667493)) (node (lf 101717107957911) (lf 900806791724957726) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027432137) (lf 954875277631717452) (lf 14027432137) (lf 14027432137))) (node (node (lf 1171595) (lf 3260711) (lf 9002803831672416895012) (lf 1171595)) (node (lf 101716705222793) (lf 684626316653428752) (lf 101716705222793) (lf 101716705222793)) (node (lf 105016045559987) (lf 918826688061112360) (lf 105016045559987) (lf 105016045559987)) (node (lf 614427) (lf 1062939679261450276) (lf 614427) (lf 614427))) (node (node (lf 3288473609) (lf 3440975) (lf 6789194546121779052586) (lf 3288473609)) (node (lf 26941189349391) (lf 837748703984304144) (lf 26941189349391) (lf 26941189349391)) (node (lf 35738356228145) (lf 94566053838892) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449944167) (lf 1044957723055947856) (lf 7449944167) (lf 7449944167))) (node (node (lf 119309428007061) (lf 3506559) (lf 8560226095687728234544) (lf 119309428007061)) (node (lf 11879702701) (lf 954846689523826712) (lf 11879702701) (lf 11879702701)) (node (lf 128107668906121) (lf 116556286296116) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 9002857859474782650376) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1006706695) (lf 2056381) (lf 7231952420594004721684) (lf 1006706695)) (node (lf 127005875314855) (lf 954870335600754742) (lf 127005875314855) (lf 127005875314855)) (node (lf 9076626847213796245654) (lf 900806791725056030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 950356287525617672) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 1679505) (lf 3244337) (lf 7674692301558441803812) (lf 1679505)) (node (lf 90068884478223274941366282) (lf 6420223621556246741008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1548349) (lf 927833890671411240) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 950362886877184042) (lf 794719) (lf 794719))) (node (node (lf 3422740499) (lf 3318163) (lf 9002839863767970807850) (lf 3422740499)) (node (lf 61026049777679) (lf 918813496874467344) (lf 61026049777679) (lf 61026049777679)) (node (lf 97926681079912863791333380) (lf 837765194645454894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12550627475) (lf 954870333050617872) (lf 8707709977384637136946) (lf 12550627475)) (node (lf 92487031301390908245950482) (lf 83569326686232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1679437) (lf 954863183003811894) (lf 1679437) (lf 1679437)) (node (lf 1076488969238724782) (lf 8707529813608332689422) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 9002947938064399990804) (lf 22541666230281)) (node (lf 26940786663433) (lf 13087260736) (lf 26940786663433) (lf 26940786663433)) (node (lf 66524816023605) (lf 927828391100006430) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777863) (lf 1071979316391034894) (lf 1777863) (lf 1777863))) (node (node (lf 81605370723237347941498886) (lf 3359035) (lf 8781587017975575740452) (lf 81605370723237347941498886)) (node (lf 1417261) (lf 774698309201002512) (lf 1417261) (lf 1417261)) (node (lf 35738356244527) (lf 94564442865708) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990885) (lf 950363986791481392) (lf 1990885) (lf 1990885))) (node (node (lf 14295408787) (lf 3309929) (lf 8707800044979138199594) (lf 14295408787)) (node (lf 131403384971431) (lf 711652308303462424) (lf 131403384971431) (lf 131403384971431)) (node (lf 6912860231) (lf 954858784957300782) (lf 6912860231) (lf 6912860231)) (node (lf 15638012073) (lf 8707610875103090622472) (lf 15638012073) (lf 15638012073))) (node (node (lf 2080579601) (lf 918841536568459288) (lf 8707718987882426777656) (lf 2080579601)) (node (lf 33538661834789) (lf 83570937561112) (lf 33538661834789) (lf 33538661834789)) (node (lf 100948774286038799349235726) (lf 102263037886522) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1908913) (lf 6936804512115580141582) (lf 1908913) (lf 1908913))))) (node (node (node (node (lf 1138821) (lf 13724918087123332661300) (lf 8707601874500905631764) (lf 1138821)) (node (lf 29140078338053) (lf 878301994438541356) (lf 9002947960054632546364) (lf 29140078338053)) (node (lf 1499191) (lf 774706005782396958) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 7822338331533634011208) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 92919001391241) (lf 3359007) (lf 8560054952304818077732) (lf 92919001391241)) (node (lf 101716705222823) (lf 6346364587667236257808) (lf 101716705222823) (lf 101716705222823)) (node (lf 34638710399019) (lf 900812289283096616) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288921) (lf 1004400584444756004) (lf 6510288921) (lf 6510288921))) (node (node (lf 7600770206283894702214) (lf 3227973) (lf 8707691956389057855526) (lf 7600770206283894702214)) (node (lf 15906218155) (lf 819734301314039824) (lf 15906218155) (lf 15906218155)) (node (lf 105015911309487) (lf 7822320301741961707564) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906709733) (lf 950363987596787772) (lf 15906709733) (lf 15906709733))) (node (node (lf 12282159239) (lf 3449251) (lf 8560136023695180660784) (lf 12282159239)) (node (lf 35737416622097) (lf 774702705234247704) (lf 35737416622097) (lf 35737416622097)) (node (lf 128106595147973) (lf 109959216431156) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429720636300764741676) (lf 7010591485112017682440) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4630814725) (lf 13872496542763149099064) (lf 6789194534027151147028) (lf 4630814725)) (node (lf 1368103) (lf 107214061633582) (lf 9003074065242245660740) (lf 1368103)) (node (lf 135802505339063) (lf 86869472083998) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 112158642536524) (lf 1728595) (lf 1728595))) (node (node (lf 11476787339) (lf 3162411) (lf 7674647265562168016932) (lf 11476787339)) (node (lf 6789194545579406164104) (lf 711647909451644944) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 105015911276715) (lf 92367030321192) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056415) (lf 950352991003951142) (lf 2056415) (lf 2056415))) (node (node (lf 10035389090457605750792) (lf 3293521) (lf 7674638261661448142890) (lf 10035389090457605750792)) (node (lf 61026184060967) (lf 954842291477413904) (lf 61026184060967) (lf 61026184060967)) (node (lf 4362575929) (lf 837765192095268910) (lf 4362575929) (lf 4362575929)) (node (lf 7449927719) (lf 6051171642093026263048) (lf 7449927719) (lf 7449927719))) (node (node (lf 972878684850667668) (lf 711647910458277904) (lf 9003056039848619868208) (lf 972878684850667668)) (node (lf 11879686313) (lf 819738699360550936) (lf 11879686313) (lf 11879686313)) (node (lf 8560262138234951729288) (lf 8456699956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 69826438291535) (lf 8707718961494147710984) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 9597689991) (lf 2007229) (lf 8781478922788425629716) (lf 9597689991)) (node (lf 127005875298439) (lf 900827140340645946) (lf 127005875298439) (lf 127005875298439)) (node (lf 35737953558581) (lf 86867861569566) (lf 35737953558581) (lf 35737953558581)) (node (lf 972894631594852500) (lf 950362884595482632) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 13758734469) (lf 3195187) (lf 9002857874867945439268) (lf 13758734469)) (node (lf 96218878664843) (lf 7527028265980833103888) (lf 96218878664843) (lf 96218878664843)) (node (lf 35738221977645) (lf 92367433236520) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827023) (lf 950367284923760682) (lf 1827023) (lf 1827023))) (node (node (lf 12013756563) (lf 3473761) (lf 8560136020396645777450) (lf 12013756563)) (node (lf 97318524510375) (lf 927820696129224720) (lf 97318524510375) (lf 97318524510375)) (node (lf 125908377215173) (lf 927837185984954414) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004680) (lf 6936714436824497684488) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1548437) (lf 107212048367632) (lf 8707746006181656166450) (lf 1548437)) (node (lf 133603213631667) (lf 7600959361861928157208) (lf 133603213631667) (lf 133603213631667)) (node (lf 12249124504285802504266) (lf 918836583665762362) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040960177) (lf 6936714440123032567822) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 6272640672762163413028) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 109964249989192) (lf 57727112241161) (lf 57727112241161)) (node (lf 35737953443865) (lf 86869472444446) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 950356288330924052) (lf 2023635) (lf 2023635))) (node (node (lf 96216999387275) (lf 3244349) (lf 9003056033251550101540) (lf 96216999387275)) (node (lf 33538124898341) (lf 7379481334988652527632) (lf 33538124898341) (lf 33538124898341)) (node (lf 35738356211743) (lf 7527091331768779194412) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 1044951123838697520) (lf 1892547) (lf 1892547))) (node (node (lf 14295408773) (lf 3244397) (lf 8781713122063677227050) (lf 14295408773)) (node (lf 105015105872015) (lf 711652312061558808) (lf 105015105872015) (lf 105015105872015)) (node (lf 15503843527) (lf 100059853537332) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 7231889363602151653384) (lf 7315742763) (lf 7315742763))) (node (node (lf 6509813777) (lf 107212585287704) (lf 9002947957855609290808) (lf 6509813777)) (node (lf 64324987412517) (lf 6862945487022662680606) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858300559) (lf 109957605818432) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990771) (lf 7674692289463813898254) (lf 1990771) (lf 1990771)))))) (node (node (node (node (node (lf 90117) (lf 16846315699) (lf 8781532962685419290638) (lf 90117)) (node (lf 6510092305) (lf 927848736225869854) (lf 7674701321951836094524) (lf 6510092305)) (node (lf 31339638464533) (lf 7822176178857304195102) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191291231262545068174) (lf 112156629106752) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 79791760605869320014209028) (lf 3326217) (lf 7674593222366639472676) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 112163273244748) (lf 57728185999397) (lf 57728185999397)) (node (lf 94300641436780481776877608) (lf 7527046293573482151976) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2023623) (lf 1004417076045676564) (lf 2023623) (lf 2023623))) (node (node (lf 96217938927759) (lf 3277119) (lf 6936741474914936373286) (lf 96217938927759)) (node (lf 59927477755949) (lf 819734300642934800) (lf 59927477755949) (lf 59927477755949)) (node (lf 34638576148527) (lf 7600896322462261133356) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1099000916437008432) (lf 1876069) (lf 1876069))) (node (node (lf 3691192343) (lf 3285391) (lf 9002812845468741419056) (lf 3691192343)) (node (lf 8781505959783715651750) (lf 7822176175558769311768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57729259987013) (lf 102261024309300) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846282987) (lf 6789194527430081380360) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 1597575) (lf 8523817079) (lf 8707610881700160389140) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 927848737165393964) (lf 9003074060844199149628) (lf 88255274414891845003001860)) (node (lf 93694038668630720082395158) (lf 7822203200455068467230) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12396644407632502259728) (lf 927851482857455688) (lf 12396644407632502259728) (lf 12396644407632502259728))) (node (node (lf 7379382255801213173892) (lf 3227941) (lf 6789194542823244169252) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 684626312492679184) (lf 128104447402121) (lf 128104447402121)) (node (lf 34638576115755) (lf 819747495453573160) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564270233) (lf 1004407181514620964) (lf 14564270233) (lf 14564270233))) (node (node (lf 1187857) (lf 3408201) (lf 8707709970787567370278) (lf 1187857)) (node (lf 12684992677) (lf 819734305474789392) (lf 12684992677) (lf 12684992677)) (node (lf 105015844192430) (lf 918828890037256236) (lf 105015844192430) (lf 105015844192430)) (node (lf 15906676933) (lf 1062972120357503038) (lf 15906676933) (lf 15906676933))) (node (node (lf 31337759285257) (lf 3219847) (lf 7674701315354766327856) (lf 31337759285257)) (node (lf 91880723694654925561987088) (lf 783709904489005080) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 128107132035269) (lf 112158239719476) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 8781478916191355863048) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1220741) (lf 2056435) (lf 6789203541226405904404) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 109964249595956) (lf 9003074085033454960744) (lf 88859811084653856798556166)) (node (lf 135802505322675) (lf 819742001653530654) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728659) (lf 116556689047636) (lf 1728659) (lf 1728659))) (node (node (lf 11611021451) (lf 3326251) (lf 7674674287159932289060) (lf 11611021451)) (node (lf 8560118009301034107016) (lf 7526983229984559317008) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 102816351084699) (lf 900812292504485928) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056395) (lf 1004407181648838694) (lf 2056395) (lf 2056395))) (node (node (lf 114908697059465) (lf 3539285) (lf 7010564482205951082538) (lf 114908697059465)) (node (lf 25841409253391) (lf 7600959357463881646096) (lf 25841409253391) (lf 25841409253391)) (node (lf 565315) (lf 95663954493486) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 9002650693891923230728) (lf 15638257863) (lf 15638257863))) (node (node (lf 1302683) (lf 107212047810576) (lf 8560118010396182773810) (lf 1302683)) (node (lf 32439284441139) (lf 7527109335172172431384) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893214411) (lf 954863182198341686) (lf 13893214411) (lf 13893214411)) (node (lf 13503584176538181550126) (lf 8707800026287440527368) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 11208351879) (lf 14093884496544902398014) (lf 8560136008302017871892) (lf 11208351879)) (node (lf 1035927981531652230) (lf 112163272884288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 35737953558553) (lf 7822320294045380313118) (lf 35737953558553) (lf 35737953558553)) (node (lf 729111) (lf 1044957718224109576) (lf 729111) (lf 729111))) (node (node (lf 43431850270727) (lf 3359031) (lf 9002866882067200196644) (lf 43431850270727)) (node (lf 129205167055019) (lf 756683910691487760) (lf 129205167055019) (lf 129205167055019)) (node (lf 1423172670715232300) (lf 783720899605282860) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 942181) (lf 1062972119015325738) (lf 942181) (lf 942181))) (node (node (lf 46732801122309) (lf 3195235) (lf 8560145027595900534826) (lf 46732801122309)) (node (lf 97318524477583) (lf 79172891050000) (lf 97318524477583) (lf 97318524477583)) (node (lf 8412670172896167502018) (lf 7822320302841473335342) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196222757233557544) (lf 8707601867903835865096) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 105014032031887) (lf 878296495538143256) (lf 7231970454783723536440) (lf 105014032031887)) (node (lf 133053122240658) (lf 7600977376260437671960) (lf 133053122240658) (lf 133053122240658)) (node (lf 130306155323589) (lf 102263037624378) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958065) (lf 6936741461720796839950) (lf 1958065) (lf 1958065))))) (node (node (node (node (lf 155655) (lf 66528306159669) (lf 6272631656766815633428) (lf 155655)) (node (lf 352291) (lf 107212987940894) (lf 8560172059089269456956) (lf 352291)) (node (lf 64325524299813) (lf 6420241643651337650206) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712209) (lf 113257751363648) (lf 1712209) (lf 1712209))) (node (node (lf 92919001325703) (lf 3457297) (lf 6494019616045590200356) (lf 92919001325703)) (node (lf 57727649128457) (lf 113262784872526) (lf 57727649128457) (lf 57727649128457)) (node (lf 12416630952) (lf 774711502937882664) (lf 12416630952) (lf 12416630952)) (node (lf 1777753) (lf 950350791846445092) (lf 1777753) (lf 1777753))) (node (node (lf 113810124955787) (lf 3440961) (lf 8560081975002093977638) (lf 113810124955787)) (node (lf 11879686315) (lf 918813493921480720) (lf 11879686315) (lf 11879686315)) (node (lf 69823216705583) (lf 927836086473326636) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258149) (lf 1004406083345154104) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671562903) (lf 3195253) (lf 7674674293757002055728) (lf 10671562903)) (node (lf 8781505959233624260750) (lf 774702702281457688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729259970569) (lf 116553870213172) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 8560081958509419560968) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 873778601320824964) (lf 16577781943) (lf 7010528441314304147476) (lf 873778601320824964)) (node (lf 125905424130181) (lf 107214061076526) (lf 8707746012778725933118) (lf 125905424130181)) (node (lf 93696104730988573316399126) (lf 819741997224329246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14027448521) (lf 109959619477576) (lf 14027448521) (lf 14027448521))) (node (node (lf 7379454317793767399556) (lf 3162407) (lf 7674638258362913259556) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 7822104113566684741648) (lf 101716168319113) (lf 101716168319113)) (node (lf 94905178124558541550665770) (lf 837761893963087912) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 761883) (lf 1044957720103157796) (lf 761883) (lf 761883))) (node (node (lf 3288473615) (lf 3457357) (lf 8560226090190170095654) (lf 3288473615)) (node (lf 1433647) (lf 7822257235954015617040) (lf 1433647) (lf 1433647)) (node (lf 35738356260921) (lf 927836089292013612) (lf 35738356260921) (lf 35738356260921)) (node (lf 15369543845) (lf 1062965523690389572) (lf 15369543845) (lf 15369543845))) (node (node (lf 101715094462601) (lf 3408255) (lf 8560172052492199690288) (lf 101715094462601)) (node (lf 11215908654132681310224) (lf 900803493190074392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 128106595131529) (lf 113257751363636) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941709) (lf 8560136001704948105224) (lf 1941709) (lf 1941709)))) (node (node (node (lf 13221666949) (lf 16846250171) (lf 8707664924895688933396) (lf 13221666949)) (node (lf 96218610196615) (lf 13087014964) (lf 96218610196615) (lf 96218610196615)) (node (lf 7010591510958326464662) (lf 7822257243650597011486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 1004392885984198664) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 1187973) (lf 3522863) (lf 9002839860469435924516) (lf 1187973)) (node (lf 58827831877675) (lf 711647914015047696) (lf 58827831877675) (lf 58827831877675)) (node (lf 9224227824150620029082) (lf 918826691416653864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321749) (lf 1004399485335765034) (lf 6510321749) (lf 6510321749))) (node (node (lf 936845489248256136) (lf 3359067) (lf 7010591503803715354666) (lf 936845489248256136)) (node (lf 61026049810447) (lf 900799098767605776) (lf 61026049810447) (lf 61026049810447)) (node (lf 1613893) (lf 819750793988456494) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 7674512142180183867400) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671579283) (lf 107212047908880) (lf 7010609522600271380530) (lf 10671579283)) (node (lf 32439284424723) (lf 918817891968090136) (lf 32439284424723) (lf 32439284424723)) (node (lf 13893197963) (lf 900819989085880374) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 9003074032256896827400) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 7305658333200028598407) (lf 3162371) (lf 8560172037099036901396) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 6442999872) (lf 22542605918217) (lf 22542605918217)) (node (lf 66524279136281) (lf 7822338308443889827870) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038938879508502) (lf 1004396184921784334) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 43433863667727) (lf 3178809) (lf 9002893903664964468772) (lf 43433863667727)) (node (lf 1053937981860438154) (lf 7822194185559232315408) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1548461) (lf 918828887084269612) (lf 1548461) (lf 1548461)) (node (lf 106994141370981130044981282) (lf 1004403883784994864) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10182981059645284720644) (lf 3178857) (lf 8560172049193664806954) (lf 10182981059645284720644)) (node (lf 131403519221903) (lf 6346391613663047041048) (lf 131403519221903) (lf 131403519221903)) (node (lf 8412670172895966150788) (lf 918829989951537198) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 6936723444023752441864) (lf 15638241481) (lf 15638241481))) (node (node (lf 999903581552459918) (lf 83567178965016) (lf 8781496956978144444472) (lf 999903581552459918)) (node (lf 31339638579237) (lf 927825092565123096) (lf 31339638579237) (lf 31339638579237)) (node (lf 1695823) (lf 918836587021303866) (lf 1695823) (lf 1695823)) (node (lf 1941713) (lf 6936768483318561112078) (lf 1941713) (lf 1941713))))) (node (node (node (node (lf 548883) (lf 66528305913909) (lf 6936714443421567451156) (lf 548883)) (node (lf 24741763391493) (lf 92363473551400) (lf 8560226102284798001212) (lf 24741763391493)) (node (lf 93091568025198314593337380) (lf 7822194193255813709854) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 8053850176) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 92918464454789) (lf 3408153) (lf 7010528450110397169700) (lf 92918464454789)) (node (lf 101716168335525) (lf 13087260768) (lf 101716168335525) (lf 101716168335525)) (node (lf 12416516248) (lf 783718700582027304) (lf 12416516248) (lf 12416516248)) (node (lf 5973385241) (lf 950356289404665892) (lf 5973385241) (lf 5973385241))) (node (node (lf 113811198697607) (lf 3547567) (lf 6936804525309719674918) (lf 113811198697607)) (node (lf 130303739125925) (lf 79172890689552) (lf 130303739125925) (lf 130303739125925)) (node (lf 69823216672799) (lf 94566456229932) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 1004417078461595704) (lf 7852564549) (lf 7852564549))) (node (node (lf 12282159251) (lf 3375481) (lf 7010609521500759752752) (lf 12282159251)) (node (lf 26941189365777) (lf 7527046284777389129752) (lf 26941189365777) (lf 26941189365777)) (node (lf 99135754527527676485877768) (lf 918844280247222324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1639370194860933196) (lf 8707664918298619166728) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 4630585349) (lf 13872496543863466164280) (lf 8781415872393642328084) (lf 4630585349)) (node (lf 1026915284316102788) (lf 900827139535339566) (lf 9003074061943710777406) (lf 1026915284316102788)) (node (lf 135802102669491) (lf 918821190502875166) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027432081) (lf 954875279242330188) (lf 14027432081) (lf 14027432081))) (node (node (lf 1269899) (lf 3309863) (lf 6789203550022498926628) (lf 1269899)) (node (lf 128105521225897) (lf 6198817656675055681552) (lf 128105521225897) (lf 128105521225897)) (node (lf 105016045559979) (lf 927833887450071080) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007643) (lf 1062972118612672548) (lf 1007643) (lf 1007643))) (node (node (lf 5435957257) (lf 3457359) (lf 6936768498711723900970) (lf 5435957257)) (node (lf 61026184060971) (lf 900799095143661584) (lf 61026184060971) (lf 61026184060971)) (node (lf 4362592313) (lf 94566456492076) (lf 4362592313) (lf 4362592313)) (node (lf 7986815079) (lf 1099000918584492112) (lf 7986815079) (lf 7986815079))) (node (node (lf 119309428007049) (lf 3539327) (lf 8707800048277673082928) (lf 119309428007049)) (node (lf 97318524493969) (lf 83569326587928) (lf 97318524493969) (lf 97318524493969)) (node (lf 8560262142083443769540) (lf 116556688949300) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826438324303) (lf 7231979435594699227144) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 2617319431) (lf 16846332141) (lf 7674674278363839266836) (lf 2617319431)) (node (lf 100617059360903) (lf 107214598307894) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076653869361651826838) (lf 918821190502973470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 1004399483054063624) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 13758734481) (lf 3309873) (lf 8560136017098110894116) (lf 13758734481)) (node (lf 90068884532266470469812234) (lf 6715371526736136437776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738222026805) (lf 954855486422417448) (lf 35738222026805) (lf 35738222026805)) (node (lf 778319) (lf 1004406082405629994) (lf 778319) (lf 778319))) (node (node (lf 10134659219) (lf 3375457) (lf 7010609518202224869418) (lf 10134659219)) (node (lf 61027123585039) (lf 918813497277120528) (lf 61027123585039) (lf 61027123585039)) (node (lf 97926681115941660810297348) (lf 837765196658720814) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 6272631650169745866760) (lf 1908841) (lf 1908841))) (node (node (lf 12550627467) (lf 79171280199696) (lf 9002857882564526833714) (lf 12550627467)) (node (lf 92487031319405306755432466) (lf 83570937298968) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388921925) (lf 100063611977782) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960233) (lf 6272631653468280750094) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 40133852274697) (lf 3293443) (lf 8707908119275567382548) (lf 40133852274697)) (node (lf 57727649128487) (lf 918844288233209928) (lf 57727649128487) (lf 57727649128487)) (node (lf 31339638497305) (lf 927828392710619166) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023641) (lf 950349691261059092) (lf 2023641) (lf 2023641))) (node (node (lf 81605370723245044590043146) (lf 3391803) (lf 9002947946860493013028) (lf 81605370723245044590043146)) (node (lf 26941055131685) (lf 783705503489703952) (lf 26941055131685) (lf 26941055131685)) (node (lf 35738356244511) (lf 94566053478444) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 1004407182319927344) (lf 1876163) (lf 1876163))) (node (node (lf 10268876933) (lf 3342697) (lf 9002947950159027896362) (lf 10268876933)) (node (lf 105015105904783) (lf 7379409281792660979736) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893181639) (lf 95665565466670) (lf 13893181639) (lf 13893181639)) (node (lf 1049465172316979368) (lf 6494019600652427411464) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 4362330137) (lf 927848735823216664) (lf 8707746009480191049784) (lf 4362330137)) (node (lf 33538661834773) (lf 83571340214296) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465358) (lf 918844280247222336) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638077617) (lf 8707691943194918322190) (lf 15638077617) (lf 15638077617))))) (node (node (node (node (lf 1204357) (lf 16443662549) (lf 9002749779680795328532) (lf 1204357)) (node (lf 55528894341157) (lf 878304193461829676) (lf 8707908141265799938108) (lf 55528894341157)) (node (lf 34638441930803) (lf 783713200071098398) (lf 34638441930803) (lf 34638441930803)) (node (lf 44535388905489) (lf 918844281589432392) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 110511187435657) (lf 3490079) (lf 8707628904894762926116) (lf 110511187435657)) (node (lf 97318121824393) (lf 6420151563962208682000) (lf 97318121824393) (lf 97318121824393)) (node (lf 33539064487979) (lf 927833887449972776) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901705) (lf 950360687451242532) (lf 8120901705) (lf 8120901705))) (node (node (lf 7600842263877932630150) (lf 3260741) (lf 9002839861568947552294) (lf 7600842263877932630150)) (node (lf 11879686309) (lf 7379517363785671557136) (lf 11879686309) (lf 11879686309)) (node (lf 105015911309471) (lf 900814489917128748) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443580645) (lf 1004407183125233724) (lf 16443580645) (lf 16443580645))) (node (node (lf 6715326495144419672198) (lf 3473785) (lf 8707709976285125509168) (lf 6715326495144419672198)) (node (lf 35737416605737) (lf 774702707247513624) (lf 35737416605737) (lf 35737416605737)) (node (lf 110514274869385) (lf 109959619084340) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639370194458083372) (lf 7231952413996934955016) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 1122437) (lf 2056315) (lf 6936768486617095995412) (lf 1122437)) (node (lf 30239724216359) (lf 107214061682734) (lf 8707908152260916215888) (lf 30239724216359)) (node (lf 101717107859607) (lf 86869874737182) (lf 101717107859607) (lf 101717107859607)) (node (lf 696403) (lf 112158642733132) (lf 696403) (lf 696403))) (node (node (lf 13624270987) (lf 3195179) (lf 8707664933691781955620) (lf 13624270987)) (node (lf 8560118009301034123428) (lf 6715326490739862650896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 105015911276699) (lf 92367432974376) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826971) (lf 1004396186532397094) (lf 1826971) (lf 1826971))) (node (node (lf 9731956873) (lf 3342673) (lf 8560081977201117233194) (lf 9731956873)) (node (lf 34637904994319) (lf 79171280175120) (lf 34637904994319) (lf 34637904994319)) (node (lf 4362575921) (lf 95661807009838) (lf 4362575921) (lf 4362575921)) (node (lf 7986798631) (lf 6936615357632695353352) (lf 7986798631) (lf 7986798631))) (node (node (lf 7969822186296669536392) (lf 878288798419763216) (lf 9003074054247129382960) (lf 7969822186296669536392)) (node (lf 11879686289) (lf 819738701508034584) (lf 11879686289) (lf 11879686289)) (node (lf 8560262142083443769480) (lf 837769590544482358) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438094895) (lf 9002866866674037407752) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 10134560903) (lf 1941693) (lf 9002839851673342902292) (lf 10134560903)) (node (lf 819750800968704134) (lf 107214866743354) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 31339772813353) (lf 86869472182302) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098997070630109332) (lf 1004406080123928584) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 1679533) (lf 3227955) (lf 7231979450987862016036) (lf 1679533)) (node (lf 129204361732267) (lf 7600815242275805528080) (lf 129204361732267) (lf 129204361732267)) (node (lf 11658630518499585720364) (lf 783720896652492844) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1826975) (lf 950373881993625642) (lf 1826975) (lf 1826975))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 8707709972986590625834) (lf 7748434236364146507923)) (node (lf 105015240155307) (lf 927820696531877904) (lf 105015240155307) (lf 105015240155307)) (node (lf 117111478853765) (lf 95663954591790) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757368004648) (lf 7010501413119470108680) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 12617728148) (lf 79173293465616) (lf 9002947954557074407474) (lf 12617728148)) (node (lf 133602945163411) (lf 7822320290746845429784) (lf 133602945163411) (lf 133602945163411)) (node (lf 14027432139) (lf 927843783054721082) (lf 14027432139) (lf 14027432139)) (node (lf 1958121) (lf 7010501416418004992014) (lf 1958121) (lf 1958121)))) (node (node (node (lf 79791760533807327459983364) (lf 3178761) (lf 6494001601647080685604) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 109964250038344) (lf 31339370061861) (lf 31339370061861)) (node (lf 66524816023593) (lf 86869875097630) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 1004399483859370004) (lf 1728663) (lf 1728663))) (node (node (lf 113809185431691) (lf 3277117) (lf 8781713118765142343716) (lf 113809185431691)) (node (lf 59926403964965) (lf 7600842263873569800208) (lf 59926403964965) (lf 59926403964965)) (node (lf 69823350956087) (lf 819749696624312364) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990891) (lf 1044957720908464176) (lf 1990891) (lf 1990891))) (node (node (lf 954846693886673028) (lf 3260781) (lf 9003074050948594499626) (lf 954846693886673028)) (node (lf 131404458746023) (lf 6346436649659320827928) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893165191) (lf 100062001020980) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 7674611221371986198536) (lf 7449960491) (lf 7449960491))) (node (node (lf 6510092319) (lf 878297595452440606) (lf 8707908139066776682552) (lf 6510092319)) (node (lf 64324987412501) (lf 756691603112132638) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967695) (lf 109959216431168) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 8560136005003482988558) (lf 7852679219) (lf 7852679219)))))) (node (node (node (node (node (lf 155653) (lf 9224480056519836713138) (lf 8560226076996030562318) (lf 155653)) (node (lf 1297071879068254224) (lf 954870333990141982) (lf 8707718990081450033212) (lf 1297071879068254224)) (node (lf 64325255864357) (lf 756691605259616286) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297806) (lf 112158239719488) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 84122371432583) (lf 3162383) (lf 8560036937906308562980) (lf 84122371432583)) (node (lf 57727112224777) (lf 112163273293900) (lf 57727112224777) (lf 57727112224777)) (node (lf 94300641405253634983526424) (lf 7600833269868454576168) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1630359) (lf 1062965520469164052) (lf 1630359) (lf 1630359))) (node (node (lf 113810124972175) (lf 3350935) (lf 9002776811174164250662) (lf 113810124972175)) (node (lf 59927477723173) (lf 837748699420852240) (lf 59927477723173) (lf 59927477723173)) (node (lf 34638576148511) (lf 837764095133827116) (lf 34638576148511) (lf 34638576148511)) (node (lf 7315726437) (lf 950367285460631602) (lf 7315726437) (lf 7315726437))) (node (node (lf 3691241495) (lf 3309935) (lf 6936804530807277813808) (lf 3691241495)) (node (lf 8781442908838841073806) (lf 756688306724732952) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 57729259986953) (lf 109955995140148) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 6936768480020026228744) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1204363) (lf 8121147447) (lf 6494019607249497178132) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 954870334929666092) (lf 9003083068043453907004) (lf 88255274414894044026257412)) (node (lf 93696104730989123407855654) (lf 783713203023888414) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12396644407632368042000) (lf 954873078608461896) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 7379454313395251101828) (lf 3260709) (lf 6936768495413189017636) (lf 7379454313395251101828)) (node (lf 101716705222821) (lf 7379382255796850196496) (lf 101716705222821) (lf 101716705222821)) (node (lf 34638576050203) (lf 7600878305864728363048) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311240331416) (lf 950367284521107492) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 1140973577) (lf 3424585) (lf 9002857875967457067046) (lf 1140973577)) (node (lf 130304812884133) (lf 837748699823554576) (lf 130304812884133) (lf 130304812884133)) (node (lf 105015844192414) (lf 918828890439909420) (lf 105015844192414) (lf 105015844192414)) (node (lf 15906676901) (lf 1071979319612260414) (lf 15906676901) (lf 15906676901))) (node (node (lf 3825410057) (lf 3416479) (lf 8707718983484380266544) (lf 3825410057)) (node (lf 11215908654132681343016) (lf 819738698689445912) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 114912455598217) (lf 112158642372660) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 9002839845076273135624) (lf 1941733) (lf 1941733)))) (node (node (node (lf 1351813) (lf 2056427) (lf 6936777493816350752788) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 112163272884276) (lf 9003083094431732973676) (lf 88859811120682653817520134)) (node (lf 100617327796375) (lf 819742002056183838) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 8456700000) (lf 1744981) (lf 1744981))) (node (node (lf 1417355) (lf 3375405) (lf 8560118002699601379364) (lf 1417355)) (node (lf 1400875) (lf 7600770206279531741200) (lf 1400875) (lf 1400875)) (node (lf 138001260109995) (lf 900812292907139112) (lf 138001260109995) (lf 138001260109995)) (node (lf 1663131) (lf 1044957720237375526) (lf 1663131) (lf 1663131))) (node (node (lf 11879456905) (lf 3359063) (lf 8707664936990316838954) (lf 11879456905)) (node (lf 61026049810471) (lf 7822320286348798918672) (lf 61026049810471) (lf 61026049810471)) (node (lf 1614019) (lf 95665565106222) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 6272559592575707807752) (lf 15638257831) (lf 15638257831))) (node (node (lf 1269907) (lf 837748700024881168) (lf 8707691962986127622194) (lf 1269907)) (node (lf 63225610018867) (lf 7822257240352062128152) (lf 63225610018867) (lf 63225610018867)) (node (lf 15772262603) (lf 100062001102902) (lf 15772262603) (lf 15772262603)) (node (lf 16040943823) (lf 8781587002582412951560) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 13355835527) (lf 14093884496544365527102) (lf 8707709960891962720276) (lf 13355835527)) (node (lf 1384489) (lf 113262784528448) (lf 1384489) (lf 1384489)) (node (lf 66524816023607) (lf 900806793335734302) (lf 66524816023607) (lf 66524816023607)) (node (lf 974919) (lf 1062965519663857672) (lf 974919) (lf 974919))) (node (node (lf 25840603766799) (lf 3408183) (lf 7674728330355460833316) (lf 25840603766799)) (node (lf 129204361715851) (lf 774698304234946576) (lf 129204361715851) (lf 129204361715851)) (node (lf 12685107373) (lf 783720901215895596) (lf 12685107373) (lf 12685107373)) (node (lf 876647) (lf 1071972721200316458) (lf 876647) (lf 876647))) (node (node (lf 10182836929063844724740) (lf 3228003) (lf 8707718980185845383210) (lf 10182836929063844724740)) (node (lf 131403519221927) (lf 79173293703184) (lf 131403519221927) (lf 131403519221927)) (node (lf 7822338331541218279556) (lf 900815589428756526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257865) (lf 9002749773083725561864) (lf 15638257865) (lf 15638257865))) (node (node (lf 105014031999119) (lf 878297595049787416) (lf 7674692312553558081592) (lf 105014031999119)) (node (lf 133053390676114) (lf 7822338305145354944536) (lf 133053390676114) (lf 133053390676114)) (node (lf 14027432133) (lf 900822186498523194) (lf 14027432133) (lf 14027432133)) (node (lf 16040730801) (lf 8707628892800135020558) (lf 16040730801) (lf 16040730801))))) (node (node (node (node (lf 548871) (lf 64329148440629) (lf 6493992585651732906004) (lf 548871)) (node (lf 417827) (lf 878296496611885096) (lf 8707746011679214305340) (lf 417827)) (node (lf 64325524299797) (lf 774706000816341022) (lf 64325524299797) (lf 64325524299797)) (node (lf 44535523156041) (lf 116554675683392) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 110511187370119) (lf 3178773) (lf 6567806592340562624548) (lf 110511187370119)) (node (lf 57728185999369) (lf 113262784921678) (lf 57728185999369) (lf 57728185999369)) (node (lf 12416630936) (lf 783718697629237288) (lf 12416630936) (lf 12416630936)) (node (lf 6510288981) (lf 1004393987374891044) (lf 6510288981) (lf 6510288981))) (node (node (lf 113811198697611) (lf 3473729) (lf 8707655927592038826022) (lf 113811198697611)) (node (lf 130304007577771) (lf 927820693310439440) (lf 130304007577771) (lf 130304007577771)) (node (lf 69823216705567) (lf 954857684640202796) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852630117) (lf 950363987328352312) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268893319) (lf 3277173) (lf 8560118009296671146032) (lf 10268893319)) (node (lf 1450033) (lf 6715389545532692463640) (lf 1450033) (lf 1450033)) (node (lf 57729796874249) (lf 6442975284) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 8707655911099364409352) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 1089541) (lf 135805928259766) (lf 7674611227969055965204) (lf 1089541)) (node (lf 125905692565637) (lf 878301994572759086) (lf 8560226103384309628990) (lf 125905692565637)) (node (lf 105015777091763) (lf 837756396002246686) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858284177) (lf 7822347340931912024140) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 1138699) (lf 3211559) (lf 8560081973902582349860) (lf 1138699)) (node (lf 128105521160357) (lf 684626314640162832) (lf 128105521160357) (lf 128105521160357)) (node (lf 94905178124558541550665754) (lf 837761898123837480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007699) (lf 1062939679261351972) (lf 1007699) (lf 1007699))) (node (node (lf 5435957263) (lf 3359055) (lf 9003074048749571244070) (lf 5435957263)) (node (lf 26941189349415) (lf 837748701971038224) (lf 26941189349415) (lf 26941189349415)) (node (lf 35738356260913) (lf 927836089694666796) (lf 35738356260913) (lf 35738356260913)) (node (lf 9003074085041038983332) (lf 1098994320709419076) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 101715094446217) (lf 3441023) (lf 8707746005082144538672) (lf 101715094446217)) (node (lf 11215908654132547092496) (lf 918817891967991832) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311039013001) (lf 113258154016820) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941677) (lf 8707709954294892953608) (lf 1941677) (lf 1941677)))) (node (node (node (lf 13221798021) (lf 2056437) (lf 9002812830075578630164) (lf 13221798021)) (node (lf 127005338443943) (lf 13087260724) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076653869361651925158) (lf 837756398552432670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 1004393985495842824) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 11611021445) (lf 3178801) (lf 7010609514903689986084) (lf 11611021445)) (node (lf 90067113590792198824411146) (lf 711647914417700880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9224227824150619963546) (lf 927833888658145320) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321741) (lf 950357389318963242) (lf 6510321741) (lf 6510321741))) (node (node (lf 1204243) (lf 3391835) (lf 7231952432688632627242) (lf 1204243)) (node (lf 34637770711055) (lf 7822338300747308433424) (lf 34637770711055) (lf 34637770711055)) (node (lf 46734412161093) (lf 7379517380278345973806) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 8707529810309797806088) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671579275) (lf 900827137522073616) (lf 7674692309255023198258) (lf 10671579275)) (node (lf 92484965266054652776169490) (lf 927825091357048856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15772246155) (lf 918834385984782390) (lf 15772246155) (lf 15772246155)) (node (lf 16040714415) (lf 6272559595874242691086) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1122313) (lf 3187075) (lf 8707745989688981749780) (lf 1122313)) (node (lf 57727112241189) (lf 13087014976) (lf 57727112241189) (lf 57727112241189)) (node (lf 35737953542185) (lf 918821191845249054) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777875) (lf 1004407180038225934) (lf 1777875) (lf 1777875))) (node (node (lf 81604190059559036492267526) (lf 3211577) (lf 8560226089090658467876) (lf 81604190059559036492267526)) (node (lf 1053944578930204810) (lf 774698307187736592) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1564735) (lf 927836086473228332) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 950362887279837232) (lf 1892581) (lf 1892581))) (node (node (lf 10268876947) (lf 3211625) (lf 8707746001783609655338) (lf 10268876947)) (node (lf 105015105904807) (lf 711652307498156056) (lf 105015105904807) (lf 105015105904807)) (node (lf 1630279) (lf 927837188803641390) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 7674593206973476683784) (lf 15638241449) (lf 15638241449))) (node (node (lf 999903581552427150) (lf 83567380529176) (lf 9002857885863061717048) (lf 999903581552427150)) (node (lf 31339638579221) (lf 954846690329395224) (lf 31339638579221) (lf 31339638579221)) (node (lf 61028331806735) (lf 954865382027067450) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941681) (lf 9002803819577788989454) (lf 1941681) (lf 1941681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13724918087124272316468) (lf 7010501419716539875348) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 107213658783784) (lf 8707800054874742849596) (lf 55528357437477)) (node (lf 93091568025198314593337364) (lf 774706003769131038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523123217) (lf 8456503360) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 92919001325701) (lf 3424537) (lf 7231889378995314442276) (lf 92919001325701)) (node (lf 92919941079177) (lf 13087260792) (lf 92919941079177) (lf 92919941079177)) (node (lf 1531963) (lf 837761893560385576) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 1004399484933111844) (lf 6510288969) (lf 6510288969))) (node (node (lf 113811198828687) (lf 3178821) (lf 7674674288259443916838) (lf 113811198828687)) (node (lf 12684992683) (lf 79173293342736) (lf 12684992683) (lf 12684992683)) (node (lf 69823216607263) (lf 7527172396562072010796) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564517) (lf 1044957721445335096) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671546503) (lf 3408249) (lf 7231970450385677025328) (lf 10671546503)) (node (lf 35737416622121) (lf 7600833261072361553944) (lf 35737416622121) (lf 35737416622121)) (node (lf 99135754527527676485861384) (lf 927851479636181044) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1639370194860933164) (lf 9002812823478508863496) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 2483200005) (lf 13872496543863466033208) (lf 9002776801278559600660) (lf 2483200005)) (node (lf 125355601207428) (lf 918841538044854318) (lf 8707800059272789360708) (lf 125355601207428)) (node (lf 105015777091751) (lf 954849988058710046) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027399313) (lf 954875279644983372) (lf 14027399313) (lf 14027399313))) (node (node (lf 1400971) (lf 3326247) (lf 6936777502612443775012) (lf 1400971)) (node (lf 128104984289417) (lf 6346391609265000529936) (lf 128104984289417) (lf 128104984289417)) (node (lf 103916399648939) (lf 954855485616947240) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608356753915930) (lf 1098994318561935396) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 44533509398537) (lf 3539279) (lf 7010555475006696325162) (lf 44533509398537)) (node (lf 34637904994343) (lf 918813493921579024) (lf 34637904994343) (lf 34637904994343)) (node (lf 4362592305) (lf 94566456688684) (lf 4362592305) (lf 4362592305)) (node (lf 7047274567) (lf 1099008065611399276) (lf 7047274567) (lf 7047274567))) (node (node (lf 828746454143238280) (lf 684626312694005776) (lf 9002947953457562779696) (lf 828746454143238280)) (node (lf 11879702697) (lf 83570937200664) (lf 11879702697) (lf 11879702697)) (node (lf 7969930299079227113608) (lf 8053850164) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438324271) (lf 7674701293364533772296) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 2617368583) (lf 16846332093) (lf 8560117993903508357140) (lf 2617368583)) (node (lf 127005875364007) (lf 107214598504502) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076653868811560468630) (lf 927828389891932190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 950360685572194312) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 1417349) (lf 3326257) (lf 8707709969688055742500) (lf 1417349)) (node (lf 90068884532267569981440010) (lf 756683906530738192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 35738222026797) (lf 954855488033030184) (lf 35738222026797) (lf 35738222026797)) (node (lf 1040479) (lf 950363986388828202) (lf 1040479) (lf 1040479))) (node (node (lf 12013707411) (lf 3408225) (lf 7231970447087142141994) (lf 12013707411)) (node (lf 91277957943850287122169870) (lf 7822347307946563190800) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 97926681115943859833552900) (lf 900815587818078254) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500755017) (lf 6493992579054663139336) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1269909) (lf 107212048171024) (lf 8707718984583891894322) (lf 1269909)) (node (lf 92487031319406406267060242) (lf 83571339952152) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 59928820162629) (lf 100064014630966) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958125) (lf 6493992582353198022670) (lf 1958125) (lf 1958125)))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 8781713109969049321492) (lf 40134926016521)) (node (lf 31338833174537) (lf 927851487487967304) (lf 31338833174537) (lf 31338833174537)) (node (lf 66524279119913) (lf 927828393113272350) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777815) (lf 1004392886789505044) (lf 1777815) (lf 1777815))) (node (node (lf 81605370723245044590043142) (lf 3178813) (lf 8707908128071660404772) (lf 81605370723245044590043142)) (node (lf 33538393350187) (lf 6862972500923845558288) (lf 33538393350187) (lf 33538393350187)) (node (lf 69823350956091) (lf 6863008545114027376684) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925351) (lf 950367285326413872) (lf 1925351) (lf 1925351))) (node (node (lf 14295441557) (lf 3178861) (lf 8707908131370195288106) (lf 14295441557)) (node (lf 131404458746027) (lf 7822131139562495524888) (lf 131404458746027) (lf 131404458746027)) (node (lf 15503794375) (lf 95665968119854) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 6789167505832317108232) (lf 1925227) (lf 1925227))) (node (node (lf 6509813785) (lf 107212585041944) (lf 9002893914660080746552) (lf 6509813785)) (node (lf 64325524299827) (lf 6346436652957855711262) (lf 64325524299827) (lf 64325524299827)) (node (lf 100949364644900102929432590) (lf 927851479636181056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1712305) (lf 7010609502809062080526) (lf 1712305) (lf 1712305))))) (node (node (node (node (lf 1597573) (lf 16443547861) (lf 6272640663966070390804) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 107213926957100) (lf 8781695117560772362300) (lf 88253503491431971867082756)) (node (lf 31339772796967) (lf 6715398556030482104350) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395921) (lf 918844283200045128) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 110512261177481) (lf 3244321) (lf 8781415881189735350308) (lf 110512261177481)) (node (lf 128104984289447) (lf 684626311687372816) (lf 128104984289447) (lf 128104984289447)) (node (lf 33539064487963) (lf 92365419610152) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 1004403882979688484) (lf 8120901657) (lf 8120901657))) (node (node (lf 7600842271574581174410) (lf 3293509) (lf 7231970444888118886438) (lf 7600842271574581174410)) (node (lf 12685025453) (lf 7822239221555506102288) (lf 12685025453) (lf 12685025453)) (node (lf 105015911243935) (lf 900814491930394668) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638241477) (lf 1062965523153518652) (lf 15638241477) (lf 15638241477))) (node (node (lf 1253401) (lf 3506553) (lf 8781496952580097933360) (lf 1253401)) (node (lf 26941055115281) (lf 783709901536215064) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912455614601) (lf 927853678659469364) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941739) (lf 7674674271766769500168) (lf 1941739) (lf 1941739)))) (node (node (node (lf 10000343173) (lf 8523833459) (lf 7010555462912068419604) (lf 10000343173)) (node (lf 30239321546759) (lf 107214597963828) (lf 9003056057440805912656) (lf 30239321546759)) (node (lf 135802102669479) (lf 6863008537417445982238) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745107) (lf 954876377143345230) (lf 1745107) (lf 1745107))) (node (node (lf 11476885643) (lf 3244331) (lf 9002812838871671652388) (lf 11476885643)) (node (lf 8560081976655523119240) (lf 6862900443329807499280) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 138001528610995) (lf 7527172394363048755240) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728715) (lf 1004399485067329574) (lf 1728715) (lf 1728715))) (node (node (lf 11879456911) (lf 3375445) (lf 8707655929791062081578) (lf 11879456911)) (node (lf 61027123601455) (lf 79172890787856) (lf 61027123601455) (lf 61027123601455)) (node (lf 4362543153) (lf 900815587817979950) (lf 4362543153) (lf 4362543153)) (node (lf 6912794663) (lf 7231763262812585050120) (lf 6912794663) (lf 6912794663))) (node (node (lf 972878684850667656) (lf 878296495001272336) (lf 6936804531906789441586) (lf 972878684850667656)) (node (lf 11879653521) (lf 819738703118647320) (lf 11879653521) (lf 11879653521)) (node (lf 8560262142083443753096) (lf 837769594705231926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13503584176538450182190) (lf 7674728314962298044424) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 11208302727) (lf 16443613373) (lf 7010609506107596963860) (lf 11208302727)) (node (lf 1035927981531660455) (lf 107214866939962) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 31339772813337) (lf 86869874835486) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098995421161226388) (lf 950373879711924232) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 918828891648376964) (lf 3277107) (lf 7674701308757696561188) (lf 918828891648376964)) (node (lf 102815948431499) (lf 7822176171160722800656) (lf 102815948431499) (lf 102815948431499)) (node (lf 11658630518499585720364) (lf 6715398563727063498796) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 12986944728738600517712) (lf 1004417077522071594) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1220629) (lf 3514795) (lf 8781496949281563050026) (lf 1220629)) (node (lf 97318524510351) (lf 954842292282884112) (lf 97318524510351) (lf 97318524510351)) (node (lf 125907571875973) (lf 95665565204526) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282128667113555558440) (lf 7231862342004387381256) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1302559) (lf 107212048416784) (lf 8707908135768241799218) (lf 1302559)) (node (lf 133603213598867) (lf 900803494800850968) (lf 133603213598867) (lf 133603213598867)) (node (lf 130305886871749) (lf 954865381221597242) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927441) (lf 8560027918612425900046) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 79791760605864921497911300) (lf 3211529) (lf 6789149506826970382372) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 927853686511222860) (lf 26940786647049) (lf 26940786647049)) (node (lf 66524816023577) (lf 6862963506918730334248) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827015) (lf 1004403881905946644) (lf 1827015) (lf 1827015))) (node (node (lf 87420906365063) (lf 3162431) (lf 9003074047650059616292) (lf 87420906365063)) (node (lf 59927477723179) (lf 7822203192758487072784) (lf 59927477723179) (lf 59927477723179)) (node (lf 35738356146207) (lf 819749698637578284) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925315) (lf 1062965522348212272) (lf 1925315) (lf 1925315))) (node (node (lf 1237015) (lf 3342701) (lf 6789203556619568693296) (lf 1237015)) (node (lf 131403384938639) (lf 6420223625954293252120) (lf 131403384938639) (lf 131403384938639)) (node (lf 15503777927) (lf 100063611633716) (lf 15503777927) (lf 15503777927)) (node (lf 16040960235) (lf 8560054936911655288840) (lf 16040960235) (lf 16040960235))) (node (node (lf 4362280977) (lf 107212987334686) (lf 9003056044246666379320) (lf 4362280977)) (node (lf 33538930286629) (lf 7379454321087469649950) (lf 33538930286629) (lf 33538930286629)) (node (lf 113813078204559) (lf 109959619084352) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 8707709957593427836942) (lf 16577896691) (lf 16577896691)))))) (node (node (node (node (node (lf 548869) (lf 2007157) (lf 8781695092272004923406) (lf 548869)) (node (lf 303139) (lf 107212987695134) (lf 9002866895261339729980) (lf 303139)) (node (lf 64325255864341) (lf 756691606870229022) (lf 64325255864341) (lf 64325255864341)) (node (lf 8781650092566125265038) (lf 112158642372672) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 92918464454791) (lf 3293455) (lf 8707610890496253411364) (lf 92918464454791)) (node (lf 31339370061833) (lf 954876383787122766) (lf 31339370061833) (lf 31339370061833)) (node (lf 101717107875993) (lf 7822194198753371848744) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023575) (lf 1062972117538930708) (lf 2023575) (lf 2023575))) (node (node (lf 113811198713999) (lf 3375425) (lf 6789194543922755797030) (lf 113811198713999)) (node (lf 11068532865974057410596) (lf 79169132593168) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 69823216705591) (lf 900814488306450476) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852597349) (lf 1062965522482430002) (lf 7852597349) (lf 7852597349))) (node (node (lf 3691175943) (lf 3342703) (lf 7010591507102250238000) (lf 3691175943)) (node (lf 8781505959783715651726) (lf 756688308335345688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 57729796874309) (lf 112155286831156) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 7231916385199915925512) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1597579) (lf 8523800631) (lf 6567806583544469602324) (lf 1597579)) (node (lf 95119098552453) (lf 107213927219244) (lf 7674728344649111994430) (lf 95119098552453)) (node (lf 93696104730989123407855638) (lf 783713204634501150) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858317001) (lf 109959216627784) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 7379454317793297612932) (lf 3309861) (lf 7010555471708161441828) (lf 7379454317793297612932)) (node (lf 97318121808009) (lf 7526956208386795044880) (lf 97318121808009) (lf 97318121808009)) (node (lf 67624193450027) (lf 819747497601056808) (lf 67624193450027) (lf 67624193450027)) (node (lf 761931) (lf 1004417077119418404) (lf 761931) (lf 761931))) (node (node (lf 26939175854089) (lf 3457353) (lf 8707718977986822127654) (lf 26939175854089)) (node (lf 15906218149) (lf 7379535378184181071888) (lf 15906218149) (lf 15906218149)) (node (lf 105015844126878) (lf 7822347323339725979692) (lf 105015844126878) (lf 105015844126878)) (node (lf 16443547845) (lf 1099000917376532542) (lf 16443547845) (lf 16443547845))) (node (node (lf 84628054252196339615170568) (lf 3359103) (lf 9002866888664269963312) (lf 84628054252196339615170568)) (node (lf 11215841098488869093392) (lf 837753097467363352) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 128107668906181) (lf 954876376337989684) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676941) (lf 7231970428395444469768) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1613957) (lf 2056379) (lf 7010564470111323176980) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 113262784528436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 135801968418983) (lf 837756396404949022) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 116009886015530) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1679499) (lf 3457325) (lf 8707691955289546227748) (lf 1679499)) (node (lf 32438747504683) (lf 7822131135164449013776) (lf 32438747504683) (lf 32438747504683)) (node (lf 7010609527555859234970) (lf 918826689403387944) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056347) (lf 1062972118746890278) (lf 2056347) (lf 2056347))) (node (node (lf 14026940553) (lf 3424599) (lf 9002812842170206535722) (lf 14026940553)) (node (lf 34637770743823) (lf 900799096754339856) (lf 34637770743823) (lf 34637770743823)) (node (lf 1630403) (lf 95665967759406) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 6567707497755597504520) (lf 16577847527) (lf 16577847527))) (node (node (lf 1269899) (lf 878304191582781456) (lf 8781478939281100046386) (lf 1269899)) (node (lf 32439150206995) (lf 837753100017549336) (lf 32439150206995) (lf 32439150206995)) (node (lf 13758980235) (lf 100063611715638) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 9002947931467330224136) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 11208417415) (lf 14093884494345342271550) (lf 9002857866071852417044) (lf 11208417415)) (node (lf 26940786663461) (lf 116561319460928) (lf 26940786663461) (lf 26940786663461)) (node (lf 31339772715033) (lf 900806794946347038) (lf 31339772715033) (lf 31339772715033)) (node (lf 581655) (lf 1004392886386851854) (lf 581655) (lf 581655))) (node (node (lf 43432789811215) (lf 3424567) (lf 8560172045895129923620) (lf 43432789811215)) (node (lf 837765199746654346) (lf 6862963493724590800912) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12685107373) (lf 837764092583641132) (lf 12685107373) (lf 12685107373)) (node (lf 942183) (lf 1071979318270083114) (lf 942183) (lf 942183))) (node (node (lf 10182981044251920580612) (lf 3309923) (lf 9002866885365735079978) (lf 10182981044251920580612)) (node (lf 105015240155279) (lf 79173293899792) (lf 105015240155279) (lf 105015240155279)) (node (lf 8412634141899923931268) (lf 900815591039369262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257833) (lf 6494001586253917896712) (lf 15638257833) (lf 15638257833))) (node (node (lf 999886538786652302) (lf 878301993096364056) (lf 8560136028093227171896) (lf 999886538786652302)) (node (lf 1089973376620322962) (lf 918817893310365720) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15906480325) (lf 7822338323837052616762) (lf 15906480325) (lf 15906480325)) (node (lf 1941737) (lf 9002776797980024717326) (lf 1941737) (lf 1941737))))) (node (node (node (node (lf 155659) (lf 66528306045013) (lf 6567779561946705330196) (lf 155659)) (node (lf 1351717) (lf 92363473453096) (lf 8781532987974186729532) (lf 1351717)) (node (lf 64324987297813) (lf 6862963501421172195358) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 116556286296128) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 110512261111943) (lf 3277077) (lf 6789167521225479897124) (lf 110512261111943)) (node (lf 89464347826477860678565896) (lf 116561319559252) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 101717040758936) (lf 783718698434543656) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973385289) (lf 950352990869733412) (lf 5973385289) (lf 5973385289))) (node (node (lf 96217938911367) (lf 3506497) (lf 9002803832771928522790) (lf 96217938911367)) (node (lf 103915460059301) (lf 954842291477315600) (lf 103915460059301) (lf 103915460059301)) (node (lf 34638307647519) (lf 94564442964012) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315693637) (lf 1004407182856798264) (lf 7315693637) (lf 7315693637))) (node (node (lf 12282175639) (lf 3309941) (lf 8707691961886615994416) (lf 12282175639)) (node (lf 26941189365801) (lf 6862963498122637312024) (lf 26941189365801) (lf 26941189365801)) (node (lf 99135754527527676485877828) (lf 8053588020) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941613) (lf 9002803816279254106120) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1409359877) (lf 66528306077753) (lf 8560054943508725055508) (lf 1409359877)) (node (lf 94569275629700) (lf 878304193596047406) (lf 8707800055974254477374) (lf 94569275629700)) (node (lf 101717107957927) (lf 86865713987614) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027448465) (lf 927853681880711244) (lf 14027448465) (lf 14027448465))) (node (node (lf 2885804043) (lf 3227943) (lf 8707655926492527198244) (lf 2885804043)) (node (lf 128104447385737) (lf 684626316250775568) (lf 128104447385737) (lf 128104447385737)) (node (lf 94905178124558541550600218) (lf 900812289283194920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007691) (lf 1062965521542905892) (lf 1007691) (lf 1007691))) (node (node (lf 44533509398543) (lf 3408207) (lf 6567833617236861780010) (lf 44533509398543)) (node (lf 34637904994347) (lf 837748703581650960) (lf 34637904994347) (lf 34637904994347)) (node (lf 4362592317) (lf 954857685445673004) (lf 4362592317) (lf 4362592317)) (node (lf 1892455) (lf 1044951125986181200) (lf 1892455) (lf 1892455))) (node (node (lf 119307280490633) (lf 3473791) (lf 9002893910262034235440) (lf 119307280490633)) (node (lf 97318524526761) (lf 927825091356950552) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107132035209) (lf 116554675683380) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 8781496930589865377800) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1105927) (lf 2056429) (lf 6936804515414115024916) (lf 1105927)) (node (lf 100616656707719) (lf 107214598045750) (lf 100616656707719) (lf 100616656707719)) (node (lf 9076653869361651925142) (lf 837756400565698590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 950352988990685192) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 1417361) (lf 3211569) (lf 7231970443788607258660) (lf 1417361)) (node (lf 90068884532267570048622626) (lf 6346436645261274316816) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 9224218816401005428890) (lf 927833890268758056) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820749) (lf 950360687853895722) (lf 6241820749) (lf 6241820749))) (node (node (lf 3422724115) (lf 3490139) (lf 8707691958588081111082) (lf 3422724115)) (node (lf 61027123585063) (lf 918813495263854608) (lf 61027123585063) (lf 61027123585063)) (node (lf 55531042086981) (lf 837765192497971246) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 9002677715489687502856) (lf 15503777959) (lf 15503777959))) (node (node (lf 12550660251) (lf 918841536031588368) (lf 8560136024794692288562) (lf 12550660251)) (node (lf 92487031319406406334308386) (lf 954846689523925016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8634004080183119200394) (lf 927841585239539766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407143362735) (lf 6936642382528994508814) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 8707800032884510294036) (lf 40133852209157)) (node (lf 31339370061863) (lf 13087211584) (lf 31339370061863) (lf 31339370061863)) (node (lf 35737953542169) (lf 918821193858514974) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827033) (lf 1062972117136277518) (lf 1827033) (lf 1827033))) (node (node (lf 81605370651179753903570950) (lf 3277113) (lf 8707800041680603316260) (lf 81605370651179753903570950)) (node (lf 1053944579064422538) (lf 774698308798349328) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 35738356244535) (lf 954857684640104492) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 1004406082808283184) (lf 1925349) (lf 1925349))) (node (node (lf 117108257235091) (lf 3228009) (lf 8560226092389193351210) (lf 117108257235091)) (node (lf 96218744414351) (lf 6862900447727854010392) (lf 96218744414351) (lf 96218744414351)) (node (lf 5302198343) (lf 927837189206294574) (lf 5302198343) (lf 5302198343)) (node (lf 128108474212521) (lf 8560036922513145774088) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 8191210140077751713934) (lf 107212584779800) (lf 7674701319752812838968) (lf 8191210140077751713934)) (node (lf 64325255864371) (lf 954846691940007960) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929465414) (lf 102262635233338) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1908945) (lf 6936777490517815869454) (lf 1908945) (lf 1908945))))) (node (node (node (node (lf 1106053) (lf 13724904574675183108148) (lf 7674584206371291693076) (lf 1106053)) (node (lf 55528894308389) (lf 107213658980392) (lf 8781587031169715273788) (lf 55528894308389)) (node (lf 93091568025198314593222676) (lf 774706005379743774) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412305) (lf 8456699968) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 110511187370117) (lf 3490073) (lf 7674611236765148987428) (lf 110511187370117)) (node (lf 128104447402149) (lf 5829855753602429288464) (lf 128104447402149) (lf 128104447402149)) (node (lf 34638710399027) (lf 92363272126504) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120967257) (lf 950357388916310052) (lf 8120967257) (lf 8120967257))) (node (node (lf 6420178585566483398790) (lf 3195205) (lf 8560118003799113007142) (lf 6420178585566483398790)) (node (lf 130304812884139) (lf 6863008529720864587792) (lf 130304812884139) (lf 130304812884139)) (node (lf 96111964126363120197550110) (lf 7600959372857044434988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778560549) (lf 1099000916973879352) (lf 6778560549) (lf 6778560549))) (node (node (lf 12282224791) (lf 3424633) (lf 7674692308155511570480) (lf 12282224791)) (node (lf 26941189333009) (lf 7822194189957278826520) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912455614661) (lf 109957605818420) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429720636300764741676) (lf 6936804508817045258248) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4630683653) (lf 13872496543862660726840) (lf 6567833605142233874452) (lf 4630683653)) (node (lf 125355869642884) (lf 107214061436974) (lf 8707908145663846449220) (lf 125355869642884)) (node (lf 105015777091735) (lf 86867861471262) (lf 105015777091735) (lf 105015777091735)) (node (lf 941365585509941392) (lf 112158239883340) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 1663115) (lf 3457321) (lf 7010564478907416199204) (lf 1663115)) (node (lf 128105521160329) (lf 6420178585559972954128) (lf 128105521160329) (lf 128105521160329)) (node (lf 103916399583387) (lf 92365419708456) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827019) (lf 1099000915631702052) (lf 1827019) (lf 1827019))) (node (node (lf 5436219409) (lf 3244369) (lf 7231916403891613597738) (lf 5436219409)) (node (lf 26941189316623) (lf 927820693310537744) (lf 26941189316623) (lf 26941189316623)) (node (lf 35738222010417) (lf 819750793317351470) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274535) (lf 1099008066416705644) (lf 7047274535) (lf 7047274535))) (node (node (lf 972861642219094152) (lf 878285499884830736) (lf 8707908134668730171440) (lf 972861642219094152)) (node (lf 11879702673) (lf 83571339853848) (lf 11879702673) (lf 11879702673)) (node (lf 8560226109437932765320) (lf 8456503348) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 61030076637231) (lf 8560145008904202862600) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 2617434119) (lf 2007277) (lf 8707691946493453205524) (lf 2617434119)) (node (lf 127005338427527) (lf 107214866481210) (lf 127005338427527) (lf 127005338427527)) (node (lf 1515577) (lf 954849988058808350) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109380) (lf 1004403881100640264) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 1679493) (lf 3162419) (lf 8781496945983028166692) (lf 1679493)) (node (lf 102816082665643) (lf 7379454313390888255504) (lf 102816082665643) (lf 102816082665643)) (node (lf 33539064504365) (lf 92367030583336) (lf 33539064504365) (lf 33539064504365)) (node (lf 778271) (lf 1004407181917274154) (lf 778271) (lf 778271))) (node (node (lf 12013723795) (lf 3440993) (lf 7674692304856976687146) (lf 12013723795)) (node (lf 91277957943850287122137102) (lf 927820694518611984) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 117111747322053) (lf 918829986595995694) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500509225) (lf 6789140484234552836104) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1548443) (lf 79172890812432) (lf 9002866889763781591090) (lf 1548443)) (node (lf 102816619585683) (lf 7527172385566955733016) (lf 102816619585683) (lf 102816619585683)) (node (lf 12249052440094493458500) (lf 900822184887844922) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040960209) (lf 6789140487533087719438) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 9003074038853966594068) (lf 40134926082057)) (node (lf 57728185999399) (lf 109964249792584) (lf 57728185999399) (lf 57728185999399)) (node (lf 66524279119897) (lf 954849988864278558) (lf 66524279119897) (lf 66524279119897)) (node (lf 1728711) (lf 950352989795991572) (lf 1728711) (lf 1728711))) (node (node (lf 87420906365067) (lf 3195197) (lf 8781695104366632828964) (lf 87420906365067)) (node (lf 59926672416811) (lf 783705504295010320) (lf 59926672416811) (lf 59926672416811)) (node (lf 35738356211759) (lf 819749694476828716) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990887) (lf 1004417077924724784) (lf 1990887) (lf 1990887))) (node (node (lf 117108257235077) (lf 3195245) (lf 9003056036550084984874) (lf 117108257235077)) (node (lf 131403384971407) (lf 711652310450946072) (lf 131403384971407) (lf 131403384971407)) (node (lf 13490512007) (lf 837769590141796404) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 6936741458422261956616) (lf 7449976939) (lf 7449976939))) (node (node (lf 4362330129) (lf 107212585238552) (lf 8707800052675719594040) (lf 4362330129)) (node (lf 29140480991253) (lf 756691602306826270) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644899552838074382) (lf 954873077803057216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1071986469257216176) (lf 7231970431693979353102) (lf 1071986469257216176) (lf 1071986469257216176))))) (node (node (node (node (lf 1138823) (lf 134706416615636) (lf 6936723450620822208532) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 900827139401121836) (lf 9003056046445689634876) (lf 88255274414894044227608610)) (node (lf 34638441930791) (lf 6862972508620426952734) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750363153) (lf 918844283602698312) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 110512261243017) (lf 3178789) (lf 9002776810074652622884) (lf 110512261243017)) (node (lf 101716168335497) (lf 6715299469142098378768) (lf 101716168335497) (lf 101716168335497)) (node (lf 67624059232307) (lf 92367030222888) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 950362886474530852) (lf 14564368585) (lf 14564368585))) (node (node (lf 7600842271574581174406) (lf 3342661) (lf 7674692302657953431590) (lf 7600842271574581174406)) (node (lf 130304812916909) (lf 819734303461523472) (lf 130304812916909) (lf 130304812916909)) (node (lf 105015642808479) (lf 7600977387255553949740) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638241445) (lf 1062972120223285308) (lf 15638241445) (lf 15638241445))) (node (node (lf 1677893641) (lf 3539321) (lf 9002857881465015205936) (lf 1677893641)) (node (lf 35737416605713) (lf 783709902341521432) (lf 35737416605713) (lf 35737416605713)) (node (lf 128106595147913) (lf 954875276826345524) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726093) (lf 8560117987306438590472) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 11074084997) (lf 8523833451) (lf 8707655917696434176020) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 107214866432052) (lf 8781713142954398154832) (lf 88858040197222780681601030)) (node (lf 105015642841255) (lf 819741997895434270) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 113257751511118) (lf 1728707) (lf 1728707))) (node (node (lf 13624500363) (lf 3260715) (lf 6936804524210208047140) (lf 13624500363)) (node (lf 8560118005452542083208) (lf 711647910256951312) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 105015911211163) (lf 7600959370658021179432) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 1004403883113906214) (lf 2056403) (lf 2056403))) (node (node (lf 14026940559) (lf 3391829) (lf 9002803834970951778346) (lf 14026940559)) (node (lf 61026184060943) (lf 79173293441040) (lf 61026184060943) (lf 61026184060943)) (node (lf 11806208975238779568176) (lf 918829986595897390) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 7674485120582419595272) (lf 16040927463) (lf 16040927463))) (node (node (lf 972878684850651272) (lf 878297594512916496) (lf 7231952437086679138354) (lf 972878684850651272)) (node (lf 797232803100295312) (lf 837753097870065688) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1663051) (lf 900819985864589366) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 8707745983091911983112) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 13355786375) (lf 137455329968316) (lf 7231970434992514236436) (lf 13355786375)) (node (lf 1035923583082487942) (lf 107214866989114) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 66524279136309) (lf 7527172388865490616350) (lf 66524279136309) (lf 66524279136309)) (node (lf 729159) (lf 1004417075240370184) (lf 729159) (lf 729159))) (node (node (lf 1171471) (lf 3391797) (lf 8560145024297365651492) (lf 1171471)) (node (lf 129205167038635) (lf 756683908678221840) (lf 129205167038635) (lf 129205167038635)) (node (lf 1423172670715281452) (lf 6862972516317008347180) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 843877) (lf 1044951123436044330) (lf 843877) (lf 843877))) (node (node (lf 46732801122323) (lf 3539297) (lf 9002857878166480322602) (lf 46732801122323)) (node (lf 131403519221931) (lf 954842293893496848) (lf 131403519221931) (lf 131403519221931)) (node (lf 125908377247941) (lf 95665967857710) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807751456828358694338600) (lf 7674584199774221926408) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 4228112399) (lf 878288798956634136) (lf 9003074055346641010738) (lf 4228112399)) (node (lf 102266796662930) (lf 900803496411463704) (lf 102266796662930) (lf 102266796662930)) (node (lf 13758980293) (lf 102261024358458) (lf 13758980293) (lf 13758980293)) (node (lf 16040927409) (lf 8707601871202370748430) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 79791760605869319544422404) (lf 3227913) (lf 6936723459416915230756) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 954875284275494988) (lf 57727649128485) (lf 57727649128485)) (node (lf 66524279021593) (lf 774711499179786280) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023647) (lf 1004407180440879124) (lf 2023647) (lf 2023647))) (node (node (lf 96216999387271) (lf 3211583) (lf 6567806593440074252326) (lf 96216999387271)) (node (lf 33538393350181) (lf 783705506442493968) (lf 33538393350181) (lf 33538393350181)) (node (lf 69823350956079) (lf 837764092986343468) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990851) (lf 1062972119417978928) (lf 1990851) (lf 1990851))) (node (node (lf 2080579607) (lf 3162479) (lf 6936777509209513541680) (lf 2080579607)) (node (lf 131404458745999) (lf 756688303771942936) (lf 131404458745999) (lf 131404458745999)) (node (lf 8486430125394151096454) (lf 102258876825652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 8707628889501600137224) (lf 15906726091) (lf 15906726091))) (node (node (lf 6509764625) (lf 107212987432990) (lf 9003074058645175894072) (lf 6509764625)) (node (lf 33538930286613) (lf 7527028273677414498334) (lf 33538930286613) (lf 33538930286613)) (node (lf 131405532717199) (lf 927853678659469376) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 9002857862773317533710) (lf 16443662515) (lf 16443662515)))))))
set_option maxRecDepth 524288 in
private def p38753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc7d48f4b1f8e01243949333864608da964c32b10323e249648f9d05263db4998c339066e3f1479f878701724c8618882eaa5930fa41f683ef1f523d2c7e3830f2513012426fc729046d08ae40c8f8904563d2c02481552642493c11b86f10e4a49241f28fc325924af426f832b26520bac94480b91f6a0cec79f52bd85ee0c0c47bd2bd1ef5137e13283a5119a233c436886f117223dc9958f7b096a137c7d4532b8ef20b3a964c22b1e96012499082370de2492420c87291f8e05541f288191f124cac7d484b509623dec7da92c90a623e72995c4010a5a3e742168fb4a64308ac7a5826510323e2417893211ef64cac7ce8293055a4c2c7b692991f8210649848737249222e445d88bd0ff21ffc436886f10e23f1c46688ad12ca1c1c121800d0dd61de47e183251f524cbe29d83a4a6574cac1158f4b265e49243ff8fc708024cc2997d3211ef620649949309117221b4466932b265e4cc62728fa8a65f0bc413288191f124cb629b83a4a6130bc498453299ef64ca47c4532ba64208ac7a58155259a0f7c7e3841926163e7420092f4a6534a64197843f1f694c2e7bd82f104ca2064985532184563d2c0aa830f06264c8496683e5264f200c42f532186260c3c7d4822905e20554024826510323e2425c84c509860b5c16e82df1f6a14b499086ff0ffe00ac7e3804f08023e7414982ad1eda3f0419a873704864c961d2932391562684466532190323e247d48fb50a5a217c98dd2491f6a05540248e5d1cbe4c6c98e931f8a921b2298ec70100560964380802b10560664229531ba492055402488191f12397472f8293086210cc2438f6d02f60cd43298a310d121c0498cc57d005508ae1158f7b06224c5e97586ef0de21ca47e3840d1f5212d498ac3e5262700941765305896a4b92115c8191f124c14115931185ee4b667e192b1808a4b7a115d2d908324c149868fc7080e3e74162881905264a641328f8925d61bc4392822b25620f8c7e185d1004a1de416788b901ba21b4091930f919a0e9a986c7290ffe08dc00d83e2a60b0b1440c82f1260a3e7414982ad25323f041938fc30ef21c1416788b910da25d493252d9858a099440c92d905e24c147ce930b85260ab47b692991f821cdc12088ad10de22ec984c2cf260f1de41938fc2a60b0ffc97ac3231f514b6696492f51f394b26162826510323e2414982ad1eda4a647e08737048222b443788bb008a08dc3928fc30ef20bdc167481986364b247ce92d91e96206497ac40725e94c0e4d188ba9033206414892fea6030d6417452ff86364bf6022822ea5f7053c1e652f990ba3f0a95ac341256a3dea97bc1c909954ad6195834f069a4ad297acfc725e71ca497552f189b60b3497088f4a5df21747d452eda4a2059240cc8191f8e1ca418d92eb808a08da241c48311ae268447548199eda0c6c40c8fc125d30aa497152e78a722e4240cc31b25923e74417870704ee1cdc40c875aa4fb1514026872b0acd262e2a2804d0e5615a240cc31b25923e74417870725b23d2c4b6886f13162064323927ca5cb1e04176527d9f7a2246026927c90eb21d444852e38e3e08c2970c9a111714b6618d804925b23f0c96fc725046d4b7612083cf25b722b44d188d8a5b3012418d92c91f3a08dc3948fc725b23dec96d840103b23ea296dc1d91f5214e417e8ce8a5b30c6c024924f045e02d41da82eaa5af19d422952d5804215dc0bd92d38d4616ea968c69f0cb54b3e4c88918a59b1ffc1f252c9808a4b22965c35b05cd4b26152822ea58f01343958232897f12fc36452c592f24b0e4c888a2a5831c4401a8224a57f1e2c05f82eca57b12d47d452bb8e521ffc1f2801b046d4ae60aa83e4a56f0cdc19c92b59e7e3f1405c92b38f0e0baa958c7030e4a3f0c3bc82cf0f2e22e44d08974a55f12c4956c3df07c2006c37882369133082c02a83430485047e4d48898823b047400f811ea5571ffc40f52a99ebe3ea42048f4aa54f11a423f8bb8a54b07140e483e4a547014c39b8242a54302fc364529f932e2664485529d9072165494dc99b124f262449352999eda3e241968f7aa52f03f4949529584e6099c7b052938386079a948c6d924d54a3e85785d521554a361048207041641e2945c5a70b321a22944c4b907ca1bec17452878f120baa942c4cf1093212c4248700a50749840f79281839a00aa2dec737048916de2de86710b6d49fe2a286550e4e15aa93ec72b046d1e0e3c287830d9149ee35181baa4f307140e3802aa4ef1a8c0de527592aa1d8e4d2893e8ec31d8c36f8760a4e717042eb52719bca14746b2526f908e49b616b84e7099949ae2b98606a4d3211c42f52678b8617a2264c78705dd06fe17382eb03921e243c586c8836b06fc33a81b4896f12dc05e82ec898f132436384c6a4cb1de43ca52638e621dec3df52618322072c0f747af86fa098a3d1c7a30f5e1c0292fc1cf03d1497622c84ef24b70f0c2135259836e06e404c848aa4a7494c92bd25518f207dc5b1525583f6080c565525398b6384c0fc8b3c96f32de462d8e1303ea2f4a5bccb7918f207cc5f84d7d838607a25decbbd1afa371c22e8d8e977b2f4c5de8459176935f623784631af92de610081fb16f149467a581a11f3902de05980b70d91493e377924d809208da925c20b06921264167524982aa0f8a923c2070441) (ReplayFast.packedGroup 6 0x4de29bdc1f109014de640c934f26ef0b0438f8236a6eb3f141bf8f3ea6e726a44c95371917a21c444c536f908e133a9b5c77b1f8921ae4358014a68f120c0068cdaa6630dbc03182eb0dea098a189c311062634e638f92ea862734e418883131f3a120c9a7800d10323e24160836d1f6a14c46744d3986224d3c40c8d391eda0a5c05a82eb0f021e1c3fb5321841210741e752dd86564db402a8fb526de090a189c31106254ade45589a1119a0e8a189d2b70f0e4d1c18952b7a69e0ab440c8313092a0c443fb87250f0208dc958c01905d90f163ff8fc686274d3c1e282ad10324ac418987f6a5634d3c1568819078a4ac43fb43c5878a3e449a782ad1f820a4c7b687370412120c132800d10323e2496e8f3f00aa0cdc12188ab10da23d495b83751f6a0c4467384b51f5214b426e52dd8f0e02e41bb9320878b4d3c1568fc105263db439b8265078a21b445592bd256f0c4469cc483001a20647c492b719b50f169a782931eda0f142108fb5055a206469c8045016a08dc377872505d60dd43fb4d3991ea120c006830f09c23ea21e2c3c5269e0a4c7b68209001a0f3c97d87fb1e963f1c0248729062208da1e2d34f055a3f041498f6d0e6e082413288191f12236443788ad078a3ed419a842104810f169a7826505263db41568fc10e6e236443788ad257a20647c49331269e09941498f6d055a3f0439b88d910de22b495e88d710da120c00688191f1234e425983c51f514af6104832b0482090c21080551f6a0dcc79f4483a69e099400688191f120bc49b286ef0e3e1c943948fc11f863f1c17b83031ef63ea405a82eb05da0cac24a92bd09663e447da820d0ff6120c7ce82931eda1cdc21092dc890720647c493650e4a3f0c1818fa905ee3dec37782f1016a0bb42598fb5257a3e4424a82eb0e523f1c38f8fc1269e0994006882f26d614c420d8482a6df1ce41ba8fc4a6db0cac104841f048208fc39c80551f8a0ddc79f536b841a1fec1e7841b083a3ed41b68f6ca6d31e243645367932225e29b2c2f125d54d8e99183aaa6c304ac79f535f8a8a4d762f3856aa6b7150c38986470aa917762ee86c8a69f01149a753599342235a9abc49909b5263e40b816910ea263a9a6c8170ba24d329aac7770e621e543758975134225829a9c71f04694d3e98882350e3e3f042db934ea6a30dec7da534fa6823ea400688191f1214ec64b8d8f0eae36129a6c6450c8e15ac7de534b8a8a15aa9a4c98313194d163ca83a5266a25da9a0c045064608ba99bc06304bd4cd64d188cea6373f1479f93178172132297ec7451f810f263948230801b0f2411592fd07924c6c0068729064a3f1c7bd83231f52126c2008f9126823e7297ed2fd07934c6c0068495266a0f247ce93371f224aec7e3840726890f2699a92f31f8e0f2498b8f9087930ab47e0870705263db439b933504ca4c6c006881907920f0c1fd8f4b009208dc392872b1f863ef42a193491ef64a643bc82410dd622b44d18962a693493c98d800d268f12549a1c0b505d94c5e99a931b001a12549569343262e4d167a5804902aa08dc37883e4a6874cd498d8419055a3f047e3870705263db439b826510323e247bd9299048222ac4368975008a08dc3928fc305ee49929a0c49509323ed421683e107be1ffc0aa8fc7081a3d2a99fcf4b1f8e4ce60aa92cca66b4ce47c882f1266a4bd299cd31b062200347bd849b09d63ea243cc87912f94cd698d800d09a6099424a88191f124ce40aa8f4b081a0ffc7e38f9d0ffe0a4c15683e11eda3f0420c842d26694ce698d800d09a6099424a88191f124b341ef8fc7083210047ce8293055a10b47b68fc1266b3ed439b833526720e92997c9a111554c6e40c8f890412082c1068f6d1ef63e4499782931f3a4cd4114830f1f520ffc20085371e963f1c0aa92cd0ffe0b7416f82d709721314261931aa66b08247b6932f05263e741068f9104163dec98b8f4b0092055411b86f10e520f947e384b508023ea2997c20b1ef60c9618892fc801b0034192870d85e24bf2192c00d0e1a1c941188235064a01247d48f4b081a4d02386c00d045600349858fc725fa0c447bd8fc30e1a206437883231f520fd42068f911e9649949248975265221b445c9308a62301343958234a6171ca4115c045046900361158f91266a4cfc188800ca59322ac43689750f290f5612180551e7d0f16466932e801b4cfc1ea82ad1f820a4c7b68737259208ac7c882651ef64c2c98483c5117621bc4568243001a4d0c7e1870526214d0e99f822b1f220c947d483f52683215c7e3533f808a08ac7c882370e523f1c1fa83fb267b3ea499dc1d91e954ce6468824110e321c44575311a6561de446189158dd621e44b443d590323e2417883d526223dea1eac2f1055a3f041498f6d0e6e4b241158f9104ca20647c480b507aa3f1402282370dde1c0c392872b0e520bb47e18fbd1f8e0c0c3bb85430ff63ea437584b312c63ed44378421115a09023c8c85d1f8d0f5605a82f105263db4964822b1f2209943c382eb06ee0dd479f8fb500aa108411f88ab115a21b4437891512d623644b192eb055a3f041498f6d0e6e08ac7c882650e061c9439587291f863ef47e385430ff61d6c37583d510261e440028554a66f0fb41f78f4b25123f1a964c22b1f222064964929905264cd67ce83e907da)) (q (ReplayFast.packedGroup 6 0x1ffc0ac815702aa3f1c7a58035081e087444f88a11342268c45c8961119e00447e2837b06fa3ed40f78f3f015e1f4c1d2935189e613bc61540118ef61cc400847af801a3d7c179842f2652227c4d088b926a202bc79f87af06f24e4e7e28fb524971dec925538b9f120c5c9c5842f26f200347af836d1f6a4e4c9cacfa905fe4e3a9c9c3e10df64e4618a82eca71f4ca4296938d91424cd41d2538b885e00941ef5351801a3d7c17f820705a21f4c3bd849926a23f129bcc32b26f24e2600f802504c61bdc1f3537986564e24131802100c60f9c79f86fb06624de29c4c32b0dea1d2c1778fc506663dea18bcf891eda0c5c195833725320ce419a8f3f1f8a3ed405c878709720bba18bcf89001a3d7c10383171342227c9948fa9260a4e149ae8220a70f05540068f5f040e49241f28419092a12d411f8f7b115a4c0c1665385801a3d7c9c1c71527063f1a982c00d1ebe0bc417983011ef63f0c05a9304a70700347af92f98e224be29bfc00d1ebe4d7601a933aa65300347af820709a20bfc2ee8fc70ffe4ca47e18711043e088495480391f7a4d3e3938655103d4ca63ff9329001a3d7c1038e5d1cbe1c849a6821d04424aa438b870b24923ef47e084330a8a012c32a928b0ad14d36390800d1ebe00b401c80351f7a3d2c2a2865526b9177610387150816087a18bcf6d1f12177418b53478eee1e522eec8b9115600347af820708324d1c216823f0dbe1b9439c8fb50002002402a8fc51e7e177411082d111423dec4d1878706ee02e446782ef096a3ea429683a48bbb00347af82f105fe0bcc7d48f7b016a12d41bb82e6862f3db47c4800d1ebe0c5c1ef83e30ffe3f1c9bf800d1ebe1c5424a82070bba3dec25c84b51f6a3ea4296840b192a087a2eec8b911560b3c16686e50012090a18bc8b91f1200347af8207004a006c014814d02b205547a58035062e4d3c1f086f10df61fe440187ff1f8e1c542078223114622944c8898312f2223c4c69383001a3d7c20787150bba3f0c9a687988bbb00347af840f006a397472f81690c8a191c7de85dd0ad54e0e0068f5f05e20bcc1768f7aa69f00347af934f26ff0bfc17988f6a69f12540068f5f1e9600d410382cf1ef612e425a8fb51f524aa42968c9504390c5e0068f5f02aa3d2c01a88b911563db47c482070dc21b9412082430012015479f8317092a1f4c7bd84b9096a3ed47d492a905fe14b41118c959146136e4c888f909b51f4e10382f305990c5e3708775001a3d7c0aa8f4b006a055c0ac80251f12081c72f83e10ffe3f1c20782231146264447c934f1f861f4c15e8c8d192a0c5c7bd877b1f8a0dfc7da850503d22fda9a7c7750ef24d3c9bcc2ef1ef51f4e0068f5f081e1dd49bc82ef1ef61dec3e98fc4a6f300347af8035040e1b8411188a3132223e43ba8e5f062e3dec3bd82f31f8a0b341bf8fb509de14146be8c2e862f0dcc1768fb505e20c5c7d4852d09c54d3e3bc87771ef60ddc7e25347801a3d7c1038419085e3db41338240a65b00841ef53298862055c1f15309a5161a243a18772a60f1a7c34452d98e8a00347af8207044a1c0c38887150e2e3f0c7e38fbd0ffe15143d0870090db21b47de488d80d20982436c00d1ebe0fdc1fc8f4b1f8e2066025927e890700347af8fa925520fc42058f911f8e10bc189c7ff2491003640c8f89269e21b41498f9d111a3ea429b800d25b20a5c7e083131ef6120c13283271f861de43829344a5eb1ffc1f0488d86464b62006d2d906263dec40c888d26523e4497a800ca5d73e74417928590b23f1a006d307001a35fc983934f10da2234127825110320c4c9948f7b1f120cc479f92d9044e08a40068a41064602c49759284a60f20647c4934f10da0a4c29e8f9ca5b34d3c43682931f3a20647c4853d25b1004616880110dd54abe21f92ae92df26444b7488d90da0c4c7bd8819111a3e220e9c1d325d7074401552d989060034674488d86660cc47e28f3f10df1d2c03187ae90db20647c4886f1f5214ec9a7826509060c4c7bd8f6d10324a6499682ad1f821cdc446938110da23349bf486fa69e099424183131ef63db440c9299265a0ab47e08737111a4e0443688cd1f120c8c1d2886f265a4b6421692aea5b320647c485351f6922361898f7b0ef23f0c39292eb06264c1c7bd486f9f223db49a7826506263dec105881925324cb41568fc10e6e4b6445d886f115a090c0058001117221b4466888d090600347c483a5074e14ec0fe8fa902ca4cea96ccf6d269e4cb41568fc10e6e0c4c40c92991ef6082c2418265001a4c249c1849b09464d1c7d48fb5270a22ac436888d25b20b44001800f008a076411b8f4b0e561ca40b493791f794b661898f7b0ef24b629c2cf6d269e4cb41568fc10e6e0c4c40c92991ef6082c2418265048622640048f3f05a20dfc9b5538384160b3c16686e90012003c12192db07a54c261898f7b04164c2497ac49b25e94de63238fc6a65b4cb49bc5381841622ac45c824300120b42996d3831f3a0c4c40c92991eda3dec1058483269e09947c493851f8a1dec996824300120b4445c886d119a14f49c0532d89064d3c1328819265a3e229c2d34f10321f6c1605383a69e20641608f6d0e721f6c7e25381a69e0c4c40c9299090609949bfc3a51f114cb6455832310da3ea4466932ca6fb1bec1f25379808a) (q (ReplayFast.packedGroup 6 0x90c36f86e5043e4ea49d253b1840e22ac45689a11346227c45d821f0dc24e929d7c00d1ebe09a417882071f6a107c18e8fa907fa25844d0889f2553087c2ee821d0e223f1c9a68fc2863f0c2c7bd831f275a00447ce800d1ebe09a417882070ef60d1439c939b04822684456889f134622ec168800325520ff418e8fa8863f0d9c18f93ad8fc63f1218fc0111f3a00347af826906163dec17882070ef60d149cd89a1113e4eb45cf853908b23ea410f831f0e223f0a9d6c0111f3a11742318d3a91f7260c47d53ab82aa0f7a9d2c0af06860b429cdc34527354e7e0a6815525d94e6e39c9380a5db00347af8f4b006a3e741fe92eca6af0d8421f825ca5b3098c21f8fb50a564d5a954c2f100223e740068f5f040e089410e870b04d23f0496c8f6c920701a412f43c5801a3d7c1ac835b1eda3ed4134936c869f0c2c7bd416981724e92008d39b1f520f140b483d9086610c4008800d1ebe240c1a783050fda3f0a270c9a1113e088a1a7c00d25523ea424a84e1001a3d7c7a580352552081c72e8e5f044a4e7c38a8fc1069e3f1a481c0110fda240a4b0c8ab117225829d0c7e91f81492e0068f5f05f2081c92582cd1f8a02bc1b58f3e9207240c7e153958dca091a481d39b078a10bc7b68169085a10c40088fa90832240c18581c9108e1332481c00d1ebe0c147da92b512063ed472f80d124be14bc5748c1103f2343a481c043001a3d7c1828fb5092a081c72f93951206260c45f932b1ef602d406e813d24be3cfc29781df18214e56021939701ba02c49ca5397827a4e5679f852f11ef077c28b434f8e360d3a1e2c169001a3d7c9d08fc3078a0c1417d88f6878b4e849ca93a7001a3d7c1e280351e96492440181d910bd0f169ca93a71f8e00347af93ab078a4e5a9d5c00d1ebe4e549d38fc70e2a05a424a8207044a228c4c888f927563dec25a84b91f523ed429784dca757228c4c8897927423f0c0068f5f272a4e9c7e3871524c94ea6970889ea74f1ffc1f1491d92a224729d2c35d05d50f160068f5f08160f141f153a3a65e227a9cfc00d1ebe1c2c103939ea7431fb4008539f844a088424183d4a73713a40b4539582d205640aa939509d23ea29cac4d103b517862f086c8a61315d42dd44e19146264447c84e087ab09b47b6434f85664c220b4d395001a3d7c103939b083210b42178fb51eda05a41ea939f1f821c2c39b826d0442227c4d088ab048a090402a832b06820d3c79f8f7b262e3f129cfd39b086610c40088e5d1cbe0acc9cf8fc70ffe4b3438d81552613207c24986a1261219629cfc169001a3d7c9cec40b272d0f560068f5f006a3d2c0aa81d9259a3ea42058fc682d34e6c2178f6d085a3ed4219843108324e54008800d1ebe081c72e8e5f02d20f9496686f10dfe200c7e3871507aa089410f802d007200d41368fbd1e963f0494581d50ace4e162ef86c887ab1bec0068f5f040e227c4d088ab0fe23f0439b826d0b7a090402a832b06823cfc7bd80b905dd05a69cd842f1eda10b47da8433086210649ca8011001a3d7c103801b005205340ac815507b63d2c01a939d1f8e0f5440f864502d2223c4c188a5044a4e140ed43d5801a3d7c10386ef0e061c6c1128fc1113e1cdc13689a111560f529cec00d1ebe00d41038715044a227c45289a1130622ac44781690c8a191c7de939d0dde1c747e0873704da0f561ea824106823dea9cec00d1ebe081c72e8e5f0ad615a49458fc10e6e09b412080db25694e6e9ca800d1ebe081c1f083df0ffe05340aa8fc71e961c5401a840f044a22944c1888f02ca06742465395801a3d7c00893291ef60be49c7cfa905f64de642d8fc2a6530bc472e8e5f257e4ca47d487af816a075c9b487aea65300347af830526514cb617c83051ef64ca67e180b50f021eba4c6c055048d25861a08499059e0b343728009048d20563a0870087ab00347af820707aa0bbc01280b907ce3cfc20c805504890f560068f5f040e0cac1ae83d48f5f0c2c17644c38aee00aa247c98d10290c5e2a186470aa500467c4800d1ebe00441338f6d04ca10bc13f8fc10e8a098403380690042397472f83e30de22004344848f0d461dca008cf89001a3d7c1038317085e4cb424a84c306564e3c7bd82f326524e543d782611f520a849c28fc127361fe43ff8fc726f2227c4d088b912c21f4c00880af1f8a0df479f5379801a3d7c1039379043d4e6e0068f5f05e60cac1039249273a3d2c7e2803506fa088479f889f015e268445c82cca72b00347af86f70e961d147e28fc10e164e72994c49500c64e6c79f87ff26523f1a9c7cf89062e4cb4261832b001a3d7c1b684b5272a3ed2261c495085e00347af84c32736096c13182a10e963f047e2870b273a3dec25a84b91f523ed417f833d271d4e760068f5f040e0bcc199877b059e22f44c888a3044200d49248f4aa73710bc9ccc02107c5130e24a842f1cbe1bdc3ff82631f8e019c0318f3f26523dec25a84b90986120c7da81ef0676077c60d5329801a3d7c38a820706620bcc05782cd117a26444519329043e4e5e7d49379881e4cea996c317085e4de49cb86f7265a098a9cbc42f07c14e2e37a86fb04c600841f35379862e10bc9c5932d26f14e2e18b842f0dee0f829bccf89062e10bc9bc800d1ebe081c72f826105423f04385938b1ef60bcc1f083df0ff2) (ReplayFast.packedGroup 6 0x3d7c13482831eda0d3c7e044459cbe39741e284bd0976178425c8f7b09620c7c008832b088a007c0588f3f06960d0c7e28f6d0e9610fc1314445801a3d7c7d482f908ce111479f44679f3a04f406e804324a206d4973444586961f621e2c31f001a3d7c23383c5065611147d4830505f23f0c7bd878109c302d417544459f6a004447b43c5888a119c24a8fb5063e00447ce800d1ebe397472f81c911ee3ea418282f91f863dec3c084c5016a0bac2f08359078a13847b688af083e2644480939691ef3e740068f5f03b249440da8f4b0a66100c5d444e1888a119c18f80111f3a00347af8207096a02d47d480dd07fa0c1401680471f863ef43c0871705d60d641e28f6d115609a427048eb86560d649258f7a8f5f00347af8207255208749bf8fa888cf00347af8fb5063e00447ce853319d2100c1fe933c888b3ed418f80111f3a003472f933f08ce09943d782bf11d63ea4295932d2552227c4d088ab19fe287424c8f7b078a4c041738ce12716007c00c80b90a1211149418c1091d700347af8fb508ce1ebc7e0870b00220afc132933f063e23ac44f89a1117223dc42d8fc311fe336c67384f119d123fe0068f5f040e0cac1ac83631ef63cfc3bc92ec91ef119c0068fb50f5e004415f831f273e4de2475c00d1ebe081c9ae82228f5f099418f80111f3a0a747b6841f256a23ac7d4831f001a3d7c72e8e5f11ee216c7e182fb1ef64afc3d748f7801a3d7c10388f7113e268445588b9048208fc3728739001201541688fc51e7e3dec1af931691ef4cfc0068f5f040e4e0c10f48eb863e4ad40088f9d083e4cfc0068f5f040e4cb4954889f134222ac4b082411ef61ce49b68fc50f0e0ba2233c8eb1f6a0c7c0088f9d001a3d7c1038a0f04d20a0c9ab8f6d1f823dec9d88f3f068e02bc63e8fa90a564cb424c8b8f059a119c45d89a311fe23da63ec0111f3a00347af82831f824ecc3f48fc2941f23ac99f8fb5063e00445078f7b18fa3ea45bf81d924a131f6996849918f9283e18f80111f3a283c1e29392941f0c7c95f88eb267e00440068f5f115a268c4b18b7f24a2055499c83e51f8e1bec3fc871505d2283c0068f5f040e397c1ac835d06be3db47e286050e72326c37587b319414d5e18f80111f3a00347af826905063db47e087452759302e031826291d723ac7d4932d00223e747da852b267e0c7c67f84991ef64d5c13292a9113e22844d089a3115623b4605535780223e74295831f265a33fc24c8f7b001a3d7c63f935704d20ba47b686f527594cb6006932d1ebd4d5e295800d1ebe31fc67f826909323db41ac8f7a91d74de499f8fb5063e00447ce800d1ebe081c38893571f824ecc9c088eb11de26844c188ab114a087c111939f00023db420f92b5047d4ece0068f5f267e0c7c0088f9d040e09941348f6d0e8a4ec479f939f275a3dec3bc80af068e0b4445e899111464ebe960933aa75b0d64173801f04bd4e7e0068f5f05f63dec1ac9393816a0b9a9c0cfb526ae3f040ce9393001a3d7c388819d267e3ed40088f9d040e087c44f89a1115622e46058f7b0ef24e0420c841f1eda1d1414e93b104ba3cfc19592ec9817067499f8fb5063e00447ce8e5f078a0b9c174801f0032009401380b90df61e1c1f38f3f1f8a10640c7835309024a0c66f84f318154e4e0068f5f267e0c7c0088f9d05f63dec05a82e706b23db420f93818a6612029abc19d267e0c7c0088f9d001a3d7c141935705f63dec05a82e7078a0d644558f6d1342107c47592eb09094d5e0088f9d001a3d7c1418711033a4cfc103821f1142268c476935703694bae00892eaa6af00447ce800d1ebe0a0c99f815526720f7c7e38419105e121299fc0111f3a003499f8f5e863f0c7418f533f8806101499f434f887e1d1414e836104b90c7e18f834ea5e31dec9cd431f80220c7c7b692f1068a4eb2978c2f11f523e740068f5f07fa09a4954889f13424ebc9cd93811f8a4b6639b87df1f810c7e0088f9d001a3d7c7d483fd05e2081c1dc831f05063f043a293b126ae3cfc7da80af068e4bc218fc0111f3a00347af83fd063e067417892a9113e22844d089a3117223b496c939f06c20d949c9539f801a3d7c10393b304ba008403186f70e960f9c79f8fc5092a02bc3bd834b05a94e1e7e28f3f25fb1dec1a592ed815e0b4296cc0111f3a00347af83fd083210fc240852b1f690c7e18f8f6d270e018c1b192fd06163dec17880111f3a00347af831d1f520ff495488a3132223e496c806327664bf40088f9d001a3d7c1fe92a9114a260c447889f134222e437b86f904a21d2c7e2877b273e00440068f5f040e0f9c24a82d3015a003c015804325d94ece97e80111f3a00347af83fd2552227c4d088b904be096c3a5843f27254ec61b18745053a4cda97ec0111f3a00347af826505064bf412f5387863e3db41858f7b1e7e4e1c1a3834b1f6a3f143a583b926ad4e1e1858f7b015e0bc40088f9d001a3d7c103831d1f520ff49c392a9113e268445c82d1275f1de43bd8fc30fb31f647e252a9801a3d7c10392a8a70f00447ce800d1ebe0c747d483fd063e3db41858f7b05e2081c13282831f821d149ab8fb525e314ac24c92f0863f0c2c7bd82f100223e740068f5f04d24ebc18f8f3f015e0d0c02a93a9080610141fe8f4b1f8e3ea43ff9386a75301541a182072762)))) (q (q (ReplayFast.packedGroup 6 0xd949b58f7a800f001c10a8fc506ca4b647b642158e620852003c0ad1f6a0cac0088f91001a3d7c10382cd1f86001c4b48905116a230c2228f7b06ba0d6479f8f6d00aa10841234541815a3ed419580111f2200347af820706be0d941b58f7b1eda3cfc222842100aa22f4438824688cf081c1e680050449111610384a305f64caa003c007042b1fc47e04007801a3d7c10388591f5208540038039006a1bac7de8f4b0ff24d3a166d34d0fd23f049778215815a3ed40088f91001a3d7c10383f1042a0be47bd835d06b23cfc7b68055084209b42de93a3044508560088f91001a3d7c1f880ad1f6a125c1958207044a227c4d088ab11720b3c4758f7b1eda0d74210898d1e7d084e123800905a902b6195800d1ebe081c056826508ce3dec16682f31f120d841b383691eda3cfc7e2826900aa02bc3bd87391f3a084c16a88bd132222bc2224213801a3d7c2338f7b059a0bec7e182f31f1202b41b08f6d04da3f041b48fc50e721dec1b38f3f015e015417c8fa9042a084c19580111f22081c42e8fc70ff615043758969120a22d443b8247079600522a0c7191cba15042a18fbd0bce011c2b3856b0b4e17860ec865a88cf02b40068f5f06b60db47c482671ed90b36056800d1ebe081c1668991117a119c7c482671eda0dec1bc9386859b02b4132832b001a3d7c10388af059a0d841b383691eda3cfc7e2826900aa1ce47ce8445848e0c7e20c848a859b02b4132800d1ebe3e2413d82671f3a3db421a848a815b00447c8800d1ebe081c0568f6d06c20db41bd83791f123dec7e28f3f05e61dec97e88bd1186264448288a312fa1ebc1fc83f11f8e3ea497c80111f2200347af87af07f23f1c1fb8f4b040e08840168039269a3ef47e1844524fd02b60088f91001a3d7c0568f7b063e3ea41668fc305f617823ccc207114622bc1108001047d0b3618f82cd1f510c7e0568f7b00223e440068f5f07e20be418f42cd80223e440068f5f059a178618f834f87ee4cea18fc0ad1ef600347af87af2752227c79f89a106fe4bc47e242cd815a3dec0088f91001a3d7c10382f31f120d9c1b48f3f1f8a1dec39c8899115622b44d089a3113e258c166885d1f8e1c543fd8223000e1baa166c0111f2200347af83f90f2102b60088f91001a3d7c1ad83751f123f1439c92bd115626844ba889f015a0bfc1808fa91f8612cc3ec40ad9f8a00447c8800d1ebe081c3d783f907e23f1c7d4885d1f861c443bb87970442174401c886c802300347af820700223e740568f8904f60b3499f8799069e227c4d088ab11ee3db418f85e11f6a23e47bd837325ba3cfa47cc5e11f6a0c7c47b8f6d059a4cfc3cc834f113e26840088f9d001a3d7c0568f8904f64bc49d49374863f00447ce800d1ebe02b47c4827b11ee0ae418f9299059a4cfc646431f91f23cfc47b8f6d059a4cfc3cc834f113e268445580111f3a00347af80ad1f1209ec103831f01723ed42648fc506721ce412084190a4523e647b8f6d059a4cfc3cc834f113e268445580111f3a00347af80ad1f1209ec1038337275201547bd82430e723f1405a84c891ef0b3499f8799069e227c4d088b9015a00440068f5f040e17847da843f11f24e2c9c488f705de3cfc7bd92fd1f8a1d2c12e87db058523e62f08fb5059a4cfc3cc834f113e268445c800d1ebe081c1b6837b06f24e1c7bd48f780c6123c161825a8f3302b47c4800d1ebe0bfc9828fa88bc300447ce80ad1f1214c4166933f001a3d7c13d82070f320cac2f08f7b0fb23f0c3888301074a0f1410f47d98f0202d418c82ec8bc31e6419580111f3a02b47c48531059a4cfc0068f5f04f60bcc2f0479980223e740568f890a620b3499f800d1ebe09ec18f8f7b05e60cbc2f0431f80223e740568f890a620c7c05a82cd267e00447ce800d1ebe02b47c4827b05ce0bc42f0d38d069d0f1699a88a0863f0b340568f89067a0cec98d42cd80223e740068f5f015a3e2424a82cd1f6a14c41e28f7b096a3ea41fe82ff192a0c7a247c74518150f160088f9d015a3e241668fb50a6200347af827b05e60cbc2748fa9271a0c7a1a7c0111f3a00347af80ad1f1209ec3d7431f80223e740068f5f015a3e2413d83fd25510b3624a84b9096200447ce800d1ebe3ea41fe80ad1f123dec179853704f6325495440bd817a1b22056c3c5063e00347af80ad09763dec166932d271d0b3618f83c5015a12ec7bd933f0fb200347af82cd06c20d9c7b693a91e7d0b3616685e11f890b361e2831f015a12ec7bd933f0fb200440068f5f059a3db49d48f3f027a0efc3ef82be859b0f1405682cd1f524cfc3ec800d1ebe081c21f834f0e963f04131870b25d6008410f83e7114a1fe43ff8983091e3f1a2f0c3c5063e02b425d8f7b0ef64cfc3ec800d1ebe081c3f68fc30e22087c44f89a127363db421f8522897702d4965446786d24dac0068f5f040e0cac1b382d1015e3cfa166c0110fb202b499f92a91146264447c8f9d0a72138a056c7d9078a0c7c0088f9d001a3d7c1038495097212c47bd8fa907fa0be4954889f114626844c888b912f20b347e187110ef20b4c05680af1e7e119c222c5d10f310b361e284b91ef600347af84b11f520be424a80111f3a0ff43ec92a9113e268445c84bb097a0c7c1038e5d1cbe178422282cd015a02bc2338f3e8fb30f140088f9d001a) (q (ReplayFast.packedGroup 6 0x26361358f828caf156432b497d8db6497a465c913119525a64d788c9931223224b2c7ab10bd2586326895b922220d24a2c6db032e073c0f7444d8b861b22225c44b0d0e113249fc1751267063c35081b88a2f1b6c28b492381fe052a46dc8db191124463b1899491b7236c5fa81fb18fd240e04880850055236e46d8c88920311c447fc8131069236e36d88db032e070c0f48c7f03ce2834100820316f62b3c3e980f70a82032c09d802b036a190c216815a91cb070447248fd8c7a4b42472c427095a2394479c9a511e523e631d854d0c9123de01d80dc91c726a447148f5906a4dcc47148ed8f22264a475c9a9128a19aa32dc6a10cb523a6489891091b731fc46d8bf503f6322246dc8db1911239e4d788dd931224ca46dc6db191631fc50686d10d2e08041018b7b159e062c3e9929301be03dc0828c8511b61a843518c8719021b2c309856f0dba254c4d4892d0be217040688c8291b7150424581b891b3209422f925a917f212445f48d78c821b2245fc519099613341ec856a917702dc01548b9810a22be0608540915718bc30348a39332239a44ac9991129108621089a69137041430148978c7a196a449c5570cad223631e865690ef25744ad40ab8aee1a22054c0a9002e02aa436c45d084d1f4e0ca92968f7b073407b81e68f5f244c47447998f020baa3c8c9a9134d1d3e36a882709f6218a371c0cb005516f60ba81da8ad70b8c380454182e605b4015452d927e269449145178a36065c92f44dd927e269444944db831606e2241c95d1135119e4ad895d133910864d48906844300e411043d38d3e19621e6c5570cb10ea605a837125650b3e03e82179156268443d42158e9e1d3434441598e9e2232056c6890e9e240a007c6fb02b20f92003c05d04bd00160088f91001a3d7c10380071f120854002830105fe3f0c7d481d91e9600d41fb814f001e02b4111889f1342235c1e987fb0f2102b60038f89001a3d7c00283011f860bfc7d487150f21003e0038f89001a3d7c00283011f8609fc3f38fc0800b08540038f89065600447c8800d1ebe081c10b834f079a3db40028fc104fe1ebc44f89a11172235c05683d3001e1f4c21040ad869e001c7c4800d1ebe00147e0827f0f5e22844d188cf113e26844bf88d711720f347b68215015a3ed419580111f22081c37486e7059e3dec1b88fc50f7a0e9427d852d25f64cf2002c0071f12085c1a78467015a3ed41d48fa90a5a0f347b68215065600447c8800d1ebe081c241800509ba23d44d088b9059e1082002c2070dc21ba40024483800e3e241a780ad1f6a0ea47d4852d042a136c46d4467869e02b47da80071f120ea47d4852d042a3252210cf7b06de4d821e7c95d112d0ea61a78217042a001c7c480ad1f6a0cac0088f91001a3d7c1d48f9d083609ec29887af113e22844d089a311fa23b49bd8516875300447c888591f8e1fec0068f5f0e2a0d3c1e68f6d05421d1410b8215000e3e2421082a10e8a00447c8800d1ebe081c72e8e5f083210ec21e83cf088a23747de898300720ea2210c26100c64d821a7c0111f2200347af83f1069e3ea210bc0071f1202b47da8535042d0f360038f89001a3d7c13380111f2202b47da8421042a0cac10387af113e268445588d7047e002c1e643a9914a089210bc215000e3e240568fb5065600447c8800d1ebe081c2338f3f042e3db41be836f1f8a3dec3bd82cf1176268c46783a8842f108413383a311a2264410b879888cf001c7c480ad1f6a0cac0088f91001a3d7c10384671eda1084133805507464c8c11f44678a823e740088f91001a3d7c2b5899108ce0fe494284828ad7001c7c4832b11a20ea2233c215000e3e240068f5f1146236c3d7827f1f821ebc13280111f2200347af87e71f861c44245841908cd15060038f89065600447c8800d1ebe0fac13d83a3078a1eba002c225000a0f4a222c71d25161dca10ac0ad1f6a00447c884a31ef6125c7d48495000e3e240068f5f0fb2004c7e187750e220c0410a82cd914626444bc8794842b001c7c4800d1ebe02b47da80111f22128c7bd84950fb23f0c18084971f52081c9d7800d1ebe00441a78f9084271e1c009c0b52721001e0568fb5065600447c8800d1ebe081c0038fc707f21c543fd8013092a128c7bd835d06b20d7c79f8f6d1f8a01542108739048e22ac45689a11346227c46c83d1000a4ca4112401380223e440038fc70ff600347af871507f20cac10382cd1ef6084c7b6836506c608547e28f3f015e0b5445e89911146236c4b283d3000a004c11286eb05f61cc42224213859a3dec0088f91000e3f1c3fd800d1ebe0fe40568fb50656081c21083cf11ba260c45888bf0a823cfc1b58fc50ef61ce41094541815e01549ca82d4859b00447c880071f8e1fec0068f5f07f202b47da832b040e0d741ac835f1e7e3db47e2842100aa1ce41e792db048d001e0068f5f059a001c388870b088b4e847e142178dc61b7c10388af11b6090410b83ce859b02b47da832b00223e440068f5f040e1b9410a8f6d08420b347e2835f06d615047bd8f3f1f86128c02a8247115a268c45d924b25dd0b360088f91015a3ed43bb8fc3059a125c97742cd865600347af8207042a3db437280111f2202b47da84210ef63dec1ae8f3f00aa091c45689a311b21ddc7e186e9079e0fc4977421586b2) (ReplayFast.packedGroup 6 0x4ad60c692b4a71f15cc08c52f98d1a057497c538b8c7a1b2432c80470bbe4d5a9c4c6c310bd4e1e46e89af10cd4e0e44b885903b54e0637686f7103d2e464ad864c802300445748b9103fe343a9bfc0470acd4dee0889292a6f302c406e53758ec61932996c62b26594dce128882b0ea14db602080a2a6d7016405140ab80c202aa9b3cc890d914d863348834a6bb1abc430535b85c213329abc0b701b94d3e380934d8b921f1430053478f2e4cfe4b3896ca67b00f4051452d8a5a1922670cce10c914cee42093359046218a3c1c7830bfe173a996c5730c054cae2b785f0a65325344b6525b808215922f0c51f0a3a344c67b8c7d19fd064e0cc81928023004430585e11722343c1de80d11a1218643078d071a16027492d814aa4eb49d4324525b820a496a98dc8e70bdd4bb636592eca60b17d44738864a52b4a5494952f1a5e2192a008cb911a1e07d46088011143a4bee3e992fa8d6b1ad44d852fb819604fc060929325d7064401552c18cb2225c0688f918e4e159a008cd0f172200442f08a1d25d607d46088ce925823e441f5800ca5d72e440d28010a5ab244432452a38b861802008cb91143a343c68892eb25f64b5460881c30fa64c1468692a300214c1634c92f98d964be297dd2eb1722343c50e815d03ea004460852eb9a1e287497d8d0d25d64b5460881c30fa63c040ec905303861f4c06580c1091a00ac0cb815b085a07a2980c70b248d4bf60e484e903b54bee68786cb1a222e4434c92eb25f333a4976c81325d94bc63b192ef92aa1b42976c6d124ea1932975c19f17214b560fa8b90a583024c93f40118386032c3e980c124fe00ac00892a78322056a951c1d91e014a5606f85f0893f127c4a546eb8ec6192a00ac0150dd54a0e38e856699cf1dc42db4c9b8b8217ba5fac04b0acd26a638e8562934b15cc2d949a3807a010432c49a180be1a220c9c1930055240e35089029333005c96a49978db64a0a4c8c6a3193526263478bf4930f103467348ab8db222aa110c7170441260e382934689770c2c25d497f84124e924bbc47b254d25ce138929492bb083497d491384f24a8a36ec207258108fe104823e87a308341e842438412090a123c209048d0906104824085a3082c16842d384160b4a16ac20b05a915462a185508aa7150c2a945558a86155210fc207043d089610382248be31b4c2f8464d8c761932324c63b0c911b4636886dc90c71b5443141e18dae0782432c6d510c9218636a886090d31b5443445f78da617da2fac6d30be917be36985ee8be71b4c2f94223840e088a10ec2070439238648988e08d6b257435a494992ba252243fc99110fd25364d1894c922f268c48b48a1934622824b3c9a312ed24ae4c4892a918f2624463488b9312222a45bc989116d19ae4cc866a92c726644cb4947934a251a494c9a51251237e4d288de929726a44a548f1935223c2482c905130d254648289729277241449d491f920a247a49cc9511271221e4a888869103254444048ef930623ba447c983111d21ae4d0886a929f26844bf488593422212375c9670dd525364b186ea8d6b253c35a494b92961ad24a3c94d0d6919ae4a3866a9293252433552e78e6e09161048244a5bb00941f248938d3e224a96dc1c325b3062c0f448678daa219a641c6a3190521ce315887287a718f41e952d1806e4d6a965c20b25f91f4e36d87d2a5271b6c9494f5f8e524aaa2b1c5450ac515a62a28568900b1904402415b8c86056a32ec63d0cb9196631e86588b9f15242e745658a8a15922b3c5450acd180e36c86028aff151c2bf46058db21812300c6d90c01181e36c86068c131b64304400d801a3d7a7c8c0111f2107b636d81ec83cf1b6c0f341e98db607a24a2c51b1289498636d9260a57b032c06092b580561504959c189036d2fd630d8bf4a5530344684529f80b24a6602080a0a52f070c945c1970a3e07be36d81ee9afb1b6c6be52858aea1a2293fc6db0fa6030409d802b03224a4a935c5730c5a16ea92fc02102f5496e0fa8c10a4a3040c925c1cf0a3a07ae36d81ea8bc3124c2f04f6d91da20d24b0c03b0141178668785e10cde19d44b08f6d0d493f1606580a69edb2e4446d8d0700ee344423f8a1d03ea07fc6088ae919d2070c3e98f0101961ef40538859005608bc7ab8fa502e2103c7a449618d3e258468645e19722343c4b08d0d0c7a17824b0cd111a1e1b2c31d88db172211fc34c8d13104633a40b0881312c1195e31e881d0cad3d2e4098ce88bc328740fa81ff18222ba436d81c30fa63c0442c85e09e03076c0bc81711cbf03040154e5d8db215cc3444ce7880e103c85f4903837206f40b789028f7b1b6c3de4ce18a9616d266dc51b032e113a650c6471e0124663a985b281fb4d9c48c40f781ee03f40154c9b8c6a026c0db86850b75325694f853e991b23a429f4c8b884214fa644c84510861c02643c6c710bd24964cc8924990b1e943ce87009907062c04d81b690e71f344394c818c1a348263fc8371326269e4d486d5134e218a63ec8410daa141c413886291371b6c2b9862d1135302e2348825106d2fd63ab80750a9a1652439c6db022a49aa325c63b0c95005600a895110e5196e31e865a96f706d4567c1b7031e122a507c685036d24b64d4892c912718f444943cd8c7a0f32506c7570d3601d42b786150b25))) (q (ReplayFast.packedGroup 6 0x9ac88b52ef8c324bba7b3cf6704fe09cc1458f509ecf5194142826d1ecd5196a328f54a8eb51d48ac90d305e64662a3ad47505ea0bfc84c5475a15a0be489d54738f0e1382a38c03d014d51be0cf807ea8db09b413990a4a8d751aca3690e106064332a36c2ff06024812a35d0a7234a0c148c9514d8c8e4532a31c2c728c551a684f90fd05ee42c2233c467106d519e6a182c71b05519613c907aa8c70e3c845512f854e08ba846d08d225e460417990baa25f0bdc17d90a0a11b4514897830121195186a309463217a101c8075463880a100c8265461a392410c20790b28e4b1c94118545f8ee24f3aa2ec6cd0da1516e36686190da15166088810b00554ca6994875ca8af012402686588127024c02282bc8bb317644aa54558d3e4f3aa29c1f5176951462a58594a89f0b5c194544d8c6a5102a25c83511da2182a24c685032a180ca23c5cb0055511630386050d0a1b140f743cd8d3e0f323bfc77f0b9d510e34f85baa637010c023865890d31eec2b785c1263621a207bd41d01ed51063b885baa50349e478040f781ee50740f681eb032a4a022b8c571002903e607c80ff005550fe0e381c5287b024c043802aa7df01149f7543b8162046aa1cc6f107c150de0a5927f819649faa1ac09d029550ce3ae943192a222a2977c54d0d9649cc49492eea85f21044d3542d8d8617a2a15c14b0bca18d46865429839e07aaa13c57b0202180aa12c3012125508e37d881ea80b0274a02542190464fa2a0fcc7d0f5e4f4aa0ec1cb032207a272fc0cb1cbd506e4138426a54f072c9535419a34e04c47dd54178386076aa0ac75d282701f4a08c88112e1503e2e085f2a5d70654975540d820607aaa05c3f1208d17862f0883691b3061446c5409838a173c3645407838a076a46cc50511b150163b886350b6d500e39580cf046d5006179830105fe456a9ffc2f905f6466a0cdc1530335497e00b925ea7fb0064012817aa7e71a5c9f953fb80964d2a9fcc107029501be0378014a7ef219c4768836a7eb228c4d68c7ca7e71a4434e8bec8e871b3c32647418e861d043444bef97de1a6472053f18e52207a2ecc9290bb1344e68981a6a7db1eac9f649a7934e1b429f7c725064e08da9f6c7ad01b94fae411882516454fa63658b90a7cf060c46c53e58d224f8e40986cf17214f8642384caa7bf153432553dd906a119e23386d0a7b7208c4128dd4a7b30c643cc53d785be1c029eac04302f51ebe3d789b2a7a7141c46c53d1a606233a9e7c5730c5616ea9e6c09f090e063c93b43d38ab605e41e953cb90f21e5a9e4c7ab24cd269e4d38952a78f1eac2f453c58032028a998c0b926614f0e420850b10c54e961f684aca73f08e416053838f9a4b063148604a53b01744b04d1380da16da688c8231069343e12482ba8edf1da43b787009a0f092c15c4cff8efa1c0267bc2e3099933a60e6810b03cd2ba6073932a943b19244a4c911106117864a4899c802300442f08a1d0d42343c0ba8ae9036a06e404c939e95d3178400886a102ea225c40392fd19fe343c50e8d110d2e121c9d28cf713261e4463e8d12943b00442f08ce90d42343c46d81750cb2225c6888b7b0a96201c34b847500da268c50e8d0725821d5c574861f253928762f080110d4205d45bd89a3143a023493c9382a783063405252c182ea1a8496053bf8f4a159a9dec45f10694eee34185baa74b004422b8487274a20d29dcc5730c014ede045818d036d4ece35785d8a47b026c0da4f4b8ce61a1c0db4d0d808e1592684c04718231c9c2b445e1a47a341c6878d0d0d961a342f0815d1a224bc46848f4b0c9a1d8c4aa8c110da13d2e7a58d0ca5e31b2c34686190a9a4bc29cbc10100554aa60f78d0b8212043c01545e1a47a341c6878d0d0d961a342f08d090c32153436889550ec64edc32445e1a47a341c68785e11823187c0688ae88bc31eac91e8d071a1e3434365868d00221b444aa89570ec6258c49293b90c92152c9338d0b0ade34449d981b500da4aa42c9875711b6022c574868d0d961b444a9879100224e5c06381f918224b6c94985e102354ee668693b79e963442605c75718154ed693c81daa55348f46838d0f1a1a1a34008809911b61d5c95452678c52499a9d9c01108ae20e441a8757104a236c2438cf6a55301b49548594a75f02640da413980da04e29d4c18b0f7a1f4c2a052a98a9a4aa29d2c82519ed4e563b88635077a16dc161804b25f31cac9a5523d9a1e34340088a1d247a025c04d809f011a2ba468893950a82031c684861d25f14e565748011274a287493c8ae900221a8c063802b0312056c0dc848b085a4b6c9ca53a581ba02c49ca939183164a4a91ecd0d247a1dc49d493a527214eb634381bca7232874008923d0ee234349d493911a121a8c2dd8d110ae6342c30792f8a72318c49c853a980221a8c0db8991273f062c9ca8ae892b323744ac539b831606f291ec0111a1a1b2c34688db273e4e6c0b98ce9045e48f49d2c60b25f2344291ec15d1a1a1b2c3468d1108ea204c3268763132a48f43a98838a743183c64d523d9a12004435185bb0b6e15cc40c8d0b0c1e3f1c879828524794e6e9cd8010a73f236c6868011143a18c49cd815d19d24e443a98d11102611d43268763132a20e29c8c99927214e6e3518b7aa72f00440c5939583f230429c8c0c70a81) (q (ReplayFast.packedGroup 6 0x525aa10c69728414bb634b92eca99f13eca6754cda9da5332a50c283294155660c881e6a947101ca5153ff85e64ffa5f7d3f317dd269636589a4a53b0a6c94e54ed865653b2a4cc0b9293144be01f912e8443081c11046578d3e195aaabc84109ea4cd2a23c6070c0a15eca2353078c7a4c1a4adc95b0c915556309856f0bdd1e0e36480bb0f0554ee0e786db2a75554e0e781e6aa9f1704a48540d83865032522d54f148a100420590c6948b47a4911840521a9290e5248a4514964bc452155518ce61142aa7d1ff21fa0ff4911554d8df21bcc7b387729e133c2475983f91e6d552e36c953eaa63208ca174f6fa8c2416c1f5901a9ecf18d4a9a49739ece54c44b9908504fa3dbaaa4c5450a8e1a8c2dc55478c664f1aaa2d543229e0c04898554385e60bec8c75541a8fa0ca2a9fc5490c7e54f60e4953b908e1b2253ec629278d29d653e860f0c3229d253eca7d0c2629ca9e3c5450a924f1aa3bc6a128ed54e62a4863f2a6f070c36455358a8a151c04d86a30b6954ce31a80a0aa633d9c7c590ad04d6442aa97c1f513ed54b60ea86c8aa5707e44e5551983ae1b22769c0fb0b96180a4d2c68d0da11ace31589a48957092428c8452895312ac35984a89d9702e43c394989d2b3a547658ed305fe3a42765c2f52a313a567778e9505f23b2aa94c71b0ee5545e00b801f01b93bfea8b952905fe0c1477f55299d2a0c0c759535f808e1c8c9af55279676380ca92c61b1bf1548e0fc8aa2aa433a8c78d82ff1de51f1e3e587c70e0153ee293824908a14f66a7d89fea6470d2c7924e0b9c2e1eec7054ee3834a2e02762c0b527b13aae7558ed305f63c7a755c2f9060a3b8a746c78d0e01398e74a8eff05f63b2a726c0552645244e10489129c971fc47268e8d1d5609e47254e4d9d8a39341368e629d8b09ac1428ec4a53b051494e551f80ba0282a75c6810cde06da77dd4eb1df5542e35d86b90db6132c26784352a1554760f98b84aa3708045b4551985e63a82a8bcf1f1dde0c0475055158dde08caa89c2a10fed54461008b6aaa1f07cc0fd8b98aa1b10d43a2825ca5df1a6c97755098e3e5422a85c36d0a515426157803f046553ce15194f29d7719fc34086db1d75541e03e8881114d53aea758e6304fa3aaaa75c27f29d554163a582609dd73baca828e950502394aa82c28704f6392a775ceeb1d3a09f472b55038b5e0292a80c6810cde06e2a7fc6b90d6e1f1c3c654fd8cfa1a0412980ff00d553ee0fa89ee9df73a5472982851df53c2e3a28260995b3c2c29d8cac9e173bbc29e8f0aa9f3017402c8384a9ef031401554f5959a13cc59854c9a992317275fc50d1b753af675f8eeb1d2a09a475e4ebfa9ea3a3413d8ebea9eb09bc1338e9ca9e71d14a78c05d04c153be3bc82d0a9db1b6ca5c94ed0a2a142c62354ed8db631742848de2a9d70a2c72554e98e960972a6fc06304b552e6a5c94dea9cf14546f154e5a9ca3af4729826b1d295396a72826704e2392aa72ce4d04fa3a32a71cd5901ce2bdaa70c7770f2d537e36d94df1aa6140460f54df8db613cc27a8c28a9a717b49314ec19d423bbc1338ec09ce31d14a694425884a39c4a708eeb04d20a04a6f4e71884a099474a8e9d04de0a1c7468e711c955386132826704f609f475f8e711cad537e13284251d7a39c47294ee780ba096a738c05d1cd71d1412f4349869239ac746827f1d8939ae13982671d550d2674a8efb04da3af21a3c3471cd60d4c773434786920d1c73854dda74652d224fc6db0972149a24ec49d093d536e28084fb09ea30f2a6cc6bb0d721b6c292852929af0b5c26754d58d761ae433f86810db6132c2288528a9a7097c0118700a9a3096422854cf8a26141c62354cd8db6353c610850d1abd532e02994aca99314146f14ec38e96097a75dc5270a4a0d84228433b883e0902197c6d90db60cac2938ec3065e0cec19a8ebaa9731b6c27f84fd09e2313a761c32b0db21b6c76b8331065a39b4a5c8ec2a98f014c12254c58b1a1d72a5fc6d90db602c4a5f54c38ef60b42a60c61d0c22186c71054bf82765292a5ec70b0e6250cc10f54bb8e621d7275dcebb1cd652e603180b1024152de25c8524a96b01541a894aca9670d14a5654b18c1e269a656c5391dd52fe66558bf90a0232b2a57c1a500f152b639c8242a95702c408c54a990fe2342a53c9511169529602c81189e2b1d2c99b4425884a3c54775827f1d39528e1ff840321b110962128efb05063a52212c27b05123aaa211c4250cd2108aa50c27f050a3e0aa4fc0b906de0baaa4ec031248d0c363c0830d02d1526e2d2927ca7a31dec19983a727a20b42a4bc055292d52661bb82eaa92f1cdc991c337074e4c8c1215495923e220a821d49520861024859549587e60fc480854938f762192a48c56f0c2617c2a47d48f20a6430c1fb91c0a91f523c82484032171523e1f583ed202d52363e485790c01522e2e186290f4e157c2f454898b561c740208568a90f1a5430986d0a6ab1c149aa54859792224c5e55483935e26c446e88770bde197c36854818d4202440bb81b6a8ff05d43508659112e1c9c06580d10182159c04d92b5036d51f605a82eea8f7010438e85ab0acd51e6a3c8bf108ba374aa3cc45f08ee2eeaa25c823289551de0ba8658a8cb5194862908504ea3d82a32d46504d20a047b754659f3e) (ReplayFast.packedGroup 6 0xf1e0f98ba303ee2ab45f984d303822104aab89ab11e612bc16380cf2a1d01beb2b966b17a259bc0bf869d038238544118f0f108207c499a8b3b135626b44d888f312c62254241883503c2037c40588110d3a29ac53483b7019e004426b84ad095e0fec1e382c90596069c0368051029618d46fc875500dd59be5e8966b2cde356ab38c193049e021c080857b00d559be70a81c1104621049e181f113562cec47980cf2ba20042b36c8dd128159aeb358ddf0a0237c2b35c4f30a1a3852b34cddf2ccf07cc5e3566597a213cc5e356638042093c0cc92cd08a95986a8e8cb6acbf064cb18565d83e62fcab2dcd8d2cb307cc5d9565788e211dc5e85655a3da10248655043a08642fc8de83f7209d594e10a8260aca31be437f882d2811172e2a485cb0a81593e3ab8d96aad351dc35081750b7a55a42a283d32ada49e2b26c6911721592e30487e10c0559260589644ac8f1a8c052564580b2045a97cc04d25f1590e2b2856324fa010438e82c2978b15345e256418eae3c3e41188410a1a31fa786c1c91e1a3c3c0df84ccac7f012496f563d8162045ab1dc84505d958e612d825d00ce0852b1bd22323760bfc87e56358b4a268c2b35633817e0bbab18c577260d58be95f86c89a0f021c683562d810e093c15c531d87ae4c72b0bc79126695856b0a9616ac5719cc33a8450ac0b23b499a52838b464a0aae7cd830382350cb0295ceac531cac926562781ce17c2b12c0590141588e83b819f1f955886394831b046158560d081a51e9951e6a3c96151765587e1859396ac3b1c9c023934a8883110c2208688ac3719bc364561984920e02b0bd057033e3e82b0ac46b1af5584e348869b1c4958462e0860f0f76520c433560f8f7603a4a07560d8aee16eab05c60f28b94e5e05a80dc81f703ec9cb560985ba1332b03c729046958166c185091a85577647e95dcac0715ec30456018f9a041c30255ff8db215cc98355fd8eae1b3c2a692d4abf702e41c455f9822600aa689c54b0c8e344aafbc6c503b557d63d2937eabe71a5c366881324e957c630c861d161157be28589a6a5af19cc96b55bdab7a45d2af6c50d267557ae30e860f16a94ece3c793b2aaf718acabd55e98c3a269aaf3d3a9190506560e181951af957960829292832b07ac0588194abc74f3456755e184aa1d429dec8252779577e02e80a4a4eb18642a692750da1577693e865cabb71d0cac183ff2749576630c89a691eb117c47a55d78d42559aaeac8130c99574e2bb9594aba3135cae7c2c7095d573604485baab971ca442f55c98a1a50ba47cc81311f1571e4d181b6ab8b14e429e919b02924852a6dd2b5037936f627c84f31b793116a6d8c45189d535e27581c9108e535aae1d24120de191c91a53b38d524ecaae0c17102f200aaadfc1c90a3249ba936c69d08fa20da50ec69b0d9e15344098a1ca3ab4f540ed513da15e4ffc89e5145904a208c6e44fe5839249b2251cffd1fbe0be47f2449b894645948ea849b2409128e251915b092e4512251c4a309324742aded14f105e45eaaddc2ed0dde08daa04c5470c7e1a22066c0250c865022061c0c3019a00aa959c6a102de4aca96ac69125a956e67218dd12afa37b2adbd4770d423e44ab352b58cea4ad2adace432aae37b2ad9c0ff04a65662ad8c35b06b2114aad7c66d0cf606daa34d4692b5e0c04179917aab5f46ec17d913ea37346e492182f722ed56b60c4815aab5746548548305235956a6336867b0371569e0c6806a959f1a8c04d8acf24795696351809b2579568e1db862f27f156866608c9d19b2208c4ad559f8d8e21440ed559d8cf219041f28450aaa3063caa881bca40f46548cf86472075468e82e92010c8e481a8d0d1a10a6a14bc8ca91970baa466a8d0d59d0a76468c8d285d52341567690292010baa480a507c671141d566eacd85390a6614f48c9559bab36461c29d91e0ab3714d42979184ab3315dc03555978a0213d4616554d81365534aa44c4589e63112acac5bb0b6a1c749a555938d4255a2ac8cdaf04062c3aac7c05900760292ac6c175151e1502ac5ca4b0a81562635181b70372027c2455587ab0e07ec1018abaab0f2c7c0fb8c40ab0b56140fb820318ed561656381fb16b9560e34888fe95732ae40fb8203186d2ae658881fb15715606351947702ea16940db557f8d4651dc0ba859b036d55f6aab884109a60f0c670c9ab11e612b24a3c63b0d9e251a296c52d0b1d020e348881327c620d40ae8995036e1d8c3428ce0810302040008082906720cc3308838aaf71f349dc5579932655de3c89556aaeb219c473940ea5ab4b5441c48f5904a23d446c5573a8ee559ca408f90aae3063c04c956f890e06f2ab6c18d011a06daab5c2e105ae0372ab4d4772ace20749bf495b8d361b3c2a6881312b5559e0ba889692fb14744be54238dde508a591c4e925fa010c59155658d3a05849f14b23908e49bc26682e101b92c5e5918b3109f62c5aab1c1970a3e35f2049c3b70492024aa1ac635286955861cf955f89aa14fa356c6d50f2223ac3569334aabb1b140f3555b8d9e4f7a0cac19502a600aa591c4ef09ea2c8a622c4ef09ea3112a76c0df020e07845f586670b8218342f840938ee2024aa01d40303ee07ec556540396ee080c54b4093813a501415e8093280552f613f94bc9c97392ca72549784e6))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc99a86c90a2a19e42558d5a91f338546fc869b00de17446ef966b108259e499a8757135626b465b8763114623646e293951c1a1b3c47c48398c361a6c23a80750eae57f441c8e0d133651dc4939450a72b1a840ba95b71346290a2b1c7230ac5290e0c784870375104620882f30a7d17be471967a882f32dc23a8d8c8107020c20b85ef1621250e1cd8c8a8bdf01bc2e88a1d0bde1a8c04d89428dc7130c31a95948bdf01bc50e85d12c2636dc41185010bde05740b68173148636bc6cb86cf0a9a4f7c49e89410f2224ac99a88670d5e1ec406085d72b16182c30686e31b5117be03785ef08ae11ec9d78c9c8bdf01bc97e80cf143a36dcb098daf19e2360c9ca863b0d9e2104aab84d50bde02644d585c111e636a4ad195cea72b365c6c19641193948f60c7809f090e49ea20bc06f0106105c5b2923d104611c49ca8b5d2b064f944c9815d0f224bf4aab8b2ca72b1a8c28089d508e207740ba83d325fa55b459692790382134caab957d0b7a26ccac384eb11d24f34576853f26ef0e6c56f523d96ca208c23885d1168e256cac98b5c882f01bc50e841701361a8c2e889439ece18d44a19189959e1dc44c8494382e656542bb92bc882f01bc50e8471082e208c4a18e252b064f944c9815d0f224bf4aab8de4928701bc50e84171046584c238895b128605cc5478501104611c48c48dd1030a507c6f684e9108e033c45c80c11a5e48f4ac684d9077a4ddc41a8837100e1d4c42f87eb27de052c03182bca6ef208c4c9899f11c61e4435688e90852219c2b7853f067238f4ad18d70a313250c0b98a8f231213a406788b90182563491e83bd090e4b5612793772c5948f669784d919a608bc1088757073642943f890d2a313063c28081dd1bda56d40e084d3108259e44d587530eae23cc66984ad01320ef4243957107820b04339844f0492149a4a1c50125fa37b40e096792b721d5c66988e1890e4eba20bd61308e217447218e290d9e204c2a6895b2b42192496a93db0132250c3a98487077a23840da82c32c86057410791890a76105a50ed4770a8a51fa041cb3b1c2a3634037967d1c1a1b3c41185d1143a37e4351809b0c6a020c22b8475247a4e5465b4a1d904629b44ad8a1d08ae117c23a87531b8a32dc1de8099275e0b0412788aeacfb29b4a3f55a18b021b3c2a695a10eae4b524b4c96906a959ee4c99582921b1b3c30885c10a9a243449789290bad59e641181c10a1a21047879335135626b44798963106210041f784ac8bdf1b5c0e085eeacef13a4934567584920af2b39c4cd2ce31e2c2e752738c2249ca574c6110be1243630d85c115d1231e463890cacdf199464d44c38a8e130ab34c47708d635e2b32c15d25f959863a98836acb703140c956578f9a1fda950d2a1037d559641284651069375628084f91ba93c66440807c9e1b324c1c888da9a0f140427e8d7494d759c401542e18182032c0c9417f84960af2037c1dd00de05fc246947905c22eec4128a6b108e13a45d989f517a20724a0192fd019e05740218b9927ca13645f68f01076e23fc8c282370736341c5c24a6b80de05fc1708bbb17a213e40ee884709d22f44a3c848d2806033c06085291e190b8653581f300de05fca3c848d0ba2371441295651c1a0b8478c54ed903a225a170ca6d09d21a740e48e150a2607c417081db1676010c0b880c11e0203fc008863d14da211c27481c91f8a23fc1db82371a0e32dc10890bf1d3a428c18186c92327431c3ce87eb288e173a78cc17f28f2371441295651c1a01bc6e28d5b0a1e51e40ee852903e253b459d42e183e2033c59d417f82fe2fcc0bf8bd10a0201bc42384e9176611c40e485d12cae2e8c28c95bf099613345cc82e105c6136478c8f1b23c21b24249842f0b9e0ed43e6919307120e7c0838aacacaf2f4428081dd104613a423889f50392500c0ed80cf02ba010c5cc93e509b20e445f6853f1e0205c4483879110ce1ec43dd8beb0c5e1b8e080944682ff29ac0f9817e8887033ca39417f94da595c0bf869d00de07242748e1510461b8cab28e0d1f8a07c459d8f0108860edc12980ff0a320e22221ca6d09d207247808e151f8a211c47f88231ab653b4221885f100e20d44c987910d5a219c2b687bb1c1204044554443908e29b43ce8ec5099e110c1ec843f0e0215f43f38750a9db13a442381c9099a23fc06780cb0022030476282371e1a51ac1de84929f8b208c42384e90f62219c4d68963106a201c3ea885e8dc7211c27481c909da132c1eb83d9099a29b4b2b85d110461454ab28d5b1c1a0b8447f88bf0f8e095459183b7071203fc37148ff903a1e9442f406facd201bc0e088ff17a22eccb328bbb2afa2fca47fc06f11fe29ae0f98d8c91ff05fc0f98dc5283e3852037c06f2cd11d5612483b307010f1e316929080df596c0ee806f03e60f1ca0145ef90821ad4aab43c7acae01bc0f98bf31046555c1e389ad27e62fb44b188fe878f0f1c1db806f09a6595c0f981c12cd62104aab89ab135e26c44d988f311ba120c47484ad095e14fc1e082c514d22fac2f7875517ba1a6ca768f0f070a1d5c1248b848eab024cb30839b0ea917be2e089f50f6229ac32b8bdd0ade18342f74a6b8f961f1c644881b10522012534c3b72b4618bc3e681071156017c1c2929104923f121e3c06f2cd60f1a3aac0cf1731) (ReplayFast.packedGroup 6 0x361434b80930dae024404c8c9d2b6e37dc40993e32b064e540ae89950ec64bf44868dd70ba60704420894694c31b8c6f994811bee1b8c6c28a610126355422b8c9d036a0ef40ae92ed0c16183c0a58df50162576a6aac81310461b34a109583272a05744c9860f0f2237d497e95a31bae4f0c6aa54818126063ca4095b68bdf204c2f793e9275b59946ec535b943a024a935c84118fd464e33993ac9f8b01b4332965f03693c060e9935b005511ae4038d108127034423586e303ba55cc1de8f0117aa2ea45e58fc517925014a1a87710c6a024cb0e935f179e033c06587f7102600449a586ef0e565264a344fc58d9a208c3718ba913de1a5c1de95f30c322f3ca2e895712c657245df884709d2033c06588ff250208dc0438fc5091a2ee4161845f2cc13f16043962d049e115cb3082bc812702741de80cb019e03043b894350d3e195ca26945f046e15dc09082c301261232780c6e32bc529a647984ae92ef1c8c9a5446b92ee585c371846b092245140ee869703ea27bc5c08bd517522ee40c28513283e2efc42384e925fa07240678fc501a2057406080cb002208bc5e593e504223a6c74e90c1179e42fc364852902e23c041db80ff21460c0c8c94977ac2e1b8cb02849303ea27bc5c08bd51752208c53480d1179649ac5df884725fa0724067815d01960b8400893e5045e25dc5e78e9b1d3a23fc78086c9290a2f243ab8619218a1fbc86154859d3a27bc31a9631218620a4415860f0e0217245e6526b8d9a208c37189ef0d2e59e428688410ea61d5c99a89a7179226b43078963179a560c5e780cb0d3e4a04044926a94d3208c34b86e309a213a42758bbf00220704b3c850d10821d5c99a89ab135a26c4479896310ee12bcac18835058a0b1c5e78807173e521453495cf28b9585e37180d12ae55816b028b8108ea2ea2b02c47708fe325a4bbcb8104222ea2235c977170211ac65155e383ea55ce0378e02a7bf1a849db86590ac200aa95ac0310e22088a6a4c46508fa2eea5d6ced314d52e460688bac917313e46a446e38dc611c4b4646e38dc659fc0fd8b912cd6140441192fd00de034445c8175256a38c435496052b052e460fd967f0dc616045c893df00de55cc068817d1c724ad46f4941f1b992e460fd8b912cfe55c435093df80de578a96ac4872ae219bc4708099077a033ca9f817302da030496a802aa7b7241445a52b580de3682787c6591f22225a5c8cb9103f601bc0688cc69bab01bc6634b9188f61b8c3ab967f0d364f7c7878dd503f659ac9ed8c7f0d5222e645c92fd00de2e440b980d101822a0495a4dd583f63752787c47b0dc61d5c34d81fb00de585c7879686a7bf11ec37187572cfe1a6c0c793df03f659ac411850118fe1aa45c8c69b0b024bf4037957302ba03447188b9110263682b35c06f2c2f034471c53dfacfe063c23d86e30eae1a6c2c081fb2cd601bcab996172d0e3c3c7218db71026134c9ef561788f60e6c0678d331e1e341263fc82318fd2f16024822e97872f145e155a588e211ec23e8b7ea6eb264c3549616995b204c9ba46e3ab4a59fc97e817502e605b406880c1117207ecb4186a30dc522e627492fd035a22e40a28cad2a7d17be41285ef11b15696b3f95a52d09578eb4381fb00de5a340688e391c62208caab88ed91da560aad2c1fb00de2874b44968d2b4a03447188dcd11eb1a4440988f4ab4b578c0ba81730d46026c31a80d12b4a5652b46c1fb00de5a2e0688da0ad1301bcb43c0d11bd136f62808dbcab4b15dc7b395a4ad0b07ec0689682aae71a840689572ad0701bc70d4f6d90463db4aab568184e2532ab3fc1fb00de07cc0688be6acfb570447e5435877a50d2ad9c089033256cab3dc1070f9a22aab2fc457106d590e6c28c97181635e26afc5091abd590631a85baabfb07d45e555db82021502abfc4752afd573e3078bccab9b130cae655b980b200aa605c69b181556d61a582d4ab4317946865515808a02d4188951505d553eea7d844e9a9313f46a4558d8abe1972ac5c0b70b9d561e0318116ab0307242de557f8eae20caab3c55728ed4cf692f933ca8a319dc36453df992a20ca9eec3d32cbe57029cac69727b94d864098832a50b198c9b04ba588ca11c423e8ba49aef13cc27c8d76a47b51dcadb8175008206d275fc5131d7d2c8e0e48b229b03364422f8dc8993b361423a8cae92b74bf46c04927960e117c58c44e58b822ba2041c4e503b501be04181f700dd243634886cf0c9123e62438c9c9073027ca2f451590564a12241c311272d01be037848309d2072428a890c8c0f0bc49ab451591f201bc28a93cd0d9e1a4470a882300de14543518d8d0c0e120c65b8475107123e670a806f0a2a1a8c6c68607090613a40e48dc511f224362de8e0c91f3117c41186910d9e20e6b328b908907363403785150d46181c6ef8e152cd6120a303c8071026559c706448390824cd44d6896313561d8c479882303821454041806f0906383434895da8907210499a89ad114623646e2818f1362120c4b1882303821a8c53681752ace195c91e881b196e11d441a866303c2037c07280e72afe56046ad8e090f8e181a28acd8d010637e430d869b00de174470a882311f2072442395931c1a1b3c2a68813121a256c32488391c12115c22f893d128232dc36c8dc50f2224ac0c785d70d5e)) (q (ReplayFast.packedGroup 6 0x10ec0ac46dd860a1b72169c77905a55a563a2815982b209840338688999316ac66454dda9ba088ab49c12f0bda2beaa92c73904ce39328e9d525167542f66fc86151c11413600f801901490fc685e91d32d26102c1f8904ca17b5a5485e90d907f642d285ec3f3081a42f2b4ad00f20260fd480d5693a3a641141fc9066a3a7103c20483f723a55a4600f801901415a3eb12805925b60462b46c1ad03b516c60d985b1015158d638a840f006a088aab3c0af259603c444388c0a88b1c2c111523d84d2088a66ac8b511860b46121800905a1333e08a944499931c743b94a178d46130c015808d0b69158666b8a171992301c65c85612ace333a664ccd703f632e2661c0592875285e570923d1971158650b8201170e15840c595e719aa4a4c66180d10d96037c3098cc90b82553c49785d79252175aab3d56719ae08049c88b86aacf0414570923d8406335a2b0d23d2ace285ca3f94770ac205d43509635278306e49e081b4ac6b285ca3f8ae12d1a122a91eccd7142e48f4b46947f15c148f624594772622327c66495d70e4e05d435081b9036a48f40c4809b2c6a4e9c570861d291d5a3650b9689180e07dc65c5689831e05d435081c309b64b6c0f3842d0a3e06dc0bb805903955a1e21683de95872cd456181fb169d5a1655c8c2f160e07e46c6568397662a741018ba8aa4700440fe820115d9500ea018b712a462f42b3fc72726fd59e601080250235119e34b8466acdf4c4411a871f0b713c3678683950736338ab34d32f26b2531c37383d0acc31c242c58081292a154269bc6910d2e36ba51eca3d1a1634dab2fc03f26a5571e05c82e682ef1a840bb95c68baf15342eb564583861b6c06782e72c221ef433d92a0abf71c1439b94c4abc71c244898551122e22b2aedc7171142245caed822285d30ba4afd82ec839704ec05880a1005659140e595ac867709bc19d51c9abc642f48e983fd2391578eaf190d907d647b2af1c3e907e2432aa9cc6db2a710d5e49687912bc508ee11d8356a9331e4449687bb2932218208bc6010c0a15ec08b564380aa0cdc1215633a1464314139907cac6340441fd90caac5b070c0f556178a321232089c0230042005c08980f90c6d584e5d28bbcac231e2417455f9904e269aaf1c5f50be619949ae48e790ce239c2fb505b886a416aaedc1610aa5575600d8019096a0c3c9be82eca5ab162c2a8505b86f20a4c12d406180c2019434481b10919098e1ef83e100421bdc131504fa09e416c20590109b7b1e2c1754c459b7a31120e8c1d125a93f163468fc4ab1f1a5cb09555b8d1e556aab6c13b2b1d5336351956ca97352e4a66555983965562a28c78b2c6521a63068868a503032c9405449832251229f4c69127d136062e2878c9adb039c0728d6c9293211c0e48d808f3f170c42387ab0c5251443cf885f0e4e2522ae7c5750b6556363e78608a49b1c7c926557ba51258fc42f557389be563411b531d87b24c72a7dc6430c820f8aa28c84b0f8a1b642e1862928a24a8a895c69722555266307966ea90b59a45d4845f177122fe28c8a69117d52064a38b36a89b1a1422954358ed650d2241c045090515b62b6944ca8bf14246dd54358eca1c0298fc63f263d4fee59993e38c2e37d29e6d22322be0bdc8cf53ad8c3e184c59b5383831e121ca7d44ab890e12aa9adc7ab0c6217a296ac3d72b594b062e18604a4cf204c9de512b8d96575248dc88f12353f1636586489f7b092cad34dc1873e0e8446d4d818c7a4e14a3b4d558b864b02226c6d9089932762b0865891af170cabd479f8db2170c314948d24ce1e9c3cf88d69817170c9c1410d821a57e25d6c68300d529a612a838894c3245c4b6499992a651724c8c5c30c4e4ee24a4c6d9291a235e380884911ad248e163835491d715e445548d98ae659ea36bc7650b6d1ab64ac94868bdf3f04876826b2255174e1d989228b2b094cad3458f94d226aa2c2c9490c99012e068804a8b0719ec0c688ba8097012c3718e03009601ba049c5790d11012e37186970ba6163c2ca804b1b823804412845f0bdd012e2ca858f0ba6012c2c0869701261b8c30c86cd2be61b446e1895312ae0614412845f11c6258c41b939511b2302c6ee8cb50132264428984270d5a13a41fa85830b0a34347d345958b1e174c02585810d2e024c37186d71b0e362c6bc86190d9a18ec978854d030a2094368815d12a6255c47589630ade590c6c48099275e115c41b85850c5e34347de458f8ba6012c04986e30b1e16545318e011c0e2664658957111c219c40ae817302da4bb43058613175a37fa4ccc8130d2e1d5c23a96791331165634b86cd00961864368895712c61b8c04985d30b1e57cc70888232b9237742ca92d5196916563ab8475106d163e34b8d871b16186436692f10a9a1b440ae895711c2258c4928c970eae163c7e285948ba7012c04985812b25012e37195730096174a4ccd3ad284126468a28e111b02560a025ca6126b6024c0ee86a3013618d402583bd280a50d43b8945f016226444cc935f27f604843fb872b06fa0af2025c6a309162dec0de86852b2a012c2da4a61a6b618d4049809b0d46063c0db93cd2a9a05ccaca8577257a024a4a3c6cd2c21174e04986e31be636146fe88230ba629846df818508be507c6eb92fd2b2605749f28df68ba7208c3718df30d9a) (q (ReplayFast.packedGroup 6 0x208c5898d9d1b2a18644d3884112b52c4e5898d3f1a7a367e307954f12b25172589d35d2d46364a494cd9f1b6236bc6d38d411046251a47cc13903164a4c47c943b00b206dc350959091f336b46cd813925b6062c94981c303b61344a1d8059036a06dc22b868b125236a46da8d431b2e4fdc3ab88f9131124a622b813925b613b436592fd1312080c5828487161a2c4c49495569b5b04e40c58c832525366e6d6813903164a4c6cd8c8399065334a1d4dad9b6e080c6db8139149a2c546d68db901a251fc6d292ef1b6532661018d88925326c44d9887711d2521c29f8d3d072a3262491c203161904e696d818b252604549bd810b0272248c52585411311248e0c59293020a042c9bd8929124604e496d818b252604544c4d2fd0a4524a609c818b2526042c9bd811525b6148c520854125f904e609c85172d6e062c949810b26f64b6c27681c31252292c6c185411082136c0db8db508ae121c21688f92d1256b469b802b18fe025cb27492982725af496d818b25260414085937b03861b6c49184db036e10b421c95ad281200ec01549239246150209cd6bd03164a4c082810b26f604e42a08a4b1247080c4e14139ad7a062c949810502725ae46da41398d465af40c59293020a04e46cb888b84062c2209cd6bd0a2e5adc0c59293020a04e44208b050406360a09cd6b70d461a8433896bd0a2e062c9498105022a037c96d84ed266a26bc4d888c910ee04e45888b0512522bcc4d2860b2be22c2c06d92a315ca1ec41c88922827326bc46486a10ce219b4b5e851725b6062c949811501be13b41018d431b0636bc1cc96bf02725b046d04139935e222c4d6892503164a4c06f898911f204e40da56c18386567c22656bf8c16186c6d080db254633c43d88922ad7b145c96d96b703164a4c08284ed1b1a2c1c6bf88411b1e4cd44d888772d7a1a843518d8b1b0a187c4d256bdad6e4b6c6c6818b2526042c9bd8a410a82363c34b85171afe210427681c309b606dc22b8487085a31fc64b95ad0eae00ac04b8d84ad77080c58a56b984062c4ab5bc18b2526041458a8db704063642b5ac18b2526558c084810f0a825622b36d2930db6008c01396512ac6046aaaac5c12cda2ba20e5c0590076072a044c0891cbd4d76a4387bb12a624b43c8935d2aa95ace30a932aad4713fc4a347858f0a173a96ac6cd0c1e5a8a8b4c70925a90b4639c877b068a0b42841d15922420d0c7fd5007a00e420c13c85eea00f083c14285eea00b090ca53875aa0073cfc8024f41a00e400c2c58f40a003208c4334f3f9e7e162c8004f7ba2d2162c7bd56b18b1643929fbc4ff0f76208c9fb56af88e2208c409964cad5b027c93b56ab9a160dcca0e537b831a4deab54c81308ee5932b53c1b7056206e2b52c18b09b60ac40db529b8c820f9261ec6cf2c99283694d8a0c983b062c0f340838392020a05dc0bb023522e645c96a5187a13c460e56a589de13dc60f407b923e220c03d5655831a268245cc4f31171562eac586c89a97353c61085051a95160e0c48582ac13208cac155eb8392130495053ff827a079a9d9d3b328024ffc89953b3a14a435417b9090a4d749e42de41cd839a079a827c28104ea41fa4c3d04f130e5952859c40b216533861fa91c896c32d841f7840521692d8685f83f923792d7e0158b5d83a658225aac7c527712d3601787070b16191c2a98a610ebd05060d6803d05620504b124b45896a0f9259cc3390f7d2cae0c59552961f24b43c88c9b0cca218257ec04303292b7614e8e6a93a3274459c4aab8786338463e49d192522d824cfc9ab135a26cc47988a311d212a49d9842292532d741008aab2b0a2c3c5af84710d2e4b6c276899f169a57ac49489d11046558c5958afd1082555c93584d3128e269c4d9875316aa18644748b450a7e1a8c9e7809f072a2b72b51c7bb0b82520ca49526f839e49baaf5cb5d0d9a57aab4ec6650bed57ae4cf8b4ca7670cb429f526f8a3a49ba94ac56f0b824a52996d2db09192c763208688958f0d5c4a949d192525a7455595851347146c96d492996ba268c4cf8b4d13a224a430595eb0c322d143518573158e4bf4021816d2b2a023401585cb01624cb2563c1fb158e4b6c439852292532c74413899f169a1b344948b2b108231f44d389ad0cc65a8a494cb1d133e2d342748b0f08b22d7c41386cd0d2e4e54afc86d1100e2554934892927655a8e451925d161d5a860cb8d7cad3f14742654aeb831a023493b499f8f56036c5758b61133e13442748b2b161e2ce442084f516be2d7434b84712aae080463f9585136226cc555875303164b6c43b88e9252614fc1c6839115fa147c1bf8b1d0fee55f430586ab0da110862108c7c933f1eac06d8aeb16c227445ae899f10be49a4acf8b2b1672031c5af84f52aae13544d988e904022aac2a0818d161e11c429f958507224a4c0878afc933f2134403969f018e2d745af8b3913462d7434b8b611046076c0ae80db15d627442a0818d161e11c426c8835132626544cf879111be23a4aab841516560f0426584ed0a7e56141c8897d15f95a7e0e1958516715a761008b5c9347080455540d993463c3a064c0c901b200aa9b8c19703d149ae285926a92ff4dc44bf569b86de1d1499b4e8d8c7e190435e86bf1d195a6638e8568ad2f17542c485508c4317b431041598cea) (ReplayFast.packedGroup 6 0x31bc1008d0498df060ca0f8c6e832b387c3e981c303b64a048ea8043032a054c6d1cda32525387e3e981c30db6211ca9f84e925fa49440218e5f032a190c0aa95eb099d37ae08192929b6704546054daf84d246326d6c6c90bb64d5a3d7c7af10db060c1e1886c9b57204c412845f27d1369e41396a29b4b13ecabe4da38206148a6d0c18b12f9367e4078809265136760fb80108d1f515c26f452d8d1e1534306856f0a59366e1ae95c69b2b06340de4d938db21a226c5cf831ed2099c7ab456b8ad60e1a6b5c03322d1351e88b827f220d35168278f6a9a83190c31e86c123a934fe21a94e89a7b00f40bd4d3783164a4cab681b69a27080400841a9836206a43444ccb8c564ee264cc04303b5320e2e080d11a41137626e81a691cb0f0c4724c819906184c6404c839a36183c68a4c6f840233c244cc4b107c10d0e1a18055113203b444388b297d3045c08e4b538bca4a0a58ac02f00f12c4e38e937e890b10642424b0d8d1210f4b294b098e6e2c22585c7310eba25ac997834512252c263ae94a71131222639c85ed01e21efc482888895e7011c9c2935680f70144019870f0b125a5c094807a958f082c057805110d52a16350888c947f04f41b183be86d700ec0a280b12ada0dac51f899101b90c5e01b8316949b014c39b82790489292602d81ab014128fe1b3968e947b169435380a281fb03f43c94a178566124a4c7c0470ace23f49a5493592da25c4aed888100fd24a639b900492471d7ca08807e921f29843b048cb8b02028a401c80307c9053e3238037029e1fec1fd898e912b4b6c9c893a9020626223dec7bd18de07ec71c47bd9c721ef41008be88f7b2a140c58e3925b64a4c6d2847104062d4c9d4810313121ef44708cca91171f4c72f47bd832e0994542968925b6268c9498e350a3e37ac6b583950f7a134c6d247bda5b613b4542853f0406243c5a988772bce04144d28e1f0c2638ba255c18f09551a9eadb85648ccf00ec05145f58a2e360c6db8841032e292cb5084ed0a3e36346a185f50f7a04e45d987d32526070c06f81051b521eec09f8db52aae1a7423e89ab135a26bc9fb944b0ec6225446e8753100e1a9c6cb80d11b4217042fb86672cfa36bc3678d132c8a033c3258cf124fe4ffc0cf946707223dca353c8231b062104434968a8beb363458885f383fa04e45d944a182064a5a1aad2eb0d1104e64738d8d11ce222c52593a91622062c949816d02e6342c0ba81391b5224a46cb83550c1618446d08db7018e1a8c6a18da90236130c02c8aeb0b76115c3a98db51a6e4fda1aac8e71252365c4458a4b03164a4c0b681731a1605d46d7813902ba4b6c27683550cbe19946db8d431b52037c3dd835710ce24f44d788dd281e17cc6d086a70b7e192c2a5935a86ab239c4458a4b27522c440c5929302da05cc6858d43073204e46d480df25b613b450b89230bea24d446e88e9119626bc1aa88e71496062c949888b02da05cc6858d831252365c9d48b111a860e6409c92db09da50ec57584570a7e36dc25088649247239c0c59293027236a4525888b02da05cc68589231a8524a6473888b14964ea4588818b252605b40b98d0b1a8604e46d480df25b613b42b78615142e24a2515c7bb2609285e28b8db71af61eec41393870be924a609c88e71b52222c52593a9162218542b7818b252605b40b98d0b1a86037c96d84ed1b0624a446e89af1b6e1eec42088649253350c2fa89238f7636da473c8e71b22080c4458a4d27522c52473c929111605d40b6817303164a4c06f88e71246185c5208d8b1a1634ec3dd895b958e2692491c8e7160e222c52093a891cf24a44918a170c16183c30b88e7147a1a34365895b2a6a270a4adca3d111605b40b9815d03164a4c06f92db09da342c9d48af316161eec4ad854b0c9624f4496879110ca219c357c6af2d39285e4948923111605b40b9818b2526037c96d8203147a26944a983570f76285c5798a2b2bce34f251ec88b02ea29249d489d0942f26944a987912ac6147451e8d0b18fa28fa494c88b027224a24adc16d02e6031c50b49238272248c4458929948e4ea464c8b0c9247184c445817502da05cc0c5929301be4b6c2768923290e269435486a71b662924a488d0b11ba35044d794929247222c0b6817303164a4c06f92db09da254c496879129221abc4948923292629349d496ba92474b6c0c59293111605cc0b680df12a624b4a4886a70d5e15bc30985f50d2a13b44ad8d4711f2248a4add5631a1628f4afc8a4c9253037c4a9892d29221abc3c884ed125234ec5208d0a9253524c6c849239a8a1eec6dc48e78c1e185c6c980d11611222e09c818b2526037c96d84ed111636246c68d8f1482239c47c8d852d6a320a47cc6970c2624a4a48892d11ba254c4d786d10d524cd2473cd91111704e40c5929301be4b6c27688e72ac61474081958911165aec6db488b91f25ae4491888b0c2624a4a4888dd135e080caab8b0492531a5c41186af0d4e269a47ccda91b6a2c446cb8d7b1b0618542b7846518fa26bc4d988dd11d217c4ab085c119e2036c6d048e78272062c94980df25b613b46cd8dad11f203444948da91b6a350c6cb8da110461eec2b785c111cd24a696d84ed0272564c494818b2526037c346895b1b56368c6cf8d9892b71b2c346813903164a4c06f92db09da)))) (q (q (ReplayFast.packedGroup 6 0x11944128697092a00a437f83e70da6151437c80230402080c4db94050c6a15bc130849113c21704366860f2c16470423391151e22254c4af8273093a3232492c52d14ce1a8c7b385f11243062cb36469b8d4655c4aa6459394ce2a44296892115223d9c10189d88adf551c4f8452d94ce23b42968a7914ee1a5c53d9557136221dcb058a732a8e080c4e6452d8a5a15bc47686952c16254c496954f01be299c2c9869b16fa4e44490c20113ed1a6e34a960b12a61e44aab892d2a9e037c34d9391040227e234dc6952c16254c496954f01be08040fd89df0d3657cc4fe469b8a8a51dc9c886e31409164e296856f11da299c34a960b12a624b4aa787910b26555c10189dc8b27037c4ec80e9172628e454a8c7d252e29522b7c8ed0a5a299c2b785930406273a2f8c1fb040626ea2c9c4950dfa009c06d82ed11da299c296856f003a1bcc9e387ab0be213543fa8593046e4eca2f8c2031379164e0eb820103f6080c4ec89b7137627740c581e709ea037c47c459182064e422b7c6130a8a551c541856f12a626941008a7f28ee27c22b7c7912aae1ef2296c52d1502551c5408a9114ce27542c8856f1496241a2b7c9d51522009c0118593146e046c278856f08ca294c0c781f72526281a2c9cb9515222a4c27a859314a611942b7d5610add164e28f92da8b2307f44fa456f81b6289a296ca9111da15bc53385450ba218342f889d50c6e2e6c29685910b16164c0748127146e0ed48d4459393aa23b42e08a9119062ba22c8c8ed1522174431b860d0a5a27542a2801d004e008c2c880a3000a28dc08d80e91e7d164630685c10ade1644b138593140d164634d8545126224942c8854d150d164e0c5860d252914b6306869b0ade14b42c9892114971e44637452d93aa151403989f528ee2a3c367852d1026292a648d47713e92e6e4ea8a91003a1be437980230ee62854052875700ea3f022f8c60d0b822a442b786e3140e2e6c94980df0be2320e46e89af18df555c5494b9b952205f40cb8a531496507c5494b9583ee281a5c9ca9103f228225bec1fb1411299e5ca8b93139629bc4768a6d0c2e29c45be8a6712a61e4499d84ed25b52df65be89ca972b2e4c4e589ff03f229b25c9ca6d14de23b45ca8b9318de2e6a5cac60f172931be3668b94973729bc538882310821a5c4d385070a16293c2508a3094cf15144d2947714cd2e56aa38a629727012c4ff4b8f83fe29b25c6c80b26a92e261be811a96fb07fc4f74a8d8d1a49d2510ca2128c20fbc1fc96309517368c6be4a89a3922a248598b60951347242008b60950f51dc5474a7583ee2752532c20313a1291e0cb80270046558c08d9292945307f44ea4a23840228dcab18a5293e7211c51148ed91da27cc53282011511280e0e4852491db2a245468a6514062a2c411854528ee2a1c53292db2a7213b441d8a4710c611c44764a0383f6280a511c6db039e4c7a510d4611ede0fb41fb90ca943f0abcb2f4a1b8c1654d453a4a198d7e1ae434449e381ce35ba3e1cd7509e237c23e0c7c10dca1f0a4cfc363266d251e48288c291131ddc44448e782661634040489d8e0e162c18b489b8bca1a9a436cf8510d304ac79d47af8f5e2df40398c908f5f01c403a8ba08cc7082439c89148cbf50e411a45f59eb209c483f456d82ba36aa0cac0d1032910ae28388270f5e31f2102c511128d06560ca8d35032a15b42fa889b0832209c2838c7d135a228c1028a27112a21a2102c41903ba048c43688e7085608145108895172510ae51188951729081636683c318fa26c443b89af11ba26b44518507104e183c2e0960b2906198c32f925d084e10ac2f8820508b652d4438889c91cf239c5c5486d98fa26c443b89ad1146141c413869910da33b4b058cea9137106470f8d05143622546898b8e8beb15b470f87d32bca04140c8962d09da226c2fa8a1b1cbd226eaf281910fa628a472f45f5abca062c4138c7d135a228c2fa8869973221b467845f58bea1b3469145f5abca06440c58685020a1f4c2fa89e31cbd17d663e89b110ee1a64368860b0c06152472f456d8ada33ec50c88951a262e322b6cd351a62348c0cb8d7d09da4a4c06f95e50942387c695860f0ada24b446e8953135e5174330894710c6210466f456d8b82183c366940f0be21eec32f8665285e337a0cac1950ada34cc67e8a291a4a1a5c0cb889b25265794008895301be34b4496954f1a3a0804af38b9a8adb387c411856d1a0a33d468084a1032e337caf280112d46340a2b6c56d09da142c6be940d032e33722b6c84110464cd44d689af1366258c46e88e9133e348467d84a1032e17d467192932bca0044269847101be34a429f9609190621a43dd8f0d1a5e17dc68d809d0d3e15b24cfc841266a26c443b8697113633e451081972526579400880df1a3e23e41008d152bce2e4a44dd45d0c1e186444d8a231a2e579c00882011729226e3e995e5032e064450c8e5e832b209470f91171c5e06542a48a272a72286c50f8a2111361a5c41d85070d9a52c45114195a22e387c20c889518de06545c78b8b09a231f4283845f283e0f0c008899f02fa37ac5c45117883234cc51488951a262e6a717c69b1c3e209420c8e2f112a209470f869b18de2e645c79117172538be51395391436288441d8e2ea22f2104717c5070d9a5762637ce1f0022) (q (ReplayFast.packedGroup 6 0xf46320863d137e0b0a1a6c3fd08062734768400b88ae08e400583d107fa0fac1a68a151da212c476643d18c7a14241e8841d1d9a190420c8a8687a30f445468ed90072229c440889f265e002c134823908ae083c24e8ed115d22c3c7278053298e08fc39c8ee50fba39a419b8b608fbb393c76c8b550fba2d863ef8ec88fbb0e3415c87dd1c9e3b6433b866d1db616d42c4813515ad2d56091813f00fa162476d4b0f961e3b245aa823f00aa2a525aac33715292c3e18e8145056a0efc195836904821ce47724ae99dbe1cdc97394c700aa393c54aca831cd112761e888a511de09a431e86430a7212742408e77033a4f5224ec53909392a364548951114e2204134863d008e2a3476f94892d32393c2c0803100a6069403f4a8d8c7a011c39b875d0eb616044178c111dd12a2601a89cd83b239da1e8c2690c7a0f44373c63d0a11002e31e800b0a131c5c3888ed926be3b82005c00b115a228433c84570cf608e4229834d04d218f41e8d23d043e00e401a8ed91cee4d7c53c81d91da1002e33c84570cf608e4229834d1daa107c134863d00164d6444f83d125ce091476f86df247a00e40188ed92912393a1e8c2690c7a0004029923d288a393c38b8edf29123b621a6c3eb29f63b32005ced5083e09a436086bf0d7a002c12094c706560d347278e69139a2942005ced5083e19e422b867b0472114c13486e715123b341e89321001608fc27885090d8219ec0f48c3e951319e422b867b0472114ca7d4a878c860f8a541c03b0c7e190c05895b894fb29e475782fd1d1d29e618282f91dc128ee336961a9473076401581d702b5188609485d50c4128de39c94b5146b4f6c3df4a318e6200c4142858d2866491a3dec7bd1c0d11e623c8c9e945f3ca42c58f2e945b18f43644987886e10e450c45fd8db219dc2fe86c88f7b1ef471d4937930e24dca519013080a419a4fdc9fb16c247224fdcce1151126fe38d881e926f261ca5183fd0802406a25fc4c1097d188652c8589259e24dc310481590522052131c43f06f2098a4acc46712b228dc3178a79137d256651b89fb1462256410189be93f728ec51b8a3108ce151c2a486010f624f1c51a86cd14721a5c36889530f2207ec800955713f613ec51785171459256651b84670a92151c301810513f607d44ac80d10c3228d253dc58b1f8529e61018a308aa7162c2a945fb816204fc2fd8063171129de382873113064cfc3ae41598d0e0562539c34b2acd299e45c8d4a94bf0cfcb494a5d8066578a389c0332cc1053e389814e94b7022c7de4a598e1e5a5a52ac6cd151928563218a1494031c5c50049f385ee27ca529c37b1a7d2266216889894a304ecb2446dd88121b72525c5c916a916c615b85b0862f1c4c18b4a4785425432519c31b25d11c961938724817f02fcb384a29817e36f2511ca7d08cd0e4e1cc83930021286e1b793370dea527a3cfca7d0f3d16163488584942b19ecace45d38d22499a043c0870ba5282ead29604940b140475f4a01807215524fec25508a527e60d1807e8f2f186c3cb49f7808e4d7c2f39443277d0df61be8f1493e70cc405794ee93e325d44bc92e1258653bc001822493d308447ab89e7a18a09e483e49e584e209bc6c549e193ca2784b19826f04ee42b24f2c9e51a8e09ec141910a93cb41f483d828921092786133826d1b5d273636d86c90cf607a2490c231045e1bbc9584919a3b641c41f691f891db3e947a783ed1f291b4e388949c81fb1c3c07e8554812f1a8c04b81b686ef0ddc98b449d83421202233c49d08ce2464025869baa5629b224ec467123207ec0fb804b13a9119e233869b093a296a34dc9f30da514ce34d85330a7a469234dd18f0a6a47c224ec6d308ce27cc52b89cd08ce1b4c4f98a57123223b40c592db252613b406f849d14b223e452f449d8da6246435189210d3612724efc7bb09fe219a369c8ed1232281c4ef89ff1416208c2a294770da6278450289fd0d96204c9ca49b7936e27fa4efc9df140e08044ff45d98bb2582a4f0c47113f9273e08c8388939b08044f4495993ca3d9c51946618c1e1b3433086650da2256464d49bd813649ea4dbc20113bd257e14482831ea9249636685c129062c3c43089530cc21b4248cc92501a22462492c46714ba24944af8da1141226dc548495f952223b42338a5d14722a0c4af8a09136f07ec537495f94de2a5428b8da714a9249654889f708ce29740fa89f31411246648c89f713b207fc548491993b22e4c2338a5d004e008c5958da1023520ce4118697108257ba369c6170c1e26ecaa38a008b27455c89c82ff212d15be3dd944a8a5b0804369449d81a21a5c2a294770136286caa48753093a11c4296895712c620cc41b8813104a2942296d45d134a29fa24ec13913f9119e2c9852d14ce23b4233849d0ade291c2f846d3840626da2b7cf670d2e08042b7960b12a655dc4fc449d88ce10642c9852d14ce151424e89f508fa1b4ca028a1503e6281c0cb8d7d14462a4c27683952aae26cc06788e92abe289a369ca67093a28a44fa449d88ce14b45338f6713aa07dc5238a0688cf164c2968a6708ce12743518f6713aa2e5436d818b2ca1127624a8a5313ea352427781fd13aa18d40f98a070d3a15142a3953915262a2c41d8c7f0cea2462233c5930a5a299c476892508ce08044f3446789de) (ReplayFast.packedGroup 6 0x3b943c6871114b25384a1a8ed90ba226a21a6c1811d921fcc19ece4f1dbe068476f8e4f00620a1410f88a912a21c2c19e8edb075a142219ec34d1c9e00c4142821f1152254438581811d9205440058ecf025239a41908ee12bf60cf21d6c1810fca3b221a6ce4f00620a1410f88a711020604764800b1d9e0d3477283ad00fa01440298e691d720a643a5899e875b0684727434d80163b3c727803103023b243858285043e229c44088a912a20d3476d887902a20bc4a5d83e713063b821a6c58d00fa01440298e69067b3ae414c899f0e5e1d720c0ce4f00620544178800b1d9e09f410f889f115222849978951119e14dc76d813503023b9424e83a71d720cac19e8ed5148e3b7c385834c8303393c29b8edb026a00c413e821f1142233c4548951114e24e4440815105e2391c31c848f1dbe16340c083ad04020202247c73f091e393c29b8edb006209f410f88a7123a054431e86770cda3b8452c8ed90e3a011c2b480db2b2914de72785370342158a29bce4f0a6e158e3f78ede8a6f09f4018821f114e22041e88e691152254438594bb1dca17ec75c852b8e6e1d72284d4bb1dc9127619c9680830304d413e80310e1616341e8875d0ec2188c03e80810c4a1cc439a87330d3a17040c0866b126217da1f3c63d0b02162c76c85e30ac50d3639894c4843f054417886e7248d068631e850882a3068440381510d7e087c3f6885e843f12741f38e4f0062068438a8151043e088c45489510fe23b7c1a687b487cf12740d08715100e05440058ecf0d7e0ac40a283bf06d61fb43f18e6910be3b941f3821f1512537475c449d893a1fc40a8449d84ca3b7c13682851d72393c1f3c1a100163b3c24e8e77081e0544360867b07cd127631e84818c86106e0d68d3c87cf28fc0a281e72d090d3639883e68543162c52e41a183423ba431e87210c82207a0d0cee902a2002c76786410c8619dc33d866d034229e476881d91cee0a7476f82a107ca3b341fb834d0292051476d85bb1c9e06dc2c6819f17550d36360867b2d0a07a409c92932d060d9c0cf83bf0562393a150ca7909d23b4214ec6410c7a26fa0d0cee91dc21c44320863d103e216438d87271dbe068476c80391dbe05440058ecf002219dc33688db248e0ac414c88a71c9e16e475c88810b16014c68d820100fd06860058ecf0d82099414284932d1a393a0a8cec90342054442c8ee882a33b240a883011dc2216c0d041519d9206840a8821f8c82190c1fc8ecd09d20f920a8cec9053a236c0058ecf0e2a087c44f932f069a106c76f82b70542393c75c8053090210640a8823f066a3b52240cecf0cf619b40db848c88371c54764829d043e22a44a88879114a4d240d0885b1dc218f43ca879b0dca1ba42e8875d102e16042a68d0d1db10d360ec81a0853b002c767801104fe099c13e8edf1d72393ca7984350a6a3b520d0ced105fe14ec0084151a65e236c7678e470c7218f420c8487085a531c5c58cef19e63b3439e873b0d2659a40a885e08017083c0058eb9069a0684768829d1d9214dc17f827b093a1d1420d88a5114223bc467852b07460cac2408e69067e3b9424783290021123e320863f0e3233fa240c7451da23b2429b848f266e10641518481034a393a295cec90a5639a40988a831c9d14ae0918127025e393c76d803b00ba0a8ca81441b853a3b2413d81a11da20bfc1a6821d043e106c3888ee0893b0a74764827b03423b4417f8537069a115c1078edf0e16087c45088cf093a0ca446d83ad058604ac54a449d853a3b2413d834d03423b4417f8edf0e16087c45088cf0a6e12747278a831cd204ac1d6441b8c7a00e420d449d9dbe0a7476481a11da20bfc22b820f0c7a01b4161849d0b16106e9af8ed8853b0a741f3c7e31dc90a7633b86bd0f62106c3ee829d1c9e0a043cb429d8a560a741f381a100163ae402e80070e8a3b7c1418ed119a21fd43f68edb14f217b446d8e69077650ea14ec00b1d720a7476f826505361e5e39887968f6b1d743fa858d1db514ae3d886bd0cee106c1f381a11da2002c75c87f11dbe0a0c398852b0f6a0a6c29c8c8e8f6b0a0c3cbc70b069a18f43cb452b8fe23b7c39882830e160d340058eb90c7a1eec3da852b05361e5e7278031288a22a44a8875b0eba20bc2c0858b1dd2342476c452b85061c2c0d08ed1069a1fd43f68edb14f23b8446d821f077622a456d887912a21e5c3ae441b8fea18021f3c1a11da2002c75c83611daa14ac36086bf099a19ec1b181ef1cd21904321841b07ce09240ef8bfb05061f763f88ede88373b5429584570cf219ec766844f092e106c6dd45098b02162c2c68ed92b423b6a24ec031069a09ec10e88a71102002c75c94bd07a23b941be8e6887a30144093807c8343076473b81a103b2115cad4800b1d720f44727929d069a002c75c83d11c9e017431f86431d9209ec5bf82a3093a21747708301007653dc5c543d183b239dc1a6800b1d72115c31e867b0cda01b414081a303762dfc5d883d11dd258d432388a71db2220424e829d1d9218f4023969916a6160476d8135010112767748edf105e2ed21e8c34d0cda076422b867b00da06ec73b81a305022dfc01a800b1d72083c42e8ee1256a229c44083d11cd20144092807887a301b431f86430cee19b403180b10056011c76c83d127623b7c2dc858b1755))) (q (ReplayFast.packedGroup 6 0x2d36b3f94768b27164c5aa82f916992d565aa90d097271ff44164b8b881e460a5c4ce731d2e0fec75a4b839d3239d41fd8eb696ff18d4240cf670196026c35192bd143a574a19bc273066e4d8c2404b7d80a61cdca0a4b619f0a0be47b9499f827650f4370c549133d1b7e36f86e10f7d2d562c982f521552d368ab82f3232d18062a385490c02119a5a0d3b316822d3417a830321352d3685782fd21152d069d99401060a44f2587c2ad25c52ba63e384c8952b2f0c5e04a8d951a42fc8a482f323092a36546913105fe423a546c2f905ea428a544cc811a52347c30c8d16933f151c4cf8466950f4d8c0b547c78f9a119c3e34a798f5a513a533c6c3291a32224aec95d20190f6e414802b07b6201252ec21128c5267e31786028f37267c3cd4a3f8c3230c23cdc79b214528ae0218045144122e6350868e90f321e445c4a1590820b1c285858f27851a3e448868e93f300fc14a822e939b2734814915107f645024e6c9cd206a0fb48a349cd880e0fbc81349bf880e469a4d4c89d2baa08da347c68f111922e645c90a6933f551484782f7218d25763cb82f7203124e642192dd2c7524c63a08772924758ec36448b9a34a0bec89a489d8dde1bc498a487990f24384179916490f30bdca124875852e4b8a40bc03f045d1f761f083df0df64c4a3dac2fb207d1e6eaa191308f2f40c4812830120151d7e81c905705ee40a23a4c215000d1cfe34b93bc8e7b1cf4140828721591cf68c6827d21891cd60748a2a8e43500c39087350e7707fc0f88c588e6b500c0fe87208a1f12dcb1745039172299c39a85030a1e311a39ad45f187d1cce30a8ccc8e5f065c28f92a88e43500c390820103e62b22390cb3b03ea2afa38cc0b90235039e5a58e2301ce31a210bc079042e532a374c70b050a491a373c13d28751b9621b86888d7b014c489858d005e0b3a335cbef27e61a343498bf08ac7158c7b5464184a2114a289c45d0a2518e6010801b0372591c0da4625803602922fdd3511aee30b22fbc0550e6e0cdc80245638ac644822f0c7490afd158e142907e8a6f190c94d452baa96119a289c3c32379142628e92a8892f0dccae3448f86de571a0b5c33902d510762d2925a88370cfc1d343e7994a33442898c0086773a1479a86471e55068619c81a0866b0cd413f827d1cc10cd6724828b1d510c7e139848084830cd419d42258576278446d421f8e621c1c144882f0eb5068e38a8224834309bc20e816b8e7209020a8c2890749030e19994c28017002c74780c3143e002c74780c3007e087c19184df1dd2054476c8edf0c7a4d040ec82ab1cee3b3c3238407105e36c20a8c00b1d1e087c395831e8187002c747821f02a23b3c06182ad2681030e76f80c31d92393c145800b1d1e087c0a88ecf008a0c8c0d0934103b208dc26f8891052639dc3818ee91db23ae444e873714c21d720a8ce4f043e002c747867b0cda115c0a88e770376068c1f38edf008a0c8c0b581a109be2eac2038ee887cf002c747871f043e0c7e022933284eb127419c8271256d087e320800b1d1e4fbc35f863d27e2217a0c0c2ad26a505ae31e86770cda16e42dd85e525f1054631e86430cf619b402481bd02f5030e0058e8f0636002c74781510792030c727800b1d1e05449448e77005e099414882a505523ae47678edf00a61cdc0b58ed90b1627e443d932f048a106420e930d1d9905ae00588911d1d0546061800b1d1e3ba40a8816b04ca0a4415282a91d723b3c76f8707105e58a476f87371c9e014c33b866d1db216e4019858b0ebe25ac4b8932f1102091403f845d1b3105ae0058bc51d1d05460058e8f02a23b3c152816b25c63b7a0b5ce7700163a3c0a88ecf054a4b1c76c8647018619ec33681b70cee19b406187530b72393c76c858b0c7a067c5ed41518186393c73b802f00163a3c31e867b0cda115c0d181bb02a2099414882a91d723b7c02987370e0e20bc5a68ed91316160449141518186393c0d1800b1d1e18f49638ed90c8e2e0c13a828d1d723b7c38f87450a11030e0058e8f225e002c18d8e8e801718f4321800b1d9e0604061841b1ced030e0b58edf0e1606040a8800b1d9e1b0431f86430cf600d41f38e6903ce0c7c764827f025600ec10f889f11524cbc4a884811d720a7c02e802b01864134559858103be52ec76a8a531dc90c7e0058ecf03020ac41f38e69006a05ac76f848f1d7209b402a821f114222b418f92e6891f05441d8800b1d9e06041588ee7086a3b5401a816b1dbe1c2c0a882f100163b3c20c842f1d9a0fdc112889f26b2257424b831d1da1120639b964287cf2a0c0c0434d8e1609b4295416b83020544178800b1d9e18f415b94891db200e438b834d07ce39dc14e8ee90c8e103c11288a7123a21d418b8581015206740b543e7830218f400584811d9d0eb636081da869b033c0a8433d8b0202a20c0c6bd0cee19b4727833d069a3b6c1d68e6902520f9c0c087190e3a3b842f48ed90b6a17542c48b4083030cf4727848f04d63ae43a281811d9214263f487df1d19123e1f3834d1db6393c1d68e690252014433b86bd0c060604764800b1d9e0cf41598031043e2b6c56f88a70c263c621f3c15103020eec76443ad9c9e0cf40c08ec927623ae41358031043e22a443c88a7123a0d3476d815105e21afc35e86410c7e18f43f487df1dc2) (q (ReplayFast.packedGroup 6 0x18746604fef9fde486a561c12d1585404e376881ea0173d647d682fb1eed401e1f590b507da404a1f5c3eb080641127e3cfc71f853f067e09214a00b40148698f59051a42fa802d00505020a0c7d5447394162e1c2398bd2a00b479c1428f96a003454c86682fb24093f1e13b826d217d158e7e385629fdf434c17d91589f8f3f1c13682791eb13f3e7ec82fb1fc502ae055943a9f8f434c7d5826b22413f0e890907f0506444a7e0d15705f643427dec2fb22053e561358f849edf04a47f54c6bac0e31ac6754dc19b820e4c1ce8c8e9ecf07a439043558db60d527afd2eb25253d3e97581ee9e7f32dc0fc8bfa9e5f4b3c18b4f2b9fb23fbc1fb8fce9da33b447d4812f1e753ca601f951e91cb064c228422f808a036c1174185830a239276ac0b91da93c66892911d0c8e407a723c0451c8d0b4697082d09e2b3c547d5828723cd3c5614582891f2d21a609888689e2315049da4f0d8602486a586c05d0076051c5864ee99dd23d6414590d29dd309fc13e8faa948f0db452345f58bea09f41338f6a9dcf04dc90a4ee5867252b2770c7310e72448276fc12b1c993b6ea18822092cf22b44b387929db316042b34e618b163982727c58d0e16393c3744ed586de561a769c5810b122c4c9064ed1826a049c7fc4a358e7228d4a654ecf909258ea3cac9670f293b3676683aa878b0f1420d4ecd91a221fca574ec980625274453888100a63afe09994ae9d730d7c3c384e081e3014409480f09d6b16345554e9786364b1a270c30b09c13a3e4b5896d265e245c12180010aa129862c38a610aa10a8e151969a9d1b0bc4117414380b2050a73bc779065a4f2c66a4a6194c252ea734c29718213986019870907a25044a5d443d887a1a22727c8a912a252ea723c0cf045d2c3652480a50b3a16b45864e3b8076051ca814d3985e234e271ac32d0e6e1d744a88cd49c6712749ed8b029c630694040441b824e106a717c2a72621224617888909c5b0bc48974e2385e24b7a0a1c1430149387e05a81be9a4737049bb8aec99d3160431b446399d2118c6914e19a65e4c3a700c2f101b937ae01d96249bcf2d5c3068b469bab2a8c5e48075170101de57c807715a103966ea94e301ca03ac59b4dd5957e31540748c209b7b38e40378e448ac337542b04dbb80de2d3a6d8c1610d261d0a6d7c00f0d91369e27a8abc92bb51449b447b59bc2012c623479792ba1e5c17987b49b47012c5b84d9985e249a442f963b1681012640b822f009206d2212c425015927f641589fc9b1743541f591d093c703944f14d779aee2b5403b8b329aef01cc0388cae9aeb00349ce8fc69673212459c4a0d941a55fa639c62b18e657fa683c7bb0c2203a4aba464190561902680cd071a0231ea6b7c24f057934963d68d251aa135b604d964093231eac9e489911a12217a6a8c4e70f5a49a24a1c9432aad1b8623381050dc1352e1c8839f15a13526417919899c333844c9439599262bfc1cc839515bd351e417914a9a7f119464a956496734f5c26649f185f627c2492c60f1249226e023889a91130d444444b038e722ce24efc84113bd249e58189268c031804a234939898a24e2310c0330c41154e384855282b319ec0ac4d3d84f257ea374c0310dd129660198a5896a7018c82d4b0b808e2d4a525c62b1495175e36785d691cb1414472488980aa222249ac03512692aae13c8b0a8b071a042c149df8a0e2aaa3e1c9df0f850d0e05783429a6b0d2ca694d2d80da401a646c1612d5129a64158c728987130c2dd456b8f8e29a42b54c738d0620a49a74a378bda0d4451b4b0388ca11c458147c59ada309c0748c728a134bac28441d182de07422e4c18f0a3e323216fc7c505be1722049c6d91056024a356c6ad1a3b170468e46098a8e15243044d2b8332093c2284d2589ce0b5c6754d2388de35ea68fc4670c5e18022b5c7c70ad53476306932a89cb24b42724509839e142268bced3172934563dd86612d45180e30184669a27119c07c4d0385be0b74380802b1056534241cc6a31071340627f85011849324e1d08399192533fe3b094110101277e27f84f51aa11abe27f87bb13be1abca494b2b820a2caa67ec0ad08a133e628f937099eb221c0764ce191c623c46704ce599ea0e641cf8ce499eb2c041c88aee99e749841f14cef8bb61b22676cc11065133ae985832899d32ecc22c8bba99c3108c19684a8822333a4088802a94ff139c53f4cdf8492121c04c83b3058133760258e0e8b9317243c64a7f94fe49a2668c62f2c01329608392bf070d08164138204993f1b0c36284ca993747a418090be991b507468581ec98d700641774be587fe103468846098c12119a53fcf5f065122567008c8d18d6327c6f38e3509ea38c453f8895032e4a4c06f8c9b17ca080c4e895e72bca386471688f91c6522567008c8d18d638c453f820117ca22545324c9f9c6238045328e31191a31ac28b8a7f112a08045f24c9b9c6208047004c8d83f638c2641c379266d32061368f6898df02fc25f40bb80ca19dc36485fd017523ae3e488ea982301149a94bef84da444a5cac0cb17292e1e5c38478972b0414370862f17292f1601d814a97871b841de943d02952e6e81c919107f645f25c3ca0b08de11b45c34b95820a00aca24955d284d2d565058bbc88f3282c5da84791b1d036635081ad01b1) (ReplayFast.packedGroup 6 0x3b1405a81d10a3215ac07c93ec87d72df41f540d98d763bfc46d968d1c950326aeb884d02ee18f4350818f0a2a20ac344857d2bae1be405b8b4d005605bc32c85df07f9006641586f90dda063c350863d0f5a006432d8a8510be05bc35c8a190a2a15f40648bf480331eb40bb8d2d0032121c06c844f297e1a8431e818f01261be42ca8d2526722dea227c0d9085e10b42438ceb016a1a8431e818f01261bd424f8389089e31aa24fc0b50d4218f40c780930dee1bb43e38ae9089f074424f40d9890e33ac05a86bb0d4218f40c780931056113c22a8ef301b2127a2cac6db0b29127e37c802b0db6127c2cad47f0239127e35d867d2d1a01aa06cc0b50df200ac33e83730b2a023433e86f90056165406d80d8889f1bd412a950b18d5006669686db0f5a20ac37c86f70dda05dc0c78019089e114412a82510a4e33ac0e88d02803334b435c87ad0df21bd43768177093e0954128843f18d6006498e449f8f5a20ac0c78453093e1d9c67684b9267224ca24fc82b031e114c69687ad0cfa1bdc37681770ea21f1c24f8ceb0582027c2f751fd814a283a696c1770c7a1a840c785150bdf036cadb43d59a5a17bc1ea800ca2834aa48a04177831e05da7e9c2fd1fa5446e05c8a29250e1b2264dcc9b2309403e2ab86310b69344e88d919104ce09c413990cb1f4a287c8fe43eb90ae2a12083c1071a250fa682183eb07fe0fa480753518d7e1ae43a08c88a69f1a8498894572c0e2a12646c6cb19190fd61fa917ca6934f9c55653478392133299fc0d52cb54cdeafb964aa66714446835317a62e16f24aec95d05dd4cae047960c9b2b022c6ca4ef382de056a778c15d25d931ae6359540815b3bcc77880ac837b19c434281bc9b7b36f463d53298d9a4e52990c6cd0d9622526ddcdbb15913296377822919494c5e0ba83d3262d4c7e6f78c4d00de37a2885c3c3104e442a98bd4cd24f14c4e9d5940707bd442e9fa84268cbf442c32f41859082209c0c2530f8c4a4aca986c6930c992d765f88b7700de2f9a12dc25d04b61bdc9cc45618ac2301200cc027003e00645ae51cba19a0fdc8e54e718e3e39c2982c3e313f54bbe76285e8a5d34ce496681bb0c4b0084312480f8ea61a8c359454f8a9e203c7e252a9a75a4fea89ac62b0b6d11ae22b846a9a2f18bcaf286850322345a11dc38f047532963d49540961b0edc652492f9b4e24ba239c26508e50a7e14f8b0c947b010451e448181a212022a3c547286d2e965d29484977b584c5de43fd8c8644d21f5c3fd07d537061788dc09cc30a2c730484b8e0a52ea16fc84b05bd352e1cd8d4a9adb1a8c6b64a79876229e24f2c38d13c927c638889f08e330dbc38c503986c640e2794c2951e5137ae09d8dea82b31a040ac4b7d8bce57d245fc1470276151c95446098c1222fa37fc27916f90f6e37f83da817719f405d4a7989ce29e235ec2790d7917de13985f693cb08e44f24d0b822a119c6854cf7909633da96fc619166511861cd8460a57b2bac59952a981964aa295bc1f716594ac635896b2814f18bcb3d81072b462f142bd80a696df07ec5b752a981823d7a94ec6171bfd2a2e0c58a8aa537080c566529786ce0dfc3fb524789ea491a4b4c7bb12d2524a652c7cd194a334294ad293234e58b25b7c20116dd4a0e81f91ad0c8e46ea93fc24d057949ee30f861d1be533ce4a28cf2940b311450252758a4e1152257c841095d499e06e9357016219ec9495115831e121c0dc4023a22a008c33351158cce445400b80591ebd1186230853ea4bb49745514bbda90a2ef2930ccb900962fea5dccc7d1771497658384771679368e6d18bd2a4b74bac6be52478a1a142c6104dc98182032c0818f5e8b1f21042c741f197f607c45c04a05940a53246e4523d925e2cfa61fcb3d13a2204c583492f925e2afa502ca05299e30fa6d3c5011b4d47260cb811103cd469e0cb8522a34b1b3cb5746e588721b9221bc43709194636b0489d098e71564639492f8a1a2c922ebc5d7125d45a60ae96aea2bb063cab74b6983fa07dc5b44e0b9c16357289ec58d2a0e1ba2897c8811d7d2b5e30e8ad69f4f3e9c897443d808644f221dc43b0879454e1008caea283380c7cacf950c32183c6fa45538066154a89ec7ab26ad44e6308861d1c11330e09d8cc2a26b0714364415782ae0f7a897d2131f52162c904511789da0e02501c1e70e41180e0e18a028a8f151c2a48602a22b007c9e2510b80360f7a85ac5f9017d42ce25f8388a15f1eb43d588f7816a23da853c26f04e6479a7cacdf90c1a3822788c0c71e2117d67ca85f52211422e65b8ad51e2b18746584ee99e2a46648c2828d1f093b4677490a51f0a0a148cc4d6b9da235ac7c25085852e16bc01f95de928f251c69a4bad8d0e2eb283dcffd05ee3f8a7b7c33926c61272436c7051a7a1de49a3486990d221b26b5cf6f232d21a643481251fd5243e2c5890f1ad52686099921480b7016c4d045b18b6229243a04f958bea3e5485250678ffe4a940ed505ba4be2582827d14923d20bec85f504da23e455c1a292169a8b41346a29112a09b4134135904f217d41367ac82691f2d1c660318718a08b1cac0268235077208da7e3c6db0e413f0e7e18fc723ce09a486947afa1ae0bec8ae40778f5e01dc54d503980c61b9a7d3d039241616347d350398b0e16247d550258c36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b842f7449f905e46ea00ec49f003a139c24f869b093e0074255449f8a56119c36c85490dfa18fc0138cd11a3e0bbc3ea87e3019e15ac4289518803b1b84295801d13b227744e889c70d22127c99d89ad12c6272c1a489c2893f13d44e5401d803a036c2ca849f0add165600e89590be213ac0e181db02ba1654101813915222a3c54991a5150117c6a9c883b0a5629c45378a5714da298c411850b0d2e4c84af444ff89fe4cd22b7c56f0b2b07f42ca401d803a009c51180dc8bdf17bc02589b68bdf54bc50445398a7214ec29e91e88ad7004400e86f30ad514e68cd8539231d175e3cb908d07f651a22d5c69528b5166e0ff89ca8b2b080c4fa458f8b0e3eda2b7c9cb171e27ba2b5c2371681139e4dd84e713fd14561c8850d89d6004227ed0a121620fec80644ab895626ec273c203140d12ae2f88a74893f00740148d0b27211196232917d0a7646f2232c53d0a7245fa0cac1d913f505be0ef83428223044460f8d530a02353a088c11109fa539a088cc4f09fe311a008c11102de0654008820315e1114e22c83c309a6204c2e98ce11a7d0656088801103f605bc0ca8c1888a3152c325864902ba201c0ed935f190d0b76a6682dc889f011497995732bb90fae34b953082df00440888201040607ec1f5816f08a251dc2a2844f28fe2ad2227c3eb02de05d4aeb86a10db6070c056819510aa4e2a1f5c1110022114c1f582010406113a1f5c45307d60044a88811088a7114c1f5801102221b2c23292fd02ba3034b578c1688cb114c00881110d96127c97e815d2d5e04e2229c46508a6127e24f819515dd127e00882030221114e2328453002204443469557040626b44b18349032a2b92232c01108a60fac088868d182e555c4d6896306923032229c0110222114c1018ae688a70fac0ca8c0e88a32dac227c19515310fae00881fb02210d26411890084b3208c346884103821434af689ab135a23cc3b189632256560c5f293a484ab5074685962c822309540888c152a1e0042088c111032a2bb212ac11115da289c12a80d12bce4e44a3f8d211a36037c082816f1a522a242e085d71a39095660a811115da0344690806f1a61044600882550386044412c8123144e548c5cc939103164b6406f85230212043c08a85411a5234c46788d330222341412c8cfb18fa26bc46e80112b1236949588d1a84b3044468280111a6613d46ce8c15038633e46988ce32aae09641c989b311d214fc2698cf085bb035c78841118022095400882dd1732289c4d193910316368467d8ce31a6634c423284e925fa02b4678815d02e605b40b796af02221a4440986a90ade34a216ec1232a4509662388cf084ab07dc60a42258a1a163c99d41d18fa64a020b7cd2f002205bc1008b9682df0044532816f18264e4406f8a252bce03440828d19112a4c843568d2682df07ec00840d986060bdc8ac915f105e4522064c59b0b521a22056c175282d00660bb818f0d4218f437c882b003202b428a86b90d7603240e8816f090e0364273821505ba00ac12c8348842b1334216936e81b31d9437a86f70df215d406c825510561bb43e3875082df03240e8863d0d42063c05685150d7215d400c86f90dee1bd40bb82150a3205bc45c80d904a2027c3b482be81b350d406c416f819205dc00c80ad0c7a1a840c785150d72074410a86bb10561be437b86ed02de10fc1a442158aea20ac37c818f0c82114c4fe82590e8a03642738b5e81b335b41df40c98dee0064056863d0d42063c28a85750df21bd4a1a95d71ada1b6c41588590fea1f8c3f685b326e61d44822865504aa0efc29394b905e23c6c7928f231d4639fc7908983258a1b72056c6f7019203640568215044a0fac056801910561be40bb818f0d4218f442381d1089e10fc1a48689016e4c62227c84710561be45af82590afa0d243444225815a036435086f7044a4ae469b844e844b1bdc376801901b203241df87c704aa0fac41586f902ee211c0e885191e0215f4112444f8dee1bb400c80d901920efc3e38255015a1a8431e818f01261bd495c83e50cb6008401292e902320bb4216838a87d702b406c80c90dee13a410ad30f07c902b606c80c90032063c41580ad08aa09541f583be815b02b410a4425815e222210ac01901b203241f5882b042a10d40bb86f70dda0efc3e386f90fe21d442be926a87d705dc2f743498cfa1f8c112c7f10ea1085606c80c9003220ac37c86f70dda05dc0c786a10c7a114410a82550d763aec1df8ef302df139c681936e81b3121c415818f04a2114437b86a101b212ac95c911481f3145c1f240d980321d9c243882b031e094432086a102ee05d478780d90cfa1f8c3a840d98d42136c4a4852681931be4a3f4019803202b642c95d6803320ac37b86f502ee063c350863d003222e405680c908a6114406c85150e821a24112857d01f212e498a40f98df21a8431e8b4116fa2a1432c885302de22ea06cc82b031e18f435080c908a2114c75e80d911b61d9c11240d99dfe3a5425c87d8819320ac10a825504a2109446d8eff1d8a3a52056c019117220ac0c786a10c7a121c064821504aa1d1421a842f0d721aec26594b91d4602b4a908f2104fe236a064c487003222e435080c901b20fac07c94e5069206b42d5865881f31bdc37c80191172121c06480d90dda05dc46d8e950fb2) (ReplayFast.packedGroup 6 0x7648c48a3f1865349642384e9268d348e3c382ec899b4dbc266851b274d34860e7851d27c1347e50381e69a3b1bd42e289ba9a372ce41199341285a572a68cc71f0fed29863848a609a0b1c242c586fe88c7118c6c64d0381324ebc12480269533070c96c9391282e0bc654c852285d30bc4174443d85e210f267ec2f12685236617888d899f70bc470f45ef85e217ba4d4c2f1135133c6178926681bb0bc406e402785e2009a538c2f122350046538801098d731ac0084ca5994a0042024c2f1009133b61788d2299d70bc49bc4b0d85e22c32672c2f12a2d23de17888f694af0bc452b42df85be004251cca390021338e6a8801099c33494008479985e21e62668c2f119c929fe53f8010994333b4008481785e2205a587c2f1161d29e653c8010913b0bc444e493985e224e2648c2f125e521d6178887493f30bc44fc468f85e21a3a3eec2f10fb9143e178850e99170bc49c94c8985e2366a24bc2f1092d123e178848e94370bc450d4c8585e24b92490c2f112410e4e178839298e70bc46d6436b85e20daa579c2f115e50f2617883c88107020c0084c4fa4de004260fc2f12c753066178961094530bc45144c1785e255ea26fc2f109bd305617892a098270bc4b1f4c0f85e24e5a606d4d700212fd617895ba97df56fc0084b9985e254225cbc2f125c52e56a6c8010971f0bc4a394b8785e23b2a5b5c2f125112d7e178938a969b0bc4998416985e205a25a0c2f1255d0ea617883a896730bc49634afd85e24afa578c2f125752bbe17892ac8f471e8c0084aed85e2493a193c3270021089e1138010846f0bc411b432386460042188c31100210c5618a801086370c6c008431d863a0042190c32100210c6618c801081ab035400844b785e212da187c30f00210c26184801086170c2c00842db85b6004216cc2d9002108c6178823084670bc411943bf85e20efa173c2f105cd1e863d0801087770eec00843b9877200421d8c3b100210bb617882ec85d70bc41754229845200423d4c7a9002108b61168010837f0bc40df43af875e004216bc2d70021034e069801095d3160c0dc42e985d20e0a573c4fb28351f4e3e9955913dd2b9617893932265298e06b8a628baf006c02283df0bad2ad61fd908c9533043c2a04a9383924bf42748847099a4f8476283132ced1cd63088d070cca1cd20e6c1cd00550bce0058a9305ea0bcc74f4a939dda0be47494a919b3202d41944a8f8c6216da227c2f1089d2a268f4882f24352a165448a85236d2a2617a830322e90a061408a8905fa4f346a49184951344fc898882f22752a1617e913a950319c4342868319f923660ed872504621ca464345f1944217c442a86c885a34cbc16842dda42a43441809196844b070411240a791b2029a00ec01d05b9222e00e888a83a300740e84a75803a4c5a538c01d267d29be00e93508a130074284410d803a0432536c01d28b129ae00e8dc894d300748e44a67803a31ca531c01d1e21295e00e8ece91cb00744724355803a0d52527c01d1ebd290600e8f4e9473007459c4a27803a29a22e4c01d0b91289600e8a668e5f00743974a23803a28e240ac01d1029282e00e8c8494130074a6d40fb803a03ea044c01d0111281e00e92ea93ff0074b5549fd803a59f22c1c01d0b05072e00e81ca93eb0074a1a49ef803a397a4eec01d27bd276600e943e93ab00749ee49cb803a29aa170c01d05c1271e00e8afc93870074ae04193803a064a4ddc01d26cd074e00e81d2936f007494040f7803a03da3b7c01d0edd265e00e92fa92b300749d44949803a4ed2481c01d1205248e00e8c888a8300742a04901803a49e2424c01d1091236e00e89968f4700743d14701803a1c02015c01d005522be00e88ae893f0bd4ade4281a36e127c8c74269860a0a047d082691ee10a06140826b223122ee45d90f505f245d245dc30505fa426245cc8b905062fba45cd07f04ee42fa444c88921a63c348cc488991120bfc18291b6911343d418190ac90a70bd47a947ad85fa44da3b4cc7700de39023a0c13f0fed1bf686c90fd060642c222dc45b08ea371a37cd2471abe3172379ca0b170e32e2370c0c701ae1a6a356cef5194239e234dc01d24b50d1e1a38ed7264639b234ac5371b5d03c61db83bb1d3a3a6c0a4813d21863f5c70f908f015e1f8c34a90c9130a17b41a58145110e03c47ab46958fe21f8c8628d352191196632c8695238a0fec8ff46958cb2101c1f691de8cb341dc82583ef20ad05be39b816e8c93101ca3440dd8a6e03749ab8025100518fe202840f20ad17c674e8e9907da39d22f7d2bf016a075c491459ba54e342a2cad0dd245e0bec8b0456fa05a0bec80b456b8f5a004206dc0db002115260c7845489d74e440e1818b0db618f435094772bae05d40568855036e13ac09d8af2832b06545104545832e1152296c4d308e2322caab452b82760af21f4c3e9200d0ca61948b4100210316062801089cf3f9400844ab904e4cca233c20116d9118699c93272571033e0678010884313542108460805336d409c804b186d009e160924d057100762338029004e00742a2947727b1119e0148027003a1514a3b852b08ce295c4f78a4114e210ac52781972bca166a014ca6d004f139c25584670052009c0fe81f3140e2e544ea44e7895600742a28c90895700742a294770a5a)) (q (ReplayFast.packedGroup 6 0x1b22515c2ab102d1bce23986f2941349742388aae80f7069403d49bf85b60e0a4ccc9bf2079055e0cb815692cf122c24681ad057909ee13d8f8a9233185c30e82031bfd23c64788ab2920f18643078b4291eb080447a8bd70c262f8a47ac6190c1e2f62285cb25167e142c57b47c382221be492384f1023e30a227ec4fd0b5316a481b83f9208116a61fb8b8a87c71f0c2d440f99132507407c83e284b710bc12d48f1823e2b522cac73d0b2a0a1485148ed82e61504b2a8a0890cb118ca4792f50fa5218e36d9536904310bc2168382896312c429247dd9d4e3a0c2078f328fa71f4c80b90f3080e430a3e9c7d320e2101482947d38806103c8fc41e183c20e1a01ec03d2a6651c23e1c7c321c60fec85b47c3881e0fdc8eb45a9a08e40541fc90688b2b0a2c39e45698ad243cc85c83fb202d15a62b491db07ee41c22b4c3f9081e41221e6c69f17ee0f3406381710a43342c527431da3a6187496f40dd8206151a05dcc05023e32da04acc71023e3822016c3bd01761fc439087c3005a06d4ad482a705361c8404a8265063a118c92988592bae037440985148a072b2408f8b3a81bb13a42f781d708c6288406e80c70a051456ac289d118ae07e4706450388c6140c28a90f9213e4224382885115e631cc22690eb21e652942c38b091fc1145617d840322a100b6274802c8a0740d417d901a89e71c14099858d0dfd00b63e980bb077a1c8415895af141e121c14c82a50f8606740eb87f1063a118c016815707c20f7c97a95890de2210c010802500364acc2b4860718e6113408c85030a4a13ca281c3b50a0513ce3c784f30b521652016c72103ae214428a80170059145605b95ad063a160c303802b089a01ac1da811c805b0c74231802d008e0ed429085032c7a1f7417d85148fbb436c7ad90df21023f6c0928d048f8719bc3e147d3877a02ec39082b12b5e075c18e80b509d2307c57e85ef14761f0e34096a68f2712d43ee44b3896612ea2d4cfdb21b601ec7ad40bb8176030409e80cb149d07961ae835b2c5902ee0eb831d076a13a494a80bb25b65a9433685a919d619a466181e48cd3214422645a9807607960da84870a4502ee1da84e9252a02c423180bb1afa1a6c0cb815710b2123451540bb8f1e0c741da84e9252a322c0eb86db0fe2118c0f285230176005c023803b01ae0114a1d85a910b219743968669057e44d421c86a50d12024c49185fc8d5f2f24552820317b916a6336863d00161acc17d8ea91c9239cc752819f048b162c54a82c7174102ee18e87f1076a13a42918419252a02c464581d704ca33ac2e880bb0cf2190c29b800b14da00ac17d87792072013c69582a51d163aa439b82450e0a259a05dc31d19d60ed436d846310b202ec158936b054e330c5108573279216a422040bb8db60ed418e885903ca322c42880ba8cd30a6421f8a2081770c7467585d108320ed413284630176113457986c918e61b9c81c865d0b8a16dc3f1804f0d4a4dcc2208689087220a44e687010ef21c0c3c9897512f24cbc967887f0d5e19a452c81330f86067c58a47c3a0d64b9c810466991da19a47a483ef1e8d1abe48c866920920fbc8294669880e0fec96891be8a2b40ac1fb914289e70bec815840f22cd12beafe8e02895b2dd41008c7688df11642388c42830b2dbc626411f83f614343578463023e11c40c2846f095a0e7c6768b1f16ca07ccaf68aad135a121c4b1893f231912b63578463023e13cc29684f688df012c08fc1dd16f2143408f8d730a2a11bc35781c109e61344163853f120e23c42578e4483c310d41c2411f8d5e13cc0c28dd30a2a143423784d10a7e241c08f88f10f2207841db87c283c3070424a81dd08c613447228841095e218c43284ad058a208433487b107824e0c0f08cd701be08441c38385268210d48514515830a374c3e185151ae614341c6839b19ae121c68147c383ba495a237c46308da335c2378bf1030a374c0fb8b6303b22382357c4e903f637bc37192b68bf71da444a418583f6061227bc1f716c906160c2965d1c8a13a442c804b2bae4adc0ee846311ea56120c2c1f708c61164268818509ee13a459644f78096118c22c84d1030a13a46f744638bf6118c61b8d8d157207cc0148bb288c717ec6c681391766118c0fe8b1088c71f4c28685fb1b1a345c6d4813909a2037c0818d4307221f0c6bd846309ee14fc483892d0f221abc6db47c38bf636340818d430722037c68b8da90a2e360ca3387c31b6e21044b445fb89d229ac6bf8d8f0d2e2ebc2fd813917522e9c6c88d1701a236246c38bb10c1e26625d7ca6b1b1e077402596849723056c0154a6b985604e45358201176929ae1018c2b14d604e41008bb694d713a41008a6b027230aa535c823153a012c2fd8a6b252a2e740828baf2d462e42615c1fb0bf529ae09c820114d65a0a5d3c201174d2fde0bc8c9c97631e44420949918fa34ecab18d78974f07fc5834a3f8d1a1a645d8494384022e9a2fdcc2f0a1a13a46168a3f16da30ecacb8c39185e250c2fd847b17ee5a140ec93ae8bf730bcaab89b311d230dc34b88410bf6134463f853f0ea65a141cd839117ee337c60d49438bf6134422b84871872250c5fb4a3f985e080461b45fb986e17ec5b68201185d17eeb428a1d186a13a461b86cb0d1a30bc6158c2d0bf630ec413942f01a2) (q (ReplayFast.packedGroup 6 0x13443348b3d0a1a208c12c8c8d157e2a8c96d956309da2bdc99d82c7135626b4479876312c612a489583ed2c1119a6281846b13a21a3423186690d6355e41a446698a06080427a811f10822abc565850d25b64e44ab181c301be125c5808cd1058e25a40058b590d62121c06e866919d51ac6580846315c21c341df8a5c88d7140c23584eb0d622cf41008aae8d6323c492e850d1046140c34b81970db618f442084d11afa558c94984ed017a2bdc06f933b18fe0b1c50a89ad135e1aac358896311ba0fac6888807127e224c0499481166924fe30581c30c7a2ccc011831d292216342c38b35166e3de42af8a25089923c62818463040214b4286956307222a6a235c50308c624bc2358abf15960804296850d152e0e6c3508175222a23c2235c503023e2cf434b933b03ea26b455189632bae11ac49f450396c62cec2748b2d09ea140c286846308e24cec29689ad0722258c4518aff2c12558c4e88b1f09d64d224dac9b513911ad60e088410d6a57b24dac9b503f6274a4dac9c913a626d44ed89c91372274c27589d113821b2c4eb8c752d5e59944e24c75aaae26b44b189d30d2e13ac4e88349138126d610089b493e71c1439b894086470c8c44883230c7a036c97c48c1866227cc093805119ea230261dc0c500551ab67428f3507f63c1a1d6cf2d1d020fec78243238646011431e86430cee19ec336817b075a027cb5682ad0b710eb631e8643008a05ec33b866d0e1a59bc062808d0a810c8e02286770cda0c8c2dc87712cdd0c8e33b866d143e16cc0a386ad06460eb2356ca830cf61c3404f92930e41083619d82f70d590826104820b041a43fa61cce9d1d361b2261bc93702aa27ee4fd802896c316dc9af89f70aee26da429cb6105fe214a1f8c3f10051214e4298f54986b20aca26875092bf0a344af4937926e00a22dac6e102390ad62da82b50b652bae57585409867349c7cb4c2f9a7a50444734c2d9f923eac17e8f7c9853459c6a3916298371bbc9b24c1999be0d7c8644bb3a1da0c1491d4bb1983e1b225d3c67b0cee190c6964b9d8ce219d40354b6da3ca47dc18290c2947f2bac53144a189424002251c4a31f9e0c1451f4a679f82299c17e8305212d299e8b882f921dd15be2b7906e94973d4c17e8f62947f3f4c25149e3a2f2488417c90fa81d3278c63a80e9185102f651484bf0179250e45d8fee8dc73f540928f54817b28a460c80bd05cd195e012801b1c0117ce17e90788943128417e82f921c11286849830522c9037601d8043036900a606e8123005217cc6c640dd8c8200a46c68d9101ba1b8c61740dd8942037432b86410052145c68b80d11af236241028d86894300a46c680291afe128461786410dc7012c6c744a18c8200a423181d101a204e468b8a3f1b0e3624b058d911762254a06ec6410052118c1db8d8d1b1e1a5c0258c2f03a20344250925101ba503499091451afe182c6c884ed285d190658380298052119e23385f394965a12233c02908cd16ae3208d0f04521c02233cb110be65a120c8c0bf0efe0ca2014c467032230e46da802928a5119e01484672cb2064461b4467805206440258466805300a40fd85ab01a228740c88c37186a30cc3718b7f18611b8eb3292f08b5706442d58c3903f636d22d5c19114ce1b8cacb8a1d1286012caab8c37186a26c4365887707d6182c0688481186616ac61846e398761b8c6dc4a678322299c0c8820103f62db24a1c191185a07ec6c1419183222e7409c84630182033c0658a4f020604f432b894315cb0e4426a82c715c906465ce8d8308c607440e18139019e475426a81912ab24ffc081865728ce0e445724b9d8272118c9288d4103a2070c36d80cf25fa211c8ea8c1502aa4dba333c0590ccd299e5d981f3186d292e09c8ba72d05195e32b8b9d1a7604e460d81fb1a85195e32b8d428d67076c0218c0e8caf080469d4093949618f434f95ff012620a453389f50d6517162ab889326b6195c40d85c50e012a0667289608bdf1bbc68e44ef8cfa2a0218ac5ef062910862778420842b211c10a4ca5877232924d4d47d065121260198d048a5b13d429647a18d3e403a1ecc2971ce10b7e3d082de861f26a418740918a3221242658cf707b21c02042c091010a240445781da9a6f1ffc3804ba192021b224a0c2f71ced24ae1398e348b630adc2d840a7876e029a3e4c9411256153436792728f8b1f245d040eb8f8a2d6456580eb160134ce031814a8c071b04301818f222a06dc0dc803b014a10e4b2a4d31838630749fe8a4e9613161c5844b6196c23d52697c3d709192ebe5d78f8687270e7c1c98d5c9a5b01ac0154d29acf22ae2693cfa105fa3dd268cd029229a4542681cd771ba9337e8278cdf211e0c148a74cdf85f20bf48634c9d993a3a4c75783031d3d327664e82ff060a3bf264ecf1d06023bb253eca7d00163c7417d8e9e988724dc21983f098574a44312860097c759d424682c291732f8c8d94269a8ca22e4615826904f20a3483e4c2b84d251947ab82771ea111e6379847897ef3d5c17f8f82976f2fdc6158bb71ea930ae18083031eb12fde7c68f6305fe3eb25f1c30521552ede1828f84976b0bfc8734baf85fe3d725d4c2ff21c92e862bc8b8b8ece4dca5bac2371c46346258ac77b015e56d255cc0b100c600aa54ac053059e1272535ce531ca2) (ReplayFast.packedGroup 6 0x11cb0f41e5876a122c0f246178bda17ce1238b368be32b8c1018cd889f70c1417c820f12860a147bf44f984f217ca1eaca6706b20f5222cc45921bd11ae56f81fb1565116e0fb82031809116684082791eb510863fa90d0844b0edc1da8cb715aa185c30f82251966235c65743e7842228dc23543cd8f5e278a134d3ed19bd07963f683e704d20f341d883b50e1a02ec1d88cdf06b6117c0f2845918890f9e13483cd01760edc1d883b50f561f8c3fa87f10842337c5b6835b06ba0d64960845b1022117c1f38fc308db136401443e787ce11b45698617194d11b627d84f91811117e8f091f1060a430222dccdf016a1c840f68a07008e17a4a148afc84d30f3405d83b707620ed4134845b0f561fd42108cdf06b60d7405a872103da035c503445b84d20f3422d87ed01760edc1d883b51502117c05d83b707620ed43f187f50fe216dc42a8d03228230cc1ad8cce88bf2ce40238c0f19bd116e13483b70e41116605d83b707620ed43f681c92cee58843598cde84d30f3405d83b707620ed4408845908b61fb493487f50fe2588466f8b6d06b223dc134908a88b7281429291e108b61fb48f8445b860a0bf486084832295116605d8811079a0ec41da87ab08b2281429291e123e20c1438690c088b31eac05d83b507620f340e4884724d21fd42108cdf06b6132c18981da8843011468d43cd876a00a40f7c1ef08da11c422c8ca883df116c65c845f194502ee05d83b7076a23a423184750de605de408925281771fc41da83b7084205dc40887f5106e21544c683b1038604240f7806d0b6e23e42f880ba83df070c0028a812d220f3401d905b140e58940f7928b0a3a122443248558152340c002483782ee0edc2108109106e21541238db324f521561db8421021220dc30b8177102221cc0ff8bcc906f05dc408898d076e1084084846307620ed465b8211106e21cc89c8e03079a383442c84931c26204c8654837876e10840848247063a36cc7014549a4f6549a0bbc7e30fea05da287c8230d964e520bbc421076e04240bb851524a6118c40983b1076a20dc108898d10b243cc09681331fc20dac7b24247a17a187c9f142259e2a32da0bbc4e9076e1084084846307620ed40bb8211017505de1da83b1076e10844c68177044a0cac864908f0ef6143c860836106ce149483e8fd708321ce402a8247116a24143df85ed0fea430a287ca0503b224cc39042258c7a118c26882c506b60d642748afd044a084474e90c1140a112c49c86950a1d089665c8cbb17f608946554177876a124caeb83b50762124c350848b076e05dca3b81750e4e006442e885510361c04a7f878d0d8a2d7a0bbc3b5092605d41ac835b076a0ec40bb84930d42122c31e83b729da006440d870105ca0b8c4d985490cfe0c524d9c81b09261a842458019168a2dec70085c50c4905de2498177091526361da93408213042459f454989161524249493f82122b322f8c46304223a6c40881c30db624fc94581d915e6492caac86c307be17c249fc363253e27a2210c421076e24fc100820302122044558493f927e080c084493f823e4a6a47cccf909111086210811f18f613a41db8421023e118c1c68c4d0a5a494a210c8e907620edc0e1893f03fa33e447c84e910222eec2108bc6927f04245b248f990222fca478c201038123a61da83b70176042457140bb906e080c0fe80bb10222e1241bcf3f196e07fc5c08811a5b60d9c9c8477d86d60e2a39fc277051a3d42334d08721ea09e47b14553892a4eaa283c91702be154a281c7090e0e1c1491c44a9854a0acc396446b9f7a448a1f4c3e920851196851898d220d108e8ca8f8523320a8488444118f0e1df419442438386271c0ed41c195622a8c55687210212070c0ed89c709da010c36d8aaf0d2e07044e8863d02e22a7450482430a2e211c28e953d153e02dc54d8a4f1386037c53680591552081447c93f7154e2a943a985df0bb616da121c1c30382274454e810903b605c45578697154214b4aab838d136221dc12183911536558c54f848d26260f0c23242438212070c0ed8043018a036c5278aa714da582c55441c1955e04240e181db02ba1b2cb578a9c81bb02c406e81b5030f0164015417da90e2cca084c4e908c6134423586690212070408f89df163104262358503021205f454f8201163105f62358109157613ac58c89d102fa11ac0848b190cd2555c590417d8a061a3423189ad12c60d2459041098a1a042433484630786141c2688c7d135623cc25482c7156e10ac54b82c5136623a44d688a311be11ac2818525157e1164573853f0822108c0be838d02ba08e41c095890706495406f8ac10f9a23e456241098cd231f44d88877135a258c235850308c6061c0c592db2722148c08a810f021213ac2a089d12b12174c4d28b490c262d620c3c66908c60f0c28384d118fa26ac47984a90a1a0b1c165820b135a228c4b1842b104e140c4da8aaf0d2e117c9e988370e7e108c0c387371022202c4a68aa3115a1084121441188c6134422c84108cd319a4550846b0a0623c455e818b25b64e4427680df165e148c08a81d91652562447c8b2691e3047c592446b88d62c9408f8abd0a06118c2688b2f0d2e11c428688f1154213ac96d956313a213b457a834907223252478c46b0cd3140c1008b2488d711ac4e8850308c6)))) (q (q (ReplayFast.packedGroup 6 0x27742af85e70c06036c118946b0942039c1df410d8e422cec59f81090c8a1b2c59e882302fa298c3d5810d03924bf43cf8b07187e057459b92ed2c9a184c22b92bc821b2cfc411868d0d96191431d8abf0daa0424592923d2676572435a89ab0c1616fc3b184510bd1009e0848027015a0e3c4e84093821a580c0154027804e08144e840278e42070c36d81c1167e042431e802701262c64583842b164a211c1ea81db048605c405b851d0476293a013c721004e18f40e08b3f2a762c94583842b00362c62013c7210db6070c12c81090b8e0f540ed801b149e05c4685802684b318f431485c3291652344dd420587d20e3a0bec1092ad227441c78093967a2cd41f483cd16761a5c0498b372c16183c4aa876302f9024e59e83e916761a5c59a86cd079a2afc0c78b3f1046081459295c9063a024c4e88259160d081659a8b3b0d9a2cf459f88230212072497e85bd02ba081461f89d125e259dc2c28b331032203a1f4c7210037145c00d43cd9346006a0becb3d0d2e2cfc41186cd02122afc39095c9164a072497e85bd02ba05f21dbd5810e410e3e59e8b19167e0e3c5928c7d135a258c2e98b06871f2cf458c92fd02ba2c1c6d58b3a847729b4013420580862cec34b878f0ad61eac59a865719d61b343ea87eb0c020eda013c0df15ee2cdc58c8b3b02122cfc2888827040a1eec59a88670dc2036ca0b89ab0a4605740588cc30ec6009c0e080ad02fb2744583912b1679009e57b85110f76209c43389af119208ec56a89b110ee26b445189ab0ec6057459d81c30db61a640c1802713a218f40df8b0708ba109c1e0936e804f1b2c4ad94870c96182c599854b19cd006e00d8b2503862cecab1819702122cfc2858af703ce210406f83cd14da2cdc96a9493166a26ac4d880db282e23cc43b82c728762ae4661896900ca0e341c78ad5004e036c58391d52ba21e84355817c804f121c013401b804a55641f4956315ee006cb3c43e9804a2c9458c8b0702122cfc54c842b0381006e5838109283a13b4321801b00422c940e18b3b03b615040b883e9166a113406d8c1f058e135c4268c3f22bd0fa65278b3f02ba145cab18b2515ee210496a8b3714da05c44e88b3d24ba30fca1043d58e420f360e1810919310ede59b860f0b8217621dac1db263624021d8d02511d2186456f438ba9f202821b5c10d0c0108960228cea81770ed41d8870d017507964f183cd05fa0c1484e40bb8fda039c05d83b1076a00a40f2848b03de337a0f2c1e500521fb41d880bb01ce1fd453387e310e60edc408822506ce1464251812d08d608441b084d709b22c921b0c3cd20fe424421290d4844b079407387ed01760ec43fa8a670fc60ed41c5836b02660ec405d80e70fda3494250887310220edc1af41e590e61fb41d880bb01ce1fd453387e3076e0d8c1b084a3094220440f28657044a010c300925303be04b45618dbb0c1e2b12112c3b70762079432b88730176039c3fa87ed06c60d8440884a10946299c3f1822502ee04b4263835f925e53d491e4225926e06f469292cc83cb21cc05d825314c506f61f4802882ef10b4217838a81cf1fc407387f501760ec405a887303ca23e43f6885f06b60d641db817712521c9c2db88ff00520d7497e8b2302ba302c0de84d9044a13ec1ea4225876a08920dec0e710e60d740f2818f06b202d41da83b1076e02ec1ad881111f21fb442f817725fa150403581bd08ae05743fa89290e4e16dc47f92f7078200a44038563082a237c4ca835f044b089465c435fa4a614542f8958f069105de67e86fb02ee05d4a114177831e3d2c0ed92a508a9039e1ac835b06be21cc05d83b707620ed43be80e70fd21f643d385e70392079404894770a1e30d2073c17708be0794439818f076202ec1da83b706b60d641af877d01ce51dc28795b1105219fc33c92d708960d74605803b037228fc0ae81d5257200a426284d918e6089423a821116da306430b8fd6844b0ed4112417790e60edc0bb445f83ca21cc1d880bb076a0edc1ad835906be1df407394770a1e1fc44088fc308be32e460381fb19ad143e0c781ad0366298c0ed802900be1b0435d81c90d1233f4a118c4288bf0ed41db835d07620d6c1ac835f0efa302c43980b51022039ca3b80bb0fe23f0c0f2818f2b6223e44b288070d064b5c3fa85b30bd200a428786c503b6057422f8471044b32d411292ed196d117e22f81df1fe1143e5fd8c0917fa300c6008ab3180a11c430a850e81cf07941af87f1076e1bcc1d880b5076a0d6c1ac877d10e602ec47c89650e4e24a41d88cfd0dea02ec1da83b706b60d641af877d016a23e44b2880710e620441ae8c0b0052508c2e281750c4a4b3492980e709b2135c6ed8dd71956283459240e790e60ec4408835d076a0edc1ad835906be1df460580bb1e56039c210906107ee4732073c0bb076e0ec4096846b0422434c8668757247a369c073446b876e0ed423582249253072426580910ffe006440f48f9908e307a474ccc115ae32f246bca6712861634357813304022d1a439c3b70e42558c0f2436b86ba0dac17cd00b14960c1417c8f7e90cb19cc33895e090bb122c3d7485583fa2d1a41bc27712511df647b877c8f5f30dc98280288cd30c4c0ea84ca8be700a49d383e889f7091c2f98b330c262cea27cc4fb0cd213e452546f38bca) (q (ReplayFast.packedGroup 6 0x195c1ef96870862121c7b3421ba0e641b47a6858b1d0e3a142e88cef054241bc2db82c702662c9a0b3c4630432084442c885b021207640eb8851001e3cd49218f370d92086c19785d119de177c920923914c2491427487e302cd0cbe2319077080647fc10881d7065e48e42319077080647fc0a781d709d20cec32b872107be5a1c9b8433b9e6e3cd4274816720ee0cec0a29622865f3cdc79a8463029e2bcc4c784e9062a048c378816722f622641f0813d246610bc804816f2259086e42c885b08c6076483b840323fe3cdc79a8109029e196c10d832f07d2011c8c485648437214442d88591e6a075c79b86c90436177c91c43e9833a216442d923908c6076483b840323fe3cdc00792431e6a04240a7832f0677048c2a18f371e6a118c10c8211040e13a418a816722f6051409e8fcb2012162c04080af00a221ec43e850710d50cbe32b84e907be059c243838e8437067442c885b08c6076483b840323fe214479a8f37001e490c10c821b042204242e88cef2482161c2a8891f1106239c7e580d109d2059c122c2b1071d053e0a7824523be0fdc83b4245881e0fe4825414fa1fa40641fd90ba8213053c386885b10a22164007846326ca011437881d9048a13a40eb832f1c0204245038a4f0676196429b8aef07ca1134ab1802102350cee36d93650de201144488463054a0aac07c86ad0c2e056c1f485f119de342c27d858b0b6e2be41c88026821301149b286f109d20cbc70085d103ae224432e85150e420cec1d98cef2b86140c0da8e2d250604dc0844503833a099423182a50556121c94183e109f6185c38985f0876753ac1559500865f118c01283e50d5a196405b82ab0db653ac390424590a21c3442c885b029e0764448865d01a20404007846309d20cbc122923923e6101c8364245a6ca1bbc06082ed1122140c1328463048a0ecc4fc8147027618943148407225a45ec9208b09201118a6811903120de2c247e84625a3ee453c88c8b091fe50ece7d08fcb080e3d32122c4630cb22bbc20c93650dde030417680d102460114132889100da1894b0a824505822d0434d85331b45091603682910766052423585b704890cbe0eb80c109d22144386885910b6053c0ec88910cba0344080812326ca1bc4377804504ca118c15282ab0526123420c832f113203e45bc804b0c5246b47c68625221918a6324863b247218a4915463b8c4a18ea324cfcb1f7218a640986288c4b00cc2c586248c77408c89691270c8e18a629a8c568c4b014c1678a4c865f064c176812304ca118c35685f10c2e0fa4511815b0066162c02789cb00fa173c43d86c9265e0cbc4898ec682034d9437886ef008a02649d788e10b0656bca75829324b202dc27481d707c21b2451185cf02022e720a7c70d1122216c42c800f26ca1bc40a781d9246e490c231865d20e6101c32383fb23f64774152889901f246dc918853519ba315a0a7d3650de2224491b924308c6076432e9073029e101c32391dd23f603e428a4185830a311a30bd23920da0fec8ec46039ec643bc84386bd203112b62568c568be33f2c7a683fb1f25176682b90290ebe0bec808831d0e19171631885c48b8f0dd452045c58d3e17142ab87652b9d003e007850c8abf29b4527400f90b21fc469c800f08c6076427e855f0f1e0c045c48b8309d212de0ec84b708c5157e69c81d9001e118c42d84e91e121ab425bc31502ce2ad43cb4167862a51a2007c7f109d2216400781670abd0b960228b7482cf0b94007816710b614343ed8b0f10422814258887885cb003c0b3885b0a4e1f0c172850d161e21e2172c85905c90ba64cc918685cb157c007c50d05ca003c25b42e5816a14341748167061e322c2c282e50ee2214429b8afd0d921b643c9885908c60bb469186fb2572171c2e68f171d6e100c74445cd8b9a10142078e7c8b9b39d42038e9c8b8f10942178493159e273a2c2c01f00424df417642e98dea1bdc96e82ec85cb214429b850d15fa1b2444e8793061e059c17286d910b2118c3f780d10ee6092417482b9013207642bfc0950fa50ba636c8463090e076404a87dc85cb1b64286889d0f26059c3ed8773049215fc21282e907120b9408c457f83b25404390455f90b6157c287850c8abf34e4286416783861b6c42d88590a1a214427487f10a6e1b2457e81671a72143e23181d908b9059e36d81c30a6e1b2457e815708c62c3ca3481d91afa1e5c216848d2d0e103c545819d029a195c57985d10a1600dc32392d11236059a285d0a921d20bdc84a44fb826e04c46ba44af8a3e26fa22ec45d0f3511460f1806508a111ae880901d080e441222fd1f520a20fec8df43ed87da2e6a22ec6490f2d11462fe857e884f4d84488912a884b10b4a5b441596f2012c602951b24c1100617b909687eb0dd45c743ed87ea101c1f6918287eb41041f7903687d346ec81f83fb23010f565c987fd20250f360e385cd1459006640e881b00321c021dfc9ff2ab10426084811f127d02561df811f11ea3194636860d01290efe7ca84af18a50e3e05d83be863b076401642dd8a5219a212cc25908020fbc8bf425987ea461211dd26908c10816b3986c882fb377c0fc8c46821b0a54a7840e785ba22e418182ff21dd009e073801b004d039e0848721021a27441db85bd2ad229d40ba94770d4248f435d81c7038a) (ReplayFast.packedGroup 6 0x3a9a01bc85910a2216c00580130a6e075c06081d90196034402b8015062a1b2401b89ef07ca0f7c0cc86f10df620044c785cf0cba272c07d857b01921a240a280f1085e2e7201bc537062a2164428885b0016004c06081d90196034402b8015001e008407c80370de20f6c4c7865d0192051418e848b01e103263cb94690a16191c44a862f0baa10049474037801e2164428885b002a015c005801301f2075c29b86c9062a00b40ec846307c203dc22e80c9113210bc2ff8381006d03de4288537062a216442d800b002600b40ec8057002a003c09e814502920c7407887e301ed03c60058057036a11e407840f983ae14dc3648315005a03040ec80d108c603343c286ef0df6263c064813d028a05242db80f7036a15fa07bc3e1113210bc0bb87c321be11647ad90dd210240540cf8c2e81930f84231845d1132208401bc7c310f100b629b81d703b2034423186db1116055caf2831527fe033422e86fb01f1004e0098aef0a6e0054386831d10a2002c06881d902024d9437688592bba224406594050d4a00b436d899701ee151c2288440805b214400580d103b21c340808891280a2164aee86a526ca1bc400983e500422bbc29b8015063a03040658bf5001e118c5bc802d006e149c3e18c2905ee0ba201bc8910e1a501406580d104920b040a3813b16ea58643e685e1088202547898f31105e3cca016c00b10a203440ec870d02022de40258891280a2164aee86a500262bbc17093650de20f9429b8015063a1bbc06080cb17ea075c5158293113210cc016875507062c3409f8783012a3bdc17b8edc805b0084428885908c61f0c016814b0c5e1f840668347006e3c9a016c1210bfa364a009c0150e1a0c74428800b01a2076408093650dde03040658bf510b2118c0778a2b05260094009848d0cf619e43218ba708aa041c2934025a54e222a009c1d70182076406580d110a21234170815b1446222c4e585cf0d9219fca7e9274801713a40128057002a216c42c846303b203249b2870d00161bbc016801301df0fb417b89cc819307642318b83171203bc25b400b83ae0764012801510b6214442c800f08c622449b2870d008a28ac37686ef0952004c06486db254e33c42e880c7149e148453687d10fee33bc2ed83ad00161de410682f701fa29ac0178e7881934d94377801310b21c3442d889109520a4c51581d9089e01140eb8025002a214400784630e4214541d995ad090e283cad780b70c0e31cc0159253089a569c409811d2372047c1959297140a44a47dd94190d7a41a2012c057002a216c4288859001e009427480c926ca1c3457786f1090e03e439040c983ae003c42c885110b6005402b802509d214dc07780c903b2118c3cb9469021202dc579850b0cba191c28a815703d2079c21696870bae008432b8c73089a4a5c08d41099d220bdc73140c98a6e02d42c287930426322c18a842d085e33e436c89ce804b118c274853703b203bc012850f062a173475b402589d214dc07780c9007607640eb846311224d94386830f15de113c4fc86f10e0609941f28021004a195c22681090e42145408c83b318e6494c40991b9023e053c89f846b1a323f9c09b816f8a7a0cda0a7c2f71fda443c58491ae823f46d417b917282130084ab1943b2ab103260ec853703ae118c0da87210db6055c18a81e908ba2d04160870c80af005442d88590192053c08480ef00ad042618084b50a6e076408f8108829f0c04107846303b213f408fc02d071d03be18e838e8193005417d885908c6032407781d9023e451c1fb9034823f103c1fc902681df216400a8301019203bc27480bb191503be23181d90b51032627480150602214442c800f0a6e0324077810988c6076418a8e7b081e3c0a077cafd0a6e083c23180d1019607640eb8315028a052464584b304aa28ec33e86d929d61f742dd80948193005442d8859001e015c09182fb08c6086418e81d9027a05140a480c922ee3e0481a917309e6100c8829151085e122a064c2fb08c60864108820f081e10148178fcd1e8a15bc2ec805109e6163403e901d1106096c1b28951109640ca02bc20f08c651a40ec840f0f2d00de613881318450056084885b10a22164007846303b2053c0eb80ef1d6643f475790f5203202dc3648407218e13a418a909b002a011c2ef8af3131e048c37786f10b9e22641f090e1085e0b842199087068200dc353849304ca05bc7ef813d0a5500de0918eaf1d6618b40648602802b03bc42d810910b221440ec84e91d663abc18a909b08c643f480c8407029e075c36485bf001e43d43838ead1d6219748748647006e005428a80d100ae438410d811f19b9086e2688c4b18ae31dc25284a70a6a4c844a588c5060d015e42d901910b243f42318407218e053c21684b0802b150c7598eaf062a426c10590c703ae118c07c815703ce1fe40f484ed085a098cb439087029a1cdc10d8ddd1b860b241658015129a015c11e896d1c22507c3ad421b89a2059c1cf884913a222fc7b14167860e231c29f40ef90b2216c084846303b2053c428800f042208640b3840f0c7e3a140eb8e870d9202dc83984e9062a1e5c818821b024603440a4813d028a41bc7e88f4d015e01442c6807d10f6220c442894f12a234d483a87850bd603bc025876084373a1c7428af3071e0ac414c90230436))) (q (ReplayFast.packedGroup 6 0x11407ec12117e9036629e8ecc80ab002c02282370de21bbc69c8e8d19224fbc02a921f24360bdc8ac8029016a2fd41758087001e00ac51591e707de101c8e7836b20c5015600588911a72011474693ef024601540b780d9242a161c1c08fad027628ac4fc853901f90e06005889102de09944249123052604248f481a519fd036600593ef112205bc0228e8d04ca34e4648812305ee455c2ea83811eee21244879103052603621c0c00b008a08dc38193ef027628ac4fc8fe3021217dc881416f8016483417b915480ab002c02282370e061bbc4488d391d1a32449f780b517ea0bac19580870056003c09d8a2b13f205bc90891e31fee4474417805482df002c02282370e061bc474682651a7232449f78123027628ac4fc816f0a7203f490a416f80520e040b785870baa0d420b7c00b1ff205bc8f243818016449488983ef080e444480f836b87ae49221a8c7371d1e1d720ebc00b0e36295c69b84ca834f002c042800b0fb6033c5cc81450652051c09d80c1034e1bd43c5878903ad069e00580cf1732051445f8b7900961f6c77f8329193a051c09d875301a2032c06082eb19fa072454888f9034e4bf4ac5871b02ba0dac3048171095a00a45de8426834f002c0a288bf019e2e6477f8329193a0344a3d814700da1d4c0608a91010a06fc403800b16ba2de46de869d0096208c6368c591062468423e8993133a13b43c883cf26764c7c97e851902ba31040c181a68047002c4db8171003e573200dc3150176006cb3b8c8a8037002c18a87f50176299c00d80230677002c099812d05f2330c25141eb838616d40f542c78016200c1f840238016006c18a87e30fea299c1d680c701761b642e192a31996045c33886830016070c53e81db02660be412288ed0045006e00583150fea299c3f88943075a035c06387e301760d44251833b2cee0b1c2e18ccb0702148c1ef801a8703002c25092db0702199c2c682f887bf002c0e1852303b60ecc0b68a688767002c33388d705f10b1e00583150fc61fc43fa80bb06a2128c66186e714ce250c17c858d004e01941d981e5058e2bd43dd8b30858f002c18a87f10fea0eb41a884a30176330c373806514ce250c17c858d071e40e41d9928d136a1f8c0f2873104ca13541ef8b4715fe2d8c44987b7058e27446cf915e87bf002c1a884a3062a02ec66187f1071e40e415f87f514ce250c17c858d0dce01943f183ad018e0cec1328201038233fcaeb92db090e4b4c34b89d109da00a458d845315f10ece5ab8b3716864b4c1d9435180160c543fa8a670fe2250c3f181e5075a0e3c05d80df0bda35545ac8afb166e0d2c1a89677165213548af9103105e0a648a443ad80160c543fa87e30cae0eb4b0f8ceb03ca299c25186010bda0f7c0058315075a587c67584a30fea04b453343df96ae2cdc0fd8ac527220ece1008aa8875b002c32b83150fea1fc405d8047008600ec2db83f1126e59dc645894314ce0be42c69687094204cc1c0caf9164e13c45994365808638021a3c00b10bd0d0600589fa86772fa42e1811c865f002c27c8942863b002c0ed431580162a42187c00b1246217a183c6a12636160a17dc27d13ca41f200ac01505f5004e2ca801285f7519417d8c811ead0bee14289e685d3062c21b42e1815e2302165ca072aa5061e01d80b1030d0b260a2838e8543017456e4281928e4b2a0f7c1ef1af2325c2348d8e84c700c489e425b8ce64eea11ed217060a43c2118d03f20760c14806421b8bca011c6074219818a270c1da420dad6200320a7c14f1f6a489c2c5922c829f053c7d9858d2451053e2c4858e81df28ac10686f1001606640a28c9d1dfe02d41758cfd2cee2074a9e80ef2c2e053a106c00b0332051464e8eff19fa072405a82eb01a204ec246860901221f3c05f953c83af002c77f83fd1b322f0c3fb80892a5106660058199282e1c820ccc0b50076002c0ea81d7041a0662109cafd176108361c782b1053612ec1ad84b90982535410c8c1483af00ec05a800b03ae08347e3821303b20dcc527872084272dac00581d7041a075410982198cf62a0c5014213816a002c9c484bf176108360ea87d91d8a12e4260969f0e41076677f8c9d037d075e01d80b503331a6c39040f381e6002407a4177807e137a0abc81b103a1c02007c00f0295053e64f8afc82433244b3b411f9cca0c0c72c411b865a448a08cc22500b2298a07dc8910b6d03e607d80f882130ca402284df1a720362083c32904622e5c39480d882030bd47bf40fda336486c7fe9123026e0cda06cc28101f6036424f8a8881f34f3407c91ba81f74f3418182f522f503e617e913e80ab015441b40f780c658f2078c84f0d9103be95281db02aa4752064d6370dfa0c14180919e812b03bc32c4057807e388a01bc1ff04062e02016c7791255009689c8e02802b5194141873e8017002c28640139f3e52847ab400f970e1fda005c4e900ae005442d885908c60764009800f17122e0c51084b7063a122c42c800f08c6004c0ec800b00ae2e2442d8b83096e05242b48145027a288401280c1019603441708a23005a094c21a87c307c500b60359599141e15ec04a400f8026076400580d100ae005442d885110b2003c231802d006e3adc2e680c902121e4c1098c8b084a10bc3a0838881931b6433e866f028a0524a7585bb012a) (q (ReplayFast.packedGroup 6 0x3c7c2e880c70bca176c90680390aa22804a6e85810c8a29142018d8b20ca05543ff83e5274e54b499e802b097a4b5c6ca408180da002c7fe8fad024a002c86a80311ffa01443d88069042e0e3c3fa87f10101085e005830b22b629cc2f681598fea485207acb97062103be0058ed281db09c40298339042d0206005922104ca485490d858d0e621c2c37f875d224625c414c88811c6247a2034c00b01da466c09e800b066e03bc03480ed233602ec761922104be1bd40ac83e901022b742db8fad241a48542c48ffd11d617b46b0834b09c2456a076c00b07d23eb40ac920d010248542c4806900660cdc077812304c23ff407a800b1f5a01441c6920d242a1624019921b0b6e1fdc1458ec307a20cac1bd837110f648148ad8cc5110a02bc198850101d903d600580510fb639ac910832b0bda0fb41e8887b11062204442893b11a603d431181fb07550986005838d01020cdc077837d0fee5a6c60883288103002c0ac920d07d23eb407781230c6a1fbc90d87f50fc2162c384919b24420a2c66094bb12e222048a9808080d3002c0ac920d07d23eb419b80631ffa01a43f7921b0fea1f841f0919a80d30cdc03183e900d2052a0b3c00b051609f490d8b9721a901a600583e91f5a056490692150b120cdc0318ffd00d203bc1c680bb07761fc43f1921b0b6e488445585ed197e35846fa8285051a0d4c0b3415980160fa47d680ef02460fbc90d81591d2e04f40a490d51ffa485401882850e1601442c6807d110625443ae873104b71f8c910415980160fbc90d804707d23eb419b80ef23360a2c130825b04c61fdc1be8ec30e965414529837102b210bc90288db098e126c5fc42638016096c31a89b72b41096e005826107d23eb41f7921b23360a2c19b80ef01a2048c027806300d2019c7fe825b0c6a49f43f090d5065248840188253078a4c02129d37f0dde007c02382eb0d4e094c244425b80163eb490d919b05163c7c12d426180160fa47d683ef2436466c145833701de03440918f1f23d2098400f804f00d2019c1fa825ba42a096c86a8329079e098a12dd27d25f2096c98343f5801647a41f48fad01de182c31a95a1120657147714261808e0fd4a8282610fee1bb431a856687eb002c0239311065202d40158193186e2064b3f89bd08f10fbe00583e91f5a0cdc0778f1d1e3e1d141fc85a70b321fc48cd83ef1cd63c2c21d91e9050e0fd464181030a6649821fac3e90fde1fc40a543ef8fde1fc41f48d33066d0fb6005828704fa47a486a8b0f062229cc8ad43e9828a051c1f481a70fed0fa6005833700ba03bc76183711c8e0ca219bc00b01de0344091912307d23eb41f7920d28f6486c1f6919b028e1fdc09d8ffd292e0cdc59c853506520fd490243ed80160fb489143ef8016448c1f48fad07de0514005921b07d23eb48cd83fb02763ff21fdc00b04e61c2439b83e91f5a0c7c45a89510eba161c0a3921487df002c89183e9034e3eb21f6c3e9028a3eb21f4c00b07d209c4135827923364354519921a87d3002c07780d102460fb41f4858107de483493e83f92436163490a87f5233659fc09f8ffd1522525a1fcc0d116250fbe00581231092162490d87ef24290fb6005803300620fb21f4c00b00a603bc091807d110625441f4921b10920d341f6d20d262243521f4c12300161f6c3f89221152a466a167c00b23d229149558d8a81df002c06883bd059e03bc90d87710eda4dfc90687ef242a0fa47d6858921aa00e4194919b04ca048c78e8f1f0296033c5c39221152a448c1b7848f145254f21f4c00b01de069c90d40ef877a0b3c3a983e9028e02643fb80cf0016104419483a901de0aea1f4c00b0ea60fa47fe83bd059e0ca405a90d5233603440918fad057a0fb41e783a90c6a4884730920d26fe50ac37789b704960baa1f6c00b0ea60fa47fe8051059e435401883bd23360994091930104c6228490a88cf08361f8491043e980160ef41678329027604fc00780ce87bf14d490242cf819e002c1de919b02460b3c90d83df1f5a04ec14a82ab1ffa448c29c833687bf002c1f483df24190fa600582cf01a24be493e86350d3e4cac4db43df80160b3c90d83bd23360f7c09f8ffd0fc20f821efc00b077a01548cd433186620f7a1f1d21b1092224490642cf80160ef48cd826501a2048c3b88b99052e2c4c7d69123241a014c01987db0fde488490a849d0b120b3a1f0ce6124410f7e1d594a907a10f3e0058031242a486c3fb858d0e161bfc1d491228797448c19c8e19093908ce137841f150d043601f810d052a1bb411943b180163a54179843c87032e1c0a5436b808633ac69842d5876223a456c861f198d0a960058d2f186d08fe005907b1fd501ee005804527de32447468d39046e2244132921f24361bbc378870324160dac1528e2d0522002c8f38fab00f6448402980330a8606941c08ffb024a01e40e0887b036a4cbc97094b5243a3ae48ac90830ef202bc563823f05aa0f2c20c84952756473a1c0c00b00660694029838124260f3c48f807b0a8633ac0b487e50ba2456490e92d10aaa1de41a290630cc6532c40687fb101222c48e788ef090a49221e7c00b00a622d44418079024a3fec0b487e522b252cc90e438180662964a4a8ebe80f7002c09e81491ff601ec909436b801634e49f7921b23320bdc8ac816f816a) (ReplayFast.packedGroup 6 0x466c02787b11e3a3c7c8ad807f243609cc891805d0e920784b29407f8016001c8f481ad20ca06cc13280690002011452496072446013c7fe8f1d1e3e1c7c5cb85b12596332449888bd241a1604797400780160004022919b009e09943d880691e3a3c7c144828704de486c7d6912301ea3ca4a7987452bbe001c1c386a3031e167c2248688809f002c000804f1f5a002c132806900fe466c040c38f063501fe00582650516304490d404f801600041328039233602c40c3807f009e486a03fc00b00d2099401f96250312016405286a31e3a3c7c144827323d2448c5a99653283a10ec2b994a4809f3044000403985920c6a000c00b21aa00e4027800100fe3eb402c800b04ca3c7478f8e3b243609b4141812f224501fe005828504fa09ac03f40018016045c194804f007201a478e8f1f028200040409123029a035455c414d8e3217e407b80b9283902060058001028200e40408fad029a2942040c00b022e466c02790d5093a4e8c040414d8016045c0a080010072466c0a692050652013c78e8f1f198617e405c414d801613b429a814d1f5a061ca0e8a508003002c0a081170652466c01c90d506560dbc1b982d72246481429a814d1f5a061ca0e9325001601a48cd853502b205347d6873902d6090477291e9000205945fd82b724364e34980416583f214146ef415987462afc59288d10a0a21c40b5414d826209d20a0c00b0072045c194919b009e01a40a0836f06e6448c9028535029a3eb40988f6e829b002c02c818711ee00eca0e8a632956189c9b5414180160ca478e8f1f19f502e605c81e3097e257208bc7f5009d03be2f2804719d501e624a895c809f002c01c90d500d248540278fad00b201e4077811702820ac43f8824520ca486c01a870b0e624c0445489510eba16042c380a50082483208bc00b0f6200e40278fad00f203bc8cd83290fee002c90a8069056e0a8c8918339026e2b441b983df15a903be00590d501de466c194827f04ce486c151912281df002c13290d502821fc490d826d22460d8ca6f842f039501fe8cd921b2762448a03cc00b0072013c7d691e90052002c86a8d8b080641940aa8186809f002c90a803921aa01b4018804f233601fc07793b100f2448c8f48d451d921c0c38b8715241a488c08b821d0806419432a82ce822f002c02990d5006244bc45340ef8016485490d870b146101e6005807f009e466c90a803921aa4ec489180790616456a03cc26b006201e40ce8a1680ff002c90a804f2336045c03f8f1f00720d7478e8c890f6201a405c80ee80ff002c86a80392762448c135803100d2456c03c81a523d20acc1c74079868a532c45988810ef6014c03f80790c2a28d208bc00b009e466c86a921500721ec4034921b0e161cc4142858d0eba25c4440838f022e456c75a9123053247a40d288e6822f002c0348f1d1e3e02e41ae8c8901df28a45f481cf14e1013e005804f00720e34194806901de448c76a848f0a2e2d32077c00b009e00e41c680b10652435413e9215026a3c7478f8f6f037e0dcc1ef404f80160e3419490d504fa485409a80ef24360f2c0059215026a0e3402740ef84fa393a027c069029a009a01cc00b21aa3ff401c919b06520cfc0278fad006209f40ac92150bda03bc20d88d1119a4b0c4a786df293903be005919b242a3ff409380b50f623c7478f8117034a47a40b29123152a28dc2c685890eea486c90682ed05d603bc2ef90b282cb002c8cd92151ffa17b409387b100d2059430292c10d8a1aca0b2d51315b5045e00592150bda049c028833f0f6201a40768079224621ec4408885129e234c07987c107560774280920506da297c514811682b3002c7fe80392336013c7d690d5065201a40ac821b241a39843f7921a82b3002c8cd827d078a02020a6c00b233614e429a8a472409020600586e90442486c585920c809f002c01c919b1ffa43540a6805d2246099c39c804f1dbe002c19480690331013e00590d50072466c0a6805d2246099c0278ee5115a2284040803b065202d43d880691e3a3c7c046889b241a088418a8e0103b251dc2ed8389097e508c67e414d8016020401d803906523ff48cd90d500d21fbc90d873102b205340514159801609fc38580690b0218c42d294bb11ee3b6c906414d801600ec480919b21aa09fc19480b5005605340ce854120ca56b401a81592602419c18a4159801600d478e8f1f113e2294997888f2c8605948918403025f0a7c8f44081801600e4194919b1ffa43543d88069242a1fdc0978159040e020410bc00b14c5081e0058ffd0072466c90a812f0f62435419487f702b24b0403485ed14be017402f912304ce1ce456d8e4d14b606620acc00b016a01a447b947b02b20174a92912282b3002c906803b00d200ac480808128ee15044e890652b5a191c911871b2555020601d80a30ee2258201cc00b02b2002c01c8ffd0616456c96588c3120a0d2c3bd80811f5a17b469a921b01761efc1508739224500e600580811f5a3ff4164803904ca0a6c90a9123146e1dd43bd915b0176138201cc00b01023eb47fe90d5040e01a43f982c9048a486c132829b23d21c2c3989123296a22b4981821711ee195c672915b147a1dec58a920d092a150c01c894d29ba1fe41f28d8a842f002c1328ffd224652d4456891723d200ec86a80691e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7fb434b8016478a1a1c00b24010cee0059154866f002c8ca43318016482a197c00b22390cb600592088653002c7fc43258016483a18fc00b242d0bb6005919c85d3002c7d742e580164892167c00b24390afe00591ea856f002c86b42b380164242158c00b219d0abe00590cc855b002c7ac42a3801642fa150c00b06510a7e005905e8537002c81d429980163bb214ac00b1ddd0a460059202851b002c8de428b80164182143c00b1cb109f60058e5a84eb002c8bf426f80163c6a136c00b242509ae0058faa84d3002c8cc42678016487a131c00b23cd0986005919e84bf002c7d8425b801647b2122c00b2211090600590a48473002c8cb42378016447a119c00b21a108860058fa8843b002c83142078016444a0f9c00b1ed507ae00591e483c7002c7c241e180163ffa0edc00b1ff5073e0058fd88397002c7fa41a98016133a0d2c00b22ad0686005915882ef002c8a4416b801644ca0b3c00b1eed05960058f3a82b3002c7f84151801646120a6c00b1f2d050e00591e08283002c7f5411b82360002097cdeb149d046e005914905ee4612080c11b02023e3208dc2fd06063dca08cc1fb1659045e005832f0ac503ae0c4802a81870344003c7ab0016036c19480070fe2250a003c00b01b60ca41c7811714ce00a43f180bb003607944268d810232030c08e80d70946031c07280eb09b211c400382690eee04b414c83e706c1030e06b800b01b6045c53e801b109a218c36286db016e0ca43f18d81023202ec3a98a0702360504378929300161b6c3a980db06520e3c53e943b198659e481c82bf01860f940f58523087204ba0a0c00b00364e0436d875306520e3c53e881f1a6e1ff49b792932876330c81c812f2cc64cb415f412f80160194b3c852303b634ac0d491d48237036c27585c52526002c53383b30676009a08cc00b0b8652340ab8990822f002c3d587f5065103b600580ed2396417207ac019091503b6076901507e642da076c4092815019e2be868900ce1d42061c00b108e073c26640af80425564a1d955906ce5072056c00b28da466413390d2814b1e544c0408184022b7a03fc00b0be9013e005804f266d01a60059568809f15ec8fe403faa7a322a004c5412b590006005800900024884034803f009e481403f836906fe0dec1ba919b0a723ff4891915b06521f843ed921524360c7c1398737292e22cc1a1888103f607cc4738ced05563eb203fc00b00d2002401f804f240a00049108007233614e478e8f1f00fe2bfc5b18391018a03540408523099210d408d915a810303140e480db01020b2c6dd407f801601fc0348009007e013c90280012442001c29c87db1e3a3c7c10081c1090e14a429182e9039e554c43789892cee02045b589668103211c06d878280ff002c000922100d2002401f804f240a001c8cd85390fb6486c78e8f1f1a960e5452981fb224609cca4b8ad115663ff419681c322b6036c1bb84c10f0501f61008b10809f002c00092210a6a1f8c8cd403f801201a401340098016000491087e10016001c773919a800f002c12d80018012001c0008069007e0a441c7403f8012001c01f80010f6221d43fb4009801600fc8918009000e00043d882e480730ce429882328013001c034838f0016001c000800900723eb415483e28013002c01c8fad007e2682003c00b00020c6c01f87b1000e3eb43fb8a1f0001001e00580010636466c188915b066600fc90a8007026a4f441d3800300122344466887f05a201f4891858d1cd2486a01fc00b007e3eb43fa919b0c16001c0008069026201fc0278ad515be14d40fd8201240a2acc0e09391015a2d4c4e891230d1a1b2c4d280ed12aa00bc01986ea809f002c00387f5007e01fc7d6919b0262013a03fc00b1f5a466c09880690a72009a027c001055a0a4c90d912306721274424932f241a2334026872b046e0e9a01fc00b000200fc3fa919b000e01a4027915b066601fc04091230e7202bc15782ab243647a4052936b1136483438480c305a223344b5802902a211c43ad40c38016000403f8069007e029408c936a814b002c3fa8001015e0abc90d8081224601fc8cd804f22b60ccc3bd800700d216042d280a4815f002c040912300fe01643fa919b009e456c199877b000200fc0038069028638ec2c085a524360296906870906a224ac2e882248103002c00087f5009e01fc0c38059007e466c00380691e3a3c7c14a8f292bbe0a7c35181890b3a47a4b2987490d120de42239205098e126c2988caa80ff002c3fa804f22b6000401f919b000e01a47fe80af00fe448c14a95df210a16042d2921b241a1c24a5d896b25c227e4061407f80163ff48cd915b06661dec00380010f6201a411c87392c860e144bf88b500fe2e644a882ab243647a410f8c912445013e00083110016000401f87f523362e6490d8731009e0aac14a91e9224602047fe80a52446087c4b5932f0482068490291d10972125a052c177000102060058001063e22d44a8821f09be488a03fcdc115a1013e40b8000807300041538038800f001c132800100d20202003c00b04ca00048cd80071f5a0a2c0b3921b06223282003c00b000201148cd804f1ffa09943d88069000e3ca4054912304e6486c07a85af071648546158a5e800f000413283250016001c8f481b304ca01a400080451492) (ReplayFast.packedGroup 6 0x7140e481d50996348c37a87210fee0074b4c89dd2a510bae44880e501761aec36082ea81cb224407285e706460a8405a88f88647039435f86b901760bae67d80c281cb179c2ef85e5008e28ec07286770c8618f417384a3091e034405a801b071e00ac684808f28810b9e31e8323131503962f385df089a1b240688891078a02ec01486db023a0b9c26c80e51cde0c1473342e791220f1400d80bb0db60dc41e780b505d60b9c1db942285df0ddc3c385c705dd0c261c78308874f0e9c278c5b70095094e0e192d9183a125c3868253071e0a843d58253038630746758173071513a604f804a89ab15341964247a772012a0e8c7eb0015012e27b804b03f6012c1238c6904022f8412981d11695091e27b804b0402012c26a8bdf009607ec123804b09aa319a123c04b09aa077410184e883a3080c025c4f71bf6074462881f900962cca0e8c4f7048e37dc27581d1179207fc59942479bf637f441184f7048e2ccc27884f3179232346c244f181a213c46f9424789ee37f46fd81ff179213cc93d824726f6085a279d2db09da13dc36588230d2e50bc3688dd712ae268c4b18d850ba636fa278cd171f2913be0ae831c89d3319c1298b4889bb061c9c844d589ee07ec10184d509d22b0226ac4f703f6137434b8253143a318c26a8c490d6230c226ec4ef09aa1372277c4f70d2e555c4d6896303f6080c1008b73154a07445ed8349175513a626a84f7005213bc27884e903a213dc10086ae89e313dc34b86b109b913be0148471086f4b6c275939104a60e2c058815d02e605b42a093ed0a42061c55c8065086e148caa881b1130e0d1c403942114c9135627b84d509de080c10081c1134613ac1c58b1b13a215b4014410ba7224dec1c5810b0a8113be26a84f709e207ec27b44d589fa135468b850309ee13f426a8d170096034462f86cd09e6287463192fd22d200a226ac4f709fa135428084ef01a2145c928850504a608045eb45058d2e3454b058d4d12ae07444b180290ba6358a277c25309dd140e0258c688a0313dc26a804b09e6012c28080d10c1e317a280c04b143a318c97e8ef1005113f627b84fd03f6319a27fc62f115618142bd85cb063913f671584f70406080428b8b4917be372c06885911656209c70e8d672d46135227bcdf909fa38a471388231bf213fc5ee847d09ee37942808e2503fa2d1c06892fd1c3605749f28d968a0337e427f8bdd03a2215227fcdf909fe13f627e8c6489ff37e471384f709d64b6c1c58e252b1e49c46cb815d1c520d24b5789930d521e4427f44f79c5212546fc8501168e13dc63281c3019e03040658a07149e4ffc081846b1ac913de27b85019c4e14046fc850303ee3192281cdf909d63894ac786b1027114066fc81fd17b913f60fb84f789ee2d1a27cc0d5187513de0688e1b00de389a279c20116e513c61018ac089df08045f044e984022f6a26ecde504022f0226ace2109aa31846fa84e917b2094c26e44e9840237d226ec203168513560fd8df489a3530448394c11bcd133e33b84ee899b08e40f18589066d04361348151081e09dc1418245021a0902252c0ad048a09fc1ba43a787ce0e9c2c684a5001512de21f8435096d132e67e82a0877f0efc29044c983862902262c90117210096012861d2539094e4ac838a840b078c091826900021fdc1768635027e49f40a0833700a200cc2c5820504ca1c32007c1e3024609a414c829500020a8412084090062003c3178635027e1f840a082ed00a206541f0858b040b504c425419581823434b3f937f06fe1bbc0df8cfd02fe07246378205071200a426282530329131e1f184610bda0792011c69f0045130634886b0897f07ec28084f70a0259ac72244bd89ba4c3225bc857068112d660d82ea8017002c7d3423d801608f208fc00b023d076600581d88463002c118410980160422083c00b020d03e600580f88433002c10c44b380162d82064c00b0191096600582588963002c3d744ad8016158a254c00b186d06f600581bc894f002c49b44a58016214a251c00b1939108e00584228477002c11d420580160812210c00b0841128600585f2893f002c42e42438016090a1f8c00b07e10ed600583b4876f002c1db42dd80160b7224ec00b25ed126e0058fc2891f002c53e4485801630b217cc00b05f111ae0058ae48123002c04841e5801607920c8c00b032111a60058d6a88c7002c5db44618016299a22ec00b0d650216005808488b3002c25044558016305a179c00b05e5039e00580e688a7002c9f0445180163482227c00b11b111260059004887b002c44444378016118200ec00b0039074600581d08867002c53a421580160852218c00b18d510960058964883f002c64d441b8016329220cc00b2099104600590a6881f002c774440980163b42203c00b10d1101600592068807002c770440180163c621fec00b190d0fee0058a3887f3002c65043f58016468a1f7c00b26dd0fb60058a8c87d3002c28943e78016164a1f2c00b0c110f8e00584a287c3002cad543df8016566a1e8c00b1d290f3e0058eaa8797002c5ca43c580163bfa1d9c00b1d810e9e00594748747002ca354391801626a21c5c00b282d0dfe00589b686fb002c4a4437b801616f21bac00b20fd0dc60058ea086d3002c89043678016434a1b1c00b24310d86005921086a3)) (q (ReplayFast.packedGroup 6 0x5440d596530e9217249c7843a806b55b42c080591bd600ec134870b05da1cc4058875d12da22842a08217006a0a6a053c007013602c43f687eb0fce1f54392823304720c7c13680a702621c2c110803b1bd60164ab68581297625b44508541042e0a2c01ace01006a4c0204dc7ed0fd61f9c079809b000e04dc0e3c12b0651026e3f387eb0fda03cc0538bc50296034405e81c70136012c5be95b724c215840fd8bff1806186426a41c7817a033c0e3926081e7073c11c8141025a001c39280f30481073e11c8141025a001c0a58bc501a202f493080cf038e074435381cd0095029e3f587e7014e09fc1368137000e03ce06782110051029e1c687e70e4a102401d80ad0fd61f5411982b706ce0dd409b828900ba001c151813b039e0cfc053839b06320a0415940a78faa1c9415b87eb0466073c2f680070fce0d9c07980a7056503ce0e79263130226149818887162a03cc24a81dd03be0abc21a8524814f1c940e78ec50fb20db492881d3055e077c62a84ff014d0746067809b038d073611c82690b0e0cda0e3c145017a2de420a839b08f6124c0a841c18fce07420d1c1c7008a07245fa419185d20c942c582ce828707cc197858b06d1041613081e106c2099c1728e6104bd040e19b87ad2359002e2db800b009502f606080d10196033c36d81c3149e1a6c4cb888b020a040c09e8643063a02f40c8814326ca2bb437687d116e906460e1888b0c86030436d80d127de02020a1c6430db6064405c82a082731d9c38040f1aab20732076c40b03450206150819101e101f612c9190804f14a4549400780fa0204671808100fa07240768c0d063a211c01382dd000e009c49380ed010201f40e48453079603141f7880701b60c74021815d05964fac09c89d1187a4fa45a741398c7a05c45368c6e81db01f40e4831d0626009e403807d0a2e020406d80071b7600a40138471004e01f40e4831d02ba0edc0fd89d128422b32040c07d03920c7409c880702ba009c42b80070286117400e81c10bd228a4040845108a60edc28c8927005227449f593e901da2b22040c13910ae01f40e4831d0286117400e81c10bd228a405d8007004e12e4189802907be08ec26c84870101070609c885700fa072418e8b6b0086211c3fa83c5094631ca0a1c0070272215c03e802703920c745b58043108e0fbc24780c30626181c01482150d6e0f3c2388c38827301f40e4831d0086211cb3b87ab0fda303c60983b082330f1415084a3182903b6409869108e22d9425f96af26ea344204bc31d299a025c48040a9a846562a03ec00700fa02a409c8027160a11c407681fb086e2af2076c02711e202a203ec0a900fa04e4013820103821a5c23381590d622742054cb2d00fa04e401380a90382056407640a99622067439081c3063a010c12186db0272009c59684f5267626b44b1882324da1d4c23e869d135e237403e86b10a5a096c4e8838d032e08ec0b8929315fe037c53680b11572061c2358b570582036c3dd8439169e503c4ea84d080fb04e40138007015204644e884eb038211f403e8143165a096c296823b0729050e054811913a213ac478802680fb02a408c89d109d6070403e8026823302a40e18007004e0c740ae84670d2204e441180270d6211c440993e9165902a601381190272001c01380a901db274434886b10c8102a61af80070e4202a41bd95d702ea050c9a785270d761b14363968501ea1a54076425b804e2c5c09c8b1f165a060c885411982322af209cc02716ca23c412d8acd16ca009c275813927220e2c08589d102ba05b40b98b5b030e02c40158065000e11c497684270c16184c3a992d30095096e5b281fb004d05de2b9804a82b305d435093b70769050e3508175263610cc9e040a98102009c390968500d2136406d40818286020440387212bae274440996848103090c12d81c1004e0204013825b0286201c28f849116aa077405d8151073615ac0008347108a210c258836b02b202a4103836d1e5205dc170814c8153104413889f5015205321b5c15106f2081c608841084b7050c27589d1102604e20b4ca050a4a0e8a0a1c027005211c40b4848b04b60dac24580bb10ae0dc467082f10a4a28140a143718792107a1b5c02702d2122c0e0836b06e20804390851d16590dc605d83de86d700a4238825b092a4bd41f48201163d08eeab1872082d305a4ab18027005211c411d8ac915662b3455e8697039214646888453132a2fbc1e088df0422104a11dc1692ac6009c25f81fb017636ec59687ab01b61464b3b83c9074505a6ab18027005211c40b481fb16ca36ec56f852d0736036a0b4cac9159a1a5c7b64007a4a6001c5b18b3d16ce0dc40e093910716042c06d817302da2d645a88d0b1a2a2c02003c00706e20702003cb63167a08ec1bb884703f62b2c9c884eb07163684058817306d611549f68425000e0764a11816886ef494c178d2db27220e2c05882f084772d8c59e818f06ee49546be9563252613ac1c5810b092e010c1298cc301620dac69480c31c46121c8c988e515e208ea1bbcb63167a268c0fd8aca86e32d8c1008b3c802f005c00f806314810c8e19d81a50b12161c0b381a117321f9c0a282a081cb12541c840b38176595a008c011144e1a2200ec5e701a20bac44882a101ca02cc2f280470d8e1b1436088630036) (q (ReplayFast.packedGroup 6 0xb415e8008805b001c00d87eb0fea101c05880ab005a025c098828704fa059c18881a30242084a016c0ab00361fd400387eb00021f8424180ad0b0204c401640ab80361fd40038407008a1fac00087e103c609a412282ed01ae120c675816b068a02aa06bc7f50bca0782069c1e3039e09a2057c1a10b160cea04bc01b0bca18c402581430fc2064419c84030ba21fac00087f5058a0bdc4a0809701561c3c198402d83c607cc13581670e0a0bdc01640ad809649f431b8143032217ac3bb8403015a078c0b383391606241417b8cd4815b28d4719834502d502ae3bb87052592244a03bc05300ee09a4424833680ef0ce470c8ee48037006c03b800b0156007406940ab801e0af4005927d25f21a7c995837e80ef006c005800708d2011c058807727de1cac3fb80ab24fa4be4a2a869f0b76130c3428577038a05c4b3c815b13fa1ffc3e340ab80164fbc00085d1003a0c4404b80ab04d2091411c886d02d502ae09a823704da27cc0d2409783c607cc13589f302cd01de00d82bd001d006e3f187ed009e006c1c7800100ee160404b801b000e0004099838f046e0c7c136870510962aac4b681a511420c24369842080ef006c1c780db001602ac00d86a7071e02ec3f1830b05aa088420c80768157011c005401b80160ee417580ab008e49f49df8f91003502ae00583b905d602ac97c935f2c3a0eb2055c69f0b7619f4984800b0ab6156431e83b905d6380449180b6812f07cc13582e9109625ac168830b02cd013e1de800e806f32ec64787bb196500d60fd951c802319d40c99694801f00dc004800f028a0eec3fa87f10016011c00e84810d4d003e0048037010a00dc01a8009143a03445bf8d0d0096033c00887ef0e1a033c0688001001e0c04024c463087a162c1584011801208540054009806e001c00480db01ae0e3c00e8217004200440f084071b820e7468581aa802300dc00480db071e085c003805900ba4e4407881ab0fde08bc0564009806e001c01a80af0012101c9c880f1007606ac3f781db00221a8c0468901009e01240d68096809306e40b681d1009213e2027c03b000e06240c78a4909f20e7408640118fde001c20395df0c6e074c02781ad02a1002601b80af00d2001c00481ab01560044528811d01ee026c03f87ef0c564be402580750286078c139826a8157001c0c4818d030e13e404d82250fde1022008c0af000e00dc00880ab0c720372055c0b102da150457581870226026a008c037000e00240d580af0022010c0d6816d01562ae403f4011822200dc01a80af00d2002428a8007035602c407482a11daa01fc05683b3007655b454194a5036616c447b87ef28f655ac2cf876b1cba00445c9810681d300dc01a80af00d2002428a800703560114241822525f2581c20283f901d209cc2008ab9038a0c72088c037006a02bc03480090a2a001c0d5837906e60a8402292f92c0e02ac2028401026e09cc07487ef05160cb4323836281d3081c10e40ab80d24be405881ad0a8206c404d8c1100ca16e40894009816200d4057803725b6062c0e180ab2ac625f4087837304a613e4150865f001102ae01b818b25b602c4057800701d2026c3f78111050e078c0558dc10c6e03549bd8541098a06d4216848a8223001c057803701d2026c3f7806902620a6413480ab009634340e740ab83164b6c36d86a3279e49dc0558439091503a60858cc2815f00dc01a87f501761fc41c7831b01aa03140748111038602bc02c81d0815f002c35386a3279e02bc2614111800e06ac52880f7095903a61c7831b0fe21f8c05d87f5006e001c9c881ab046203a40978221025a0592074c6c503921814293814106520a440749247022105060968025123234040e5412f806e001c9c881ab071e0c6c3f8812f00ba126c0d6831c825f00dc01a838f06360742083ca0507e903c607881c7047103c609b812d0281029e00f80b101e100de08381f1006a00dc06a80c5014e04bc39040a7820e067c01a81f1006e031406a8007014e1fd405d87f1063611242568231044204b40b28ab901ee537c21a941c846304cc119828504d9067e0ee8006814f001c0cf809b8136029a0cfc007080e1fbc0cf813104d61c840ee8a071afa103c204827316a607ca0cfc26903c6001c2038721140e35f40ee840f081209e45a98244806f001c1c78a81080e33ac112804308c60a840988a1b046201fc0cf803717090856067803500021fc40d38b97099a118c100c0e7060216241584107842a02f40678035082a041c3f881a7172e08041504107817a033c01a8b79082a0854060823b028a1fdc24981071a460ea409080ac847702f40678415042a002c59c84930891085605e80cf0fea051c3f784150e1a1022103c3310c8e099a100c07f2d36052a0f8c0d1000e1c8406d80d7018e0e3c00e812f03c20e741cf8037196d07860f18337026608e431887ef0096162c13441dd806e32dc0fe8b8483b709a409581da83a70a2413b824482a3098c0a88273040d074618e8541016a03141c782a0839f162c19b40ad815a12941b441ab88b63cfa079cb6903e1029e11c813303c5026e09b8131044100d63f387eb013600d409d80a709662df2053c1c109e100d604d80b10fda1f9c3ea8725000e029c09b813304820a6414a826903c600ec6f580592ada1a8c01a8283094a) (ReplayFast.packedGroup 6 0x12c01180070c36187c2a480bb03ee029c636407785520a9c029c00900a6121403b858905fa45aa00ec09f0c1604341c78107018600740888113023a16cc3378116823b027c305810d020e030c1c7801d022219f408bc0bb19f5044e3b8838e822319b433b82b4803b007404f41079122041a086c0d1013f027c011800681f728cc07d409f824602ec04f80a783861b6c18e8043138e380467880a7108e469a04fc123071e027c41c8720813f048c1c780250e42027c2368008820f0e3c15382a90b6d04163b3876d0ad60c3a069c2db01a50156011899f0952287c02a81cc8207030405e803f0012267c00740fd998e556c66940f79c2a377c5e8842b1b8903c6371813102563ce2077c0ef026204947f640ef9e8604ac7c740e986ca4bf206ec6a300950266245809909190366067800681af03fca7c814a81a71e7415040c985420e1425b83868027004c4af873d04f63d8205bc58b0b1210f43f780e681570bec232409d87c20c0c05b4035808a00d40144051813a1c3201fc02300a202ac762803f0196110c5ba403f80a228a4011803e816f02dc1f040ab80a228a401187eb015600fe1e284a3007d02de17f90e88157014406084b480ff162c08182f5060645b2028c0510052008c15084d709b2213c3da8b791b4634940e481a9004e11dc21683ec80a3032c01493ef006b137c26b84d92cee1ed2011c7f50fe21f8c3f680bb07760ef409e800f00a201fc01a8023097500d609e87e3077602ec3f687f10fea0ef4164800f00fe2ce400e80ab0096011c01a934b0d3e16ec2bb837e806b1fb41dd83bd01761f8c3f887f5027a003c03f8b39098e0b2400e80ab00960f1c02880bd0dda1c9c056811724c230042408034815b097421a843f068102ae02385810ace1bbc27082f908c2163445d407f859216dc02580ab25fe01fa055c2c925fe026a04bcf7b05fa025a04dc5b700962ecc04b83050419025e53d923480ff01fc2c685871eba0c147df407f80ee0c1487390f71ec218847ee40779f92162491b40538b1a161c7df82fd1ef101461de800f027a0eec3f187ed017a02ec028805325fe01da03dc5b70096400c2c685871e79014e02883bd001e0eec3f687e30fe21fd4164813d00a602eca8a852f145218142db804b017a034403d807f03be0d4c6298c550c1a08f491f407f817602f43f887f5077a0eec164813d001e014c3f18a290c0a034403d852f0b6e012c8018f4100fe3e546ff407f8f761834703407b8a5e16dc025807b1aae3564306900280f714bc0ef8c2080a70ef4007813d0fea1fc43f187ed017a02ec1dd8b3900a601de1f181e503be0d4c2978c2080a30ef41dd82c90fea1fc43f680bb00a22ce422c80539916008e27086ef01a2032c0e4937f2696008c18e4051829e13c2027c693097901260c28b6f2ccd00be15f905907e6471a005d1a90b1646c2004c0090fea002401787f1001500e624a92b8805f00241758891008e00e46758c0f000e00bc17c812507c500e60278008805f1fb4004c009005e2df49af869f0c7a1f9c00787eb109e215c4fb932b0cfa02dc4fe40318b72012a017c02f0012070402586350fce002a017c00701361fac004c009000e101c02980310092014401c8875005e034c0258009151e0892017c02f0012001c077840680a700c40248051007221d40178009000e025c07785e5043608fc09380aa80a3002400382990262047a024c0310012001c14a8d391122025a01cc0310012001c00080510092101c0988d39048a05ac0048031044a174401780ef000e00e41a287e105d90146018802f0012120c2ed80ac8073025c21140318012001c23181310012128c1e282a1006202d403b8006806300bc00482a1043600c402580338fde034a018c463048a014c03f8001048200c401780090542086c19b80b50b0200cc700804307a60a6c49a834d04d2014418b80c900724ad4453888128dd00e638d824107ee00e2028c00104821c44018891d114e58d411180c907ee1c6c01cd2ab04e900ce318802f8012026c0034009805e00740079405001100be019802f00721fdc3b8800e807300e41508033070100e60178033112200e2024c1e305ee059a01cc00b280a2e5a017c033005e49f4004402f8096118c073802f0b1a2c4c21e4033827e18d4319862f0066128c1e282a10fde1f840ca8008806718cc31a927d0c6a0022017c46300020804266400981a2012c00782650246000400487ef0fb6133418082f7064600bc019832d064a0ac43bb8b0f052e0d2c1978339146a00e451b860d0c260d0c1a883731ad100ce132858900660c7c0738b0f052e07ac11b805306720362017c3011a720ab2004c04b001e099409180010016034c004813f0fc20c040c88049052600bc1358165029a0cfc29e83ab11a225bc10f8c91020900be025826500f6162c1a8834b00a20cfc29e80d9075600bc468829f12de2dac10f8360815f23e41a340adaa7a02d40d182128157000423182f70906059a04bc39d001604c4143827d00121fac00082f702ce02d403bc1bf06de101a016c6310095006e64883468013006c3fa87e10012048c09f86330c6a003c02582bd24fa050c0c88403005a01dc0f18e4d02c900b63fa87e10c6a18cc00782bd24fa012c3f5802d0002081417b80af02cd00b615e8045018203f2004c01b0fea)))) (q (q (ReplayFast.packedGroup 6 0x1c62c882300a23134296955707421c844d68c0502b2258cac18c7680a307241f783b714fd0136308960e80830f0c146403f801a248c0204035801a0c9c01f800d25f20134988818124fa1a7c01a932b043100d693e8597007e003401a848d25f21cac98887e11716248c1a3881902ae0c443c686c5063901063d18346807f49f401f8771262100fe97c927d0d3e010440c9311007e4cac1da403f801e00fc020931125f22064026927d006a0b9c2cb80510d3e003431a80c506aa1c82028c2c10e9a055c33f8687109a0f345c9824f088e1312020c72b009a00fc007804127de0d1c491874d058208d2020c00f25f249f439582e727de577434f800d068e1ae4491857526124c1c0a987e100ce13e201fc00d063500d697c843324f9003e0078041001a1a9c046803502da30ea01ac00f00821a9c046837c801f006c020803526961c9c20e800f28f600fc02893fd20b61c84b3b83fd001a0ee43fb82ef0541014600d8041006a4d2c393804587fa0c7201ac00f008200fc01a88191f22193c0229299092600840de92fd25990116006808f043100d601f801b001e0d1cb3b804511fa00d49b64045801a03140208171030e293c390803f801a033a01ac021058d008e2058028803700342b5400f801a0c9c93e800f2622023c40c92f90d3e0ed2007ce2f24fa1caca4d92f905ce51ec00683470d72248c00787470fed003e34f805b04310036007803f001a006c1e2400f808a02d447c8023001e23dc006803f007600d425181d900a2070c22685ef04261424228851d1b42008469783dd19e65a3c051836f0ede0aea028c03f008a008c00780b5015e201c47b806d000e066410b92532d0a022c04681ab00960e7423a82112afe1d5c4cd88b7051d00d601a8044803700fc35c801a808b00fc00682a10242008c0078007008a213407c805100aa00a45158109012a09644e3839f0726378428f84d705e22ef408d4055854228ac084925280a3003401f804510860a8409092b92b3d011601f800d00360a8201fc023001e42bc011803f00ae030a01fc02300ae003c011803b19ca240418e800d109e0ec201ac0b511f24fbc00d402380aa01440228035007e00240078007001a008c24182250e1a00a426f84d709b20d1c6f18ddf1bc2376441d88230d2e1b34084861d134e0a4c88b402380a2015402280c717ea0144006803f00120404011801a80ab014401f812080a300fc004800f000e003418a84a305420f144268029016a135c26c805503922bcc0284055878a0a842518213038605f2028c00d007e0a8405a8315006a003c07481c905420b8c2318009013a02dc025802909b202d40038631151e039c36b87710ed604a409a81d7012207bc1b9848b1fd100d601f800d006a128c15083c519f500d601f805102420034004810126ca1c7c3958a8500fe1ca407c872b0e3e002402585b7006a182c01484d709b210346ef8de125da3772011c00d108621140118a850d8622449ad807f009501460b7803f8052002426c93ef0f56003c00687e70fd601441f38ec5181e011c01f4051800e152401285b728aa4d7a005c5b70096014402a800b1f1101562c3858d1f0d01462db8051009500fe2db804b0012015401f806b0b123e2c17f8f6080d72ed48d540558b6e012c004805500d616345d4800a80d72ebc00440558b0e162c0024051a3623e2c2c491aa806b1a7c34740238e3e04e45cb400f801a008c03580c10542014402580d124fa01ec15080bd006a2dac004800f028e0aac02a40518046003403582a1010201440044081817a00d203dc023001a01ac150959f003501ae0068023017a032c03592fd063a322c48081a300f656cc0b4407b801a01ec011806b063a068c23192fd001233f437780d100964dfc05b809c80f701ac97e8cfd0dea1bbc18e81c5004602d447c834701a200340a389d90112113c007952900964dfc073809d0b0e10f2035c023016a23e41a380d1001a07545b5811909460f1436480bf00d6051c0d380b280d7034405a88f9001a008c1a38b6b078a075425186c9017e568c08c403fa1da0bfc8d84023a7de034405e800d0f4a213c42b87eb0faa1f9c035802300f600241d3803f26be05d44c7407ba7de1e94006884f10ae1fac3ea87e700d6008c17983d1010a040c010813b01a2032c0608ba113de1dfc25488eb01320f6c5054023801a02f406b807b02760e1c06480230a4901ee00682f307a2034406093f9074e02040ea898e80d74fbc00687e70faa1fac42b884f0f4a030405e8c850f320724011808701fe052c1f2808500ba12344f0841480474bf44f788af09520a94b0b849c803b178c4bb400d8fea003400e80bb05d628a4977401d8046003405a806b00f6002400e8e010906011c3fa87f1013501ae006807b016a1f64035814901d101ee0a288f680d700343ec80b511f21e641ad849d06b21e041868eb900d6003405a80e90fb101ae0e480cb174e4bf40aa89ef0c02562c340867d00d50036011838f0fea007400680c305520a9c083804b27de027c4488077812e0022006c10d19d60e3c00387f5003a1fb42308077013e083c15380fb001a49f4092807a821b1fd400e80450fda1182053c5e52695027e8b7923b05fa09b203bca3308c1007604f801d0096008c1c7860b0f560bac05d85e9145201dc061409f803a) (q (ReplayFast.packedGroup 6 0x4c00a80d901b64d2c00b89c302ea092c07940178026005406d934b014a020400b824b0769005e06c81ab000f004c00a80b901a6001c0e1802b25b6007400b80db0e021d141268047014a02849a58081009500ae0628379008e293a00ec0c50386271c06d8047131e29043ff859a802b1c8c38e87f68027004c06c801d002a077427581aa802b007400a80a3013a021c05c802b005a12341dc8d6f043100b600a80a3013a02e41dc82c2805705d45218110803b02e400e87eb014e1c9c37787f52cee0e4200ec0b90116011c00a80a3005a007404e836f057a0dcc00980d904aa06aa00ec015013a02e404580a3003a05fc01682d9008e00ac321802d0172022c2f28015013a028c00e82bd06da49fc0bf967500c60b5c16c8095010e4d2c48084c90e4e281403b8093005101de378882d0d1201dc0cd831c803b00b405c85e500c6005416b804726961c9c00e82d9012a0274043808306da2e9c046809b0d720d1a04dc6e508820d02046ca4f0a49020e016801301b2011c16c80828117018c00a808d0116029a046c013075e00b41ae835b05b2020c06c4063802a026c059808d005a028c04a809d010e02e405787e1017e02ec16d8319015a018c1b782bd016218f43a8867f10560334a96848b01f5018e0568319017e18f416d80b70e02018c3a8867f175a2e8205bc6f70163055c1a340ad81760b6c05b80ad06da02c205bc0bb05b60dbc058c2bd01621bdc49140b18e021d44415884d093d02b605d82db0712210c380806384ae0862016c0b900c600b2041c4c9035500b605d802d070a02e402382a126be1c8c06980150146027404380c5010605fc12689010056270c38088970ffe56b45f1408381720a849af801301b202dc05c8857054100b605c80d9002a021c04e82a126be028c0168379057a0864009810f035500b605882a1005a0e0a031c0bb0fae0a82016c0631386215c44b4013802a028c04e80b9002603e2011c0830091004e3fa80150146027405c812b01720054043809d012a028c011801300ee06da009cefb002610ec13284888047044c06c80150146025404e8087017200b440c80ad017610243f580bb05420dbc078802301dd02b613287f500263bec056812b866a3be474982851ca1044e00a80a3013a02e407cc7f512e503b65bb81f717a102b621d963881273c9c751840b04dd005606c80150126029439380d681271fd406d8101017202b406280a50dde1ea41c880470f9a03b418e8171022e024a076c6c5038a024a05bd5d703b902b639380a5808e044a00ac04701b602da001c00d00a60c6c001801b1f41000e07c8f7500a600341dc80bb029a02947d28f5708161c543bc926501da25d44bc89f100064b8496182d30bba12647cc80ad1ed200541a287df1f4502b61a0843f015a1bdc25840c381b64d2a052c053001a0c8400680530636029205cc055006902967d08f5701f23dd406180b91f3e1c140068053029a49943fa8979014a4b0c40c86dd1e9103e6006830b00a502e63f8805380a602e43f78f9c81733e0c09b805a80a7014c7c1805b026e3e72052cf9d1f3e3e6c2c384f080a7006c05c8f9f01f2016c7c183a104ca3e84382814d06061f847d1873100a6260c4bc897b12de23ec3ac84e326223e6c2a1831126163dd47d2820b1719014e7d08f830fc23e8c3bb873100b60e5c382814d0606014c08085eb014a1efa029cf8300a6053207ccf9f01723e0c7d08705029a0c0c3f08fa30eee03e40958f7506664d12095cf83029a0c0c18840f99f0614ec0a640b981f20b0c00987eb0542036c02d8e571caa04ac0ee81c327224b6485a80b8825706ac02d40539f420c0c06d400ba62213c439287f700160ea4029400b84561ca4988800b01b213ec014412980ba0282093c1010fde00c2092d05523860fcc131412396aa1244502852523dd048616b8048823f145c02441178d860d1a064c18d022d027e064804880ef06340c484f880a7014c03b809e81ff00ec081801f01fd012e03d804a823319d434280b48213186c30f8e0281db1c4416680ec8093042408f80490232042402481ff000d047e024811d83fa016a024c1090092016c101811d00aa376208ec05b040635fc0be84eb1bba18744d289550ec60e2c0ae912b1bc101260248bbe8237080c02d411983ea311a08bc07f0d11012602481088227036c76c411182ea1a840ac837b2636122c3638ae8809301241018006821b02bc0bb80b48213016c6ef810903fa2f1a084c109189a360c2758ded1be2377c6f7882308e201541c58de902ba4f92084c05b03ee377a083c8410e69040e09188ca8203048c67440a18246028207fc1231c0102f6091833c800f02f400340b986e602e207dc4a1094d03e65fb800881d31a441a440a7808e029a073c9210621035e0068ce281a3003453c40cf801a3032065c00d17dd03260068c4e818f003406240c18b021a9205bc5810ac9012e2dd804a816b16cc02540b38ab6012a057c62b0095028e2d1804a813b1694025409b8aae012a04cc5a70095025e2cc804a812b165c02540918ee2012a047c765009502362ac804a8117157402540898ed6012a043c5a1009502162d6804a81031a7c025407f8aee012a03dc575009501ae0068a7e80b7003406c40578af2563202ac00d01b5014663c800d019e120c193831b18f6) (ReplayFast.packedGroup 6 0x400e8bcb17a61b3430e869710461b444a98957125a258c0138807103a206c688883108ae11e45de8753005a2e7c0268833179a00ac3e2809a805b065c1dc87c70a3e092425785aa804f0154004801d17961b345e9869700b6187436889530f22000401180190156225c4198bb9138e147c5cf40018012016c1018055004e255c4b189550ec6254c3c8892d0cd6006c00680290046002400c805b179627b44f58bcf17a618742a788131046560c8958ba52be63f14418847317ca058c0af81970a9600040468a77179a21841ab93a101c220fc41e80e30ae1009e02a866b00124c8402d86d10c3a033a011c023003a2f52011c01d0012006402d84eb0052008c708861d07163bc470b401d82360026004802717e22f4400c805b2ac6047c5d18bf3073214b4014400980aa00240138bf117ce2f4400c81c3001a2fcc016831d018e090c0ae80431a3e011c00e8bed234a00a2016c055004e2eec5f98bf1104a51e45f3801900b6027c0558ba3100e12ac5f58055004e2f9c00c81c3063a031c0ae80430abe30f40b88bec801300640e1867503d2009c004808117da2fc4016802717a200640158bf3098200a2016c055004e00240408bed17e22f9c00c81c3177651e4412802909de4f92004c01903860c7401380c117a200640e1805b138e194c328817902e200a4028800900d200b45d183990066134c055402d97e22f44238872f005a2eec246855309a60102034c019004e03040bc86750386016c081805903cd0026014805b077202dc0044051804e2fc45e8802908e2016c5c280bd092601d4001402780aa006402d939109d6009c02880dd071605740b9816d036206bc035802914da342c2388009000601d403483b919a6331c66687c901f901a602a805b000601d40808ab900d20b0415c813102660322034c05500b6040464980b32315014600c838b00d60144034406b80aa4e440b9816d1a1629b496d84ed00b638dc71f8d7300d6374c04a81071c8901ae02a8e3700b612ac722406980aa4e6c22b939102e605b46858a6d004e13ac02d806922ba01ac44a8e3d1ae237442558e4280d701549c8817302da29b4014815d01be204c0358dcd104a174cb2689930d521e443a78e3880d7204c348805b27ca1d0c3328825127a13946e7406980aa115c9c8817302da342c014815d004e4b6c27684eb00b6122c649809509a614b429f8e391c8624243678691195901460b684dc804f384c028806901ba4e6c26d84e9082e009a034c05509d63834701939100b60e2c0ae817302da556c53687c91c11014622b838b004f01542758e0d0d22380c367939101be016c0ae817302da00a4536881327ca382432686652aa9006600c8028804701543de4019819a01ac02d8203019a01ac02d8019100e575c0fb8c77102631e200cc055019a01ac00c80b908de36f4011806900aa014404c402380aa36f405c8c7900b630941cc852d004d006602d806b03ee31ec02a806b18f211c4636805b1046003403b84d3011602ac6808c251a0e31c405280190bf630f40ae802280ef01540068c79104601ac2388c6d00b601a404580ab1a0230941cc8d070a7e31c448580a512c6006407485fa80d301540358c7918da1304034876880d701bc02d81f900aa01ac02d8c531842021c366861d12a625544ab892d0ec6258c62e8c5b009a20cc411869718aa02ac03b88071a2220c422b8753017e315ca3b81750d420c1c00781ba817f243452a80be811b1b6408680af02ee0224047934d144e030a035c00d00d5021e02a805b18a618744d2806918ad01ae02a80d3010e51dc62b805b18a618744d289530f2201ac62d895712c61a3400d8c5d1082208c43080292be6582440992ed07fe11d44188a77000101ae069808728ee02ec090801b00d60232043c05500b6314c30e86cd01a2001c62a87b10b821984a418c5d10c2219c41d884109da021a069c1f900b503463e68006819f080c5e540cd80b603b402d811b03f22dc2065c03b025103261138181005211c48c540c3963a1c0205fc54b01ba043205cc1f700b502de02a80fe806700cc266406f80de3162004c4d9001101be02a8e0300de384a03fc0bd014201fc05a40b38c3e1cca058c4950245012624a82f0804f009c02440ad892a03da055c0d70091029e24a80e6814b0b7c02440a3892a10c204ec4950835026e1fd804880d701ac024409981a2012204bccdb009102564d18048812759dc024408d819e0122045c0cb0091021e2738048810725140244077908e0122031c3d70091012e24a8526808f1254291402d8a3a0122015c51b0091005624a852480232d5400140078176004c003801b0fed001e00382650026005405c80d3008e036ca3d934b1db218f404c8097005600b4380804b00c61a0400882d90fce0a82031c63d04ca111450c8eeb0926122c21780f51009012e40a88010ffa122c1a0402d812e026405c80d329ca1f9c150870112460b6401686890ffa0d1a016d4e50d0e064c01680c901d500b61328b55092202ac001402b808e004c00a80db1db2023a00bc08f0e01001e0098015000e031400b8047014a0204527801d821e0862003c007002f004c00a80470185001e0098015000e036c052947b01021fdc18c94f90431001e00380170356036200bc013002a02e415e80a50121001e02380c5000e))) (q (ReplayFast.packedGroup 5 0x40ce805b00e602f4003801d0005001e000819d0925001602a802300360d1c421800900b6004401f800501121fbc0848026800b015401180090002067402d80070f9a1f84012800f002a0012007c0550046001c3f0800900b61f340128027003200040ce800f0076028403f8021010205ec014849308f2414c8e083f303d5009e000819d004e016a003c01b01760d1c4218011007e008c0068001033a016c00387f70e5a124c23c803100e602f40294031804600040ce800d003602ec1a38843002200fc23c8493003200a403e822d0c161c0c195883b0126016c057803900e2014c01880a0807301540048cb9197632dc6588a13142232cc1d28823265224943dc87b311aa202c48a4011804600040ce805b0022005603881dc8023006c08b802301761f2c01c87f7008200340038019068e1ae435f80930002067402d8011010a00ec00a80a107e200c605394f8802b00040ce87cb017600f400f805d00b2019ca7c838910560efc00a401180f600c443284910021010602a80090002016c0808057022a1cea01cc055001200040ce805b011e1fbc084802780e602f4002402380aa006c1a388451086003402d83b9020a008c01380390e021f1c3e287f71716040403d403980aa0034114872d001e59d2013c01b01260024000819d00b6009c01440238036024c0048001033a016c0148023004f07fc056402380aa006c0068347108a024c421809d0e02006441d800900b620ac12887c50046009c016cd5b1c06385439a8e08804f016c0ff8000804713b42a286f8803b07fc0048001196e11fc709401980360ff41a38843012600e418e4009823a000602a80190386002401384eb26420004345805b01ba187c36889530f22008c96d84ed003a4cd441d83eb0cda1b6c055810b0151007602a80090032009c275800101ba00747078e0525e205741c540278012016c013805500120004345805b003a2f2c30e945d12a61e440118019005a4cec019c4ed048500b602a800900021a2c02d801d17961874a2e8953125a008c411801b001a19cc00c809f01262e7c403804d26522f3422b8bbd012e0354041806314d9009e1018bd28003006400d800127224b6c1c580c702da15040c380652736009c0558347130e0122013c055003200049c8838b02da061c9cd80c70a8201940b98d0b021613ac00d800d0db6016c9c0942310321f4401383d5091601841dc829d024e1fda013c055003200041c5881909d6508c9c8816d030e4e6c063854100ca05cc685810b25b6006c006802900121b6c02d8487012a1b94051829d0fea00c448c8a2f069d000602a800d0046002400c81c300b6) (q (ReplayFast.packedGroup 4 0x13a003c00d01aa0314003800900de070c18e81710abd001e02a8007005200247048e03000a201c000805b1c2a384c34e8477104620d44c9892d001e0134005809f1ab5003eb50802b001213b428f8e1510820052005c001005200240ce80ac8007002403780011c261a7400288071c2a00a423b8d1113261e4400180332676047a001c0091c2600144038e1500021a7401484771a22264c4718823001a01bc0ce805b1b8a02b42468183013e000c6ad807300e2144465b8429077202449cf4007801201ba002c00100b6006c0498347022e20ec00c8023000a003c00880070fc6002c00984ed048e07fc00a401380120004009805a8017006c022400780aa2114421801b0002067402d80e5006a001c005801d008e005c278801f0076017c05040178112005a00fc055001200040ce805b023213c401d80a100b2592c0f6802501610076267801c801700040ce805b07b2032c005401d889658ac02580b5032e0224537401580aa0024016805a8023008c000819d09260042009c9c70e75004600780af00361f843f787f5001a004c002802300320d1c35c86bf01260ff40048001033a016c014847900fa0044001808500760284094801f00f2082400a888d24bd0056092865908be00bc2a180371c164d544058d12802304c402d400f8046) (ReplayFast.packedGroup 1 0x5b000207fc02a800300da00247018005100e000401480071c1a1b3c0b08db10ec626547098477250a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38753 : (runProg 6 (evenMask 217) (s38753,get4 s38753 0) p38753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6333 := (m.poolC false [17, 53] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6335 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h70 h78 h81 h90 h120 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s38753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2934 113),Z7152,(R u1 Z3 1)⟩,⟨(R u16 Z796 16),Z4224,Z7769,(R u16 Z796 16)⟩,⟨Z1320,Z5201,Z1320,Z1320⟩,⟨Z2043,(R Z5762 u96 96),Z2043,Z2043⟩⟩,⟨⟨Z166,Z3357,Z7403,Z166⟩,⟨Z1003,(R Z4632 u112 112),Z1003,Z1003⟩,⟨Z1434,Z5318,Z1434,Z1434⟩,⟨(R u107 Z2237 107),Z6206,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z333,Z3609,Z7491,Z333⟩,⟨Z1108,(R Z4823 u124 124),Z1108,Z1108⟩,⟨Z1582,Z5456,Z1582,Z1582⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6486,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3820,Z7639,(R u43 Z521 43)⟩,⟨Z1195,(R Z4942 u96 96),Z1195,Z1195⟩,⟨Z1837,(R Z5601 u90 90),Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6816,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2999,Z7208,(R u65 Z25 65)⟩,⟨Z906,Z4340,Z7791,Z906⟩,⟨Z1371,(R Z5225 u96 96),Z1371,Z1371⟩,⟨(R Z2072 u56 56),(R Z5797 u112 112),(R Z2072 u56 56),(R Z2072 u56 56)⟩⟩,⟨⟨Z188,Z3489,Z7423,Z188⟩,⟨Z1024,Z4740,Z1024,Z1024⟩,⟨Z1475,(R (R Z5351 u90 90) u127 127),Z1475,Z1475⟩,⟨(R u107 Z2272 107),Z6316,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z352,Z3652,Z7534,Z352⟩,⟨(R u70 Z1137 70),(R Z4846 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1619 u96 96),(R Z5483 u112 112),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2553 113),Z6612,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3866,Z7660,(R u16 Z577 16)⟩,⟨Z1218,Z4970,Z1218,Z1218⟩,⟨Z1874,(R (R Z5627 u90 90) u112 112),Z1874,Z1874⟩,⟨(R u120 Z2764 120),Z6844,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 Z3121 45),Z7236,(R u65 Z65 65)⟩,⟨Z958,(R (R Z4432 u90 90) u96 96),Z7838,Z958⟩,⟨Z1398,(R Z5253 u112 112),Z1398,Z1398⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5854 u112 112) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3524,Z7445,(R u78 (R u70 Z275 70) 78)⟩,⟨Z1040,Z4775,Z1040,Z1040⟩,⟨Z1507,(R Z5385 u112 112),Z1507,Z1507⟩,⟨(R u109 Z2324 109),Z6368,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z385,Z3712,Z7578,Z385⟩,⟨Z1159,Z4868,Z1159,Z1159⟩,⟨Z1678,(R Z5515 u90 90),Z1678,Z1678⟩,⟨(R u113 Z2603 113),Z6745,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z3999 u90 90),Z7691,(R u45 Z634 45)⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨(R u45 Z1892 45),(R Z5664 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2811 u56 56),Z6869,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3232 u64 64),Z7259,(R u65 Z125 65)⟩,⟨(R Z986 u81 81),(R Z4556 u96 96),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1418,Z5278,Z1418,Z1418⟩,⟨(R u43 Z2213 43),Z6010,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z304,Z3570,Z7464,Z304⟩,⟨Z1082,(R Z4796 u124 124),Z1082,Z1082⟩,⟨(R (R Z1544 u14 14) u62 62),(R Z5421 u96 96),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u49 Z2491 49),Z6434,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z475,Z3765,Z7606,Z475⟩,⟨Z1179,(R Z4893 u127 127),Z1179,Z1179⟩,⟨Z1775,Z5552,Z1775,Z1775⟩,⟨(R Z2653 u56 56),Z6788,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z750,Z4060,Z7733,Z750⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z5028 u127 127),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u70 Z1979 70),(R (R Z5714 u96 96) u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7080,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2949,Z7168,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4244 u124 124),Z7776,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1324,(R Z5207 u127 127),Z1324,Z1324⟩,⟨Z2048,(R (R Z5769 u96 96) u112 112),Z2048,Z2048⟩⟩,⟨⟨Z174,Z3390,Z7409,Z174⟩,⟨Z1007,(R Z4656 u112 112),Z1007,Z1007⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z5322 u112 112),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u107 Z2241 107),Z6228,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z340,Z3615,Z7503,Z340⟩,⟨Z1122,(R Z4829 u90 90),Z1122,Z1122⟩,⟨Z1586,(R Z5465 u96 96),Z1586,Z1586⟩,⟨(R u49 Z2525 49),Z6520,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3830,Z7645,(R u107 Z542 107)⟩,⟨Z1199,Z4952,Z1199,Z1199⟩,⟨Z1850,(R (R Z5610 u90 90) u96 96),Z1850,Z1850⟩,⟨(R u113 Z2725 113),Z6823,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u107 Z3041 107),Z7217,(R u65 Z32 65)⟩,⟨Z922,(R Z4368 u127 127),Z7798,Z922⟩,⟨Z1385,(R Z5234 u127 127),Z1385,Z1385⟩,⟨(R u120 Z2078 120),(R (R Z5810 u112 112) u127 127),(R u120 Z2078 120),(R u120 Z2078 120)⟩⟩,⟨⟨Z192,Z3496,Z7427,Z192⟩,⟨Z1028,Z4744,Z1028,Z1028⟩,⟨Z1487,(R Z5360 u124 124),Z1487,Z1487⟩,⟨(R u45 Z2300 45),Z6330,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z360,Z3672,Z7544,Z360⟩,⟨Z1143,Z4852,Z1143,Z1143⟩,⟨(R (R Z1623 u96 96) u127 127),(R Z5489 u112 112),(R (R Z1623 u96 96) u127 127),(R (R Z1623 u96 96) u127 127)⟩,⟨(R u113 Z2557 113),Z6630,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z594,Z3881,Z7667,Z594⟩,⟨(R Z1225 u56 56),(R (R Z4981 u90 90) u96 96),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1878,(R (R Z5633 u90 90) u112 112),Z1878,Z1878⟩,⟨(R u120 Z2773 120),Z6850,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3150 109),Z7242,(R u65 Z69 65)⟩,⟨Z967,(R Z4448 u90 90),Z967,Z967⟩,⟨Z1404,Z5259,Z1404,Z1404⟩,⟨Z2176,Z5970,Z2176,Z2176⟩⟩,⟨⟨(R u70 Z283 70),Z3540,Z7450,(R u70 Z283 70)⟩,⟨Z1050,(R Z4779 u112 112),Z1050,Z1050⟩,⟨Z1514,(R Z5394 u124 124),Z1514,Z1514⟩,⟨(R (R u109 Z2328 109) u110 110),Z6402,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R u70 Z395 70),Z3722,Z7588,(R u70 Z395 70)⟩,⟨Z1163,(R Z4873 u124 124),Z1163,Z1163⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5521,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),Z6754,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4011 u96 96),Z7695,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1261,(R Z5012 u96 96),Z1261,Z1261⟩,⟨(R u109 Z1930 109),(R (R Z5671 u96 96) u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2819 120),Z6874,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3237,Z7270,(R u65 Z130 65)⟩,⟨Z991,(R (R Z4569 u96 96) u112 112),Z991,Z991⟩,⟨Z1422,(R Z5284 u127 127),Z1422,Z1422⟩,⟨(R u43 Z2224 43),Z6118,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z310,Z3579,Z7470,Z310⟩,⟨(R Z1090 u81 81),(R Z4803 u96 96),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u126 (R u78 Z1555 78) 126),(R (R Z5433 u90 90) u96 96),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u49 Z2499 49),Z6442,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z484 u14 14),Z3774,Z7612,(R Z484 u14 14)⟩,⟨Z1183,Z4921,Z1183,Z1183⟩,⟨Z1781,(R Z5561 u112 112),Z1781,Z1781⟩,⟨Z2664,Z6796,Z2664,Z2664⟩⟩,⟨⟨(R Z773 u80 80),Z4080,Z7737,(R Z773 u80 80)⟩,⟨Z1308,(R Z5035 u127 127),Z1308,Z1308⟩,⟨(R Z1990 u110 110),(R Z5727 u112 112),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u120 Z2879 120),Z7108,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2961,Z7192,(R u1 Z14 1)⟩,⟨Z894,(R Z4273 u96 96),Z7780,Z894⟩,⟨Z1328,(R Z5212 u96 96),Z1328,Z1328⟩,⟨Z2053,(R (R Z5778 u96 96) u127 127),Z2053,Z2053⟩⟩,⟨⟨Z178,Z3418,Z7414,Z178⟩,⟨Z1016,(R (R Z4700 u112 112) u124 124),Z1016,Z1016⟩,⟨(R (R Z1464 u96 96) u124 124),Z5331,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u43 Z2245 43),Z6300,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z344,Z3619,Z7513,Z344⟩,⟨(R u70 Z1127 70),(R (R Z4833 u90 90) u112 112),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1590,(R (R Z5470 u96 96) u124 124),Z1590,Z1590⟩,⟨(R u49 Z2529 49),Z6545,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3854,Z7650,(R u107 Z551 107)⟩,⟨Z1203,(R Z4956 u96 96),Z1203,Z1203⟩,⟨Z1859,(R (R (R Z5616 u90 90) u96 96) u127 127),Z1859,Z1859⟩,⟨Z2744,Z6833,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3073 u64 64),Z7223,(R u1 Z38 1)⟩,⟨(R (R Z931 u81 81) u90 90),(R Z4384 u96 96),Z7808,(R (R Z931 u81 81) u90 90)⟩,⟨Z1389,(R Z5238 u90 90),Z1389,Z1389⟩,⟨(R u120 Z2087 120),(R Z5823 u112 112),(R u120 Z2087 120),(R u120 Z2087 120)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3503,Z7432,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1032,(R Z4750 u127 127),Z1032,Z1032⟩,⟨Z1493,(R Z5374 u96 96),Z1493,Z1493⟩,⟨(R u45 Z2310 45),Z6335,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u16 Z370 16),Z3683,Z7568,(R u16 Z370 16)⟩,⟨Z1151,(R Z4858 u127 127),Z1151,Z1151⟩,⟨Z1630,(R (R Z5500 u112 112) u124 124),Z1630,Z1630⟩,⟨(R u49 Z2576 49),Z6656,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z607,Z3885,Z7673,Z607⟩,⟨(R u120 Z1231 120),(R Z4985 u90 90),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1883,(R (R Z5640 u90 90) u124 124),Z1883,Z1883⟩,⟨Z2787,Z6854,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 (R u126 Z3188 126) 128),Z7250,(R u1 Z89 1)⟩,⟨Z971,Z4492,Z971,Z971⟩,⟨Z1410,(R Z5268 u96 96),Z1410,Z1410⟩,⟨Z2196,Z5982,Z2196,Z2196⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3547,Z7455,(R u78 (R u70 Z288 70) 78)⟩,⟨Z1065,Z4785,Z1065,Z1065⟩,⟨Z1519,(R Z5402 u127 127),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6414,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z420 1),Z3756,Z7595,(R u1 Z420 1)⟩,⟨Z1167,(R Z4880 u124 124),Z1167,Z1167⟩,⟨Z1754,(R Z5537 u112 112),Z1754,Z1754⟩,⟨Z2626,Z6779,Z2626,Z2626⟩⟩,⟨⟨(R u109 Z663 109),Z4028,Z7701,(R u109 Z663 109)⟩,⟨Z1278,(R (R Z5016 u96 96) u112 112),Z1278,Z1278⟩,⟨Z1943,(R Z5693 u112 112),Z1943,Z1943⟩,⟨(R Z2839 u127 127),Z7049,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩⟩,⟨⟨⟨Z158,Z3322,Z7281,Z158⟩,⟨Z995,(R (R Z4588 u96 96) u127 127),Z995,Z995⟩,⟨Z1426,(R Z5293 u112 112),Z1426,Z1426⟩,⟨(R u107 Z2228 107),Z6160,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z323,Z3589,Z7476,Z323⟩,⟨Z1095,(R Z4812 u127 127),Z1095,Z1095⟩,⟨Z1574,(R (R Z5438 u90 90) u112 112),Z1574,Z1574⟩,⟨(R u113 Z2508 113),Z6462,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3799,Z7619,(R u78 Z492 78)⟩,⟨Z1187,(R Z4927 u96 96),Z1187,Z1187⟩,⟨(R u43 Z1801 43),(R Z5572 u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u120 Z2673 120),Z6802,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 Z782 16),Z4092,Z7744,(R u16 Z782 16)⟩,⟨Z1312,(R (R Z5048 u112 112) u124 124),Z1312,Z1312⟩,⟨Z2018,(R (R Z5746 u112 112) u127 127),Z2018,Z2018⟩,⟨(R u128 (R u120 Z2884 120) 128),Z7128,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2972 u62 62),Z7198,(R u65 Z20 65)⟩,⟨Z900,Z4324,Z7785,Z900⟩,⟨Z1360,(R Z5221 u127 127),Z1360,Z1360⟩,⟨Z2060,Z5790,Z2060,Z2060⟩⟩,⟨⟨Z184,Z3460,Z7418,Z184⟩,⟨Z1020,Z4736,Z1020,Z1020⟩,⟨Z1468,(R Z5343 u90 90),Z1468,Z1468⟩,⟨(R u43 Z2249 43),Z6308,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z348,Z3635,Z7527,Z348⟩,⟨(R u70 Z1131 70),(R Z4839 u96 96),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1609,Z5475,Z1609,Z1609⟩,⟨(R u113 Z2549 113),Z6570,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3861,Z7655,(R u107 Z558 107)⟩,⟨Z1209,(R Z4961 u112 112),Z1209,Z1209⟩,⟨Z1866,(R (R Z5622 u90 90) u124 124),Z1866,Z1866⟩,⟨(R Z2759 u62 62),Z6840,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3078 u64 64),Z7228,(R u1 Z45 1)⟩,⟨Z936,(R Z4412 u124 124),Z7828,Z936⟩,⟨Z1393,(R (R Z5244 u90 90) u124 124),Z1393,Z1393⟩,⟨Z2102,(R (R Z5831 u112 112) u127 127),Z2102,Z2102⟩⟩,⟨⟨(R u65 Z232 65),Z3517,Z7438,(R u65 Z232 65)⟩,⟨Z1036,(R Z4771 u90 90),Z1036,Z1036⟩,⟨Z1503,(R (R Z5379 u96 96) u124 124),Z1503,Z1503⟩,⟨(R u109 Z2320 109),Z6350,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z376 u6 6),Z3694,Z7572,(R Z376 u6 6)⟩,⟨Z1155,(R Z4862 u96 96),Z1155,Z1155⟩,⟨(R u16 Z1637 16),(R Z5510 u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2588 49),Z6733,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z614 u80 80),Z3983,Z7680,(R Z614 u80 80)⟩,⟨(R u120 Z1240 120),(R Z4992 u96 96),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1887,(R (R (R Z5651 u90 90) u124 124) u127 127),Z1887,Z1887⟩,⟨Z2804,Z6859,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 (R u126 Z3197 126) 128),Z7254,(R u65 Z115 65)⟩,⟨Z982,Z4520,Z982,Z982⟩,⟨Z1414,(R (R Z5272 u96 96) u112 112),Z1414,Z1414⟩,⟨(R Z2203 u110 110),Z5994,(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨(R u70 Z292 70),Z3555,Z7459,(R u70 Z292 70)⟩,⟨Z1071,Z4791,Z1071,Z1071⟩,⟨Z1530,(R (R Z5411 u112 112) u127 127),Z1530,Z1530⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6422,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z449 65),Z3761,Z7600,(R u65 Z449 65)⟩,⟨Z1175,(R Z4886 u124 124),Z1175,Z1175⟩,⟨Z1771,(R Z5544 u96 96),Z1771,Z1771⟩,⟨(R Z2649 u56 56),Z6784,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4040 u124 124),Z7714,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1293,Z5022,Z1293,Z1293⟩,⟨(R Z1967 u6 6),(R Z5709 u96 96),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u120 Z2870 120),Z7073,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨Z162,Z3328,Z7398,Z162⟩,⟨Z999,(R Z4612 u124 124),Z999,Z999⟩,⟨Z1430,(R (R Z5304 u112 112) u124 124),Z1430,Z1430⟩,⟨(R u107 Z2233 107),Z6186,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z329,Z3601,Z7481,Z329⟩,⟨Z1100,Z4817,Z1100,Z1100⟩,⟨Z1578,Z5446,Z1578,Z1578⟩,⟨(R u113 Z2513 113),Z6474,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3813,Z7627,(R u78 Z503 78)⟩,⟨Z1191,(R Z4934 u124 124),Z1191,Z1191⟩,⟨(R u107 Z1827 107),(R (R Z5588 u90 90) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),Z6811,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4120 u127 127),Z7757,(R u16 Z786 16)⟩,⟨Z1316,Z5197,Z1316,Z1316⟩,⟨Z2026,(R (R Z5756 u96 96) u112 112),Z2026,Z2026⟩,⟨Z2893,Z7139,Z2893,Z2893⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2937 113),Z7155,(R u1 Z4 1)⟩,⟨(R u16 Z797 16),Z4228,Z7770,(R u16 Z797 16)⟩,⟨Z1321,Z5202,Z1321,Z1321⟩,⟨Z2044,(R (R Z5763 u96 96) u112 112),Z2044,Z2044⟩⟩,⟨⟨Z167,Z3359,Z7405,Z167⟩,⟨Z1004,(R Z4640 u124 124),Z1004,Z1004⟩,⟨Z1435,Z5319,Z1435,Z1435⟩,⟨(R u107 Z2238 107),Z6212,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z334,Z3610,Z7492,Z334⟩,⟨Z1110,(R Z4826 u90 90),Z1110,Z1110⟩,⟨Z1583,Z5457,Z1583,Z1583⟩,⟨Z2522,Z6488,Z2522,Z2522⟩⟩,⟨⟨(R u43 Z522 43),Z3823,Z7641,(R u43 Z522 43)⟩,⟨Z1196,Z4946,Z1196,Z1196⟩,⟨Z1840,(R (R Z5603 u90 90) u112 112),Z1840,Z1840⟩,⟨(R u113 Z2718 113),Z6819,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u43 Z3005 43),Z7211,(R u65 Z27 65)⟩,⟨Z907,Z4344,Z7792,Z907⟩,⟨Z1381,Z5229,Z1381,Z1381⟩,⟨(R Z2074 u56 56),(R Z5801 u127 127),(R Z2074 u56 56),(R Z2074 u56 56)⟩⟩,⟨⟨Z189,Z3491,Z7424,Z189⟩,⟨Z1025,(R Z4741 u96 96),Z1025,Z1025⟩,⟨Z1477,(R Z5353 u96 96),Z1477,Z1477⟩,⟨(R u107 Z2277 107),Z6320,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z353,Z3653,Z7535,Z353⟩,⟨(R u70 Z1138 70),(R Z4848 u127 127),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R (R Z1620 u96 96) u127 127),(R Z5485 u124 124),(R (R Z1620 u96 96) u127 127),(R (R Z1620 u96 96) u127 127)⟩,⟨(R u113 Z2554 113),Z6616,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z579,Z3868,Z7661,Z579⟩,⟨Z1222,(R Z4974 u112 112),Z1222,Z1222⟩,⟨Z1875,(R (R Z5629 u90 90) u124 124),Z1875,Z1875⟩,⟨(R u126 Z2769 126),Z6845,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u126 (R u109 Z3137 109) 126),Z7238,(R u70 (R u65 Z66 65) 70)⟩,⟨Z959,(R Z4436 u90 90),Z7844,Z959⟩,⟨Z1399,(R Z5255 u124 124),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5856 u112 112) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u70 Z276 70),Z3525,Z7447,(R u70 Z276 70)⟩,⟨Z1041,Z4776,Z1041,Z1041⟩,⟨Z1509,(R Z5387 u124 124),Z1509,Z1509⟩,⟨(R u109 Z2325 109),Z6372,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z386,Z3715,Z7580,Z386⟩,⟨Z1160,Z4869,Z1160,Z1160⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5516 u90 90) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),Z6746,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4000 u90 90),Z7692,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1255,Z5004,Z1255,Z1255⟩,⟨(R u109 Z1918 109),(R Z5666 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2812 u56 56),Z6870,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3234 u64 64),Z7260,(R u65 Z126 65)⟩,⟨(R Z988 u81 81),(R Z4560 u96 96),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1419,Z5279,Z1419,Z1419⟩,⟨(R u43 Z2214 43),Z6012,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z307,Z3572,Z7466,Z307⟩,⟨Z1083,(R Z4798 u127 127),Z1083,Z1083⟩,⟨(R (R Z1545 u14 14) u62 62),(R Z5426 u112 112),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u49 Z2492 49),Z6436,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z479,Z3767,Z7607,Z479⟩,⟨Z1180,(R (R Z4895 u112 112) u124 124),Z1180,Z1180⟩,⟨Z1778,Z5553,Z1778,Z1778⟩,⟨(R Z2654 u56 56),Z6789,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z764,Z4064,Z7734,Z764⟩,⟨(R (R Z1304 u81 81) u90 90),Z5029,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z1981,(R (R Z5716 u96 96) u127 127),Z1981,Z1981⟩,⟨(R u128 (R u120 Z2875 120) 128),Z7098,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2950,Z7189,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4252 u127 127),Z7777,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1325,Z5208,Z1325,Z1325⟩,⟨Z2049,(R (R Z5771 u96 96) u124 124),Z2049,Z2049⟩⟩,⟨⟨Z175,Z3395,Z7411,Z175⟩,⟨Z1008,(R Z4664 u124 124),Z1008,Z1008⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R Z5324 u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,⟨Z2242,Z6294,Z2242,Z2242⟩⟩,⟨⟨Z341,Z3616,Z7507,Z341⟩,⟨(R u70 Z1124 70),(R Z4830 u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1587,(R Z5466 u96 96),Z1587,Z1587⟩,⟨(R u49 Z2526 49),Z6536,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3843,Z7646,(R u107 Z545 107)⟩,⟨Z1200,(R Z4953 u90 90),Z1200,Z1200⟩,⟨Z1853,(R (R Z5611 u90 90) u96 96),Z1853,Z1853⟩,⟨(R u113 Z2726 113),Z6824,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u107 Z3045 107),Z7219,(R (R u65 Z34 65) u81 81)⟩,⟨Z925,(R Z4372 u90 90),Z7799,Z925⟩,⟨Z1386,(R Z5235 u90 90),Z1386,Z1386⟩,⟨(R u120 Z2081 120),(R (R Z5815 u124 124) u127 127),(R u120 Z2081 120),(R u120 Z2081 120)⟩⟩,⟨⟨Z193,Z3498,Z7428,Z193⟩,⟨Z1029,Z4745,Z1029,Z1029⟩,⟨Z1488,(R Z5363 u96 96),Z1488,Z1488⟩,⟨(R u45 Z2301 45),Z6332,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u16 Z361 16),Z3675,Z7552,(R u16 Z361 16)⟩,⟨Z1148,Z4853,Z1148,Z1148⟩,⟨Z1626,(R Z5491 u124 124),Z1626,Z1626⟩,⟨(R u113 Z2558 113),Z6638,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z599,Z3882,Z7668,Z599⟩,⟨(R Z1226 u56 56),(R Z4982 u90 90),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1879,(R (R Z5635 u90 90) u124 124),Z1879,Z1879⟩,⟨(R u126 (R u120 Z2774 120) 126),Z6851,(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z3151 109),Z7244,(R u65 Z70 65)⟩,⟨Z968,(R (R Z4452 u90 90) u112 112),Z968,Z968⟩,⟨Z1407,Z5262,Z1407,Z1407⟩,⟨Z2177,Z5972,Z2177,Z2177⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3543,Z7451,(R u78 (R u70 Z284 70) 78)⟩,⟨Z1051,(R Z4781 u124 124),Z1051,Z1051⟩,⟨Z1515,(R Z5396 u127 127),Z1515,Z1515⟩,⟨(R u45 Z2330 45),Z6404,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z404 u80 80),Z3733,Z7589,(R Z404 u80 80)⟩,⟨Z1164,(R Z4875 u127 127),Z1164,Z1164⟩,⟨Z1731,(R Z5522 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2614 113),Z6758,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4012 u96 96),Z7697,(R u109 Z657 109)⟩,⟨Z1266,(R Z5013 u96 96),Z1266,Z1266⟩,⟨(R u109 Z1931 109),(R Z5677 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2820 120),Z6879,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨Z139,Z3317,Z7273,Z139⟩,⟨Z992,(R (R Z4571 u96 96) u112 112),Z992,Z992⟩,⟨Z1423,Z5286,Z1423,Z1423⟩,⟨(R u43 Z2225 43),Z6120,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z320,Z3581,Z7472,Z320⟩,⟨(R Z1091 u81 81),Z4807,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u126 (R u78 Z1565 78) 126),(R Z5435 u90 90),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u49 Z2505 49),Z6456,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z485 u14 14),Z3793,Z7613,(R Z485 u14 14)⟩,⟨Z1184,Z4922,Z1184,Z1184⟩,⟨Z1782,(R Z5565 u127 127),Z1782,Z1782⟩,⟨(R u120 Z2666 120),Z6797,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4081 u96 96),Z7738,(R Z774 u80 80)⟩,⟨Z1309,(R Z5037 u112 112),Z1309,Z1309⟩,⟨Z1996,(R Z5731 u127 127),Z1996,Z1996⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7109,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2962,Z7193,(R u1 Z16 1)⟩,⟨Z895,(R Z4275 u96 96),Z7782,Z895⟩,⟨Z1329,Z5216,Z1329,Z1329⟩,⟨Z2054,(R (R (R Z5780 u96 96) u112 112) u124 124),Z2054,Z2054⟩⟩,⟨⟨Z179,Z3433,Z7415,Z179⟩,⟨Z1017,(R (R Z4708 u112 112) u127 127),Z1017,Z1017⟩,⟨(R (R (R Z1465 u90 90) u96 96) u124 124),(R Z5335 u112 112),(R (R (R Z1465 u90 90) u96 96) u124 124),(R (R (R Z1465 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2246 43),Z6302,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z345,Z3620,Z7522,Z345⟩,⟨Z1128,(R (R Z4835 u90 90) u124 124),Z1128,Z1128⟩,⟨Z1591,(R (R Z5472 u96 96) u127 127),Z1591,Z1591⟩,⟨(R u49 Z2530 49),Z6548,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3858,Z7652,(R u107 Z554 107)⟩,⟨Z1204,Z4958,Z1204,Z1204⟩,⟨Z1862,(R Z5617 u90 90),Z1862,Z1862⟩,⟨(R (R Z2755 u56 56) u62 62),Z6835,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3074 u64 64),Z7224,(R u1 Z39 1)⟩,⟨(R Z932 u81 81),Z4388,Z7813,(R Z932 u81 81)⟩,⟨Z1390,(R Z5239 u90 90),Z1390,Z1390⟩,⟨(R u120 Z2091 120),(R Z5825 u124 124),(R u120 Z2091 120),(R u120 Z2091 120)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3505,Z7434,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1033,Z4768,Z1033,Z1033⟩,⟨Z1494,(R Z5375 u96 96),Z1494,Z1494⟩,⟨(R u45 Z2311 45),Z6336,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u16 Z371 16),Z3684,Z7569,(R u16 Z371 16)⟩,⟨Z1152,(R Z4859 u96 96),Z1152,Z1152⟩,⟨(R u16 Z1631 16),(R (R Z5502 u112 112) u127 127),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2577 49),Z6668,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z611,Z3886,Z7674,Z611⟩,⟨Z1233,(R (R Z4986 u90 90) u112 112),Z1233,Z1233⟩,⟨Z1884,(R (R Z5642 u90 90) u127 127),Z1884,Z1884⟩,⟨Z2801,Z6856,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z3189 126),Z7251,(R u1 Z91 1)⟩,⟨Z979,(R Z4496 u112 112),Z979,Z979⟩,⟨Z1411,(R Z5269 u96 96),Z1411,Z1411⟩,⟨Z2197,Z5984,Z2197,Z2197⟩⟩,⟨⟨(R u70 Z289 70),Z3550,Z7456,(R u70 Z289 70)⟩,⟨Z1067,Z4787,Z1067,Z1067⟩,⟨Z1520,(R Z5403 u112 112),Z1520,Z1520⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6416,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3758,Z7597,(R u65 Z434 65)⟩,⟨Z1168,(R Z4882 u127 127),Z1168,Z1168⟩,⟨Z1755,(R Z5541 u127 127),Z1755,Z1755⟩,⟨Z2628,Z6780,Z2628,Z2628⟩⟩,⟨⟨(R u109 Z664 109),(R Z4031 u112 112),Z7703,(R u109 Z664 109)⟩,⟨Z1279,(R (R Z5018 u96 96) u124 124),Z1279,Z1279⟩,⟨Z1944,(R (R Z5699 u112 112) u124 124),Z1944,Z1944⟩,⟨(R u120 Z2867 120),Z7069,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨Z159,Z3325,Z7283,Z159⟩,⟨Z996,Z4592,Z996,Z996⟩,⟨Z1427,(R Z5295 u124 124),Z1427,Z1427⟩,⟨(R u107 Z2229 107),Z6174,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z324,Z3591,Z7477,Z324⟩,⟨Z1096,(R Z4813 u90 90),Z1096,Z1096⟩,⟨Z1575,(R (R Z5440 u90 90) u124 124),Z1575,Z1575⟩,⟨(R u113 Z2509 113),Z6464,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3800,Z7621,(R u78 Z496 78)⟩,⟨Z1188,Z4928,Z1188,Z1188⟩,⟨(R u107 Z1815 107),(R (R Z5578 u112 112) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2678 u124 124),Z6806,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4096,Z7750,(R u16 Z783 16)⟩,⟨Z1313,(R (R Z5050 u112 112) u127 127),Z1313,Z1313⟩,⟨Z2020,(R Z5753 u96 96),Z2020,Z2020⟩,⟨(R u120 Z2885 120),Z7133,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z2978 126),Z7200,(R u65 Z21 65)⟩,⟨Z901,Z4328,Z7787,Z901⟩,⟨Z1361,(R Z5222 u90 90),Z1361,Z1361⟩,⟨Z2062,(R Z5791 u112 112),Z2062,Z2062⟩⟩,⟨⟨Z185,Z3465,Z7419,Z185⟩,⟨Z1021,Z4737,Z1021,Z1021⟩,⟨Z1471,(R Z5345 u90 90),Z1471,Z1471⟩,⟨(R u43 Z2250 43),Z6310,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z349,Z3637,Z7529,Z349⟩,⟨(R u70 Z1133 70),Z4840,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1610,(R Z5476 u112 112),Z1610,Z1610⟩,⟨(R u113 Z2550 113),Z6572,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z559,Z3862,Z7656,Z559⟩,⟨Z1212,(R Z4965 u127 127),Z1212,Z1212⟩,⟨Z1867,(R (R Z5624 u90 90) u127 127),Z1867,Z1867⟩,⟨(R (R Z2760 u56 56) u62 62),Z6841,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3105,Z7229,(R u70 (R u65 Z62 65) 70)⟩,⟨Z941,(R Z4420 u127 127),Z7833,Z941⟩,⟨Z1394,(R (R Z5246 u90 90) u127 127),Z1394,Z1394⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5836 u124 124) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3519,Z7440,(R u65 Z233 65)⟩,⟨Z1037,Z4772,Z1037,Z1037⟩,⟨Z1504,(R (R Z5381 u96 96) u127 127),Z1504,Z1504⟩,⟨(R u109 Z2321 109),Z6352,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u70 Z380 70),Z3696,Z7573,(R u70 Z380 70)⟩,⟨Z1156,(R (R Z4863 u96 96) u112 112),Z1156,Z1156⟩,⟨(R u16 Z1639 16),(R (R Z5511 u90 90) u96 96),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2590 49),Z6739,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z615,Z3984,Z7683,Z615⟩,⟨(R u120 Z1243 120),(R Z4997 u112 112),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1888,(R Z5653 u96 96),Z1888,Z1888⟩,⟨Z2807,Z6861,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 (R u126 Z3199 126) 128),Z7255,(R u65 Z116 65)⟩,⟨(R Z983 u81 81),(R Z4536 u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1415,(R (R Z5274 u96 96) u124 124),Z1415,Z1415⟩,⟨(R Z2204 u110 110),Z5996,(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3557,Z7461,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1072,Z4792,Z1072,Z1072⟩,⟨(R Z1540 u14 14),(R Z5418 u90 90),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6426,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z455,Z3762,Z7601,Z455⟩,⟨Z1176,(R Z4888 u127 127),Z1176,Z1176⟩,⟨Z1772,(R (R Z5546 u96 96) u112 112),Z1772,Z1772⟩,⟨(R Z2650 u56 56),Z6785,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z4047 u127 127),Z7721,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1296,Z5023,Z1296,Z1296⟩,⟨(R u70 Z1973 70),(R Z5710 u96 96),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7074,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩,⟨⟨⟨Z163,Z3351,Z7399,Z163⟩,⟨Z1000,(R Z4620 u127 127),Z1000,Z1000⟩,⟨Z1431,(R (R Z5306 u112 112) u127 127),Z1431,Z1431⟩,⟨(R u107 Z2234 107),Z6188,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z330,Z3602,Z7483,Z330⟩,⟨Z1102,Z4819,Z1102,Z1102⟩,⟨Z1579,(R Z5449 u112 112),Z1579,Z1579⟩,⟨(R u113 Z2515 113),Z6476,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3814,Z7628,(R Z509 u90 90)⟩,⟨Z1192,Z4937,Z1192,Z1192⟩,⟨(R u107 Z1828 107),(R (R Z5593 u90 90) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),Z6812,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z787 16),Z4200,Z7759,(R u16 Z787 16)⟩,⟨Z1317,(R Z5198 u96 96),Z1317,Z1317⟩,⟨Z2032,(R (R Z5758 u96 96) u124 124),Z2032,Z2032⟩,⟨(R u49 Z2902 49),Z7140,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2942,Z7158,(R u1 Z5 1)⟩,⟨(R u16 (R Z798 u14 14) 16),Z4232,Z7772,(R u16 (R Z798 u14 14) 16)⟩,⟨Z1322,(R Z5203 u112 112),Z1322,Z1322⟩,⟨Z2046,(R (R Z5765 u96 96) u124 124),Z2046,Z2046⟩⟩,⟨⟨Z172,Z3382,Z7406,Z172⟩,⟨Z1005,(R Z4648 u127 127),Z1005,Z1005⟩,⟨Z1437,Z5320,Z1437,Z1437⟩,⟨(R u107 Z2239 107),Z6218,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z335,Z3613,Z7499,Z335⟩,⟨Z1113,(R Z4827 u90 90),Z1113,Z1113⟩,⟨Z1584,(R Z5459 u112 112),Z1584,Z1584⟩,⟨(R u49 Z2523 49),Z6506,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3824,Z7643,(R u43 Z531 43)⟩,⟨Z1197,(R Z4947 u112 112),Z1197,Z1197⟩,⟨Z1847,(R (R Z5608 u90 90) u96 96),Z1847,Z1847⟩,⟨(R u113 Z2719 113),Z6820,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u43 Z3009 43),Z7215,(R u65 Z28 65)⟩,⟨Z908,Z4348,Z7794,Z908⟩,⟨Z1382,(R Z5230 u112 112),Z1382,Z1382⟩,⟨(R Z2075 u56 56),(R Z5802 u112 112),(R Z2075 u56 56),(R Z2075 u56 56)⟩⟩,⟨⟨Z190,Z3493,Z7425,Z190⟩,⟨Z1026,Z4742,Z1026,Z1026⟩,⟨Z1480,Z5356,Z1480,Z1480⟩,⟨(R (R Z2294 u112 112) u124 124),Z6322,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R u16 Z358 16),Z3654,Z7537,(R u16 Z358 16)⟩,⟨Z1139,(R Z4849 u96 96),Z1139,Z1139⟩,⟨(R (R Z1621 u96 96) u127 127),(R Z5487 u127 127),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u113 Z2555 113),Z6620,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3875,Z7663,(R u16 Z582 16)⟩,⟨(R Z1223 u56 56),(R Z4979 u90 90),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1876,(R (R Z5631 u90 90) u127 127),Z1876,Z1876⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6846,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u126 (R u109 Z3139 109) 126),Z7239,(R u70 (R u65 Z67 65) 70)⟩,⟨Z960,(R Z4440 u90 90),Z7849,Z960⟩,⟨Z1400,(R Z5257 u127 127),Z1400,Z1400⟩,⟨Z2155,(R (R (R Z5867 u112 112) u124 124) u127 127),Z2155,Z2155⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3527,Z7448,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1042,Z4777,Z1042,Z1042⟩,⟨Z1510,(R Z5389 u127 127),Z1510,Z1510⟩,⟨(R u109 Z2326 109),Z6384,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u70 Z391 70),Z3716,Z7584,(R u70 Z391 70)⟩,⟨Z1161,Z4870,Z1161,Z1161⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5518 u90 90) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),Z6751,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4007,Z7693,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1258,Z5006,Z1258,Z1258⟩,⟨(R u109 Z1924 109),(R (R Z5667 u96 96) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2816 120),Z6871,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3235 u64 64),Z7261,(R u65 Z127 65)⟩,⟨Z989,(R Z4564 u96 96),Z989,Z989⟩,⟨Z1420,(R Z5280 u112 112),Z1420,Z1420⟩,⟨(R u43 Z2222 43),Z6014,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z308,Z3574,Z7468,Z308⟩,⟨Z1084,(R Z4800 u90 90),Z1084,Z1084⟩,⟨(R u78 Z1553 78),(R Z5428 u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2495 49),Z6438,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3769,Z7608,(R Z480 u14 14)⟩,⟨Z1181,(R (R Z4897 u112 112) u127 127),Z1181,Z1181⟩,⟨Z1779,(R Z5554 u112 112),Z1779,Z1779⟩,⟨(R u120 Z2660 120),Z6791,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z767,Z4068,Z7735,Z767⟩,⟨(R (R Z1305 u81 81) u90 90),Z5030,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u70 Z1982 70),(R Z5720 u112 112),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2876 120),Z7103,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2956,Z7190,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4256,Z7778,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1326,(R Z5209 u90 90),Z1326,Z1326⟩,⟨Z2050,(R (R Z5774 u96 96) u112 112),Z2050,Z2050⟩⟩,⟨⟨Z176,Z3412,Z7412,Z176⟩,⟨Z1009,(R Z4672 u127 127),Z1009,Z1009⟩,⟨(R (R (R Z1462 u90 90) u96 96) u124 124),(R Z5327 u90 90),(R (R (R Z1462 u90 90) u96 96) u124 124),(R (R (R Z1462 u90 90) u96 96) u124 124)⟩,⟨(R u43 Z2243 43),Z6296,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z342,Z3617,Z7508,Z342⟩,⟨Z1125,(R Z4831 u90 90),Z1125,Z1125⟩,⟨Z1588,(R Z5467 u96 96),Z1588,Z1588⟩,⟨(R u49 Z2527 49),Z6538,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3847,Z7647,(R u107 Z547 107)⟩,⟨Z1201,Z4954,Z1201,Z1201⟩,⟨Z1856,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1856,Z1856⟩,⟨Z2731,Z6825,Z2731,Z2731⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3047 u124 124) u127 127),Z7221,Z35⟩,⟨Z928,Z4376,Z7803,Z928⟩,⟨Z1387,(R Z5236 u90 90),Z1387,Z1387⟩,⟨Z2082,Z5817,Z2082,Z2082⟩⟩,⟨⟨Z194,Z3500,Z7429,Z194⟩,⟨Z1030,(R Z4746 u112 112),Z1030,Z1030⟩,⟨Z1489,(R Z5372 u127 127),Z1489,Z1489⟩,⟨(R u45 Z2307 45),Z6333,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u16 Z362 16),Z3680,Z7562,(R u16 Z362 16)⟩,⟨Z1149,(R Z4854 u112 112),Z1149,Z1149⟩,⟨Z1627,(R Z5493 u127 127),Z1627,Z1627⟩,⟨Z2574,Z6646,Z2574,Z2574⟩⟩,⟨⟨Z605,Z3883,Z7669,Z605⟩,⟨(R Z1227 u56 56),(R Z4983 u90 90),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1881,(R (R Z5637 u90 90) u127 127),Z1881,Z1881⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6852,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u128 (R u126 Z3185 126) 128),Z7246,(R u65 Z71 65)⟩,⟨Z969,(R (R Z4468 u90 90) u127 127),Z969,Z969⟩,⟨Z1408,(R Z5263 u112 112),Z1408,Z1408⟩,⟨Z2178,Z5976,Z2178,Z2178⟩⟩,⟨⟨(R u70 Z285 70),Z3545,Z7453,(R u70 Z285 70)⟩,⟨Z1063,(R Z4783 u127 127),Z1063,Z1063⟩,⟨Z1516,(R Z5398 u112 112),Z1516,Z1516⟩,⟨(R u45 Z2331 45),Z6406,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z406,Z3735,Z7590,Z406⟩,⟨Z1165,Z4877,Z1165,Z1165⟩,⟨Z1742,Z5523,Z1742,Z1742⟩,⟨(R u113 Z2616 113),Z6760,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4016,Z7699,(R u109 Z659 109)⟩,⟨Z1275,(R Z5014 u96 96),Z1275,Z1275⟩,⟨(R u109 Z1936 109),(R Z5682 u112 112),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2823 120),Z7040,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩⟩,⟨⟨⟨Z141,Z3318,Z7274,Z141⟩,⟨Z993,(R (R Z4572 u96 96) u112 112),Z993,Z993⟩,⟨Z1424,(R Z5287 u112 112),Z1424,Z1424⟩,⟨(R u107 Z2226 107),Z6140,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z321,Z3582,Z7474,Z321⟩,⟨(R Z1093 u81 81),(R Z4808 u112 112),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1572,(R Z5436 u90 90),Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z6458,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3794,Z7614,(R u78 Z486 78)⟩,⟨Z1185,(R Z4924 u90 90),Z1185,Z1185⟩,⟨Z1784,(R Z5569 u124 124),Z1784,Z1784⟩,⟨(R u120 Z2667 120),Z6800,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4083 u96 96),Z7739,(R Z775 u80 80)⟩,⟨Z1310,(R Z5042 u112 112),Z1310,Z1310⟩,⟨Z2006,(R Z5738 u112 112),Z2006,Z2006⟩,⟨(R u128 (R u120 Z2881 120) 128),Z7116,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2968 u62 62),Z7194,(R u1 Z18 1)⟩,⟨Z896,(R Z4296 u112 112),Z7783,Z896⟩,⟨Z1330,(R Z5217 u112 112),Z1330,Z1330⟩,⟨Z2056,(R (R (R Z5782 u96 96) u112 112) u127 127),Z2056,Z2056⟩⟩,⟨⟨Z181,Z3434,Z7416,Z181⟩,⟨Z1018,(R (R Z4728 u124 124) u127 127),Z1018,Z1018⟩,⟨Z1466,(R Z5341 u90 90),Z1466,Z1466⟩,⟨(R u43 Z2247 43),Z6304,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z346,Z3632,Z7525,Z346⟩,⟨(R u70 Z1129 70),(R (R Z4837 u90 90) u127 127),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1592,Z5473,Z1592,Z1592⟩,⟨(R u49 Z2531 49),Z6552,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3859,Z7653,(R u107 Z556 107)⟩,⟨Z1206,Z4959,Z1206,Z1206⟩,⟨Z1863,(R Z5618 u90 90),Z1863,Z1863⟩,⟨(R (R Z2756 u56 56) u62 62),Z6837,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3075 u64 64),Z7225,(R u1 Z43 1)⟩,⟨(R (R Z933 u81 81) u90 90),Z4392,Z7819,(R (R Z933 u81 81) u90 90)⟩,⟨Z1391,(R Z5241 u90 90),Z1391,Z1391⟩,⟨(R u120 Z2094 120),(R Z5827 u127 127),(R u120 Z2094 120),(R u120 Z2094 120)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3506,Z7435,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1034,Z4769,Z1034,Z1034⟩,⟨Z1497,(R Z5376 u96 96),Z1497,Z1497⟩,⟨(R u45 Z2312 45),Z6342,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z372,Z3688,Z7570,Z372⟩,⟨Z1153,(R Z4860 u96 96),Z1153,Z1153⟩,⟨(R u16 Z1633 16),(R (R Z5507 u124 124) u127 127),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2578 49),Z6694,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z612 u80 80),Z3975,Z7676,(R Z612 u80 80)⟩,⟨(R u120 Z1234 120),(R (R Z4988 u90 90) u124 124),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1885,(R (R (R Z5644 u90 90) u112 112) u124 124),Z1885,Z1885⟩,⟨Z2802,Z6857,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z3191 126),Z7252,(R u1 Z100 1)⟩,⟨Z980,(R Z4504 u124 124),Z980,Z980⟩,⟨Z1412,(R Z5270 u96 96),Z1412,Z1412⟩,⟨Z2201,Z5990,Z2201,Z2201⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3551,Z7457,(R u78 (R u70 Z290 70) 78)⟩,⟨Z1068,(R Z4789 u96 96),Z1068,Z1068⟩,⟨Z1521,(R Z5405 u124 124),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6418,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,Z7598,(R u65 Z440 65)⟩,⟨Z1172,Z4883,Z1172,Z1172⟩,⟨Z1756,(R Z5542 u96 96),Z1756,Z1756⟩,⟨Z2636,Z6781,Z2636,Z2636⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4032 u112 112),Z7708,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1280,(R (R Z5020 u96 96) u127 127),Z1280,Z1280⟩,⟨Z1955,(R (R Z5701 u112 112) u127 127),Z1955,Z1955⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7070,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩⟩,⟨⟨⟨Z160,Z3326,Z7287,Z160⟩,⟨Z997,Z4596,Z997,Z997⟩,⟨Z1428,(R Z5297 u127 127),Z1428,Z1428⟩,⟨(R u107 Z2230 107),Z6176,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z325,Z3598,Z7479,Z325⟩,⟨Z1097,Z4815,Z1097,Z1097⟩,⟨Z1576,Z5443,Z1576,Z1576⟩,⟨(R u113 Z2511 113),Z6466,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3810,Z7623,(R u78 Z498 78)⟩,⟨Z1189,Z4931,Z1189,Z1189⟩,⟨(R u107 Z1818 107),(R (R Z5580 u112 112) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,Z6808,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z784 16),(R Z4104 u112 112),Z7752,(R u16 Z784 16)⟩,⟨Z1314,Z5193,Z1314,Z1314⟩,⟨Z2021,(R Z5754 u96 96),Z2021,Z2021⟩,⟨(R u128 (R u120 Z2886 120) 128),Z7137,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z2989 126),Z7202,(R u65 Z23 65)⟩,⟨Z904,(R Z4332 u96 96),Z7788,Z904⟩,⟨Z1362,Z5223,Z1362,Z1362⟩,⟨Z2064,(R Z5793 u124 124),Z2064,Z2064⟩⟩,⟨⟨Z186,Z3471,Z7420,Z186⟩,⟨Z1022,(R Z4738 u90 90),Z1022,Z1022⟩,⟨Z1472,(R (R Z5347 u90 90) u112 112),Z1472,Z1472⟩,⟨(R u43 Z2252 43),Z6312,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z350,Z3639,Z7532,Z350⟩,⟨(R u70 Z1135 70),Z4843,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1612,(R Z5480 u127 127),Z1612,Z1612⟩,⟨(R u113 Z2551 113),Z6586,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z565,Z3863,Z7657,Z565⟩,⟨Z1213,(R Z4966 u90 90),Z1213,Z1213⟩,⟨Z1870,(R Z5625 u90 90),Z1870,Z1870⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6842,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 Z3117 45),Z7230,(R u65 Z63 65)⟩,⟨Z944,(R Z4424 u90 90),Z7835,Z944⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5838 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3521,Z7442,(R u65 Z237 65)⟩,⟨Z1038,Z4773,Z1038,Z1038⟩,⟨Z1505,Z5382,Z1505,Z1505⟩,⟨(R u109 Z2322 109),Z6356,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u70 Z382 70),Z3707,Z7574,(R u70 Z382 70)⟩,⟨Z1157,(R (R Z4865 u96 96) u124 124),Z1157,Z1157⟩,⟨(R u16 Z1642 16),(R Z5512 u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2591 49),Z6741,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3992,Z7688,(R Z616 u80 80)⟩,⟨(R u120 Z1246 120),(R Z4999 u124 124),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1889,(R Z5662 u127 127),Z1889,Z1889⟩,⟨(R Z2809 u56 56),Z6863,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 Z3202 126),Z7257,(R u65 Z117 65)⟩,⟨(R Z984 u81 81),(R Z4544 u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1416,(R (R Z5276 u96 96) u127 127),Z1416,Z1416⟩,⟨(R Z2206 u110 110),Z6006,(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨(R u70 Z296 70),Z3559,Z7462,(R u70 Z296 70)⟩,⟨Z1076,Z4793,Z1076,Z1076⟩,⟨(R Z1541 u62 62),Z5419,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R Z2456 u64 64),Z6428,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z459,Z3763,Z7602,Z459⟩,⟨Z1177,(R Z4889 u112 112),Z1177,Z1177⟩,⟨Z1773,(R (R Z5548 u96 96) u124 124),Z1773,Z1773⟩,⟨(R Z2651 u56 56),Z6786,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z724,(R Z4048 u127 127),Z7723,Z724⟩,⟨Z1299,(R Z5024 u112 112),Z1299,Z1299⟩,⟨Z1975,(R Z5711 u96 96),Z1975,Z1975⟩,⟨(R u120 Z2872 120),Z7077,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨Z164,Z3352,Z7401,Z164⟩,⟨Z1001,Z4624,Z1001,Z1001⟩,⟨Z1432,Z5316,Z1432,Z1432⟩,⟨(R u107 Z2235 107),Z6196,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z331,Z3606,Z7484,Z331⟩,⟨Z1104,Z4820,Z1104,Z1104⟩,⟨Z1580,(R Z5453 u127 127),Z1580,Z1580⟩,⟨(R u113 Z2516 113),Z6478,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z512,Z3817,Z7633,Z512⟩,⟨Z1193,Z4938,Z1193,Z1193⟩,⟨(R u107 Z1830 107),(R (R Z5595 u90 90) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2708 113),Z6813,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4204 u90 90),Z7761,(R u16 Z794 16)⟩,⟨Z1318,Z5199,Z1318,Z1318⟩,⟨Z2035,(R (R Z5760 u96 96) u127 127),Z2035,Z2035⟩,⟨(R u113 Z2921 113),Z7141,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2946,Z7164,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4236 u112 112),Z7774,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1323,(R Z5205 u124 124),Z1323,Z1323⟩,⟨Z2047,(R (R Z5767 u96 96) u127 127),Z2047,Z2047⟩⟩,⟨⟨Z173,Z3388,Z7407,Z173⟩,⟨Z1006,Z4652,Z1006,Z1006⟩,⟨Z1447,Z5321,Z1447,Z1447⟩,⟨(R u107 Z2240 107),Z6220,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z336,Z3614,Z7502,Z336⟩,⟨(R Z1121 u6 6),(R (R Z4828 u90 90) u96 96),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1585,(R Z5464 u96 96),Z1585,Z1585⟩,⟨(R u49 Z2524 49),Z6518,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3825,Z7644,(R u43 Z532 43)⟩,⟨Z1198,(R Z4949 u124 124),Z1198,Z1198⟩,⟨Z1849,(R (R Z5609 u90 90) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2720 113),Z6822,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u43 Z3018 43),Z7216,(R u65 Z30 65)⟩,⟨Z921,(R Z4352 u112 112),Z7797,Z921⟩,⟨Z1383,(R Z5232 u124 124),Z1383,Z1383⟩,⟨Z2076,(R (R Z5808 u112 112) u124 124),Z2076,Z2076⟩⟩,⟨⟨Z191,Z3495,Z7426,Z191⟩,⟨Z1027,Z4743,Z1027,Z1027⟩,⟨Z1481,(R Z5358 u112 112),Z1481,Z1481⟩,⟨(R u45 Z2299 45),Z6328,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z359,Z3656,Z7542,Z359⟩,⟨(R u70 Z1140 70),Z4850,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R Z1622 u96 96) u127 127),Z5488,(R (R Z1622 u96 96) u127 127),(R (R Z1622 u96 96) u127 127)⟩,⟨(R u113 Z2556 113),Z6624,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z589,Z3880,Z7665,Z589⟩,⟨(R Z1224 u56 56),(R Z4980 u90 90),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1877,(R Z5632 u90 90),Z1877,Z1877⟩,⟨(R u120 Z2772 120),Z6849,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u126 (R u109 Z3141 109) 126),Z7240,(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,(R Z4444 u90 90),Z962,Z962⟩,⟨Z1401,(R Z5258 u96 96),Z1401,Z1401⟩,⟨Z2175,Z5903,Z2175,Z2175⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3531,Z7449,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1044,Z4778,Z1044,Z1044⟩,⟨Z1513,(R Z5392 u112 112),Z1513,Z1513⟩,⟨(R u109 Z2327 109),Z6388,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u70 Z392 70),Z3719,Z7586,(R u70 Z392 70)⟩,⟨Z1162,(R Z4871 u112 112),Z1162,Z1162⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5520 u90 90) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2612 113),Z6753,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4008,Z7694,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1260,(R Z5007 u112 112),Z1260,Z1260⟩,⟨(R u109 Z1925 109),(R (R Z5669 u96 96) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2817 120),Z6872,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3236 u64 64),Z7263,(R u65 Z128 65)⟩,⟨Z990,(R Z4568 u96 96),Z990,Z990⟩,⟨Z1421,(R Z5282 u124 124),Z1421,Z1421⟩,⟨(R u43 Z2223 43),Z6112,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z309,Z3575,Z7469,Z309⟩,⟨(R Z1089 u81 81),Z4802,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u126 Z1554 126),(R Z5432 u90 90),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2496 49),Z6440,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z481 u14 14),Z3773,Z7610,(R Z481 u14 14)⟩,⟨Z1182,(R (R Z4902 u124 124) u127 127),Z1182,Z1182⟩,⟨Z1780,(R Z5556 u124 124),Z1780,Z1780⟩,⟨(R u120 Z2661 120),Z6794,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4076,Z7736,(R Z772 u80 80)⟩,⟨(R Z1306 u81 81),(R Z5031 u112 112),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u70 Z1988 70),Z5726,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7105,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2960,Z7191,(R u1 Z12 1)⟩,⟨Z883,(R Z4263 u90 90),Z7779,Z883⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨Z2051,(R (R Z5776 u96 96) u124 124),Z2051,Z2051⟩⟩,⟨⟨Z177,Z3417,Z7413,Z177⟩,⟨Z1015,(R Z4676 u112 112),Z1015,Z1015⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5330 u96 96),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2244 43),Z6298,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z343,Z3618,Z7510,Z343⟩,⟨Z1126,(R Z4832 u90 90),Z1126,Z1126⟩,⟨Z1589,(R (R Z5468 u96 96) u112 112),Z1589,Z1589⟩,⟨(R u49 Z2528 49),Z6540,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3848,Z7648,(R u107 Z548 107)⟩,⟨Z1202,Z4955,Z1202,Z1202⟩,⟨Z1858,(R (R (R Z5614 u90 90) u96 96) u124 124),Z1858,Z1858⟩,⟨Z2734,Z6827,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3067,Z7222,(R u1 Z37 1)⟩,⟨(R (R Z930 u81 81) u90 90),Z4380,Z7804,(R (R Z930 u81 81) u90 90)⟩,⟨Z1388,(R (R Z5237 u90 90) u96 96),Z1388,Z1388⟩,⟨(R u120 Z2085 120),(R Z5822 u127 127),(R u120 Z2085 120),(R u120 Z2085 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3501,Z7430,(R u1 Z206 1)⟩,⟨Z1031,(R Z4748 u124 124),Z1031,Z1031⟩,⟨Z1490,(R Z5373 u96 96),Z1490,Z1490⟩,⟨(R u45 Z2309 45),Z6334,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z363,Z3682,Z7567,Z363⟩,⟨Z1150,(R Z4856 u124 124),Z1150,Z1150⟩,⟨(R u16 Z1628 16),(R Z5494 u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2575,Z6654,Z2575,Z2575⟩⟩,⟨⟨Z606,Z3884,Z7671,Z606⟩,⟨Z1228,(R Z4984 u90 90),Z1228,Z1228⟩,⟨Z1882,(R (R Z5638 u90 90) u112 112),Z1882,Z1882⟩,⟨(R u126 Z2778 126),Z6853,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨Z88,(R u128 (R u126 Z3186 126) 128),Z7248,Z88⟩,⟨Z970,(R Z4476 u96 96),Z970,Z970⟩,⟨Z1409,(R Z5267 u127 127),Z1409,Z1409⟩,⟨Z2195,Z5978,Z2195,Z2195⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3546,Z7454,(R u78 (R u70 Z287 70) 78)⟩,⟨Z1064,Z4784,Z1064,Z1064⟩,⟨Z1517,(R Z5400 u124 124),Z1517,Z1517⟩,⟨(R u45 Z2334 45),Z6410,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3739,Z7593,(R u1 Z414 1)⟩,⟨Z1166,(R Z4878 u112 112),Z1166,Z1166⟩,⟨Z1748,(R Z5532 u96 96),Z1748,Z1748⟩,⟨(R u113 Z2617 113),Z6762,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4020,Z7700,(R u109 Z660 109)⟩,⟨Z1276,(R Z5015 u96 96),Z1276,Z1276⟩,⟨Z1939,(R Z5688 u112 112),Z1939,Z1939⟩,⟨Z2832,Z7044,Z2832,Z2832⟩⟩⟩,⟨⟨⟨Z156,Z3320,Z7279,Z156⟩,⟨Z994,(R (R Z4580 u96 96) u124 124),Z994,Z994⟩,⟨Z1425,(R Z5291 u127 127),Z1425,Z1425⟩,⟨(R u107 Z2227 107),Z6156,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z322,Z3585,Z7475,Z322⟩,⟨(R Z1094 u81 81),(R Z4810 u124 124),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1573,(R Z5437 u90 90),Z1573,Z1573⟩,⟨(R u113 Z2507 113),Z6460,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z489,Z3795,Z7618,Z489⟩,⟨Z1186,Z4926,Z1186,Z1186⟩,⟨(R u43 Z1789 43),(R Z5571 u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2670,Z6801,Z2670,Z2670⟩⟩,⟨⟨Z776,(R Z4084 u96 96),Z7742,Z776⟩,⟨Z1311,(R Z5044 u124 124),Z1311,Z1311⟩,⟨Z2017,(R (R Z5744 u112 112) u124 124),Z2017,Z2017⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7119,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2971 u62 62),Z7196,(R u65 Z19 65)⟩,⟨Z898,(R Z4304 u124 124),Z7784,Z898⟩,⟨Z1333,(R Z5219 u124 124),Z1333,Z1333⟩,⟨Z2058,(R (R (R Z5787 u96 96) u124 124) u127 127),Z2058,Z2058⟩⟩,⟨⟨Z182,Z3437,Z7417,Z182⟩,⟨Z1019,Z4734,Z1019,Z1019⟩,⟨Z1467,(R (R Z5342 u90 90) u96 96),Z1467,Z1467⟩,⟨(R u43 Z2248 43),Z6306,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z347,Z3633,Z7526,Z347⟩,⟨Z1130,Z4838,Z1130,Z1130⟩,⟨Z1593,Z5474,Z1593,Z1593⟩,⟨(R u49 Z2532 49),Z6564,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3860,Z7654,(R u107 Z557 107)⟩,⟨Z1207,Z4960,Z1207,Z1207⟩,⟨Z1864,(R (R Z5620 u90 90) u112 112),Z1864,Z1864⟩,⟨(R Z2757 u56 56),Z6839,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3077 u64 64),Z7227,(R u1 Z44 1)⟩,⟨(R (R Z934 u81 81) u90 90),(R Z4404 u112 112),Z7823,(R (R Z934 u81 81) u90 90)⟩,⟨Z1392,(R (R Z5242 u90 90) u112 112),Z1392,Z1392⟩,⟨(R Z2097 u112 112),(R (R Z5829 u112 112) u124 124),(R Z2097 u112 112),(R Z2097 u112 112)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3512,Z7436,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1035,Z4770,Z1035,Z1035⟩,⟨Z1500,(R (R Z5377 u96 96) u112 112),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6344,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u16 Z373 16),Z3691,Z7571,(R u16 Z373 16)⟩,⟨Z1154,(R Z4861 u96 96),Z1154,Z1154⟩,⟨Z1636,(R Z5509 u90 90),Z1636,Z1636⟩,⟨(R u49 Z2579 49),Z6696,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3976,Z7678,(R Z613 u80 80)⟩,⟨(R u120 Z1237 120),(R (R Z4990 u90 90) u127 127),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1886,(R (R (R Z5646 u90 90) u112 112) u127 127),Z1886,Z1886⟩,⟨Z2803,Z6858,Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u128 (R u126 Z3195 126) 128),Z7253,(R u1 Z102 1)⟩,⟨Z981,(R Z4516 u96 96),Z981,Z981⟩,⟨Z1413,(R Z5271 u96 96),Z1413,Z1413⟩,⟨(R Z2202 u110 110),Z5992,(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3553,Z7458,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1070,Z4790,Z1070,Z1070⟩,⟨Z1524,(R (R Z5409 u112 112) u124 124),Z1524,Z1524⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6420,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3760,Z7599,(R u65 Z446 65)⟩,⟨Z1173,(R Z4884 u112 112),Z1173,Z1173⟩,⟨Z1768,(R Z5543 u96 96),Z1768,Z1768⟩,⟨Z2648,Z6783,Z2648,Z2648⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z4039 u124 124),Z7710,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1292,Z5021,Z1292,Z1292⟩,⟨(R Z1965 u6 6),(R Z5708 u96 96),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u120 Z2869 120),Z7072,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨Z161,Z3327,Z7288,Z161⟩,⟨Z998,(R Z4604 u112 112),Z998,Z998⟩,⟨Z1429,(R Z5298 u112 112),Z1429,Z1429⟩,⟨(R u107 Z2232 107),Z6182,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z328,Z3599,Z7480,Z328⟩,⟨Z1099,(R Z4816 u96 96),Z1099,Z1099⟩,⟨Z1577,(R Z5444 u96 96),Z1577,Z1577⟩,⟨(R u113 Z2512 113),Z6472,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z500,Z3811,Z7625,Z500⟩,⟨Z1190,(R Z4932 u112 112),Z1190,Z1190⟩,⟨(R u107 Z1819 107),(R Z5587 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),Z6809,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4112 u124 124),Z7755,(R u16 Z785 16)⟩,⟨Z1315,(R Z5195 u90 90),Z1315,Z1315⟩,⟨Z2022,(R Z5755 u96 96),Z2022,Z2022⟩,⟨(R u120 Z2889 120),Z7138,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2996 u90 90) u124 124),Z7206,(R u65 Z24 65)⟩,⟨Z905,Z4336,Z7789,Z905⟩,⟨Z1365,Z5224,Z1365,Z1365⟩,⟨Z2067,(R Z5795 u127 127),Z2067,Z2067⟩⟩,⟨⟨Z187,Z3488,Z7421,Z187⟩,⟨Z1023,Z4739,Z1023,Z1023⟩,⟨Z1473,(R (R Z5349 u90 90) u124 124),Z1473,Z1473⟩,⟨(R u107 Z2270 107),Z6314,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z351,Z3641,Z7533,Z351⟩,⟨Z1136,(R Z4844 u112 112),Z1136,Z1136⟩,⟨Z1615,Z5481,Z1615,Z1615⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3864,Z7658,(R u16 Z576 16)⟩,⟨Z1215,(R Z4969 u96 96),Z1215,Z1215⟩,⟨Z1873,(R Z5626 u90 90),Z1873,Z1873⟩,⟨(R u120 Z2763 120),Z6843,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z3119 45),Z7234,(R u65 Z64 65)⟩,⟨Z957,(R Z4428 u90 90),Z7837,Z957⟩,⟨Z1397,(R Z5248 u96 96),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5844 u112 112) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3522,Z7444,(R u65 Z239 65)⟩,⟨Z1039,(R Z4774 u96 96),Z1039,Z1039⟩,⟨Z1506,Z5383,Z1506,Z1506⟩,⟨(R u109 Z2323 109),Z6364,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u70 Z383 70),Z3708,Z7576,(R u70 Z383 70)⟩,⟨Z1158,(R (R Z4867 u96 96) u127 127),Z1158,Z1158⟩,⟨(R Z1647 u64 64),(R Z5513 u90 90),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2602 113),Z6742,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3996,Z7690,(R Z617 u80 80)⟩,⟨(R Z1248 u96 96),(R Z5002 u96 96),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z1890,(R Z5663 u96 96),Z1890,Z1890⟩,⟨(R Z2810 u56 56),Z6865,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u126 (R Z3209 u110 110) 126),Z7258,(R u65 Z118 65)⟩,⟨(R Z985 u81 81),(R Z4552 u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1417,Z5277,Z1417,Z1417⟩,⟨(R u43 Z2212 43),Z6008,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z300,Z3564,Z7463,Z300⟩,⟨Z1077,(R Z4794 u112 112),Z1077,Z1077⟩,⟨(R (R Z1543 u14 14) u62 62),Z5420,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u49 Z2490 49),Z6430,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z469,Z3764,Z7603,Z469⟩,⟨Z1178,(R Z4891 u124 124),Z1178,Z1178⟩,⟨Z1774,(R (R Z5550 u96 96) u127 127),Z1774,Z1774⟩,⟨Z2652,Z6787,Z2652,Z2652⟩⟩,⟨⟨(R u16 Z732 16),Z4056,Z7728,(R u16 Z732 16)⟩,⟨(R (R Z1301 u81 81) u90 90),(R Z5026 u124 124),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u70 Z1976 70),(R (R Z5712 u96 96) u112 112),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2873 120),Z7078,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨Z165,Z3353,Z7402,Z165⟩,⟨Z1002,Z4628,Z1002,Z1002⟩,⟨Z1433,(R Z5317 u96 96),Z1433,Z1433⟩,⟨(R u107 Z2236 107),Z6204,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z332,Z3608,Z7490,Z332⟩,⟨Z1106,(R Z4821 u112 112),Z1106,Z1106⟩,⟨Z1581,(R Z5454 u96 96),Z1581,Z1581⟩,⟨(R u113 Z2518 113),Z6480,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3818,Z7634,(R u43 Z519 43)⟩,⟨Z1194,(R Z4939 u90 90),Z1194,Z1194⟩,⟨Z1833,(R (R Z5598 u90 90) u96 96),Z1833,Z1833⟩,⟨(R u113 Z2713 113),Z6814,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4216 u96 96),Z7764,(R u16 Z795 16)⟩,⟨Z1319,Z5200,Z1319,Z1319⟩,⟨Z2038,(R Z5761 u96 96),Z2038,Z2038⟩,⟨(R u113 Z2928 113),Z7143,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38753 ok38753)
