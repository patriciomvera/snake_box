import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s33476 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1143997877564981272) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 704540) (lf 15100813457) (lf 15100813457)) (node (lf 44535388921925) (lf 8412634131997808754742) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762365821102) (lf 6272568601973985820684) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6198790635083801870468) (lf 15033491552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 918826688061177896) (lf 128104447385737) (lf 128104447385737)) (node (lf 6107619411) (lf 1080980466318344264) (lf 6107619411) (lf 6107619411)) (node (lf 208915397509228) (lf 7305631310497920057364) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14027071633) (lf 1026937272601968724) (lf 14027071633) (lf 14027071633)) (node (lf 16174686353) (lf 119852807815212) (lf 16174686353) (lf 16174686353)) (node (lf 15101288655) (lf 1117024657037197398) (lf 15101288655) (lf 15101288655)) (node (lf 3211569) (lf 7305631313796454940698) (lf 3211569) (lf 3211569))) (node (node (lf 5972959257) (lf 123155503644696) (lf 5972959257) (lf 5972959257)) (node (lf 14161584323) (lf 704584) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365787955366) (lf 6272568599774962565128) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3506533) (lf 7674755370644922777670) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204359) (lf 92368305225768) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 128649974579228) (lf 1351717) (lf 1351717)) (node (lf 112713499443340) (lf 8855446061760190873654) (lf 112713499443340) (lf 112713499443340)) (node (lf 974965) (lf 6125039685380314759180) (lf 974965) (lf 974965))) (node (node (lf 42334217707533) (lf 17046683659) (lf 42334217707533) (lf 42334217707533)) (node (lf 128654538793098) (lf 8412670153098246389800) (lf 128654538793098) (lf 128654538793098)) (node (lf 117112149942421) (lf 1080989262411497544) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 7969885233938512265236) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 139647305891926) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 1080980466318344236) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556769312) (lf 9372026982006338224234) (lf 193520556769312) (lf 193520556769312)) (node (lf 3309887) (lf 7674737335355692335136) (lf 3309887) (lf 3309887))) (node (node (lf 972865490711117960) (lf 1026904284635545624) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125907840311491) (lf 14227783764) (lf 125907840311491) (lf 125907840311491)) (node (lf 1925227) (lf 6493992579054663139336) (lf 1925227) (lf 1925227)) (lf 3506545))) (node (node (node (lf 4630618117) (lf 100064886702124) (lf 4630618117) (lf 4630618117)) (node (lf 10846928731713944436742) (lf 1117024657037197340) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1695943) (lf 136347495497786) (lf 1695943) (lf 1695943)) (node (lf 1859795) (lf 1044928581433901068) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 9328721978) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 9371972902526925963304) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348761) (lf 9150611993433217990732) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162391) (lf 7674566193072293806102) (lf 3162391) (lf 3162391))) (node (node (lf 30238650343447) (lf 1144042957541720170) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576050203) (lf 1144039658134208556) (lf 34638576050203) (lf 34638576050203)) (node (lf 1925347) (lf 891802894427799588) (lf 1925347) (lf 1925347)) (node (lf 3457357) (lf 7453376408669798318116) (lf 3457357) (lf 3457357))) (node (node (lf 1279039888305635340) (lf 8855392002071987912728) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12027664488512300269574) (lf 125358956118106) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742797) (lf 7969786148149640167432) (lf 7315742797) (lf 7315742797)) (lf 3416479))) (node (node (node (lf 581639) (lf 12214951990) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 116559507521576) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353743) (lf 1144039658134208570) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130743) (lf 7969669061156398088212) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 128652189450312) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 918834384642424876) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026649) (lf 9150611997831264501844) (lf 136903762026649) (lf 136903762026649)) (node (lf 3244321) (lf 7674701301061115166742) (lf 3244321) (lf 3244321))) (node (node (lf 819742003801809030) (lf 9150341748868272947224) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (node (lf 125909249589412) (lf 7674476113383164837896) (lf 125909249589412) (lf 125909249589412)) (node (lf 3391835) (lf 1044949473899970598) (lf 3391835) (lf 3391835))) (node (node (lf 1302683) (lf 1008898681950502940) (lf 1302683) (lf 1302683)) (node (lf 99740291179273090748661770) (lf 139653681234026) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 5682263784414951669772) (lf 16175194347) (lf 16175194347)) (lf 83571943768088)))) (node (node (node (node (lf 155659) (lf 1105948) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 15704342556) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531386436) (lf 9371864823832450269238) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1657386792662171728) (lf 7674521151578461880332) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 756688309946753158) (lf 15704342535) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1044928033423917192) (lf 1008898681950765096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14698569923) (lf 125351037157448) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884832141374) (lf 6272631656766815633428) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1543675923) (lf 1117009263874179083) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 131948912115756) (lf 12282388627) (lf 12282388627)) (node (lf 17114603679) (lf 9150612001129799385178) (lf 17114603679) (lf 17114603679)) (node (lf 3211577) (lf 6125057707475405668378) (lf 3211577) (lf 3211577))) (node (node (lf 119307280507029) (lf 136349643374616) (lf 119307280507029) (lf 119307280507029)) (node (lf 15235342531) (lf 15704342600) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365385072806) (lf 7674521149379438624776) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3441003) (lf 7969930299621600002122) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 819747500218302504) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 116554004594716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 8855464076158700388406) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 7305631306099873546252) (lf 1007735) (lf 1007735))) (node (node (lf 79174300680324) (lf 954863185889493046) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926672416811) (lf 1026913080728797224) (lf 59926672416811) (lf 59926672416811)) (node (lf 117112082825364) (lf 1117021358502264904) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227913) (lf 5903651740395191353366) (lf 3227913) (lf 3227913))) (node (node (lf 46731190509587) (lf 1117012563684425818) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220161174) (lf 125351037157420) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272225) (lf 666609718919331852) (lf 15101272225) (lf 15101272225)) (node (lf 3211591) (lf 7305658340891777351716) (lf 3211591) (lf 3211591))) (node (node (lf 50031738707987) (lf 83568655663128) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840311429) (lf 128657088397396) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288176133265261609002) (lf 7674584199774221926408) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506547))) (node (node (node (lf 10000343173) (lf 116557561364524) (lf 10000343173) (lf 10000343173)) (node (lf 11342766243) (lf 918826688060948520) (lf 11342766243) (lf 11342766243)) (node (lf 53331750412361) (lf 1053958868151468090) (lf 53331750412361) (lf 53331750412361)) (node (lf 991349) (lf 7674728317161321299980) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 128652189450298) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 589868) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332425) (lf 9150666036628746534988) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293463) (lf 6272631657866327261206) (lf 3293463) (lf 3293463))) (node (node (lf 84022336846697872777953286) (lf 756688302966538264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104749883086422042) (lf 1117024657037197356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 936842188833816618) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 1044949473765752868) (lf 3244369) (lf 3244369))) (node (node (lf 2214846491) (lf 1026904284635775000) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 139652607492186) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194605) (lf 7453367386077380771848) (lf 7584194605) (lf 7584194605)) (lf 3539325))) (node (node (node (lf 1630343) (lf 589835) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 125355600674856) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353681) (lf 1144050653250650170) (lf 132506252353681) (lf 132506252353681)) (node (lf 2039929) (lf 6272586620770541846548) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 136348770959432) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 1008906378532012076) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354006204568) (lf 9372026969911710318676) (lf 136354006204568) (lf 136354006204568)) (node (lf 3211559) (lf 7674728322658879438870) (lf 3211559) (lf 3211559))) (node (node (lf 1677910037) (lf 83568655433752) (lf 1677910037) (lf 1677910037)) (node (lf 1144019320927797406) (lf 13690830906) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15638225063) (lf 5682263782215928414216) (lf 15638225063) (lf 15638225063)) (node (lf 3539291) (lf 1044946175633473578) (lf 3539291) (lf 3539291))) (node (node (lf 1318945) (lf 360476) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 981884780365168694) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114734831) (lf 6272559594774731063308) (lf 17114734831) (lf 17114734831)) (lf 819738704393715736)))) (node (node (node (node (lf 548883) (lf 9328721948) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 100060390408220) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 9371900852629469298742) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074417) (lf 6272586616372495335436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 352267) (lf 16107233392) (lf 352267) (lf 352267)) (node (lf 32438747504683) (lf 7822338313941447966760) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 139646433149000) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783935) (lf 1044926382947483668) (lf 17114783935) (lf 17114783935))) (node (node (lf 10134659219) (lf 123154362794070) (lf 10134659219) (lf 10134659219)) (node (lf 4228309015) (lf 1026932871938015276) (lf 4228309015) (lf 4228309015)) (node (lf 123159933730974) (lf 9150612004428334268512) (lf 123159933730974) (lf 123159933730974)) (node (lf 3359035) (lf 1044942876024799258) (lf 3359035) (lf 3359035))) (node (node (lf 88520954912905) (lf 7822239225953552613400) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530236715075) (lf 116561923440716) (lf 55530236715075) (lf 55530236715075)) (node (lf 16712081641) (lf 1044919785072312328) (lf 16712081641) (lf 16712081641)) (lf 3285391))) (node (node (node (lf 1597603) (lf 1026913083346157608) (lf 1597603) (lf 1597603)) (node (lf 125355601207458) (lf 128649974693916) (lf 125355601207458) (lf 125355601207458)) (node (lf 7449731143) (lf 9372026953419035902006) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 7969732107153134878732) (lf 1007715) (lf 1007715))) (node (node (lf 253969) (lf 1008906381418037302) (lf 253969) (lf 253969)) (node (lf 11068532859376786292772) (lf 8265123222106065813544) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12618104419557713788950) (lf 8855392030659290234956) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244301) (lf 7010456384819777716246) (lf 3244301) (lf 3244301))) (node (node (lf 117108257235077) (lf 1080987064931844192) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120623145) (lf 1008926169741606956) (lf 8120623145) (lf 8120623145)) (node (lf 1859683) (lf 936825696562053132) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 7969759141945038684196) (lf 3342663) (lf 3342663))) (node (node (lf 119857371897994) (lf 1116976278525247512) (lf 119857371897994) (lf 119857371897994)) (node (lf 1026932878448541828) (lf 14630469718) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 129207851638955) (lf 7010510420318724866056) (lf 129207851638955) (lf 129207851638955)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 125353654517804) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 1053934678895329320) (lf 11745419427) (lf 11745419427)) (node (lf 62127843418185) (lf 131948912230458) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523817079) (lf 7969930265536739541004) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 116557292929096) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 14630469676) (lf 11879702695) (lf 11879702695)) (node (lf 48933972287513) (lf 1053958868151484500) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293467) (lf 6494001593950499291158) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279781031942) (lf 83568655302680) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705583) (lf 12214403126) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 127557308473424) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424597) (lf 7305703377987562766374) (lf 3424597) (lf 3424597))) (node (node (lf 4228112411) (lf 8412697165899917639704) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 136354475212896) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999)) (lf 3441023))) (node (node (node (lf 79791760533807327459983364) (lf 14228185172) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824421) (lf 139649252048936) (lf 97318121824421) (lf 97318121824421)) (node (lf 8855446076609906966672) (lf 1026932871938015304) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712122600) (lf 7674539170375017906196) (lf 16712122600) (lf 16712122600))) (node (node (lf 9731940489) (lf 1053954472319729740) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 1144014369366392876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558312547387064394) (lf 1026943867054456918) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3326247) (lf 7969930271034297679894) (lf 3326247) (lf 3326247))) (node (node (lf 1677910025) (lf 1116976278525018136) (lf 1677910025) (lf 1677910025)) (node (lf 1450145) (lf 15033172026) (lf 1450145) (lf 1450145)) (node (lf 16577798343) (lf 7231790284410349322248) (lf 16577798343) (lf 16577798343)) (node (lf 3440993) (lf 7674737355146901635140) (lf 3440993) (lf 3440993))) (node (node (lf 10625473221738958618640) (lf 5771722780) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129207314784459) (lf 100061330079798) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735727) (lf 7305577262904345001996) (lf 140203907735727) (lf 140203907735727)) (lf 954846689523597323)))) (node (node (node (node (lf 1138821) (lf 125353654517788) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 128649974464540) (lf 15235080355) (lf 15235080355)) (node (lf 114362968260804) (lf 1116992771199778870) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507124957360) (lf 7453178237092054122508) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1400971) (lf 16644104312) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 8633995053186144632872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308434414017740820) (lf 1026943867054456904) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 7305793440084505690132) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 131950455947350) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 1144026463994478636) (lf 105015642841239) (lf 105015642841239)) (node (lf 139652608147614) (lf 9150639028225121796196) (lf 139652608147614) (lf 139652608147614)) (node (lf 3506491) (lf 1044926383752790048) (lf 3506491) (lf 3506491))) (node (node (lf 720660063086346376) (lf 8633895965198249279512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55531042054213) (lf 128656551526476) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789388457) (lf 7674566185375712411656) (lf 132506789388457) (lf 132506789388457)) (lf 3408241))) (node (node (node (lf 1409359877) (lf 1116985075893731368) (lf 1409359877) (lf 1409359877)) (node (lf 125355601207428) (lf 1053965465221333020) (lf 125355601207428) (lf 125355601207428)) (node (lf 16040730831) (lf 5771952186) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 7010528436916257636364) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 385055) (lf 1053942377691824182) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 8855446054063609479208) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 8412724216084984234060) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 6272613643467817746454) (lf 3260687) (lf 3260687))) (node (node (lf 954846693886673028) (lf 1080989264223535204) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 171531867439144) (lf 1117015860944044076) (lf 171531867439144) (lf 171531867439144)) (node (lf 1876195) (lf 765696606900404250) (lf 1876195) (lf 1876195)) (node (lf 3244363) (lf 1044939578160955428) (lf 3244363) (lf 3244363))) (node (node (lf 18143888236557) (lf 9150503878454858579992) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 16107044950) (lf 1630279) (lf 1630279)) (node (lf 129207784521898) (lf 7969741112153366380552) (lf 129207784521898) (lf 129207784521898)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 136347495268359) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (node (lf 101553901283135817486237712) (lf 1144034160575987770) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 5903633724897170210836) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 119856096297032) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 16107044908) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 9150566961834990714964) (lf 66526963769369) (lf 66526963769369)) (node (lf 3490077) (lf 7010528442413815775254) (lf 3490077) (lf 3490077))) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732696719070564040734) (lf 119858981978166) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 128108474179749) (lf 5682227753418909384712) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408215) (lf 1044939578295173158) (lf 3408215) (lf 3408215))) (node (node (lf 12819112095) (lf 9372062965723380514840) (lf 12819112095) (lf 12819112095)) (node (lf 12101460473106039078920) (lf 136354743648356) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826572574767) (lf 7969930263337716285448) (lf 69826572574767) (lf 69826572574767)) (lf 100064886702087))) (node (node (node (lf 84122371432581) (lf 704523) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104984289447) (lf 1026913080728567848) (lf 128104984289447) (lf 128104984289447)) (node (lf 5839167571) (lf 981901273039798344) (lf 5839167571) (lf 5839167571)) (node (lf 1007723) (lf 6125039689778361270292) (lf 1007723) (lf 1007723))) (node (node (lf 10805715081) (lf 116557561380948) (lf 10805715081) (lf 10805715081)) (node (lf 16174686383) (lf 131948912001068) (lf 16174686383) (lf 16174686383)) (node (lf 14698569883) (lf 1117018059967332438) (lf 14698569883) (lf 14698569883)) (node (lf 3260715) (lf 6125039693076896153626) (lf 3260715) (lf 3260715))) (node (node (lf 1677893641) (lf 112160387203096) (lf 1677893641) (lf 1677893641)) (node (lf 5033730115) (lf 16643981370) (lf 5033730115) (lf 5033730115)) (node (lf 16577847463) (lf 1044916486537379848) (lf 16577847463) (lf 16577847463)) (node (lf 3375461) (lf 7969930296323065118788) (lf 3375461) (lf 3375461))) (node (node (lf 15100813471) (lf 12214255644) (lf 15100813471) (lf 15100813471)) (node (lf 8634004080183119200394) (lf 1053942375476953142) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485263) (lf 1044916486805815308) (lf 140203773485263) (lf 140203773485263)) (lf 1008889888475185176))))) (node (node (node (node (node (lf 155653) (lf 2953019399) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 14630469660) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388921869) (lf 8633995060882726027318) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 6493929530858903093260) (lf 1974385) (lf 1974385))) (node (node (lf 684626317392527492) (lf 15033524320) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128104984289417) (lf 954855485617012776) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698586323) (lf 1117009263874179144) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 7674566191972782178324) (lf 2089087) (lf 2089087))) (node (node (lf 14027202705) (lf 1053958870366240852) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026295952) (lf 123151745351724) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 17114603739) (lf 1144046255204073558) (lf 17114603739) (lf 17114603739)) (node (lf 3244337) (lf 7674566195271317061658) (lf 3244337) (lf 3244337))) (node (node (lf 5972893705) (lf 125354526933016) (lf 5972893705) (lf 5972893705)) (node (lf 15235326147) (lf 14630469704) (lf 15235326147) (lf 15235326147)) (node (lf 1071984269831225510) (lf 6493929528659879837704) (lf 1071984269831225510) (lf 1071984269831225510)) (node (lf 3539301) (lf 7969930297422576746566) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335431) (lf 11275395112) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 136347495497756) (lf 55528357404707) (lf 55528357404707)) (node (lf 114362968211596) (lf 9150593966940080570422) (lf 114362968211596) (lf 114362968211596)) (node (lf 958563) (lf 6272613637970259607564) (lf 958563) (lf 958563))) (node (node (lf 42334217805837) (lf 17046790270) (lf 42334217805837) (lf 42334217805837)) (node (lf 128654337392778) (lf 9150539916047970631720) (lf 128654337392778) (lf 128654337392778)) (node (lf 119311307415701) (lf 1117018059967332424) (lf 119311307415701) (lf 119311307415701)) (node (lf 3482023) (lf 7674755343157132083220) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 1008926172627337306) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1117009263874179116) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556703776) (lf 9372063010803357253738) (lf 193520556703776) (lf 193520556703776)) (node (lf 3350935) (lf 7969930276531855818784) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1053925882802421784) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 119860995244116) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030211084331) (lf 7231862342004387381256) (lf 61030211084331) (lf 61030211084331)) (lf 3359091))) (node (node (node (lf 2483200005) (lf 9328607276) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012546469894) (lf 1144046255204073500) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 16040714439) (lf 1053954470104891450) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7969786150348663422988) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 119856096297018) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 9372062974519473537064) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882121) (lf 9371972922318135263308) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 7969714098252183502870) (lf 3211543) (lf 3211543))) (node (node (lf 47830836387863) (lf 1117024658312331376) (lf 47830836387863) (lf 47830836387863)) (node (lf 32439015923739) (lf 1080992560946429996) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859779) (lf 936838890701586468) (lf 1859779) (lf 1859779)) (node (lf 3490125) (lf 7674737337554715590692) (lf 3490125) (lf 3490125))) (node (node (lf 1279038238836817932) (lf 9150539907251877609496) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 113263053914246) (lf 128657491050586) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315742765) (lf 1044931879700398088) (lf 7315742765) (lf 7315742765)) (lf 3441021))) (node (node (node (lf 1122439) (lf 475147) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 11274993704) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353741) (lf 1117021358502264890) (lf 132506252353741) (lf 132506252353741)) (node (lf 2089207) (lf 1044917586854330388) (lf 2089207) (lf 2089207))) (node (node (lf 5435957261) (lf 131948912115719) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 954863182198259756) (lf 1450033) (lf 1450033)) (node (lf 136904298930329) (lf 9371972926716181774420) (lf 136904298930329) (lf 136904298930329)) (node (lf 3277089) (lf 1044939577221431318) (lf 3277089) (lf 3277089))) (node (node (lf 819742003734659206) (lf 10200907800) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325167) (lf 136351656640566) (lf 17114325167) (lf 17114325167)) (node (lf 127558718357668) (lf 7969624018563054534664) (lf 127558718357668) (lf 127558718357668)) (node (lf 3440987) (lf 7969786166841337839658) (lf 3440987) (lf 3440987))) (node (node (lf 12819095703) (lf 1026913080728420380) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385855918090) (lf 136355548954736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203907735787) (lf 5903624713299868942348) (lf 140203907735787) (lf 140203907735787)) (lf 83572212203544)))) (node (node (node (node (lf 286731) (lf 229387) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 16107044892) (lf 2886000675) (lf 2886000675)) (node (lf 12249124497688531386380) (lf 954863182332723254) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1657386792662171696) (lf 1044917586317459468) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1138699) (lf 15704580202) (lf 1138699) (lf 1138699)) (node (lf 1044931881915957384) (lf 1026913080728682536) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14698569875) (lf 128649974693960) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884832075838) (lf 6493992585651732906004) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1812111379) (lf 1117009265149542484) (lf 1812111379) (lf 1812111379)) (node (lf 100067571941522) (lf 136347495497772) (lf 100067571941522) (lf 100067571941522)) (node (lf 17114554575) (lf 9372026973210245202010) (lf 17114554575) (lf 17114554575)) (node (lf 3227961) (lf 1044925283838492698) (lf 3227961) (lf 3227961))) (node (node (lf 88520954929289) (lf 139648178307096) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161633475) (lf 16107044936) (lf 14161633475) (lf 14161633475)) (node (lf 16175145189) (lf 7969669054559328321544) (lf 16175145189) (lf 16175145189)) (node (lf 3457387) (lf 1044953874765119568) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 92368037019688) (lf 1597579) (lf 1597579)) (node (lf 125905424130211) (lf 981901273039798300) (lf 125905424130211) (lf 125905424130211)) (node (lf 7449747535) (lf 9150611981338590085174) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7674566187574735667212) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 100064886964278) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 24741897609229) (lf 1053934678895673384) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761551593620) (lf 1117024657037197384) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260681) (lf 6051225692985136201750) (lf 3260681) (lf 3260681))) (node (node (lf 46731190542357) (lf 1144034161448697946) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 131948912230444) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101206689) (lf 675616917771436044) (lf 15101206689) (lf 15101206689)) (node (lf 3227975) (lf 7674593222366639472676) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897410068490) (lf 1008889885857742872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182341) (lf 131955623329876) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288167125515646877738) (lf 7969732104954111623176) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 9328836652) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 92364748455976) (lf 100617059377319) (lf 100617059377319)) (node (lf 62127843434569) (lf 1117009263874179130) (lf 62127843434569) (lf 62127843434569)) (node (lf 958565) (lf 7969876222341210996748) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 131948912001035) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 13690830892) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 9372062994310682837068) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 6493992586751244533782) (lf 3326231) (lf 3326231))) (node (node (lf 84023517438318590189256710) (lf 83565836730392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124557991190806554) (lf 1144046255204073516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 59930162520133) (lf 936853183950094398) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342673) (lf 1044953871812329508) (lf 3342673) (lf 3342673))) (node (node (lf 2214846487) (lf 1080947480969527320) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 125359358771296) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693645) (lf 7674728314962298044424) (lf 7315693645) (lf 7315693645)) (lf 3359103))) (node (node (node (lf 1122313) (lf 1138760) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 128654135607336) (lf 2751766537) (lf 2751766537)) (node (lf 1080987069898670284) (lf 954875276826345544) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1693419988264583256) (lf 7010456383720266088468) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288604689) (lf 954875280517398604) (lf 3288604689) (lf 3288604689)) (node (lf 62125695639569) (lf 1026920777309929516) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354476007576) (lf 9372062998708729348180) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227943) (lf 1044942875756363798) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768329) (lf 1008889885857513496) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564849) (lf 14227767354) (lf 1564849) (lf 1564849)) (node (lf 16577847529) (lf 5903624711100845686792) (lf 16577847529) (lf 16577847529)) (node (lf 3318163) (lf 1044953872214982698) (lf 3318163) (lf 3318163))) (node (node (lf 53328528793629) (lf 100059182366748) (lf 53328528793629) (lf 53328528793629)) (node (lf 129206509478091) (lf 1053942375476838454) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194319) (lf 6493920523659648335884) (lf 16175194319) (lf 16175194319)) (lf 83571943997464)))) (node (node (node (node (lf 548899) (lf 116557561364508) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1008906378532012060) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 1008906378532274230) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191877809) (lf 7010456379322219577356) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 614411) (lf 16107044875) (lf 614411) (lf 614411)) (node (lf 32438613270563) (lf 918826688732299304) (lf 32438613270563) (lf 32438613270563)) (node (lf 12544308436063486623812) (lf 1026940568519524424) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114718399) (lf 8781397857995132813332) (lf 17114718399) (lf 17114718399))) (node (node (lf 10403094675) (lf 123154631229526) (lf 10403094675) (lf 10403094675)) (node (lf 3691307031) (lf 1053954470104891436) (lf 3691307031) (lf 3691307031)) (node (lf 139653010899102) (lf 9371972933313251541088) (lf 139653010899102) (lf 139653010899102)) (node (lf 3391803) (lf 7674737332057157451802) (lf 3391803) (lf 3391803))) (node (node (lf 119307817394325) (lf 819738700836945944) (lf 119307817394325) (lf 119307817394325)) (node (lf 55531042021443) (lf 13690912844) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175145129) (lf 6051252706886319079432) (lf 16175145129) (lf 16175145129)) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 1053934681110429736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 131948912230428) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027448523) (lf 9372062982216054931510) (lf 14027448523) (lf 14027448523)) (node (lf 1007699) (lf 1044925282898968588) (lf 1007699) (lf 1007699))) (node (node (lf 385041) (lf 1026920779659116598) (lf 385041) (lf 385041)) (node (lf 11068532859376786292748) (lf 8412697174696010661928) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1777753) (lf 9150539935839179931724) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 7674539171474529533974) (lf 3162383) (lf 3162383))) (node (node (lf 83572884127876) (lf 1117015862219309152) (lf 83572884127876) (lf 83572884127876)) (node (lf 8120623129) (lf 1080983764853276716) (lf 8120623129) (lf 8120623129)) (node (lf 7181475939) (lf 972854493581082636) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 1044928583044513828) (lf 3408201) (lf 3408201))) (node (node (lf 119857170497674) (lf 1143997876692123672) (lf 119857170497674) (lf 119857170497674)) (node (lf 1026937276495052932) (lf 15033172054) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130857656139978) (lf 7231871349203642138632) (lf 130857656139978) (lf 130857656139978)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 128652189450284) (lf 13221601413) (lf 13221601413)) (node (lf 12282290339) (lf 1080956277062205480) (lf 12282290339) (lf 12282290339)) (node (lf 62128917192781) (lf 136347495612474) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 1044949472155140108) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433735) (lf 116557561364552) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 15033172012) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 1080980466318360660) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375389) (lf 7674593214670058078230) (lf 3375389) (lf 3375389))) (node (node (lf 87421443301523) (lf 1026904284635299864) (lf 87421443301523) (lf 87421443301523)) (node (lf 69823216705567) (lf 112162400469046) (lf 69823216705567) (lf 69823216705567)) (node (lf 13134604257418382180388) (lf 1071971068376105040) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473749) (lf 7969786164642314584102) (lf 3473749) (lf 3473749))) (node (node (lf 4228112407) (lf 8855464059666025971736) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 139653010145376) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574827) (lf 7969885227341442498568) (lf 69826572574827) (lf 69826572574827)) (lf 3473791))) (node (node (node (lf 79791760605864921497911300) (lf 14227767307) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 819747495990444072) (lf 92919941079177) (lf 92919941079177)) (node (lf 1080987069898670224) (lf 1053954470104891464) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712122584) (lf 7969687075554907602964) (lf 16712122584) (lf 16712122584))) (node (node (lf 10805715085) (lf 1080976070084001868) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795094032) (lf 123151745237036) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558312547387064346) (lf 1117015860944044118) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3408169) (lf 1044949472826228758) (lf 3408169) (lf 3408169))) (node (node (lf 48929945346057) (lf 100065759117336) (lf 48929945346057) (lf 48929945346057)) (node (lf 12752126112) (lf 15301640250) (lf 12752126112) (lf 12752126112)) (node (lf 15637995687) (lf 7305577260705321746440) (lf 15637995687) (lf 15637995687)) (node (lf 3473761) (lf 7969885260326791331908) (lf 3473761) (lf 3473761))) (node (node (lf 10625756950164884619280) (lf 123151745122332) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129207314800843) (lf 981884780365283382) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114718443) (lf 7453151215494289850380) (lf 17114718443) (lf 17114718443)) (lf 83572212547608)))) (node (node (node (node (lf 1204357) (lf 128652189450268) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 112155286896668) (lf 12013887651) (lf 12013887651)) (node (lf 936861435992506508) (lf 9150566945342316298294) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1085498367650955440) (lf 7674539165976971395084) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1663115) (lf 16643981323) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 9150503887250951602216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486509076) (lf 1053965465221333064) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3252619) (lf 7453367392674450538516) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 131948912230411) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 116554004594732) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 9150666049822886068324) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 7305793446681575456800) (lf 3522875) (lf 3522875))) (node (node (lf 972865490711134356) (lf 8855256894083166552088) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 55530236715013) (lf 131955086458956) (lf 55530236715013) (lf 55530236715013)) (node (lf 136904835899561) (lf 7969714090555602108424) (lf 136904835899561) (lf 136904835899561)) (lf 3441009))) (node (node (node (lf 2483101701) (lf 1105964) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1117015860944044060) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 119852807815226) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 1080963975187660854) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 9150593959243499175976) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 9150593979034708475980) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293455) (lf 7010483406417541988374) (lf 3293455) (lf 3293455))) (node (node (lf 116558232961156) (lf 1117018061242564708) (lf 116558232961156) (lf 116558232961156)) (node (lf 171531867439128) (lf 1053967664244621356) (lf 171531867439128) (lf 171531867439128)) (node (lf 15772459235) (lf 792718204664676378) (lf 15772459235) (lf 15772459235)) (node (lf 3342667) (lf 7305793448880598712356) (lf 3342667) (lf 3342667))) (node (node (lf 15944730714125) (lf 954846689658306584) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 16643981398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071985919098699946) (lf 1044926382142177288) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3219847))) (node (node (node (lf 73735) (lf 136348770959404) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 11274764328) (lf 26940786663461) (lf 26940786663461)) (node (lf 101553901350691461298454544) (lf 1026943867054456890) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 6272568606372032331796) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 123154362794056) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 16643981356) (lf 16040452267) (lf 16040452267)) (node (lf 66526426767385) (lf 8412724220483030745172) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522845) (lf 7969759134248457289750) (lf 3522845) (lf 3522845))) (node (node (lf 6715326495144419672198) (lf 756688305114120216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 96114251522628260181950494) (lf 123157516910646) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 127558718603460) (lf 5903588682303826657288) (lf 127558718603460) (lf 127558718603460)) (node (lf 3424599) (lf 7305793449980110340134) (lf 3424599) (lf 3424599))) (node (node (lf 1319071) (lf 11274616860) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 139653278580836) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 1044949471886704648) (lf 69826438324303) (lf 69826438324303)) (lf 83564762955787))) (node (node (node (lf 92918464454789) (lf 1138774) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 1053934678895444008) (lf 128104447402121) (lf 128104447402121)) (node (lf 6107603027) (lf 1008922871206674504) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 6272613642368306118676) (lf 1007707) (lf 1007707))) (node (node (lf 11879456905) (lf 981901276328181844) (lf 11879456905) (lf 11879456905)) (node (lf 11879653521) (lf 112155286896684) (lf 11879653521) (lf 11879653521)) (node (lf 14698504347) (lf 1144039658134208598) (lf 14698504347) (lf 14698504347)) (node (lf 3457325) (lf 6272613645666841002010) (lf 3457325) (lf 3457325))) (node (node (lf 5972893717) (lf 116558433779736) (lf 5972893717) (lf 5972893717)) (node (lf 5033746499) (lf 17046683706) (lf 5033746499) (lf 5033746499)) (node (lf 16040648871) (lf 5903633718300100444168) (lf 16040648871) (lf 16040648871)) (node (lf 3391845) (lf 1044949475913236548) (lf 3391845) (lf 3391845))) (node (node (lf 10805780625) (lf 475164) (lf 10805780625) (lf 10805780625)) (node (lf 8634058124478226456714) (lf 1080963973643829302) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485231) (lf 8781316788803793485836) (lf 140203773485231) (lf 140203773485231)) (lf 1053925885017407512))))) (node (node (node (node (node (lf 286725) (lf 2953019403) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 15033171996) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 8855355989767643299894) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946257) (lf 7231799293808627335180) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 756683911430455428) (lf 15301640203) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 792726454291169416) (lf 92364748685352) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14295916739) (lf 119852807929928) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884832141422) (lf 7969714097152671875092) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7674638256168252833928) (lf 1080980467862077524) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 125351037042732) (lf 3959873587) (lf 3959873587)) (node (lf 15101288607) (lf 1144050653250650198) (lf 15101288607) (lf 15101288607)) (node (lf 3309873) (lf 7969714100451206758426) (lf 3309873) (lf 3309873))) (node (node (lf 88520954929301) (lf 128653061865496) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624729795) (lf 15033172040) (lf 13624729795) (lf 13624729795)) (node (lf 1108013066850189478) (lf 7231799291609604079624) (lf 1108013066850189478) (lf 1108013066850189478)) (node (lf 3359083) (lf 1044949476047454278) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 11274616843) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 112155958018076) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 9371954895824997842998) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 7010483400919983849484) (lf 958547) (lf 958547))) (node (node (lf 81000833945388945089052676) (lf 100064618414134) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 981877083784003624) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761551708356) (lf 1144039658134208584) (lf 118761551708356) (lf 118761551708356)) (node (lf 3514795) (lf 7969930269934786052116) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 1026940571136852058) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 1144030862041055276) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401054597152) (lf 738665113934135304) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 6494001601647080685604) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 918817891968155672) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 123159530176596) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 7305649318299359805448) (lf 61030076604459) (lf 61030076604459)) (lf 3391859))) (node (node (node (lf 4630683653) (lf 9328721964) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 11274649640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1958095) (lf 1080976068271767610) (lf 1958095) (lf 1958095)) (node (lf 1728691) (lf 1044931879968833548) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 123154631229498) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 12214255660) (lf 4228243499) (lf 4228243499)) (node (lf 48934106505241) (lf 8855491109851092566092) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227927) (lf 1044923084546768918) (lf 3227927) (lf 3227927))) (node (node (lf 47832447000599) (lf 1144046255204073483) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751532957909034) (lf 1117021358502264876) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859747) (lf 127554355683364) (lf 1859747) (lf 1859747)) (node (lf 3178833) (lf 7969885242734605287460) (lf 3178833) (lf 3178833))) (node (node (lf 1279039888305586188) (lf 9371900836136794882072) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 44535120453701) (lf 131956025983066) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194661) (lf 1044939576281907208) (lf 7584194661) (lf 7584194661)) (lf 3473789))) (node (node (node (lf 1237127) (lf 1138746) (lf 1237127) (lf 1237127)) (node (lf 2751782921) (lf 119858042454056) (lf 2751782921) (lf 2751782921)) (node (lf 123709085556881) (lf 1117024657037197370) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783927) (lf 6051225691885624573972) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214731785) (lf 131950455947336) (lf 2214731785) (lf 2214731785)) (node (lf 62125695688745) (lf 100061329932332) (lf 62125695688745) (lf 62125695688745)) (node (lf 136354476007636) (lf 8855491114249139077204) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309861) (lf 7305793441184017317910) (lf 3309861) (lf 3309861))) (node (node (lf 1253401) (lf 819738698689380376) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 139650191573046) (lf 17114325151) (lf 17114325151)) (node (lf 16040927459) (lf 1044912088490803208) (lf 16040927459) (lf 16040927459)) (node (lf 3473755) (lf 1044931881982099498) (lf 3473755) (lf 3473755))) (node (node (lf 1302679) (lf 1116985074618007580) (lf 1302679) (lf 1302679)) (node (lf 99740291233317385788735498) (lf 139654083887216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090831) (lf 6051198665889813790732) (lf 132507192090831) (lf 132507192090831)) (lf 10201653272)))) (node (node (node (node (lf 548875) (lf 1138716) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 16643981340) (lf 11208532131) (lf 11208532131)) (node (lf 12249124496039062568972) (lf 8265096208204882935862) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792527724592) (lf 6051225687487578062860) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 106507) (lf 15704342539) (lf 106507) (lf 106507)) (node (lf 1044931881915941000) (lf 1053934678895558696) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 981901281160872082) (lf 131948912230472) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783983) (lf 7969732111551181389844) (lf 17114783983) (lf 17114783983))) (node (node (lf 1812127763) (lf 1144030862913814612) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 139646433034284) (lf 1499191) (lf 1499191)) (node (lf 17114554527) (lf 9372063002007264231514) (lf 17114554527) (lf 17114554527)) (node (lf 3277113) (lf 6272640667264605274138) (lf 3277113) (lf 3277113))) (node (node (lf 119307817394327) (lf 819738699897421848) (lf 119307817394327) (lf 119307817394327)) (node (lf 15235375299) (lf 16643981384) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 1044917586049024008) (lf 16712016101) (lf 16712016101)) (lf 3162479))) (node (node (node (lf 1335443) (lf 92368305455144) (lf 1335443) (lf 1335443)) (node (lf 125905424130181) (lf 1117009263874179100) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302214727) (lf 8855491097756464660534) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7969714092754625363980) (lf 974931) (lf 974931))) (node (node (lf 112159850864778) (lf 981884783653765174) (lf 112159850864778) (lf 112159850864778)) (node (lf 26941055082509) (lf 1116985074618384424) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1144050653250650184) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 6125012669280108625942) (lf 3293449) (lf 3293449))) (node (node (lf 10182728842672787832836) (lf 1026943869403299936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107989974220062870) (lf 136347495612460) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622460577) (lf 882782501033508876) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260743) (lf 7969741127546529169444) (lf 3260743) (lf 3260743))) (node (node (lf 86871821664394) (lf 1053925882802536472) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026937276964839618) (lf 136353669906516) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407411962059) (lf 1044925282630533128) (lf 131407411962059) (lf 131407411962059)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 119856096297004) (lf 13221568645) (lf 13221568645)) (node (lf 11745435815) (lf 1008898681950535720) (lf 11745435815) (lf 11745435815)) (node (lf 62128917192783) (lf 1144030862041055290) (lf 62128917192783) (lf 62128917192783)) (node (lf 958549) (lf 1044942875085275148) (lf 958549) (lf 958549))) (node (node (lf 1433739) (lf 112155286896647) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 14227767340) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332377) (lf 1008922871206690900) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195163) (lf 7010501420816051503126) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546404981246148614) (lf 10200776728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 1144050653250650156) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426180) (lf 936857581996605510) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3375445) (lf 7010528451209908797478) (lf 3375445) (lf 3375445))) (node (node (lf 4228128799) (lf 1116976278525362200) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 128657893703776) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 7969876220142187741192) (lf 7315693613) (lf 7315693613)) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 13690830859) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670217) (lf 131952670539816) (lf 3288670217) (lf 3288670217)) (node (lf 1008921229322190992) (lf 112155958018120) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905775456473) (lf 7231817312605183361044) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5436088337) (lf 981896878281670732) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1053942375476805676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1117015867454554264) (lf 1080983764853276758) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260711) (lf 7674737329858134196246) (lf 3260711) (lf 3260711))) (node (node (lf 2214797335) (lf 1026904284635430936) (lf 2214797335) (lf 2214797335)) (node (lf 1564833) (lf 704570) (lf 1564833) (lf 1564833)) (node (lf 16040927431) (lf 6051198663690790535176) (lf 16040927431) (lf 16040927431)) (node (lf 3375457) (lf 1044939578966261808) (lf 3375457) (lf 3375457))) (node (node (lf 53328528777241) (lf 3892674588) (lf 53328528777241) (lf 53328528777241)) (node (lf 120410282221763) (lf 918834384642572342) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194287) (lf 7010429357724455305228) (lf 16175194287) (lf 16175194287)) (lf 83572212432920)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328836636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1116992771199516700) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 1026920777310191670) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 7231817308207136849932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1155211) (lf 16107266160) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 8265060171711282511912) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308436063486623764) (lf 1053962166686400584) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140204243271870) (lf 7969759133148945661972) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013707411) (lf 125353654517846) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1080976068271767596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465285836958) (lf 9150666047623862812768) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3440955) (lf 7674755346455666966554) (lf 3440955) (lf 3440955))) (node (node (lf 119307280490633) (lf 8264961083723387158552) (lf 119307280490633) (lf 119307280490633)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712016041) (lf 7231844327605877866504) (lf 16712016041) (lf 16712016041)) (lf 3342703))) (node (node (node (lf 1089541) (lf 1080956278606266408) (lf 1089541) (lf 1089541)) (node (lf 1026913085091496068) (lf 136347495612444) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027448519) (lf 112155286896698) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 7969741114352389636108) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 1026920777309929483) (lf 647185) (lf 647185)) (node (lf 11068532857727317475340) (lf 8412724196293774934056) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287348821) (lf 1117004865827684428) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 1044919786011836438) (lf 3211535) (lf 3211535))) (node (node (lf 954846693886673028) (lf 1053967666459263076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120508441) (lf 1026943867054456876) (lf 8120508441) (lf 8120508441)) (node (lf 6778806339) (lf 127552745070604) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 7969786163542802956324) (lf 3162443) (lf 3162443))) (node (node (lf 981871590588432522) (lf 918817892639277080) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172895966150788) (lf 15301640278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857656139946) (lf 7305658325498614562824) (lf 130857656139946) (lf 130857656139946)) (lf 3473785))) (node (node (node (lf 11074183301) (lf 131950455947308) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 1116985074618040360) (lf 12282355879) (lf 12282355879)) (node (lf 62128917192777) (lf 1026940568519524410) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 1044953870201716748) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 9060401224) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 15301640236) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 1117009263874195540) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 1044926383081701398) (lf 3391773) (lf 3391773))) (node (node (lf 100615582834835) (lf 1080947480969052184) (lf 100615582834835) (lf 100615582834835)) (node (lf 11732412989545260630046) (lf 116560447045686) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474425541) (lf 127557845344344) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490133) (lf 1044931881713664038) (lf 3490133) (lf 3490133))) (node (node (lf 10805829787) (lf 9150638986443679940632) (lf 10805829787) (lf 10805829787)) (node (lf 48933166948361) (lf 128658162139236) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929871) (lf 1044943974328483848) (lf 62129856929871) (lf 62129856929871)) (lf 3506559))) (node (node (node (lf 79791760605869319544422404) (lf 14228217940) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 92364748570664) (lf 128104447402149) (lf 128104447402149)) (node (lf 1080987069898653840) (lf 1117004865827602504) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712007896) (lf 1044919785877618708) (lf 16712007896) (lf 16712007896))) (node (node (lf 11879456909) (lf 1117004867103031372) (lf 11879456909) (lf 11879456909)) (node (lf 11879702697) (lf 125351036928044) (lf 11879702697) (lf 11879702697)) (node (lf 12765696388194831515674) (lf 1144037459110920278) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162411) (lf 1044953870872805398) (lf 3162411) (lf 3162411))) (node (node (lf 5972893719) (lf 10201022488) (lf 5972893719) (lf 5972893719)) (node (lf 1597507) (lf 15704342586) (lf 1597507) (lf 1597507)) (node (lf 16040878247) (lf 7674512142180183867400) (lf 16040878247) (lf 16040878247)) (node (lf 3490145) (lf 1044943978355015748) (lf 3490145) (lf 3490145))) (node (node (lf 10805829785) (lf 131948911886364) (lf 10805829785) (lf 10805829785)) (node (lf 129207314768067) (lf 1008906378532159542) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943823) (lf 7674512144379207122956) (lf 16040943823) (lf 16040943823)) (lf 981868287690473483)))) (node (node (node (node (lf 1335429) (lf 136348770959388) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 5771952156) (lf 15235113123) (lf 15235113123)) (node (lf 936861435992506508) (lf 8412724203990356328502) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124760752) (lf 7969687071156861091852) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1155085) (lf 16644137080) (lf 1155085) (lf 1155085)) (node (lf 95668988559498) (lf 9371864816135868874792) (lf 95668988559498) (lf 95668988559498)) (node (lf 119311307530437) (lf 1117015860944044104) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293443) (lf 7674728321559367811092) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 131950724382806) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1008922871206674476) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287299617) (lf 9372026978707803340900) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 7674728328156437577760) (lf 3244351) (lf 3244351))) (node (node (lf 972861642219094152) (lf 9150404799263056248856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55531042086981) (lf 136353133035596) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803241) (lf 1044923083607244808) (lf 136905372803241) (lf 136905372803241)) (lf 3457393))) (node (node (node (lf 4630585349) (lf 360459) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 1080989262411497500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695947) (lf 125351037042746) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 7674611223571009454092) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 1080963973643681803) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 9371954888128416448552) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 8634103159368411021388) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 7231844335302459260950) (lf 3326223) (lf 3326223))) (node (node (lf 116558434312324) (lf 1080992562758418538) (lf 116558434312324) (lf 116558434312324)) (node (lf 1405189058061467672) (lf 1080989262411497516) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 15369789635) (lf 936833392740794394) (lf 15369789635) (lf 15369789635)) (node (lf 3375437) (lf 7453367401470543560740) (lf 3375437) (lf 3375437))) (node (node (lf 18143888187405) (lf 8265096191712208519192) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027628456416746422278) (lf 17046683734) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7584194667) (lf 7969759126551875895304) (lf 7584194667) (lf 7584194667)) (lf 3375485))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 11274879016) (lf 2751782949) (lf 2751782949)) (node (lf 123709085573325) (lf 1053967664244621370) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114800375) (lf 7231799298206673846292) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600842271574581133446) (lf 123154631229512) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 17046683692) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 8855446078252865290324) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 1044928582104989718) (lf 3178785) (lf 3178785))) (node (node (lf 711652314142883974) (lf 756688306053644312) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819292335) (lf 125356540198966) (lf 12819292335) (lf 12819292335)) (node (lf 127558718603428) (lf 7231754255613330292744) (lf 127558718603428) (lf 127558718603428)) (node (lf 3490135) (lf 7674728331454972461094) (lf 3490135) (lf 3490135))) (node (node (lf 10671579287) (lf 92363808899100) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 131957099724906) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143666798638) (lf 1044953869933281288) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 83572212072472))) (node (node (node (lf 92919001325701) (lf 14630469643) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121808009) (lf 1116985074618155048) (lf 97318121808009) (lf 97318121808009)) (node (lf 5704933443) (lf 1026937269984591944) (lf 5704933443) (lf 5704933443)) (node (lf 1007675) (lf 7010483405318030360596) (lf 1007675) (lf 1007675))) (node (node (lf 14026940553) (lf 1008922873824018516) (lf 14026940553) (lf 14026940553)) (node (lf 16174686377) (lf 116553870278700) (lf 16174686377) (lf 16174686377)) (node (lf 120410684874907) (lf 1080992560946430038) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 7010483408616565243930) (lf 3522861) (lf 3522861))) (node (node (lf 2214797321) (lf 10201251864) (lf 2214797321) (lf 2214797321)) (node (lf 13356277955) (lf 13690830920) (lf 13356277955) (lf 13356277955)) (node (lf 16577519783) (lf 6051207670890045292552) (lf 16577519783) (lf 16577519783)) (node (lf 3424613) (lf 1044953873959813188) (lf 3424613) (lf 3424613))) (node (node (lf 123705863905425) (lf 589852) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634058124478159274122) (lf 1116992771199664182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114718415) (lf 5682272791614206427148) (lf 17114718415) (lf 17114718415)) (lf 1080947482513244184))))) (node (node (node (node (node (lf 548869) (lf 9328492572) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 15301640220) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 9150503894947532996662) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 7453160222693544607756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 756688309476966532) (lf 15301959780) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1044931881915957412) (lf 981877083783888936) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14295916691) (lf 123151745466440) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529086) (lf 1044923084412551188) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1204243) (lf 1117009263874179079) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 128649974579244) (lf 12282388643) (lf 12282388643)) (node (lf 17114603727) (lf 8634103167064992415834) (lf 17114603727) (lf 17114603727)) (node (lf 3178809) (lf 1044923084815204378) (lf 3178809) (lf 3178809))) (node (node (lf 84122774184073) (lf 131951596797976) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161600707) (lf 15301640264) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365787725990) (lf 7305586267904576503816) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3391851) (lf 1044953874094030918) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 11275427880) (lf 1204363) (lf 1204363)) (node (lf 55528357404677) (lf 1117004865827602460) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436465227) (lf 8634103147273783115830) (lf 5436465227) (lf 5436465227)) (node (lf 958515) (lf 7231844329804901122060) (lf 958515) (lf 958515))) (node (node (lf 112709673787525) (lf 954863185621057590) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131661) (lf 1008898681950879784) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761551708308) (lf 1080992560946430024) (lf 118761551708308) (lf 118761551708308)) (node (lf 3178761) (lf 1044953870738587668) (lf 3178761) (lf 3178761))) (node (node (lf 15944596496403) (lf 1053962168901124186) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989974220161190) (lf 123151745466412) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272273) (lf 666609718516678668) (lf 15101272273) (lf 15101272273)) (node (lf 3162439) (lf 7010510435711887654948) (lf 3162439) (lf 3162439))) (node (node (lf 50031738740763) (lf 954846689523990552) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289221) (lf 125358553464916) (lf 117111747289221) (lf 117111747289221)) (node (lf 109412288176133265261609034) (lf 7453223270889304653832) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424627))) (node (node (node (lf 9463472261) (lf 112159514787884) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707747) (lf 92363808931880) (lf 100616656707747) (lf 100616656707747)) (node (lf 1712209) (lf 1144026463994478650) (lf 1712209) (lf 1712209)) (node (lf 135255098540210) (lf 7231979437793722482700) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1433745) (lf 125353654517818) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 475180) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 9150639015030982262860) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277079) (lf 6125057705276382412822) (lf 3277079) (lf 3277079))) (node (node (lf 47830836371475) (lf 1144050654123114616) (lf 47830836371475) (lf 47830836371475)) (node (lf 11585104751532957909018) (lf 1144042956669141036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772442819) (lf 936839989810561062) (lf 15772442819) (lf 15772442819)) (node (lf 3211601) (lf 7969930278730879074340) (lf 3211601) (lf 3211601))) (node (node (lf 1302559) (lf 1008889885857857560) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 136354072559706) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584194637) (lf 7305793433487435923464) (lf 7584194637) (lf 7584194637)) (lf 3506557))) (node (node (node (lf 1368199) (lf 1105992) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 123156577386536) (lf 3288670245) (lf 3288670245)) (node (lf 132505178579089) (lf 1144046255204073530) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023607) (lf 6125012668180596998164) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 131948912115723) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672361) (lf 981884780365135916) (lf 62125695672361) (lf 62125695672361)) (node (lf 123159866671256) (lf 9150666041026793046100) (lf 123159866671256) (lf 123159866671256)) (node (lf 3162407) (lf 7453367393773962166294) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 83567715909656) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 589882) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638225095) (lf 5534689829625983565832) (lf 15638225095) (lf 15638225095)) (node (lf 3490139) (lf 8781505956480817807402) (lf 3490139) (lf 3490139))) (node (node (lf 1564831) (lf 1144006672784883740) (lf 1564831) (lf 1564831)) (node (lf 113813212455107) (lf 139654620758136) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090799) (lf 6124985642184786214924) (lf 132507192090799) (lf 132507192090799)) (lf 10201686040)))) (node (node (node (node (lf 286739) (lf 100064886702108) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 17046683676) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531337228) (lf 9150539923744552026166) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192074449) (lf 6125012663782550487052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 221195) (lf 15704612970) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 1116985074618269736) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 136347495612488) (lf 1744981) (lf 1744981)) (node (lf 140204310388927) (lf 7969741118750436147220) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3422740499) (lf 119856096297046) (lf 3422740499) (lf 3422740499)) (node (lf 4228309031) (lf 954875276826345516) (lf 4228309031) (lf 4228309031)) (node (lf 139653010899150) (lf 8855464099248444571744) (lf 139653010899150) (lf 139653010899150)) (node (lf 3309881) (lf 7010510430214329516058) (lf 3309881) (lf 3309881))) (node (node (lf 119307280507017) (lf 7527091320773662916632) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 17046683720) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 5903651732698609958920) (lf 15638241449) (lf 15638241449)) (lf 3244399))) (node (node (node (lf 1597587) (lf 1008898684568207400) (lf 1597587) (lf 1597587)) (node (lf 92370051022980) (lf 119852807929884) (lf 92370051022980) (lf 92370051022980)) (node (lf 7449731147) (lf 9150639002936354357302) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 6272631652368769122316) (lf 974899) (lf 974899))) (node (node (lf 112159649513604) (lf 1008906381149601846) (lf 112159649513604) (lf 112159649513604)) (node (lf 59926672416781) (lf 1144006672785260584) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104419557713788998) (lf 8634031101774372962380) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326217) (lf 6493947550754970746902) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235091) (lf 1053965467167572064) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691323417) (lf 139646433148972) (lf 3691323417) (lf 3691323417)) (node (lf 123709555343520) (lf 936825696159399948) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293511) (lf 1044926384021225508) (lf 3293511) (lf 3293511))) (node (node (lf 981871590588432522) (lf 1080947480969412632) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 954875284410613892) (lf 139652204838996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411765419) (lf 6494001586253917896712) (lf 131407411765419) (lf 131407411765419)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 123154631229484) (lf 10000375941) (lf 10000375941)) (node (lf 12282306727) (lf 1026913080728453160) (lf 12282306727) (lf 12282306727)) (node (lf 53331750395977) (lf 125351037157434) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 7674737324360576057356) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 112159514787912) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 704556) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 1026937269984608340) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277083) (lf 1044925283570057238) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279848181766) (lf 83567715778584) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216705591) (lf 12214288438) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134604257418382426148) (lf 936859781019861066) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391829) (lf 7969759143044550311974) (lf 3391829) (lf 3391829))) (node (node (lf 2080595991) (lf 1143997876692238360) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 131956428636256) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315497005) (lf 1044942874816839688) (lf 7315497005) (lf 7315497005)) (lf 3408255))) (node (node (node (lf 79790579942186610048679940) (lf 13691347020) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920688686960707141640) (lf 136350717116456) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1080978823360118928) (lf 981896874993221704) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905708339416) (lf 7305604288900155785236) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 5436219409) (lf 1026932874555457612) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126824) (lf 1080963973643681836) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1794139) (lf 1117012562409111638) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7674755344256643710998) (lf 3309863) (lf 3309863))) (node (node (lf 48930482233367) (lf 1080947480969183256) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819243169) (lf 14630469690) (lf 12819243169) (lf 12819243169)) (node (lf 16040927399) (lf 6493920521460625080328) (lf 16040927399) (lf 16040927399)) (node (lf 3408225) (lf 1044953872617635888) (lf 3408225) (lf 3408225))) (node (node (lf 53328528777233) (lf 4832198684) (lf 53328528777233) (lf 53328528777233)) (node (lf 129206375243971) (lf 954863182198407222) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203907735759) (lf 7231790286609372577804) (lf 140203907735759) (lf 140203907735759)) (lf 954846692946640920)))) (node (node (node (node (lf 1106053) (lf 123154631229468) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 1144014369366392860) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 1080963973643943990) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124957392) (lf 7305604284502109274124) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1269899) (lf 16643981319) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 8412634124301227360296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974708232082422267924) (lf 1117012562409111624) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3187075) (lf 7969786154746709934100) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 128652189450326) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 1117004865827602476) (lf 105015642841255) (lf 105015642841255)) (node (lf 139653010800798) (lf 8855491123045232099428) (lf 139653010800798) (lf 139653010800798)) (node (lf 3473723) (lf 7010510433512864399392) (lf 3473723) (lf 3473723))) (node (node (lf 119307817394313) (lf 8412535036313332006936) (lf 119307817394313) (lf 119307817394313)) (node (lf 55530505183301) (lf 125358016593996) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803301) (lf 7305631303900850290696) (lf 136905372803301) (lf 136905372803301)) (lf 3375473))) (node (node (node (lf 872488965) (lf 1080956277062172683) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 1026943867054456860) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712335) (lf 116553870278714) (lf 1712335) (lf 1712335)) (node (lf 679987) (lf 1044926382410612748) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 1026920779927552054) (lf 253963) (lf 253963)) (node (lf 11068532859376786243596) (lf 8634085125178692206632) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48934106603593) (lf 1144026463994560588) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 6051252714582900473878) (lf 3244303) (lf 3244303))) (node (node (lf 116558434312338) (lf 1080989263955099748) (lf 116558434312338) (lf 116558434312338)) (node (lf 171527438139416) (lf 1080987063388209196) (lf 171527438139416) (lf 171527438139416)) (node (lf 6778806307) (lf 936831193717538838) (lf 6778806307) (lf 6778806307)) (node (lf 3195211) (lf 1044931881579446308) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236565) (lf 8412634115505134338072) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964839556) (lf 15704342614) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130857655943338) (lf 7674593206973476683784) (lf 130857655943338) (lf 130857655943338)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 131950724382764) (lf 13221666949) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 1144006672784916520) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 101553310987325458780586000) (lf 1117012562409111610) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800663) (lf 5682272796012252938260) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 9328836680) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 15704342572) (lf 11745452199) (lf 11745452199)) (node (lf 53332287234073) (lf 1144030862041071700) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440925) (lf 6494019608349008805910) (lf 3440925) (lf 3440925))) (node (node (lf 100615985504407) (lf 1116976278524887064) (lf 100615985504407) (lf 100615985504407)) (node (lf 11732696719070832476190) (lf 12214517814) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 125909316706469) (lf 5460866824533992112136) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 7674701309857208188966) (lf 3359063) (lf 3359063))) (node (node (lf 10805829783) (lf 9150666008041444212760) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852041) (lf 131956697071716) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574799) (lf 7674755336560062316552) (lf 69826572574799) (lf 69826572574799)) (lf 3539327))) (node (node (node (lf 79791760605869320014209030) (lf 1106006) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318121824393) (lf 1008898681950650408) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728595) (lf 116554004594760) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 6051252713483388846100) (lf 1040507) (lf 1040507))) (node (node (lf 14026940557) (lf 116554004594699) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849705) (lf 128649974464556) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569931) (lf 1080989262411497558) (lf 14698569931) (lf 14698569931)) (node (lf 3195179) (lf 6051252716781923729434) (lf 3195179) (lf 3195179))) (node (node (lf 2214797333) (lf 10201137176) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 16107044922) (lf 4765294659) (lf 4765294659)) (node (lf 15235342503) (lf 7969660047360073564168) (lf 15235342503) (lf 15235342503)) (node (lf 3514795) (lf 1044946177378304068) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954585) (lf 136347495268380) (lf 123705863954585) (lf 123705863954585)) (node (lf 8043708269824413548682) (lf 1026920777310076982) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 7969660049559096819724) (lf 16040943791) (lf 16040943791)) (lf 981868290979348504)))) (node (node (node (node (lf 1597573) (lf 139647305891868) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 125351037042716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968260748) (lf 8634085132875273601078) (lf 114362968260748) (lf 114362968260748)) (node (lf 132506722107568) (lf 6051252709085342334988) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 42333143965709) (lf 17046683655) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053937981793255562) (lf 8265096200508301541416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311307530389) (lf 1053967664244621384) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 7674737328758622568468) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 136348770959446) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 1053958868151468076) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556769360) (lf 9150666053121420951658) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277119) (lf 1044942876427452448) (lf 3277119) (lf 3277119))) (node (node (lf 972865490711134344) (lf 9371765728147973521432) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 117111747289283) (lf 139651667968076) (lf 117111747289283) (lf 117111747289283)) (node (lf 1117024664621449384) (lf 6125057697579801018376) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 1138732) (lf 1409392645) (lf 1409392645)) (node (lf 10846892702916925472774) (lf 1080992560946429980) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16040714443) (lf 128649974579258) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7969759128750899150860) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 1116992772475125814) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 8855464068462118993960) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 8855464088253328293964) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195157) (lf 7305631311597431685142) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 1117021359777448042) (lf 1237015) (lf 1237015)) (node (lf 171531867324440) (lf 1117018059967332396) (lf 171531867324440) (lf 171531867324440)) (node (lf 15369789603) (lf 936836691275677728) (lf 15369789603) (lf 15369789603)) (node (lf 3391821) (lf 7674728330355460833316) (lf 3391821) (lf 3391821))) (node (node (lf 1279039888305635348) (lf 8634031073187070640152) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12027664488512367419398) (lf 123159932829786) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7315742821) (lf 7674638242969750470664) (lf 7315742821) (lf 7315742821)) (lf 3391869))) (node (node (node (lf 319495) (lf 12214255627) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 112161460944936) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178595533) (lf 1080989262411497530) (lf 132505178595533) (lf 132505178595533)) (node (lf 2040055) (lf 7674521155976508391444) (lf 2040055) (lf 2040055))) (node (node (lf 1187857) (lf 125353654517832) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 100060390408236) (lf 16040452263) (lf 16040452263)) (node (lf 123709622493337) (lf 9150593983432754987092) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211553) (lf 1044931880639922198) (lf 3211553) (lf 3211553))) (node (node (lf 819738705199775878) (lf 8412471985918548705304) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819292319) (lf 128655075131446) (lf 12819292319) (lf 12819292319)) (node (lf 1044961022799544484) (lf 7453115184498247565320) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359067) (lf 7674737338654227218470) (lf 3359067) (lf 3359067))) (node (node (lf 12819095707) (lf 92364748423196) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 136355146301546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584177088541343790) (lf 5534689831825006821388) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 756688309341978648))) (node (node (node (lf 92919001391241) (lf 14630871130) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289445) (lf 1144006672785031208) (lf 128104984289445) (lf 128104984289445)) (node (lf 5704933395) (lf 1053958868151468104) (lf 5704933395) (lf 5704933395)) (node (lf 958573) (lf 7231844334202947633172) (lf 958573) (lf 958573))) (node (node (lf 11879587985) (lf 1008922874092453972) (lf 11879587985) (lf 11879587985)) (node (lf 132503030800529) (lf 5771952172) (lf 132503030800529) (lf 132503030800529)) (node (lf 120410617757850) (lf 1117021358502264918) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178801) (lf 7231844337501482516506) (lf 3178801) (lf 3178801))) (node (node (lf 48930482233353) (lf 119856968712216) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 14227767368) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365787955398) (lf 6124994647185017716744) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3457381) (lf 8781623064364780814404) (lf 3457381) (lf 3457381))) (node (node (lf 15100813465) (lf 14227767324) (lf 15100813465) (lf 15100813465)) (node (lf 1679437) (lf 8265060179407863906358) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 6051207673089068548108) (lf 17114718383) (lf 17114718383)) (lf 1116976279532273688))))))
set_option maxRecDepth 524288 in
private def p33476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c04246b380b602fc02d86b30d6e1ee43d586a70d8a01bc87b8148a1f3181c22c50f784b20c3412b50f581224252879c7270d4d1a7e02d80930d3e436a86fc05b21bd42d685a81f2a1a70dec86950f180b605f4132806f000a08f2836d06d017d43be161904ea1db040c87450eb8e521cde3dd8736a1d3026416780dc87f7026c1fd506f817e41bc0a5472b817e1acc35b87b90f561a9c3958071000e0eea1fec09b07f9439e03382d101b9439621b8518a1c70c5437750e1862a425286fc26305e63f8c82750db884e016c1bd90daa1bb016c86dc3cd0779435e86b80bea1b31d1422c5055a0aa02fa86bc6b70d5201ca35ec6bd017d435602d816b0295434e2d283e4a1a31acc05f50cfa0a208fa866c1710ddd1e963e087a50c71432e02d825f007601ba864c34106a9431e3548702a0af05ac0728263057a1bbe02d90750ed61bbc11e800f000a415a83ac05b0d5a1b2483a506da0da090a38fc7910e3d431630a8302a0bb005405f905d0d31430e03281e502b91cc63918730a12f083c11746b58d6a02fa0f8d09703e1430602a90bf841a08ba85ec6a90d6142ee0868148a1731204279504180ce410214bc091052d42de3e787138f821c4a85ad0710dc1421e04a80f5210d42ce0ff852ea1630b4412b50af8d021ebc3e087be8103031406880808d4b1a943aa504185a24102856c7cf0ec31f043b047b18f661ec235dc6bb017d3f863ae87770fa91d3e3e0874e8deb1bd47f082eca157093c19350a988c61872344c6570d11429e182834f068d1f2e3e687cb204d42960c58086a14710e406e50a18092021a350c0f10d41427e14c80bf20ba1bda84ec7b90de93fa60258fe8a137082c12250998f561baa84bc6e10d531eac354509580ba02fc8378150a1271bfc17947118f9a1c42848c0d906d1423e37b870105e13eae82582f08f4718e43408fab0f4542368448688a117192481390898d023eac3e5508780a202a283dc7bb0ded41b683686eaa0d3017c83d46e7872e3f5a350c095008e02a234fc731017e1a8435e46978dce1bbc34b869f0d4e1cbc83450858d6e02fa834d06900e5420e05f83bd0d6e42063d5872aa0ff1bbc3b5872ea0fb10f428c507b841608fa83cc17120c906460248190a0ef0434835469b80ba039c1368171017e1acc35b86970d361a9c362907580de000c0a44fbb80963eea380c7bb0e0102060248080a0e7026c21980dca0d741ac05f50718f561b12837c6c520db1eac35b506b8d723f6c0a447058d3e1c12834c0070779411e04a90468d831ee4360506780ba00ec072816b20cb01bc824c0bf20921a9a367c7910d9d1afe35f86e6a0c7073c0a4408380c6020a830c7b90dcd417e03180808d9b1eec36647278f721c9a82ec7bb0d69415682a86baa0b707c405f90490db906c604b81b0a0b304440ad46c78d8e1e443765057829201bc36fc6c10d7f1ee4353412d83e204b436f87bb0d7d08e604c82389fa3026c7e85055847a414e34f86ee8f0f1f043c350518dde02fc34f86ba84730b6415042318462007411c41b5812e06d2827c20b047906d608c81b4a09b0bb4825c0bf0dfe41263dc86b2a08f013c0545045818a031c1b4504380ce0b74820c20d04ad021e0318086a07f1f4c3cec60b0d471a8c3ce503d8ca21a1c7cdcf9b0cd540ee00f8031045d40e60268fb8a06f03ec1815035812e06d2819c4410a3140c62f48694a05f135422a8ff48433085c10c8646a05b115428f46a58d4a1eda815c07f033d40a60f68520837f06940df50278ca2406a80ec6810a4640743df50258cc219ca811c21300654086290864d08f21dc43a88494a03f1964344501d8f821dba80dc6770d111e9e3d38638a033119c30e50178dae1d463d98750a02b197434a501380da13146c550118b22403e32f8670a01b1d9c3bb8718a0171d343afc7cd0ebd40262c8866ea00f13cc31c87630f661e9a802c74d0eaf1f343ab500386020be406e50018cb613040a284b09fff0b6414e4ffd85ae0a7a7fdc3a508313fe61f884189fef19dc34286090f961f343cb4ff58cd63fce28f84758f621ecc3b8446b88d6032423a4ff18c9a12dc23c84929fdf006c01783ae9fdb083c14e4feb80c603ec13e80809fd3018c14080869f670e147d94fe7813610ec1c283fc9fcb061408881329fc71b9c7f0c7b90dfd3f7e06480d904053f761e58dd4878701a41e1419180c603e40c880829fb71e4436345718ace15c43234fd98b8a3f5e32585531fab1a043be87b30f85084e10882130c8d3f4e034843b07853f4621e83fc9f9f185c30f8fcd85aa3f2e22280dc9f93076c2884fc781f2075c0c582029f8b03e4031819701053f0e32e86729f8314ac21b84729f7f197c3394fbd80c603ec13e80849f77018c14080849f67026c21d83f68a27026c1bf8fb28a1f144c06c850e9f73018c07e80849f6f076c29584370a293ed603180fd01053ece208843307ed3ec621a83c29f5f19ec1ee85c11f5b13c4340875f1f571f343de4fa985b60a827d3c21505393e963d7877b8f821dea7d1c2b11f431a0437d879f0f893e7e322863d049e0caa7cec67b07ba13d27cdc7ad1f331f343e54f9789c619ca0d7c121035d3e56242848700653e4e56c85c317b93e4633d848109e1304e7c78bf109aa304a7c7c4bf09862fd2335c6490cd53e3622884551975) (ReplayFast.packedGroup 6 0x124a8ebc4830951473e328853b07e2473c2d951d589060e9425451d38e7e1dba8e8c2fd0c31473e2e88684a39b3e8415a51cb8f521e2c2d551c98c8215742ad805907020eba8e3c2fd0c3d47161f884fea3870e942b051c188c614ba8dfc495237b1d543e151bb8a7616ca8dcc6d90f8546de3a791b58ede147a8d9c53f006546c622985c7081546be29f853d006546b60ef81aca35717c406e51a9871e10628d3c78b0f51469608f81aca347165c33851a185b23fb28cfc53b0ab946763de87110691466e857866aa333024c04684530815465e21b846901b9465629985aaa32711ec27a519180be1cbc8409053210a002c11f518f812a03cc06e518d803608ba1adc34106b5462e1fd83fd06fe108a879c3bd21e601ca8c4c1db02021b128c3c5410b65461601e83c9077a460e8798070a303011c055517f83ba04640d641af89f206ba8bec27f218945ee1888148a2d303ec0269168a2f3074c18a8148a2ef15641d85175822645ce0ea81aca11f0a94104908ea2e30c0c06d846ea0ab023c02f82c903a241528b7c31506a90e261c483870c8d45b618a90bb0d8e08f28b5c26521dd45a6141808483e307240f85167840e432c35f823ca2cb009c0b1516386fa3ec2823c0f5208d42f607a80a8814b00dc1e9840700e242f405251618c0617728afc0190109457629d855aa2b7178c2db515985aa1844181515785a6079c87b513783ce44da8aac60122a715042dc51518a3a115a8a7c0fb010517962f280dca29b1c8c378514b8222058a8a4c15d228f00bc1e15145809602128a1c383076545060f1815ca27f006c04141f1806e06e40f8513da25a0d1289dc441225544e619083190c8d44de1708fcaa26b14ec2dc513388820f0a898c31320c544be20380a4a25b1c443de512b86fa0f0a894c0310761448e3bb86bd0d4e1cc48915127a2421ab2892c3d700ed448e0398007077543663bb90d8a2431c14179511f861a058a88ec213046d446e3548072a2330ddc1de51178222056a847c2bb211e0a6288ac5c50f19444e2ac83b2a1f71d7c27850f181e2021237ac091054a082437a438387060e0432350df80de1b7c83150dda1121a1286ac7c321a71dd428f50d1820211b2867c11102b9429e0258082a137098411e508d82d6418a845c0f7015141b6028910a864b0c9431f832ca0cf41fc1de46b380ce1aca37ac2bb0de9415e02f90cea07b017c836501f8cee42327eec04901051f3607290f08d3f10b434f47c9857a437a34bc0610d2d1f1e0e590668f8b024c86947c180c2426a3dfc67721151ade03486b68f7701a487d47b9839643523d9c1cb20ad1eae21490dc8f4f19f4853479f8cee40f23cac677203d1e4e1eb8fdc80e7016c039406f80b601ba03ac05b00e901c602d807080ef016c03b45ab8cf216aa2d4c6790b51169e33c85a689e319ec27845518c96154211ec05f04790a6604882988357023c0d543bd80c20ef21f0c09307c10eee03083ba878301841e043bf80c20efa120c05f0481091602f8244847f017c11f424380be090a0a8c05d02a1052e02e814a829b01740a6414f80ba053a0a4c05d02910f7e04983de87c7024c1f140a5811a029224bc64d092d126e326849a8933193424c44958c9a125214dc09105350f9604983e48d0b19dc34243458cfa0d1227ac67b09e913ce33d84f2869719f41a543498cfa0d221a3c67d068d124e32684928d0f19dc343468b8cee1a2a2a9c64b0aa51536325854c8a9f192c2a747918f661e9a3adc7b30eb51df63d9877c8f1b1f043df473f8f821cfa36ac7c10da91c2e3d5870a8eef1ee486847358f721e32392c7b90e691c6e392871a8dfb1c9437e46db8e4a1b6a3bac7770ee91d9e3bb87668ebb1ddc3ae47558eee1d523a1c7770e851b663bb86d88f171e7c3c547418f3e1d023bfc79f0efd1e163e687848e471c8c3ca474b8e461d2a3b5c76b0f251c3e3b5870e8dcb1dac372470d8f221c32371c7910dc51a663dd86988d031f2434047c38f8e1a023dfc7bf0d011ef63de86808f531f14340469d8f861a0231cc7a90c71005634e80148d331a6400a41f181ca016c0f84355868207441628354a1df017c8775063821a0174831511181e2011c82f50b180ce42c285cc67b21711a2633b86889ffb02647fe4fff81323ffa7f6c0991fd93ec60348fb09f8304047e043f781360fda057c095015d095e033825687f3026c1fc429d81320a7214fc099053d0a8604c82a09f4f02647d342a381320a8a0adc06502b50586032816082c701940b1408980c60222055c095015502b604a80ac82bf01940af415d80ca05720d7c097035d06b604b81ac8367025c0d950098cbe40227e9c3851fa5443e07e8fba9f8b01347e2510d808e03c404141f183e201ba82cc1d700ca061482c46fb8f3e1bea885c0f301530254054510980ca075c0c5815aa19b03ac17646f58dea0a62380c30f0dd51bde38086f6a177074402f8315217543260ed85290405413e131904e8e431dac390504f81ce4332375c2c900be074486486eb209d1bbe18986ee8dd71bac3d5871c8e771c8c39d4feb80963faa883c09703c243da882c0fb010b018c0424fbd80963ef2881c0310769440622290e6a1ff055409150fd841a08ca7d4c0991f511ae607c8082817f1ae405f50fb820610d406e50f782061b1621b80dc8d6f)) (q (ReplayFast.packedGroup 6 0x3ba220dc41b201d1f66013801906e639ac09d813309c219d40cf91690949011606780cb008a144220dc0cd0052165412b40458cfa026c04b924f0fb219c433984b309fe11dc20d8045109e2124423880f0c9a4934420c45321a9011633886730836033c060809b012a00ac00c809908da0ebc022881311fe23ac46980a3089e38f47248295072e49da022c41b0966193493a867d0f861d5402284928837033c060809b012a00ac00c85910b1a11cc1d9841a901f164442b47d9819e032c045c65d0a2d0116437839510d500564308841110622c445c88ad249e22a4455867d116e19343e187550fb2026c04a808b012e12d423c88bf03d2124c24a8045024a203c0f68129037a06dc7118e1906760a4c1bc870f002922fe9008520917313bc49a488390c222fc4209165110622e426e8fbe917322a440781a50182009c00c80971172197433984e30fd204d4041812b1ad205c472b48b989de033c06585189107203c06780cb0136009c00c8099012e22b4927850309fe18f4320867309c6487409a85b91cd121864309165107e220c927880d117221fa477c1ff033522e618286490cfa033404a8029012e06944778681248a1c6c93f8347054e0aac18783111d5a3aac45c8eae91df123c04d80950b9e1734477926f08420e9449248b984e2095a441c83f247645944068649110622e447f82950b860c1477e9245069e0694486850311f522e614a85c3060a192404a80270032026477e924511720c4470081b903763ae472d81ff026922e632480cb0182025404c891309723b6a441d23b110620fc8b2880d0c9219f404d80950132025c45c8903226a499448088eb0b9a028c340871b24fe069447d85032466243245cc83f22ca2034324867d012a025c8a9922111e2173c05186810e3649fc91e8503128222e43df52218caa192492d92210f1a1ebc33584cf11c149fe1828dfd06220d1a8a9c09b0132454a93ecf990d0d499604d8099226a0254015801924c93d9e1a78f66a4f737f41898e0e8c7318e493cc755092548ee91d880ca4ef240c89a8900a4eb173c477523ba47621d4927851b126949ce31d85b8a4e3493c49ac0cf01961442492c901126a493c2e18295124a0694922526f8136026489a8886a4db1744343523b907e459491d84cb24d93b6e33e85c3225a3b6a936c6490cfa218444386550b9a466a935c7af0cd549a62f08618a4cf0d3434a523b8996192433e923b0d021c6c43080990a36192406580c1012a499c76dc305052a3bf41a483111c023b6c0dc81bb1d72396c0c98202a4cf026c04c9135111d48ee04d8099226a48ea932c3b30841493604d80990b961704428913510a539ae7118e6b06824932931c42f0bbe1dac35d52619cee06e46f2524d812a025c9268e6a9d5306f4754525f904e0894443525d852a491292dc09b012a4966231841e9cf714cc2a74e699c460a5406680cb124e140c1b488b91cd5388e04c8e691c4606e40dd8e7a9c4739a404a80991bd206dc711523da47a206a477c09b0132170c2e688eea4af11ec24a524f8136025c9275255901a1f9c0958874a4a711e425d8494a00b196c0a284bb025612c48028494a4a314cc14a83dd0b55493e24184fea49b492418a8e571d5206f46fe524b8aca191a924c095012e3be473381bd1c1d491e3d486a30c11491633e8099012e0d2469c912ca487170c14a83490b521c5e3c587168f3b1e743d44efb8f521dfc2a64e69812a026404b8e111df606f473452418f1616a245cc8b9069e2502495c92b069e22b28d3d1a70b5142268448686a47f026c04c85bd0b8e1714477c8f1226a23ba91ec1a5124d48ee41f85c3111d48e604d809922b5488689e893d0b92214a89ec5bd0b86215a77ec67d227939f673e85c50b7e24f273ec9350b7a24e2735c095012e389673592211cfa06ec7124e6b9cd63bf291bc5c70f8522de04d80990b86173445b88b8a46b11cc20f5233869e1efa45bd135116d48c635284949c3706f40db8e1aa45f026c04a841ea45b1a8c3d4522ba37a124a914c67b0f19489e2f1861ca44b192433587af24471dec3c686310a9d459606591649cd739ac0de8e12a44306dc0dc8dec9c5b06ec7164aa18dbe0522548caa115220e5c541521f8c5618d4257513d8b860a5489e421b8436087432344718a2e031423850eb885a0dec1e090eb07c948762948516a43710bc1bd83c0a43303fc0ec80dca42f03fc90ac1db01b948461678fec9b8748446e182651ea9484e07c804b20bd4846130826d1b751f2e3e587aca41f0e647eb520d8a661542905c403080237ba904c60b240f1a8c3da5183a3060eea0b9cdf702e6377a856d0ad09e5481608080f31be93a4e15e82c11d25480e1ee8e18a4031dd43e151ff81320b6406e51fd821204346f0506f80ba41ba8fdc059006547e633386468def032406386930c010a5e15d82ed0dee0a5a14cc2bb04120a9414c51f788620ef28fac60705e547ce0ee811902c547c6168827706053d9e14a85d31ecd47be23c84b5092947a623c91e8a3db14848f5c7750fa947a625a8689092a1d443e851a38cc2468a09ec113035904de09e801b026d479e2e98686a3cb120c25251e385b63fb28f0c4dd23b51e262a683b78efa1e221d6c3ad003e0eda8efc7a90d4618328eec37f075d476e24184a6a3b31d3c3bd854d0c6a) (ReplayFast.packedGroup 6 0xcb401c84e10fd61fe42c8808b0ce100e6807858d007204941968fbf092e229c259859110562394482893712320e6423c84950ea61dfc42a88ab8b9a22aa453c5911261125e1968fbf0072049433684b300d2019c45388db11fa24b41cc85c5122211e424b87530efe23b42a6892f0a6216242f98834914f1154433403980720cb40128017114e3b8445d48a7807220bc7df84b300ca018c3f588db11a2066446a81e9204100e6417832d00ca018c45388b3033200e4433832d00d2019c0128017079a0f4c7ad83b30b3615641b88f29104500e601c80e90cd2099403786ab0e1a0cfa459c82f065a35c43ef8265116535c62ce87f90fd522ce196806900ce009400b87eb079a0f4c3fc8f5b0b2e0eca453c867105e0cb445385910ff1229e03280630332229c0328063004a005c41a88b31dc23612459ced900ce018c42e831306220db46d848a7865a0354068806900ce019403183c51b0e36d418985171db2229c2c688b2917701a445d83cd07a63a6245dc06900c635cc1e28d70915f0194031911a905f20bc452ced9106b03540688516905f403c41788db106a2292417d00f02ca0cb44178455106a22ec2ce8dbe906b0cb4197882a905f22bc1978595105d20ae2ca859110551ff62e288be8ff31fe422a87fc905720ac22a8834a30b11e42494f5186ee4612794c06900ce018c6da8f2904d23d42045c0d501a2022a196c32d1f7d47760ba8d7a865b0354068832d0a2d446e72c911b02ee45960b68d66a237019472c806321a735ec0b48d6a9cb305f40bc81711cb1416e12286c702a140c61b48372a00f406c802d0d30fa93d9e33086709e9b01a403385e90b0d202640487e4865b0cb47a6865d1eaf16543384f4d9db236fe42e87e5065e208a459c39911650cb6270832c905314e42c2432d8cba19c406a80c3065a1644239432d8cba19c419690151b7e0d844144f27903646d276dc7570ed936fe32e867100d2019c0318025002e36fc7af8db71e4e219a6dfc06900ca018c01280170626362477682650b1a0ecc77483c90b2a20aa414c063004a005c45288a71e9a16542c6882911660ecc13283991b950cb632e867100ce0194349832d1db63d342ca8edb0186018c414826104ca45646df4f4d914a01a40338063004a005c7af8db71e4f0f247ae8ee18b1a0eca76dc0671db60c441898f569db7019c0328ed3061e3b8276cc06700ca0d841924eaf85060222756c01d04ad3aae355872d079a0eec00380709d530af482b46ef82e21bba735c697047d39a60c7815c9cbb0ddc1e383ba9caf081c724c2cb047d391e88d87489c7b01340434e398a8216ea711c5f50a8215fa70cc37f07ed384e0e6905a9c0b199434a4dfd8432095a628c1cf021a0542519c1d3021205a48bd4947871a191a0c2c18502b925061618244927f015c1d849358e461772495c3ab00aa1582486c653121a140c67649278e321d9c279490d8ca618ac327862f0caa2432492c78b0ec9243e8c5841e921b305c1b086950ba217cc67e8c5114662cac0d292429207260c503812b174d2026404812b10e12406032815d004e037247dc7af11eb1dec2a648f18cf60c140d290069153172c45448ed873223ae299854c91530e5c2a6481f83b247fa40ec6510cd5206e2e284c907324762248c6350922154240cc53b226a478c2d9481587e21082409c55d0ab601648ee48078b9e028c400c7a90e82103a3c4c5c50ba614cc3c485a68fef137c8ed47dd80a602ba3ecc77d0f35106e2708672876b0c4479340458eae12c200ac865002a01141da841b10963efc40384dd09c621243f1871588f2401220dc41b22ca033406580990e2a20543ec881b052a1f74339865d06d2207c1a7881c8fbb030401380190132137427181350fba020c0a28e5b02f236023ecc8150182026c01580270032026489a88eb103219cc26e84e3102604d43ee881101060ecc0a283991cba05e46c247158836459406780cb0e2a13bc0d287d90ce6197428c47d9804e006426e84e3026a14a44544715883645943ec8715052a2004475867309ba49943fb48eb8136026493947f7a2ca0254013801909c604d4475890f11f623b43fb80a3025605146ef48eba2ca0334065850306d214a473548018136025c4938917249e13fc48184770c7a401433984e30ff51f661a788eb0fb2026c04b850309fe248448684770c7a401433984e3100123ae92784dd1f8624aa3ecc34d083600ac013892b091a19743ec85290ce51c5620d830522ca03340658099068a1c543a8881d06d219742818673121e137427188fb0fee21860959252903b3d341898ed8876b011400a8861019e0334065809910b620741da925b128623ac494924f0a0649941b489470c023d9c49f48eb90b6496c4a185c9103a0c140d2915324ba24fa1dad165019a032c04d80950132025c47a80a311d60a5449f9135076a24a40d28dfd0622150470985bb0be60da21dac93b11ea0334065809500560064927850312160ed41b48947073a0d3c72348eba2ca033406580950132025c7088e01034a0c444948e390a060da2022c861008a2272469c663206122e63279266916f1934458c305069e3bf2456c59304ad22ae11285529153025c04a927b24920c4c7548e5691070d3477e486f8b824942427c4510c11203e4078e0908023812407c403080a))) (q (q (ReplayFast.packedGroup 6 0x12cc25353618906016402a84a89fe73fcc40e535f8b9a1e329aec39926b749e44755359873223b493cd2790f0133be23c8ceea0170e748055305a60a19aa9abc333130522b62bf88ad0b114d561ce839918e54d4e1ce8fd6a6a313241cc8492a69f11ec915534d873a47629a5ca6906622d72709c0ed1c254d2605181c4a68f0e5c5bf5345925e379a98dd31b0f014d0e00e90b0a68316fc2e18ad4a367158c2ae83a923654cfe2cc861ea5971dd43ae87550cae11e4965533d8cce0caa915c64d24554cee17e861ca673198499753378c9a133c95842ff85fe0bdc06e459d8b3a0cb299ac051015d4cce2e891d0928f0e2c4a353318b2e185a482c58b2632160c30d890520814cbe2ce8670a65b12e42658cf0a64f16fc993532b8b861704565440d81461032994c2e3197b111c30f4b3b967617342e58b1296772cec2e78cbca64f170c2e08b10a64b1a0405186db03894c8e05193218f861d0c206531f875e158298ecfa510394c6e3aa849aa55f476495753198a72162c2ae531788660fe298ac2211fad4c4e25c84cf191546f68de849aa6230e748c2530f870a10ec1fc530d8cf214cc2df930b9faa153a984c41108661294242848307f94c1e261866aa60b1ebc3b08f90a607197c2c4530181920ff297fc1a5143d4bf64c5833316c94bee1fe843308454be60f68f0088eb148423a866aa5ef19243258bd8a01b40341a452f58ec246d2979c02f003e04e2978c335131546563c59194a5df115430451958b7e4652976c62b0cd54bae1c683fca5d3133c33552e78cc614e42c4449989324b963aa8780a5234a4431186250b56249427a52918f7a472c3af9290a5c7199419352e18cc6162296fc38d06fe156a96ec4cf171506d60ee81b4a5b7040423952d9887e180296bc58d1ad14b5622a8f00a5a7163480752d18cbe15fa967c2c90ddd4b3625f84d518ed4b2e24984af078a147a805c47b2016464a964c33116b5402e8058492a58f0e648ec87aea58b01641d95267a4ce067a961ca5b06622d3a960c81d0cd64afe3298bbca57b0e647f852bb827e12c295cd02f17114ade2e9879ea56b1e2c3e98686a56719243268baca39719e48e552b18cee1e34957c7af10394ab62e28680a55718a43c652a98b7a346a953c33112e54a960f48372a543192c95052a3899212d45c050b7a16e1a1a950c6790b7e14cc8e54d199a3e171468c529f8ca219545b2529d8cfa19e45ba529b8992132c5c652998cee19e45f05297a52e2f542de8bd6a52f17142df8bdca2ef01648bb525383ca058a8fac3c924a53aae0748eaa8ddf0994377516d81de47d2238c43708e10d6e162835aa25f0b248b6504f857a413a34fc0e90d3d1f2607387c89ac3111c6b048ed8b7e23b2071c0e3225d48661699218a43b076c90e517d820645f28bdc1d322f546662e39198814b038c05247c5885a1f123e0c2c70f8149be139926ea49301649244379884e0de2906c1972441478e0f091e29c530784714418583ae06128f8c5bf241943c607d91f08d6f03ec35b4047808e43c20d7c1e1035d3e9e16b8fa6a52b014411b529387f60fe4241837f09514a4631a84f4a51f111416d80dca51b114c28f528b9f420aca944c4dd0ce54a1e329866aa50b165480752838b1a0cb2940c3611c0949fe3cc860a8e571cac000800d230549ee2e2854c8483125c120525386ee00f4132831324a61a9c3939061077a02f4121527784861afc03752758dbe01c2939c645065549be02590bea08309c4820526782c2452c0d0525d81ee02b2735c4971cd5494e0b88074a4a3081c12e823c8a2b11140f386930a29250610589409e0b015409d4d179e0a345c2e385c51979345e7828d170b963312782c5bd0b8216fc65f4e2d963e17246724db19b6238b47824d999cb2362c0b48d769acf05ec6b34d61879a3662482c6670a7215fa3c9c9051bb61e4c6ee49059ac22412540c39d07322a02926c0bd017608f4363814ea303081c164823c81e303c48c0524984fe15641078232a48b078409e52438c8e0e0c91ec54500653e6e3288f9b0d090de61bc840107bd3ff610a8ffca4770b24187903c89fb048427e9034a44303e4044520182fa039403751e3887a13ec28a51678a8e0fbc2d9511b93b627a41128a06a227026c032832306360864323838d0065438e02980a89cc335dc0b88e60a0d3023c08681cf20b9408602680829d5f03ec7574f4d803e0f0a794c5cb0a993c7623d8492925f081c4974f1b8f5e1d3c7f84f01a4021492770c5271d3313bc2884e2989f640d270bc1cb01d641ba6ebc48d0c8d36c60de81b71c3936667ba83d31f09365e2ad8d958c8212a26c7cd951b320f146cb4d73878a36226b8c021002e04ec26f81329ad70c543d94d698a72156a352c6a50cd535861e783cd1f15356e10590569ab30b0c834493784be459a498c011078124be12d8ea8925b197433749199bae10146b049119e360f3478e49059f0a0f5c7c348fd8a6616fc2a748e58a72157246dc59f0a72158246ac7370dd1161e16490e28b07161c31d858291a3009400b9112916722cc78081bb1c5122ce0de81b71c2d229e360814890ab1944342482f87e216ca415c6631e991fe63fc8d6b1aae06e46b447f98ff2356c0dd8d8e8ff306f40db8d58892f004c00290f2865b1974338408b83d2066201cc82f1f7e) (ReplayFast.packedGroup 6 0x51ba642c479190938c67188f631c860aac79a4e319c620a941568e3e9c6338c41538f30a90b10dc28b54839fa6160aa40c2cf054151fe16782d50b6951f629d93190bc248442da547b859e0a72a3cc29506894f9606293e4a8ef07740ae54538a761574a2993eb80b2156a071c58b24d1010602080e28423190c10893eaa8eb0cbc5b14e619cc205e40b48d8aa8e7077408c815aa8e3077c81a518d805a4632a37c37f00654c7e8dd853b28ae0074018931e8297052c0048776a8db516456d546b87160fdaa31c11d02c545061959141064d4b3696684d528c5509e0629426a8d317442da529ba53613faa33c53b237616e41079456a8cb0fd48dd4cefa7a213fa66cd41f19de3362a31cbef17ea132c5fe544d8c3e513430c54618cce512c323545fa4a60662a2ec32b28b7047432351bd8c9a46f2a2ccb79052a2f7aa2bc5b90bce0a72a2acb0309962bf2a29c53b0b72425c2ae544b860e512aa28cb0b16721324591544f83ca067aa26c43908d9512e1848032a89310dc23649ab9356269c26c8c7a9357134c26589aaa7d34a8c9f48ba0a88f19141935445898625f29ddd3bb181d50ee18586468e57018439545158a2a50eaa21c6612881045608a81170c8d50a63289428a8830c24193543f83b6145aa1ecb65066229c28c7c1db231d50ee0f28324a873113c1ca943789923de2a1ac5d31fed4c4e16a86949dd3456480a49c39772130c5c549c1898e27024dfc9c3136326c426884bb191d0f9e20f918b07ce3f424d6c9bf099e134c4d649bf98fe136c4df49bb899e136c4dd496792ce2bfc26d896892cf130c263896696372c6c26784b915fd2c6e58d84c315f933469898c7f09863342772c47b236d273625b84d112f9270e66a89c3098a320a4d8c9b1096e27326c2cee91b0a0f347724d038ca2194c68154338c7a1292a18c5330b4d50be14590a7050d33b623d847919d950b6329919aa413174c904881ca84b0e74a1251b7a36e1ef2a15c6571fc21a12a14c6570cb23062856c657090242b4342542781921462a12c39918e9508e1cb88aaa8430e741cc8c6ea83f11ec2408cd49f3b119422e80dc924b24947ce5357a6ae2d72a0ec65319f5506e25f8ccea833049425353938cf24e4a91ec5432479505e5d984c3170950561cf84a89fc33f8425846378c6e13ca978d2f114e139ee2df82251cf5504e1998986808b01143d654118b7e39ea9bdc48126f5503e2e98fa4a81b04948f7530d8bd218648ab86169f4b1734325878d0f7a4c343cc87850c160a949fe4e7b8cd63e9473d540b8eae1eb29bdc65b028a4deaa04c48126f5501e1cb8b84a6f74dec27950fba1f61de293ed27d0f2d501632b8481215a406aa01d3f70a211e4632d87909e4f132479351eda3da406aa00cd0b2172340a9ffc5d30cae437295ad2b527fb14cc2d44fd58cf23f529fdc22512b14fe63ec860c9a0f19ec33c8d069e4f115479352418f5214cc92053f7888a40529bdd37b09614fd6018848ca7e70f74204535d87322df2993c4c926b92cee9938b3aa7e3192c98653ef873a3c749f6d2e50aa54d6e1ce935aa7d7156c02c822ea7d312f45bf53e78192145a9f2c0d908d94f8e06d8510a7c304740af53df8f42147a9eec6630d294f6e21e83faa7b30b9c30551a987b646a28dbc75f09e53fc626491b71fe14f5e27386748f431dd43d053d588a6113c64053d3872a48aa691c6770cf2348a9e8c43d07f14f3e32986a51fe14e7e1ca8ff0995f111c28f455f8a72157a58fc7410ea52c3e58785cf0b822c7a587ccaf0b862c3a995d32b273e2b5a9e6c5d30c114f2e00e8031075d4f26316922aa3f314e48fc53c788f613ca716c4cb099e134c4d54b219c5a16f42e18b20a78b17248cd53c38a7e08ac2b053c18cb21a1a9dfc45505ce477a9dec2e705614eee61184c917f94ed65c284cf17494b3660684cf17e94a6e21e8516a46b025404d80c1019e48d2679c45512ed3336666929b259a4ed2666cccd277233ca666cccd19be130c63d53b98972133c64353b78786160a679cc9d096e33ca9daccd5097a320a9d9c15d06494ec6229845516f94ebe25f8b80a5eb4bd485c53ad8cf619e45e153ab8caa194c5ab53a98caa466a9d3d3a712ee13045c053a789ae12f44be539d869a0dca4e3d39d138d4e963448be4a7470b8c1b953a18ba63e6a9cfc5cf17314e7626c84bf09aa26a24e3c9c7098e136c64349c79356130c4e3539b819214429ccc45110014e5e1648936a5f74bec2105395884203dc23953938f7a1d7c7ce5391874a4e3e1bf83f8a71b138433a4b439686170c2de8b4aa0ef4bd47c84b13962617042e185bd1629331e02e9076998b33142e185bd16912d165a285c10b862c5a5a2cb450b9e331a9c5c667049e14e42c78580a157199c8555389887211ca9c3c5850b024e1622183c2a70712fc7cd5381842608ba9bfc4d525614d3e33d934e9a3f17443054cc59a3e17245a24b439a4217245a34b13962633142e78b42a6fb07b445f4b138b8e1724589537b8eb61d8a7eacfd511d54de633393778a8a191a9bac0f50c394db6320863d26d9424606d9090a6e7113c28f537189aa153c9b7cfa50cd54db61298588a33719248cd536b898633c249fc483127d4da629f822b0ab94d9e29c858b0ab54d9626a8b7c927f12948ed837f127d490e3339242a6c7)) (q (ReplayFast.packedGroup 6 0xe3c1ed8788ab67026404d9134ab6312cc7e155af808e0662ad6c5c50c1556ae1b08014ab532ee422a8b80ab4f2d541988a60ab4b13ec7e455a394ce2f2c1128ad2ab430894566559f899e134c4bb559d8d4e01baacdc5bf1fa90bde17b824b05155666a538616820317b4080504b81de412aacbc2950691422632c8677069e4222acad4a72501564e2a095918be616d2ac7c45123bd56361929441a882430a6fec5891bfa0c5c323558b844a23f26fec2dd1bf956261c584f707f9561e08a8032ab0b0c9c19581e328ba0572ac1c483094e560692284fea4d74764935557d843255f2abfc5f30afd44a600e9128aafb0b7418b8256aaf7013c05755798cfa466aabbc591065955d62f99280aae711443065571874a1292a58c5e90b1652c430b54a7888a529a9fcc5c504d609b49fc8552a55f0e542e592aeaadf111421e9186aadb198c2f98580a487512c921556baa4609a48635569a9b60d84702837303f617ba7fac6531fe93f8632b8fe12035559e26f84aaa1f711ec299839d1e520f7487d556591da133c9b7556380ae1292ab0c34f060a0d12aafc64d12f53cd62a08f34aabb118c20c555b8bc2461aaacc1bd036e383aa23c63d288d555e16e8256aaab10c47355553839a03b435e4f55aaa609741338f54aaa73cdc1308f2ea947093c14352918cf24a4277fc64d0f1919be26e866e9c4f0794a88851906ba381270ace15037606dc7134e159c2a06f477f4e6f9cde37c2733ce671bcd3a1607e8fb10056007c06e808506ba528a739cdf71ce606e47424e799cda06e473f4e6f9d0206e47374e679cce06e473c55519bde379c6f88431040e0ddc1e390669e0f06f40dd8f06aa9f08945ec554d899e2972aa5cb5d044a2b12aa4c5c923bd551e2d288e0aa8b03740148256aa4700eca915543807601c2aa0c2e10c01362e0b6817d0302362aa9fc02d1ffd54f60168132aa7700ac1d855378a7654daa9cc115026554dea3f90f6aa6b04f427f553383ca54c60b2815caa5f086c14e552d887a3862a95c107035954a62ac94eeaa4f086c7ff50c7a18e0bb2a92c5410b69548e134806eaa431b8c0f9551f927e13fa952c34d254954762e485c51609546e06280d908dd546626f81a0aa2f10cc9c753ff99564ffc656550b8036542aa8ac305068d544e0f081acaa2307940b0516582ee07a472c9164aa1f016401983a329dd543618e8372a0970b04825916c852f08241528296aa1700bc1d85509806200bc1858382aa0f0c1c9bc50b5839642d40a44ec7861e3b1aa82d2810029540e07e8088aa03442400d90a4a9ff085416b825681030444040815aa8ef0464a3b54fd82c2057c062913ea9f746441de94f9801a004c82b515187964542a7bc37f27a153d6215851ea9ab14e4a6a54f38222057a881c059220608daa78c42708b153be02c8236a9db094c11754eb8b8a53a632592250c5618a4985438d8c8213fc1c693d0a9cf10f41fb54e58732133ca71d36f0aa5515e12783249c87156ca2b84111c85538633b9088a9bf15048c38fd30b1153767e9949aa9b707d4a6cc35f06e5535e17e85990c3153562c7855ca9a7016471f52418c96490297cc67d25f12a662e38a98a1f303bc87c50d780b6435aa68c273281b083412b516b862645aa6a8c429095a3972362c0fd00c6079c36248a581320b5c06e4891885a0dec1dd421d85420a7410e85b291030464714487781fa149ca24487181ee10cc20980ab003e0fda41dc53b0b6920d62f18618891f163c11b40399db220d401c8871091e1a962708fc2891f21dc4408867097a229442e865b01aa030c033806311320cc4411848f05160bf441d889108e6172422a8d512335123e0338063002e008c817889105fa166411b8284807321dc452885d0cb600e44408877096a123c44c86a5281953363a78732a81b21dc76c888100ca018c2728871281a067276cc835299a3b6442e54cd8fca0ccca6654cf81ce01caa66c0391131532e218820720cd53261e48f7aa98f1c4c1a254c58c8618ec19554c38042005c09d5231a46219aaa60cd950ac145b6160916c86b707441ad504f8626413aa18c5bf28614ff62df93fc91d716fc4754c598cee31620c2c111030952fe3308f968ffb192c3fe52638126498a835c05d20d552f61879180a307486c83f8242a0cf419c7244eab87a600f403847b9800a08fa008c16b1d560f347ed87b90022000c8c1535f8c964d7a911c64b244504d67f78134a977194c263866aa973198c2ff8694a96f1204a5ac1a509e552ce3a7939ea96317a4469858b22ae1862a57d30d11a552b6801861ca957015c1d754a98cba3e5a080c101214546ae26f84a68bdf17bc8d5501788f604ac24a9017037d529e16a9216a94b0d941b180dca9470bd41b947cb8f962072a50c97b066a2982a4fc0c701921802a4ec0d701b21802a4dc5b51f4e1622a4cd47f0605525e04a809b0841525604b809b09fd524e0aa832aa92318f431f8122a91f0e942ad548d8cce093c9c3548b8a7a0e8c2ad53bb9c7e13fa46bc4c709b6235a2bcc5790c8d390e29d88131c8516163338584a59b4b349dd54898906121c81a4cff9dfa33fa158c2950561521e52e84d514cd51be02a822ea8cf0e94211531f8cfa2dea62cc67b0cfa31627b1c3a3090a12a279ac5e10b693cc67d394829c87519c98f4e3f8136) (q (ReplayFast.packedGroup 6 0x109c0498fe91bca49346f890f920fe146c71e80891bde03140648e9906f149362b99344a1f33fa46f2842701261d1483f8e3d1bde482c1e28456a0ff09ec9a24375857a0b041ba8de6a04305940f94e93831e37da6a8c1631bbd24c613d8df888b70eec6f380f9241a575c6fb8def057a05d4130831308b637948878df51aa21cb43978fdb20a60534007823c88b70c4c0ba820724a2493437887311cb90eee12d83758ade37ea12dc5d12bce0eec6ef83751bd6096c0b2845b1bce09ecaf385d10776377c1ba8deb04b6059422d8de7032e37dc21880f92bae37bc1e38e5d0e5a42047ed874912620c341888ded05ba3ab2498c063029a053c8fe81c703a6025c6f682dd0d8a03746fa843d2bc243e222dc2c1086257d418982430dda1bc47ed8731126205321bad5e7086245a41418def241a37dc72e872d0e5e3f6c829837502ca116c6f382cb06260914007814c88b703e422d830d2685116e0a781d32bf50dd6141922084b703e412d8fb520be0dd46fa425b81f240846f795e70096379412d8de704f6022212dc25b1c5a1cbc8298e56877737ecaf380f9031640846f783bb1bea443c7da8de50112006c141827b221237ac6f38e93061a38b483f92508777062c1dd8eaf1bd50eee6fd84312bce03e40c590211bde0ddc89383bb21021d240eb860701de116c28d8202abcf579cb028ddeabcf12b4b018df7032e3abc21b8deb2bce37d2b02c0f903ae062c0ae801b1f6a417c6fa8375050637aab00c4452c06377c0eb9600ac0712b46fb81971f8a14a47e491d709cd580607c818b02ba51dc0b089010036378418682d505c20b6c16f8fb520be37ac6f68de91bce37d412c80ef04164152affc0f900c64852afec0e900e557ee1b78decabcf37e41ba920ca24f0f341e583c51aae37dc7e28dee86eb579c8938d5685e30a9412d82f0801b0f343d590db001a0dd46f94ead9d5a02129a1c277268602128eec16d20c513f6186835f06de378c27e81cb02da47f40a44d5b8122356a27cc059038e07340e581c91bda377c6f084370a4e019404b81190a2e14448f9869109f20c6410991dcab3b090c81e906100025672afcc5d104760ee48878582abeb096c1318df91bca355caf9910f1be957ce13095f32bea57de381916cabeb10c48409099077a004c72455f39bf257c46ab828100960b2c1e580871bee063c6ef831322da3f8c12155f181de0b2c13195ef879a5552a8bc4112a2d45560f3843700c603f48ff82e10d2644dc04d8df90c1e4552af6c42d085237cc6fa809b0d8957ae2088deeabd343e42ee83ff0b420fe2a96cfd31be145362b68df8a09f3f4c6f94881a09e377a3c7c8811bc11cd61b68ded03a2074c6f088811bbd0dd6214952d0f1e1cd48408745077a43e41ba801306ee0ffc8a68deeaa5b10f404d8067038e0b0430380ef085217742ef85a10d0654b41de90810e9243e422d83ff0a364f448f1802f1bc207440e481cf1bda378c6ef82dd063a03740fd815aaa5b0dd47e884fb1bc207440e491f79bda0db46f1514d887a026c6fc82c10c0e10a4a9693d109f616846f0917703a207240e78de51bda378c6ef91f71bce096c2ee914d047d47de03281c71bf2181c07782dd063a037407c8d5704da449c84794ff1bd1003600682c10c0e03bc21480610d7a436439191f70bb94c867d38de8a3ef0dec1bb8d271a521704990427384e643f2890cdeb0582181c12c80ef079a448439786ad23ee001c0395127858203bc12c83cd2aaa379c30382751bca00ec8938072abcf0b04303825901de09ec1408de71bca395c84c870305e5492e0f181610346078c032924b1aae063c6fb83cb078e37d46f78df901fa40e421b91ff04b209ec6f48d591bcd492e0f183cf07920f346fb8def1bea37e421b852724a6145c288801b005e046c08e86910c8e15541d8841109fd47761c180329d973ef4761c25d1bc938b61bb8431078115ae2b5924a9c0704f42534dcd81ba17bc21b861c937b26f46e683cd1ef126f61e283c91bb126ae4d58e2d09b613544de4b198b9a172c58c4d9b9c06366c0b88ec29c07060c8ee4dff9bfe0aac1528e029bff37fc1538ecaabcb258c4f4812b1599578e9058e9c9d47578475184051be9578620384011be5391e0748e4729e1577e214851d0796116aaeec10920d5576e1328076abb3015c09d54f1880253c2aebc04d010957561bf83b29e5f3cbc1358dba8423084411855d3869e401a8b2c64b0f19434e2e58afa9cb339648b290d2aba30f341e28dceab9f138c28755cd86e222baae5c5270ce94e4e2e09392ab9307fc1b94e3b9c7621d2ae3c649117d571633e8679119123fe47f84b90996244a47fc8f9097e23fa739c4530a4938ee25c887a9c230a5404d80950132025c0518e3b1c220f740d288c89b6336c47395153a2a639f2ae1c3a5292d230e33d867d11850a5e0778296ab83234c2f4836b0c31498615582a71d1538e6067802b0785190e04d80991c7118fe31f86430afd3bde127828a9cef028c2074e65a4c2399270fce1f1dee06ec73b4e2183763882737d319003200a411748b3916639ba8afc0c122bd56fe84083bcaaff198c2a0957e925b033c066892d20121802adec031005e0c2a6cac3a51b2a470aaddc6790b821e329bbc66326ed56e601784892b6f544c27f536fa6de23aaadac423083e) (ReplayFast.packedGroup 6 0x1c3c1338df91bd645a46f78377078a15bc1de8dfb0e5a1cc41668fdb0e1a554a387c061029e378c0e5816d085203b472e8de7062238a483a86c90e1e0cda83ac14f1bc6072c0308149001247f405f809703c20afc1668deb1bf603ec8804e29829e378c0b681cb1fb6052408391fd1c5237cc0da8df89cbb0c44103825d059208f440fc6ed21323f6c842870d8012052235cc311029e378c0b681cb08b6379c103825d059208f489786ed1bc21c7c1ac868303c2149ca42445b829e0d346fc83730777185487842ef84ee0dca139c3111bbd096e02686b8829f37e407c814f1be2096c40f8dfb1bda0bbc6f5828322b1053e89f814f047715b46fd414f81f23eec6f283bb04b241d46f694bd21321c0c376870d1fb60a0c6f5830f047645b46fa845b1bbe09cc0a78df688b703e47dd8de50776096483a8ded297a426438182831bd645b46fa843503ae062c8a4414f9bda04fc0ba81d3064a0cf40a7852b1f1d0eee83a8ded047603e490695d7011202146fb8def0316007cb048ddf064a0c5453983d11f6237d2177c25b077637ec6f391091bee0bbc22d84291bea183c7e0445b81f2575c6f783bb1bce096c6fd83752c02397422d872f1bbe414c909510985de483240fc25b1bf644246f38445103d484ea80818b061a484caffd2511bc944266fc85730ade37c412d8dfaa0eb110440f427383a60afc1398d5701ce1bbc0b8826d1bce41d4390870506b20bcc7d38de901221a6c2eb960e9f973fb46f242ef81f23eec6f28259297a426438186e920f60a0c6f582c904b637ec1778de901320b6c7e580d92bfd3f2e16d809901f2018c7e542ef84b603e47dd8de51a4e34a4152829905de0bb42de80ef248d207e07c8fbb1bca018c0ec881f1bd2585c1418deb054a44246f8825b1bf60b84af680dd2c02212a884c06301f2207c6f48fbb1bca585c1418deb0586081c12c823b221208f4374907b053215b46fd85a5209d585e03180f903b23eec6f2823b241a575c0428df70032007c06e825d05c237ec1e19550a27f15cc6f35109861a03e46f383131bbe44240c5913eabd757ac237561581b6035c34185170a3614ac2938de31bee05bc0f9509585ae37a404882d11bd60b7c6fd805d0572036c06b80ef0856181c35e86b50e461b342ee85df0b4a1a0c6f9851909de13ec6f091fd068206aa7f1c1d300ba0c547f19085212a416e84c800f04893f8e004800b20b50bc630380ef05720b7416c8de71bd257ccafa8de51ab23f8c1784c5185720b441698de71bda082c18a82450d8e3142b09c6030c0e11cc6fa5611839607346ef831d1bd9583e2bd8dfaac1b0c740b1945b8236516a104c2090586097c11f560b82ca05ac0ad8dde9d87096407e91451d8558260258ec282971d243a290710295581e03180fb01b94776186831d23ba377ab02c3cd079e37d4b01c5271bed579e047914cabc3016487e55bf81be030c03b954300e209946f280351bce083471f524d80d603fc0cc86bf02ca040c6fa80df01921c948958df121b60f343988df90d5e01dcaa1807104b209946f280351bce43f62ac90fc8e4b040c6fa80df019203146f7920b1d560f4c35386af0e4a1d2c1bc845709de146c28851fb839a0afc3bb4ea99bd609b40f4806b020a06840b280df2402548c01a80051bca13e42ac8ea91bce083413a8234a29b06b46f047cd8b5e0a7a162c091058a421238ec56f1bf11afe0ab806502ca0c3421286eb1aae1c746fb924d0f9a37c421684310d7e37cc6fd8de701360b7c06e47cd80ca1bac38e81a123f637d46ab914d1bf610bc6f9809b0f9a462412a8de68e3b1bac6ab80b5017a10940b2830d0e3a37d4214842b1be237ec8958def0af63aac6f386a704ca53c683082428e3b1bac6ab80b5017a10940ab816524ee37c421684311be637ec293871d0a2e14446f3866509ee0c6c2ba8646a4ef0c3489583c31bde199c1c4803d0636379c13292768dd7063c37547cdaa5a1c7603580bb017a1094223815502ae059418694f11bda56fc6f181a10a4e145c34183590e3a1aa484c87ccab7f019474c92050d7e37da876c2bd058637ac8768de8a9e3055c0328425085a10c46f98dfb01361a4c89b85170a4e4932375c18b23f637d43758ded06320c84a788df1086257b41708dfaa9e30e247d8524da49a068407e91fb1be94d168278df0a49b48148fdc429085637c48a68dfa8dd71bac07e81a08dd71bac0d046bf816a02f421283cf085a10c46f98dfb0136037416d82d51bd237ac1058263047a1afc03b46eb82aa055c032830d084a3a146f8842d086237cc6fd809b01ba0b7c16d82d51bce37a46f582610dd645467148de0a1f315a46fc4e99831a430a37fc38323f509ce0cb80f9219106d60308427012603b40da83c5079637bc6fb804d22d237ac1ba907f0eee1ad436e86ff0e6e3a64810845505e609841338de71bca1564139507f838e072c0e48ddf1bc2063c08c815c836b03b41bd8061084e024c03190f91bd60dd483f87390e9242140e681cb039237b46ef8de1023206d4aef86f79bee063c86141b5812e109c30186071bf644dc37b85a107ca13bc0da50f981da0dec213916924163abc87c81cb1bbe063c6fb91512b7e1d2287cd1691bde03ec14180ed06f601842138093077a42043a4908529e20ae43018302a0ff109c1bd95be9d33))))) (q (q (q (ReplayFast.packedGroup 6 0x37d407486c91bee063c83f8ddf210a0c4c38646c981d2379c6f882071c921bc43a5814f1bc65544aef86071bd645a46fc438582060a0c044837982ca076215dc2d5214505fe072817f00e108ee37890610e621a9c1de800700e9078e16881df84f20c0a0eec2671bc907660ea8df1029e378c21b80fd03b237dc83f852708e637e488786151bca37ac133814f1bc618546f580eb0c1e37ec1608431221e379430180fd00c2018c0e381dd1bce22946f48091054a3eaa0eec6151bd6183c6fd82c1221e379407e81dc83b337e407e843703aa37c403181c7221e37940ec8deb050645a48af8def01ba439c1bb83c705aa379c6fd8ec3299507668878de501fa10dc0a78de301d60dd40ec903904b209ec6f381dd1bf645543078ded08e60734a5e851b0d9107760a78de3040e03ac03181c71c921bb484c86e30e060aec1798de92c2647fc28d8ded039a07ca0ecc2e3221e379407e843703aa053c03181c703b237cc04d80dd04ce07746fd955105ba0dca0eec14f05c645541b941d983aa37c46f783c706ea053c6f180eb221e379407e843700c6071c13381d9114a09ec6f482a5148d07666f8842d012601840a78de31bce55446fd91551bda073482894bc83ab053c03181c7088244cc017801f06fa0e146fc81dd1f6a07540ec819a83bb007c35b8deb06ea053c6f180eb070a37cc049837d1bde00bc6fa841d1d46109c0ee8df70a3a0f4422b88cd0e8e1d1439b877723f60de40e48ded09de51c46f041dd86ea053c6f180eb20fe15b42b98dfb1bce181c02f877704c2424a0ecce8502c507562108876838f071c0f18de703aa37d407481d903ba355c0a78de303ca079c0f08ddf1bda37848fe82c9062a023c0ef906b089242d20efc1dd1aae46046f880d9018a077a0eec1d903aa37d48c08df101b20f4c90941d983aa37d40ec84271be64604a9641d9ac3a07646ab81dd2c35077e0b295ff078507760f18de703aa37d407481dd038e0b248c08df1062a40f412c8f4c83bb46046f880d9012637cc1c283c283b307646f181d51bea03a40f18de70476023c00080091bc207740ef8ddf1bda05ac93a9178847737e48c08df1047607546fa80e9230237c40f18de700be071c06c9619059642143548eab242507660ea8df501d2078c6f381c7029e075c0ec8d571bbe4b3c6f640e981d203b4756561784ca39aa8c0d61b03aa37d421481e31bce017c0e381db1bc603b40f381e11bda37848fe82c9062a023c842906b213205940b58d5703c6379c06290a70112379412c918083ab07546fc55ff803e020aa90c29d1bd11b26a9086ec83ab07546ab81e31bce42ec6f582bd0d9142ee06280d705064312364c1d51aae053c6f186c902da586a364d61b03c237840f38ded03c6379c18a90bb0d8e078c6f381d51aae443caff41d5ac3a0754b0d45878ada37c20ead61903c6379c18a82c9038e161c0ea8de301ca1bba2c3c1e31bce1b24829826503c6379c18a8df9038e035c2c3918101ce37948be8dea9c53184c239445b8f9a37ca0f1ce2903c6378c0a781d72c2e355a0f1ce2908b607a4b0f8d5704ee05b46ef81e306e5587e0be8e2988b638a46f5960984f237e2ab5c0d9018a11ca990c0eb01ce3ab66f1814f1aad38a6714845b03ce37b475690cd84ea37e2756cd571542379215dc2bb054a4332714c93108b507560eb81d51bbe418c6f04aa181ce0afcab582a52641116e0f28aa1018a37e47148ead0e3a37ec6ef857308b637c2ac4c16d1bc52a86ac48aa11bbd56260ed8de2954344246ab816b01ca071c9a2960915420004001803b20d6379416082c71bd648446f44aa182d65624b0480e5038e587c03780091541587eb0c805b2b12071c072960921be41946f082cd03be37b2b00c03b1bc93d3606c80c51e9a0212756c0c501ae3ab2ac4d61b2c3e58046ab81712b11587e12c80c501ae095c00e961f02ca417cb0c8d56ac3f096406b8257003a03140429588ac0309640628df90ade15cc6fd8df108b638a60b2808888b70c340a78de32c0237d4714845b1bd9580607696012c3b079c6f6561b83ca377aac4c1db2b12378ab0cc17d1bc6075cb0bc1711bbd58460be8de2a68b10c42179344ac1f1a9c360917aac13079c1888decab1309646ab95891cb958060e382cd086207846f091fd011e41aaac4cdf91aae039410685731be215bc6fd84311ea237bc9bbc0590ab208d2909d12b1bdd051e10a8de9012208346f282491bbe484c16e81e7040a1c746fd84312c024ddc6f981471bea48140818de31bd609a43e353778192094c10a821705ba079c2a2958926ee0da2ac4c5b52b1158066f28ddf040a00a4011801d01ba10dc21e8df51be6051c394c0851aad051e1bd80610076436c34f8729028e1a62909c215229337a4897c2c722131c746fd510183c6058a83acdf51f6237c21ddd075077637d283ad1691bde0c8c18d85690c8e053c6f1831d1bda5844076857320ea0f146f850758ae615bc6f88dfb00c210a41bb82cd077a4204842808f035e378272ec26b1bc9177e30186830bbd38a616e915f0d891c3e35c8ded04b20974133915f1bf2379c6f582dd01f64d0c27e86c51be913f62b4831f062e191c8b48def06ee0b74af6814f1bc606d41e28df3077a1cb47ed84fc8d73053c6f1816d0396018418886b91bea10a40768e5d1bce) (ReplayFast.packedGroup 6 0x2fc6f38313024715dc6f8843100be377c0e780b3011e017435e87310d76414c05f8de7020e41ac81e82452bea004c1038deb077a379403685da817f068c2bb8df100be0084013802d038e074416e835b017e37ac2bf8257061a0c24091848b0c7e109421880dd1bf61a4ca13463f80be377c0e7808f0166041c835869b02da3ab22bfc0bf1bd6068c0e882dd06b6017c6ef81cf011e15dc6f8805d01661c746fd857f126210c413a8d570eee379435381712a4502fe01680bf2c1242c205fc08f00be377c0e780b303a20b741ad805d0aee37c431f8df5085202fc7ed91dd214518fe0e88021004e455a1adc021004e071c7e841d180be068ca48802d1bf207449908deb04f242c4184832883a3017c6ef8ded1bf215bc6fd81d100ba15dc6f88431039e02cc04786bb0e421ddc36e835b005a54841aac05f1bbe023c0e780b300ba0d521adc1cf05ae42546f48df52c2a0d6a2bfd4910c7e15fc32081228df30b4c16c8deb1bd21b4699082631ab51b3e1328de68d8f37b48ff8de88afb017c6ef8021004e071c8ab81031bda439c18a8de68af30c4c6f345778882451a1abc2630e1a001411e42738d8e25020e8c05f04e5039e368872122dd017e02f90551bf5017e073805f1bd60b4c16782d11bda37a46f381d10dd20c3c4a041d182323784073805f1bd60b4c6f682cf1bd20d041688de70416074406d80b3020e00bc83d86cd053606ac2d085a509de0ff46f9405f823a046c02f8de70aee041c08c8de101ce017c6f382dd1bda0b5c6f4834103a24c8404780b30af2355c02d8431017e1b3c0d584ef0e3e09b4171835720961a0c6fa8fb706e515e6073805f1bce0b740a793a280bf039c063801b00be096413187288ae34c844978de52be657e46fa405f805e1be402f932103a2039c08c8de1011e02cc35d90530ae237b40e881191bc2023c91d457185b237a41058e4883a3039c06d80c70232378408e811b0166008401380b1039207446f18ded226e053c90c82dd1bf6355c6f58de704c615c46f895552be20f3c1e496051bea37dc6f79449031a104427f8e268ae315c46fc40e7805e039c2bc83c31be115e682a8dfb20ea009c01081c701ce037406f857d1bda15e46f381191bc202cc21891811bc607248aa518181be053c9029179a24e55546ab515580be023c81e86bb29f60c34829924aa2670c341b45075823a046c6fc90750ae237c283ac027038e039c2bc8de720aa37ecafa8deb2c0e3a4a2b5c11b0ad5039e2bc8de701ce11046f8907522493a4e1328d5681cf039c1f0c4411be1039e21b8df50af2379c07383e11bd23a4c892c4451bf53a4e105801b1c921bc43988e9306f641fe21e8df281cf15f46f685791fce41fc6ab80e701ca37ac851c36f1bc541fe0748df5086a053c6f180eb1bd60e142c15075abea37ac1328ecb1aad0f8621285791bce04646f080b307c207246f18441086e053c6f88df51aae449cb0b43e1887a0f82749c42501920ef43d583cb1aae3a4c04143e1823237842bc8de7088a00b414f8df31bf6109404780b300be1af439d908521021aec3b585a1088210dc6f88df506f617741de845107c115f62be9055823a046c2b58df88f9b1f346f44fe78042009c0e380df01d2037421c8df48afb008401381c70afa3f4606f80e901ba10dc6fa45db9f7a355a2becdfb0af2379c02f8119005e071c2ed86630cce05842be86f91bc2074404780b3017e1b8cab7816503a2008401381c701ba145c28d81fd03e6378a2bec1191bc215e46f380b3005a0a7c6f4830f0af9176e6fd81191bc207442bc8de700be023c08e811b0166041c017802d0c8e150414f8de904160d042ed829b0b4a37cc7f380bf0d9e06ac2778fd09fcf00bc37cc42b086241d22edc08f0166041c37c907b0d9e1ad40d58431085e13bc6f88fe71be515f60e8805f011e0d044a08beb0dda426438f90850bb60d6a2bcc11d023615e419190f90c8d0d5635d872106a915e608e811b0af215de6f885770afa191a2bcc11d023600b42bc8dfb04ae41544988d57086e37d48519120a0ab00b412b90551262355a82ac0270042071c06e80df023a046c01685791bf610c4030825704b204646f0808f0166415483f9065007637e4849c2751bc941fe0138021038e03740e48de3240a485c8905055838e05940b040b3816641fc6fd40b3a12617448c382c11bd6415415c802d0166428eb0482568167424c1638de90b620b046f582cd1bda17448518df120aa02f405c80b3020e0c34184831d063e191c6ef848b0afe44946ab838509fa37d2892c1711ea205246f78fdb0a2649243558df51bca0f34aa150a3a14637cc21d9146a1470f6c84990550af6461a849d05520fe37ec1638ffd1bd141fe38e90548af315d42bc50559bce0b246f682c32a7e37a27dac1c702c53eae183936d26f13d362158431085e37d46f88df301361eea761c1d300ba03a435380090eee0b24742c71d1bcd291e0748071079a37c4466c5731bf11b2e0e9805d01d20004003800302921b2c83887310f5637c42bd8dfb10ef10ac16690848e8f017c10580e904ca0c3c82a90ef1bc2426416281cd03a6378c6ef81191d3254cc8928df68e8b0b3c8be470d84c6533a35bc443038e0b54b0380190d6e37e2364cde71be2081c72486ed1fb6426421882cb02ca017c0a78de303b2)) (q (ReplayFast.packedGroup 6 0x1cbc39890530d5e0d5c0a08076829b15dc6f8912701ce37ec038814f1aae017c6ef80b300ba004c058835b0356448c44887351be501c60738dfb000e379c010802704b201c46f1814f294e355c1318dea80e302c40738dfb03560d6c00985771be2017c6ef80b3020e006c0e5801100e241ba073c0b106b6004c05f8de10aee37c402f8ddf0166041c00d8021004e071c0a68deb220e37d4073825902a2378c0e580111aae581c07d843d20be37cc0b2809320dd0546058814d1bd6004c02f8ddf000e379c1ad80b31fc657ea073c0b1004202fc6f0814d1bd6441c6fa85771be2001c6f3835b0026017c6ef80b301ce072c6f1814f22f105362bb8df1000e379c058835b0026017c6ef80b30042009cafa80e70396378c0a791891aae57c46fa40b18026001c6f385771be2017c6ef80b3029a02c41228dfb1fc637b416982d91bd637a4afa82f11ab237d43788731243638b46f985131bdd02c606d8013000e379c02f8ddf020e02c407493211bea37ac2be82cf02a209cc6f442458026001c6f3805f1bbe02cc08382e105b637b46f481d3062a43d20a6c013000e379c05f8de100be377c059810709f637cc049814d048a37ec1708ded03a64382122c14d017e378427d8df309de004c0038de70aee37c402f8ddf01663f8c8758ded0b4a0b646f4414d81b6004c02f8ddf020e02c407493211bea37ac2be82d5059e05446fd8de90d861cdc0a64013800e379c2bb8df100be377c0e384ad1bee004c074932106b637d46f580db0a4e15f416a82cf0a2237ec6f4894111aa0532009c5771be2017c6ef84ad1bee001c6f380b30042009c00981cb03a6378c6f6814f07be355c6fd8245231237d489382652aa9091606d83632439004e02f8ddf000e379c18980131bda15dc6f8805f1bbe12b46fb80b3020e0d541ac8dfb03560f7cac4906a8027017c6ef80071bce0c541aa83591bf606ac02f8ddf0166041c835816500ba421484c9081000e379c2bb8df1207a091400982071bf20ef46f2806d1fd2355a1acc355000e379c05f8de10aee37c402f8ddf00ba02cc083802106b24214835903d210242640b295f5048a37ac0098207220e0ef46f28df5079a3fac6ab43598aee001c2e880bf1bc200bc0108027038e02440498de91be610f427d83fd01ba0d64a134355800e02fc6f08577005e071c06d83550122024c6f48df305b613ec1fe851906b316c4970435586aa37ac06380071bce017c6ef805d0166041c00d908520d642640b283591bf60b6c6f490ef04b2098c82f8d5686b315dc6f880b32bea090a1aac0071bce017c6ef805d01660b3c6f4809120a22502038c165010e355a003c00705ae37a416f8dfb012202cc1688deb2642017c6ef805d05ba37b40e986bd0e7605343bb86dd0d761c8406d8107038e01c46f1812303a6144428c851b0d0607cc0a28358829b02fc6f085771be213bc27d87c51be501c600382d71bd2024405982d11bd64c8402f8ddf00ba0b746f681d30d7a1cec16f8dfb01b602fc6f085771be201c42568df70a520f047e48df309de1f12038c14f1aae001c1688deb2642017c6ef82dd1bda074c16b8de90122031c059810720de05948648172800f001c1aa835b0aee37c402f8ddf020e00b40388d57079a0efc39687311fb61abc22b8257061a05c40a644578aee37c41e6805f1bbe09640b88076800f0d5405f8de10aee37c402f8ddf016612b46fb8007028601c46ab816b1bc614a41e0869f1be5001e0038d5700e302fc6f08121005e006c0108027005a24c412b90f928c1001e2bb8df100be377c1aa835b0166041c0168071000e072c0e991f687bf1114349921c878310f4ad240718aee37c41e680bf1bc200bc0e38093000237cc038843d09f60fdc357851107fe1d2c28d8456800f017435e86b30e62001c3d5435586b602fc6f085771be2017c6ef805d0166041c0178021004e00b40e38df5231210dc6f180dd039603f46ab816b06aa12b46fb85270a2213bc27d8df301260dec35a86b30e6e00f401d83df1bde37941ff91771bf10d5605f8de10aee37c402f8ddf0166041c837872b01260f246f98def09f6144a0e8d5fb1bc506ae01680910126116c6f4412382da41ba073d19129f20f0205fc1ab1bda009c1aa8deb01ce00840e381d101ba048c6fd80bf1bce017c2bb8df11bbe1a4c2b884292bda48146ab8de322661eca2b8c1231bf606ac6f6869306aa37ac07381c722660d546f593210c7d06ae1aa8deb017e379c02f8ddf062a06aa1aac1231bf602fc6f3805f1bbe073c0598027038e0b547f381d12c0e1bbc6ab41d1824644920d5c0e72642048c6fd80bf1bce017c6ef81cf011e15dc6f8805d01660084013802d038e06ac35a86bb06aa1cdc3908de9088a0a7c06e85a10b5e37cc1bd83e509de509c3418358835715dc6f8805f1bbe008401381c7084a10a406e8df501fa48146ab8d6b1bc5039e99081231bf602fc6f3805f1bbe073c2bb8df1020e00bc0e380db05c20b6c6f68de9062a0d040738355035610b42778df307fa17ec28c4123817e379c02f8ddf039e023c2bb8df1016610c40e8857f1bd64c842b881231aae0c5437c8dec8aff074406d85771be202fc6f3805f1bbe073c08381c7059e0b4c6f48ded18a20d0418a84ad0f82048c6fb86e901d21b346fa8ee1035507461ad805f1bbe) (q (ReplayFast.packedGroup 6 0x355c86d87310d5e0f3407482050d3e0b246f6836f115e576a102c1cb03a607420f9c28f03aa37cc6f881211aae37d41e680d51bf2071c0f98de70ad215bc87385bb2a8e37ea0f9c1211aae436c397905304ca35620eacdf501aa071c04d90e71bce37c40ea8dfb05aa037401187cd085204846ab83cd01d20b0cb0b41e3858a077684c894083b30b3c18141d58242355c16582650242355c07495ee8357048474940d59be2035406d8df90242355c0d59159060618541358de5120a08c20d5cdf10242355c0d58df501d20f340ea843f1be6436c39886af00ee0dc4b0841d5a0fe10946f881211aae06ac6fa83cd01d2125c34b8dfb1c92379c06a8df921b6420439881e30e921abc301817308b200d401d920b036b43f46f241ab81aa036c8628df881ab036c06a80cf1bf204846ab81c704b209fc13c8de51bce00ec2228dfb1cae4184353817321ee37d20b9c3cd2bf905be0ae8dde82a3582c6f1414f84be081c01d95fd04521b94356414d82ca056a0a5d60d1bd905061609084824304846fc41238e023782090c14f1bc605046ef805d039607646fa80e902420964141827b050237ac6f38de502da0dd418992510dda42648298fdb0dc61c0c0a481dd05e6002422686ba824304846fd8587029e378c0a08ddf02da07646fa814f1bc606d46f980070356053c6f181411bbe07646fa80e902e637ac1ba842903960174842908102a205cc6f583750282377c02e814f1bc6072c0ec8df501d210a484290710eee1b740908dfb036a37cc21f81c72042146c288851709f61a4c8fe917b1bd904860b98deb06ea07646fa80e9029e378c0a08ddf03960174215860703aa37c40908df702de577c256814a824337c40ec8df5029a379cafa8121024505ce0a78de322be07646fa80e90282377c0e5805d01f605cc6fd842b1f7a02240b68de5033607cc6f885731bce0c4c165881f24a107ce0ec8df50282377c1dc814d0e1e1b220b9c1d91bea053c6f181c70d6e05cc6f881b51be507660a08ddf029e378c0b681d883bb4c840f94173887e0b54b034141800e071c0b1815d06f237d40a781d51be2378c0da8df303ba05cc6f583bb1bce45a46f7809b01d21bac21e81411d96581c15c919083bb378c0e4878e82e705cc0ea8df082e7001c0e38173079639a46fb417382e6053c6f180070a3a1bda0b9c14f1bc606d46f9800703ba37bc031804d1c7e08141ba8447038e08ec84c816302ba0c340c781732136379a11dc0e9000e071c370953103e5077600381c71cd20f14214837501d207746f3826129f507760a78de31bee14740da8df3078a111c0b9c14f04f6026c031800702e6099c6f2820d1f76012c01980c7010e0e2ca689113033505ce2978a88829b24c40a78de3036a37cc1dc8173210205346f581dd028237ba0eec063000e0134aeb8e3f019208340ee8122828310a40a0414d885245a40a6417382e6063c6ef814f1bc606d46f9823b1bd603ec7de93431bca1ae427e8dec8477053c6f1818f1bbe072c214806101d2001c16090850357023c8a841739262053c6f181b51be610a475780891c7a021c0a88deb019237bc00f872f21020b0430383c50ed61d24af441239be205cc6f395f31bca048c72b41739bf2053c6f181b51be6026c30382c10ba2018c214806101d2111c0e3893122da1c0c382908102a2063c6ef81cb0d7652b441b4151885238f40a6cdef02830f1488c41219be2379c0908de5040e11146fd8e4902474264afb4121abe64492083c53b0ac1039e01d82c1264255540398de70d4e019c84e81c705820a64aaa8de9114a379a02fc05f1bd637e422380e7018e481407e8de31aae15bc6f381211bd2041c15e817d26420c3449b8fca820f37ac6f18d571bce041c6ef80071f69048602f8deb088e37e407392051bc603f46ab856f1bce041c6ef8007038e447c02f8deb057a09b499085d1088e349c69490ef0f92426438182ed0552491a083c3130f65039e6f58439038e039c6fb81210246037404c8de9020e15bc6f341239bee018c03280691aae06740b98df1079e1faa083c2611bee356413082bd2642041a090d32105720b8416d82df1bda37a46f3830f04c243bc083d09920c21c0c35382ed054a37948878d57030601dc1e7858681cf183c21c852708e501d64408d5680bf37e4307843902060e142b7856d1aae379c6f8846f08e6580c13283cf0306017c6f784111be610b41bd83bd04761cc46ac86af1bd201d43a2960080bf00f41bb81c7030609948fa80751bbe1a9c032872700e2017c1de40bf85a2095c18e8ddf02e223346f881c70e3a37ec7a68f5101ca428a05ac5731be102ce8d68de0816340d46f0407182060aea02fc09b1be637e421685868027355c74280b5017602f43774007838e009c010802f00be377c2bb8df1017e378408f8121000e1094218842d085237ec6f98df509f60ff41fb85ad0c8e1a347db91e31bc6149c7ce8df705be0b54170816f1bce37ac6f681d91ad6355a003c0bf1bc2017c6ef80b3020e008401381c7002602c40738dfb0356111406e80071bea481488380fd1bc637ac6ab816b1c2d001e05880e71bf606ac1ad801300be377c0598107000e378c0e58122800f01c405880e71bf606ac1ad8013000e379c2bb8df100be377c02e80b30042009c0a794a7224e355c6f59123029a) (ReplayFast.packedGroup 6 0x140818df50016377c06f81211aae02440048de9029249247ed8def0d563aaa005c00501be030c06081211aae001c0e3816302ba059435f800b1be200346f580131bce0c74191831b1bda01cc6f2820d0dfe3d446f7407382ca04845508d56802700346f582bd0242355c131800b1be2001c0e3816302ba1afc0b2830d000a037c7a88e6b048656746f783cd20c202dc6fc92050d4e3aa46f1400d801637c400381c702c6057435f8165061a001406f81211aae040c6fa83cd001a37b418e8de704ca01dc3539061048100360058df1000e071c0b1815d0d7e0594186800d1bce001406f81211aae0b2449b8de501fe378c0e6805b1ea237bc6fc924903c637a2006c00501fe378c0e6800b1be204846ab81031bea0f3400381c702c6057435f816501be016c7a8924d1bde37ccadf871d0d5237ecaf388768017001c0e3816302ba1afc0b28005019204846ab800b01ce44ac00681050e4a413a006c007038e05740b28163000a037c06480c30242355c08192771bd63ec487682bf0a86199c0a58de68017001c0e3815d000a048400592050341002e00381c702ba0014090800d001637aa006c121088e001c0e3815d000a0b8c0fd8104801703fc0d0400580e637c422080731be204846ab800d1bce002c0098ddf03a637b40e3806923fe37a400286a720c245aa009c0d5001a379c15e81211aae098c00381c702c60c3400294f10d4d00160028df500e637c40908d5701aa00346f382630162484a005c0051bea004c0398df100d203540068de7057a04846ab82632642071c05a8de9017637bc01e83d30162435c3538093001641846f9823d087647fc1878dec817701cc6f8837d00e637c41e1807307c102d600980d5001a379c15e81210da2355a058c03d07a657f2002c05f016a37cc6fd80731be210d40e38069000a02ec8ff8de90b4a00346f3820b0026035415e81211aae098c0038d590dd21bc483d87370e460a6c2ee860308de0ffc1f184ef034e02c2002c0b51be6024c0398df1086a004c03480d5001a379c15e81211aae098c99081c71ab61b1c00980d5001a379c15e81211aae098c990805b000e071c82b903d000a0c3418a9065029a377a05dcded086a071c0e68de31f8214ac4698516816b01cca96401380e637c40098dfb085e413a03ad3451bf6004e03a8ddf0242004a03ac007038e02d2039c007038e01cc05d8075016b057435f816280e7001c0e38073061a3544039800d0af101ce05a80731bea04846ab80d5264200346f382bd04c6017c6fd8e6b079237bc12186f10e4603a409191831be610cca8b82290b424582091c165000e071c0a1816e81d300346f380731bea04846ab80d504c60af412186f10e4602d4990805f1bf639ac1e48def079e37dc49b8de509f2378c21b8fc10bbe4872073c18d02b902d60068de701aa0af40908d5704c64c8400381c700ea058c0ae830d02ca567203ac0d5001a379c090807480e700346f381211aae035413182bd08524c841e68e6a801b04846ab80d52642003415c82df1bf60b5c6f480b51bea23346f883cd00e637946fc82e3224257846f7803d04da04846ab81730d5a1c148b64073807609a415290c700e502d66fc80b5001a0b7c6fd843105ae036c06a93210242355c2b4824d04a203a46f981231bde00f41bb83c901ce43ca091c2291e6a545a074cdfb1bd204846ab83db0b4a16ec0738a8d079237bc9bb8de5054a2942073c12104da355a006c06701aa04846ab81c7001a37d48398df3119a37c4136800d1bea019c06a81c707b610dc45280dd1bd2017c6fd85a501d2017c6fd8df9086e03540908d5708e658140739093105903a602f8df91bd24c84301908f0b6e379413a8832801b37e406a82e30242355c2b98df10ade37ec890800d04da04846ab8173006a00f401d81b51bdd00360908d570d4e1c9c00640d59bd637e406a913f0242355c13281231bea37ac06a80690242355c0e380e91bca07546f48d5920c21a9c0ec81d11be6026c06e82d505a637ec6f6842b0e8d07460748de503aa37a46f58d5920c21a9c0ec81d1024637d406a80691bf204846ab81c707b6109c3a38ded05a603742b3856d0b7637ec2d2883283b337ac22080d483ab07440918df51bd603540348df90242355c0e390e903b2492421d86031bde37cc01e83d31c8d03a60918df51bd6035403481211aae071c07441d1824637d46f580d500d237e40908d57038e096413f82791bca379c074c0e90d4e41841048e571bd237ec22190e881d304846ab80e9000e071c865816502e205ba091cdeb1bf203542b98de71bf2185406a843500be37ec0e3806921d237a416381d102460c0a0e8c20b0242355c0e3825904fe0bd411f8de50f76418401d80970d4e3784900870103a103566fc81211aae37c406a81d500be18546fd823b1bce0b2c122812322fa0c0c6f282590076081c102823f03e641846f186a72401048e1678de905a637b40908d57000e071c0d68265024509161bd83772bd637ca11dc1d500be37ec06a8df90242071c033827905a2551487390e90c86025c04d8de91bc237cc2d288c9068237b418e836f033239643fd4229882211ba102c43120ce532c1058de50e8a37a20f9c1211aae0f3c239852d1bed075606a8df1038e37d40ea8df303e637a404c90e921ce379c0328ddf0242)))) (q (q (ReplayFast.packedGroup 6 0x2e221c5cb8907160eee8088bdf09862eda1c5d01117be0e2c3d7876108060eec28283e0880740445ef838b0f5e1d8428083e1976e2f0c2408a0907c213ca1ddc3bb0c3a222c447900287c73e6c5f043bb976e17448088bdf07763e6c2f48be0877740441dd8bde87c306945ba43df874a4d9a1e0c38f26cd0efe26792ae8777130c5c4438ba50e2eda059c0b31f050e262c68f66870b17249de43798b7a48221bac645060e06b49dd435b875a0d661d98053083d0d5e68581a514850d5621c8e28823f047c8b941cd839a1f2a1a3c50b0a1a03721a0c0a31f420ada191c5f3230d0c7e325864d18f90c5e2e7878c862b335c26989ce85e749f430442f185e2130c4dd42f185e2131c2698c7685e3269c25c89a885df566430f427b894609ea176c091213d09e613c8dff1c010b5e8c68f04826b015c2518134859f0f7449285a6859719f418287a4859314c4315926d0b690b1e01a864123890b162d194c6858712d498842bfa07e1a2a15ec4bd21a90aee24183f12b0212a2154c4d508923fca009c53b006a041c40a820f00a2004a14dc7cf0e261d8431b83468533372c2018dc884d3203c773426384c609a454b427b80ae4bcc1d94279813a37fc76482ad1dad09d61c483c284e700b401893cb23660eca138c39d16fd09a65488263072a2a2a131ca811521094632f8f572141091607980ac8487014c8a142418cfa1e3211fc5d327f908f62f192808317062c192423b9c1e3c341558f08845310cc1fb42158d3a18c42a6420b85de0c92104c1fb2055081e2d48717068908162ad915d0a7a4bea0f9d1b9037d02ae02780aa83c716242e88f9a83b356a45d941d59e5e099412e8dac83a71714a7241d180620a7415182db22cd071e1f8915a836b1644a5741ab8996466a0c1c04b010d05ce287816f83ce234a0b5c4530c1105462df9240829b178c34a414b890a52320a4c5e70bc9051e1ce8f2882870e9c25441418c5a18a48df41238c921e72090c5c727a503ae77e8b0081d304ac8df40e7805e007c09940d58256281205fcbab0256282a05ecba30256280a05dc09b087a4852002c0051c8a38cc1528e40817302e472f81791b1102e60b481711ae902de7ef8516816b18f43228328816726f41e98dd28163362c6cd4077890619448ed84a909660e3c9b740758b9e4c8a039c5cf01464732037c2952ac1017e25c93108077079c28b403587e216e2009c0a9018e03dc7fc829e802310648458420801b19ec005c64d1dc9002673081750306359a003c0eb028100160028f6505563cda002c2ad054e3cca001c3eb230d0006001830d001a379c0008005000e44bc6f482fb29fd001e09080090002001c00240038242002400080050006001e6f581050582017c6fd4003801a379c0009149002237b40068de70006002c6ef81211aae00246f1816b000a037c0038215235a378486f803500763794138822e802300140818df5001a379c001800b1bbe04846ab80091bc605ac00080bd0172037c16686cb1bf601bc3538ec3114d00360008007059237b4059800b1bbe0c4c00082c31bd2001415e8deb000604846ab80091bc605ac06f90df007a00ec6f78de5249237e2001c1211aae1b3c00080031bda0b348844003800202f40908d57001a000c72e40098002001407f8deb058237ec15e8e84800301d40004003800a083412c8667018603040908d57000e0c5c37f826d1bde02fc6f54001800a030c06081211aae001c00480011bce000c12c800d062e0c7c136826b1bd637941068073017e37ba006c2590016377c00280df018e04846ab8257208637941348deb1bf2040c07f85731bea378c6f881470021000e0058ddf0242355c0b880030016377c0e78de10012001c8d64003801200046f3800d0016377c00280df0242355c02d9065000600ec8358de5061a02ea006c007011e02ca000c1211aae002c6ef81710012000403b86a6800306ac00280df0242355c03780130002003203bc6c10016377c00391310165004e002800b1bbe072c6f1920501be04846ab8eab00ee37bc893913b1be100360d5800501be04846ab805b210a419484c87b88013002c6ef800501be04846ab805b1bda074c0588deb01fe378c0b580091bce0c5449b8df9001a3792004c00b1bbe04846ab8005016237ac07f8de302d6004c6f680df2082379401d80b50f8e01bc004960e816b04846ab90411bca00ec002800b1bbe03fc6f1816b020637d40e980df00b60964a7f8de9058a1aa452340b1802604846ab80b104d2098c05b8de5041a379a058c00501be002c6ef8ded03a602c405a8de7062a40f205ac0130242355c05a803b1bca02ee1068005018e433412b40b58016377c6f681d30242355c02d800501be41e4058c0131bda002c6ef8005018604846ab80070122024c00080091bd237cc05a8de5041e534c6f780b701621a9c360817122f502de00280c70242355c12c826304ae379a058c00501be04846ab8007038e02c4037920502a102d66f681211aae002c6ef81710242355c004800b1bbe074c00280df062202d2009c0131bd902d60a486df2a45004e009808f1bc2001c0e381ac8027002c6ef81d30242355c18680130d3637aa039c20d0dfd004e00280df0242355c02d800b1bbe074c8429071061a001c0e380ff1bc642348a6400d801a421482d906a801b) (ReplayFast.packedGroup 6 0x193431c45a7861251722d1c5bf2569161e2df935a8b0719e47d245818cee503a2bfc649256115f602e90688af3172c9f7444990564c32212c2f1137d0e1e1be8387095110567e99163083d102602a902285a30b4490b43e3826604dc02b91e487c307d41b9405380a60dfc20a83b0879f18f493940b3816626f41e783cb078e372a059c0b307c20f541e88dd087c33dc41eb8dc6816702cc7b94381873a132c93542ed8c921a748cd877d0c5622a2154c4d526e61dbc3b8877b0f624bb44544251a79206aa0b5c2ed069102865db80a117c2195c15440a1a53a09445cc80a1179a0e045ee845307c610945ef8bb70a3e1dbc3a7816b130a1a941f08ba882d702845e6838117ba114c1f1851f0ee61a8c3b8875b0ede171c5db816b0ba24a045af900116ea189412043e3884a56c45ef425187c62edc0508bcd07022f742048985098211243b7825088930f8c2128bdf070211243c6864d175215c61d292d6881310945ef8bb701422f341c08bdd0d4a10245d4864d1712144e3c68455236910965db80a1179a12fc329929d23360f8e2128381976e2e242898bd507c62f7c2cb857117c215f45af86590af217440508bcd14120e0434287d50eea4b2c8148ba9271a26122bec51317aa468c5ef83e381422f345c484d50af217442b883e28af3144c5ea857929ae4d9c98c858b0a72199c02c90bf0b0115e62898bd526ce4c642c586190c2e41042bbd1630b0515c6447888b0a2652c45ea45138a260e045db4513a53a2b5c2e6901117be50b45db44fd8bd24a0222dd19b0cd618c447d440981422f3425984bf08110e2e0d184fe867711dc95d80b485532edc0508bcd06760aa41c58bdf17122f740508bcd08aa4a148078a6b0b1a4a5c28987730d46116c306438b85520e2a21fc5c710810aa65db8be105520e0421f8bdf0c924cac958443f87022e640508bcd171215c49b989850ede1dd43a784fd273e4e345d4438181420cec5e642a981422edc5e682a9067712f45c442a9976e2f84154876d0eea3e6434486850ba22dd41a784fd16be185c7b38447087e2f7a154cb8901422f345f085210a3e03b42238bb70702180c444888d0aee185c5ba8a0903d615e43448685069e21dc38582a9067515e656b8be125321f3c3e8935f0f622f5440e859717bd15de0508ad7179a2f8494c85d10d0a1f3c3ea935f25962f541ef8ba8870302845e68be1253213041c08bdf066a29ac2bb9029141115de5f0876d0eea3e6427e93330d090e060508bcd09822b5c5ba8a0920521dbc3b6935f1f322f5434491a3070115c60508bcd09824a645cc93730ede1dc43ba875b09fa3d9c5af932b200218943c645138142147c5e640b783b602da27ec7b7258216445ef443f81422f347f98be08553135440e87b70eea1f2c7cd82cd1fe60aa429089352aa505ae2e3816a87172f7405092b9179909468168b88843f094c10f40a19712094421f80a11eae2f7a128c25116be02845ef94bf130a282481285270a5213741c58ba9026e04ac72c910d1c7a00042118ad701462e62128cbb7087e02845ef8f9704a111265ea929722c909461c58a6b141202845ef89850e2a05145d484dd2026094471e84aa887f028432f8bde886719348df438b83ca02845ef838b175213748128429a8c6452c253438b83ca02845ef838b02c2100e2718fbe87172edc23c8a09085202845ef94bf204a2614259929d01d10286050898508660e2c2014433814210cc21485132532192409f81e5089213f45db815d087e04448ed8ba889fb282427e8bc2889307940508433176e057423c848102222ea48ed8bc2886702842898be10ca212cc201813f28ee430c5db843f022204742198ba9095218d4240838f1786140427f866b08524e443d788f517a910ce2598403027e144c5f086510089100e0508985066a29ac1998b5f0a26100c5f040a1976e02845d484b9086510fe25c84790a262f8432884b1087e1d62219c51317c2194422440a183fe0282201c7cb069a515a050c4df0142067c0f285130a5e10dc201851887030d3c5af40a1870204c426f851317c21944324843301422d7c2148b750acf0d3c80f44339f7214ba050c5670702061c26f80a11116223c03f820b0a5e10cc237456789be147621b852e8703137c289888b111e476c25584a70342066c1c08487009a0794a3180330a3240cc222936c808b011433545138a062f0c5db8481275a19242148a0909fb2dd427cc1a5236d125e29c91c281d31934074445b85ce2b5a22cd2972335115e07383b0889b04ac91844498cd61ebc21fd29908523bfa219c35f06ba3e72216c5c90d3910a6050842597ba172456b44099f862f7a1f0d39f17110eee20f805322150e2e26d8b88857312140739414814340441c5844708c62e641f08ba9014214242128ad68143223c1c5888b232e0ae42318b9907c22ea45c483950776149c234844720222f7c301888915ae4cac21286830a0617bc5e18bb709023c7432987530e9a1d043af8757081e102427984b10142073ca589263075a3dfa212cb89072a2f7c3249299100e28221f0c3bb0716118c5cc8527088e40445ef864914120f8456b925d014634cc21291e5084f0e3c4034425978628245ba81b1034a3872201d1e523b6120ca8b953487c30e2c231932b0a0a40445ef8bb7275a194c8cd83bb8776)) (q (ReplayFast.packedGroup 6 0x234c1b183650bd24a0487d88e117f219541c08c9b0a0e465c66890030c3615e45838593044a2a323ffc5412ab655bc7d987ff07ed219e77e8afc90bb0c145fe4833863e20242f488d325020d345fb8305106520262f1823d0cc61504aad88d329ce3ecc1b187ff806222b23d5c5cf160916b64378b0a868714cc1ee847b073a1eac98885ad0ea60d0c8ca47eb8ffe3ecc3d985931bf9123e25c8c88835330f46208c3b186e0e742e5880880172df43f5831f10ba002c63c94212b363252005c85d0fd6123c00590fb0351002e42e87eb1a2e002c63f935508f6166cad8922a90bb1fac247831f10ce31f2247cc3f187a30dc87d8c3a80171fac68b848f18de30d4635800b034a286a005c59b0015123e3f5848f18f230dc63f8c7d03530f74950829515f9069e0d381a920b9123e18f87eb091e219c1ce8d1710ba0c7c3f5848f10ce345c23d839d2b360e742cd8ca919a248aa433cc93193e11ec97f9392891f30fc61e8c3b188211ec247858690bb3f5464a4823805a4fd2404c48f269d1ffeabf8fb306451fbe32e86470be64c0c80a92852af91fae1918fb32b2615042f98fa725c11f962e385cb19411f861d5892b095102be05787dd009e12a23efc0af0fba014408347939906509465147278d2a18ec417459b8cfa2d9a247cc39097230da1acc3591ff10a6639d83e480cf19ec7d64065873e129201cc66b240e1f52012c10321cd0086a2d815c802f0a646ae40098012197c01c8009119a008400b86710ce6137409c8867004a22bc3f24025802e00e400488cd0042137409c806700ca0094296880911760ecc2cd836d064a36fa1dac4550171034e1e48f5c81a336340be8ec481870ed47638ecc8013002400b802111f604ccae6890480d305c40b68d9c80c718a43199230804711e421940098012019c031828b124a208a004c0690012034c0618017004204cc492806700c6008c45787df091e0a12061c0d1018614b410140d38012034c0ff803881a7019403181991ae200e2004c06500c6008400b80d30e4e04cc00487fe81a7034c393c8a70071034e49280d30186019c03280630042005c099879310462024004828501521f843f787eb1fda133c39347938042005c09987931db101a649280690072232444c879380c6177c033806510461e4c145828511a212a41e7885c91a3008ca9448c980d200e40108017119204ca3c9c3330fc901a6a61806500c61e4c03484e5033901a63c9892500d2019c032806309da00243ef87eb05160a1446880b28f27019403189270f261fac27480088f27249c492806900ce01940318931016600243c9892f0fbd24c649384e8925f2344142492780ca018c0ff8198917701a403188bb1d3e3a741e48d74924b226419a89058fca23ee01c81ff00ca018c4538d71033123d61e48f2091ab4b9493d48cd89c6229a464c4df114f019403181ff033d229627783f68703172c1c0489184c23682446cd7b07923afa445c311061e3b52397c72f1eb122262a085f325c1220625c918490ef1bdc8cd484f872e201a40fc81f1bb653247c248379e1e0c4c7584833993e3bf4582482d8b6616e416d952e905719f47eb481f9ac257446ea480f874a365a3fdc0f9032e575c25547d58b8e213a3e8c115094210223e6c53f041a15721dbc3b728611f1e3e38e648f931f240dd81b91d051f2600081b71c551f1e70f81bd036e3832158c6fd05611f1605180008f833df47c383c51f151eee7278f81080a3dc23dcc08f198d1ece27b843d28d51eae1ee900a86ef0ddc218c0610862420a16fc2df04ad1e963238489891612240194269901e09a470384071ddd1e7634a85188f1f045c782477783b614ba3b9cf052bb215823b5c661083507f60fe81048e97136c26189ca8e9311a430e47478cee19f463447459f4e08e419347418972270239bc099251d1cd66578ff8876b0c4c1da4731899e132c581472f86263b8a396c0630092561a395ca710e53089456e472780023a541538e968e4b2ef425c8bae817f02fc4c347238e461c944ce84b913251c9625d84d318311c8e4c88c0b098e303a390c10308e506be0d79245094d1c7e20f90e308311c7638e8cc10b9e2cfa38ec5cd0b962c5a167c481034a0b3a38bc5930c311c3eab785108e1b0fc48c3470584ea1622381d5710c82470a380c5d10bcd1be60f684cd202d1bde33d867d16dd1bc632585c504811bbe325959a8ddb07840d846eb8b2649a2374c45525f11b9627c862d23351b8e229860c8dc3132c92b46df8b261122176c5cb05d91b7600c953a8da3133c5a846cf8b7a0282366cb6b099e2d9a365c02f003e04ea364c28f1e691b1e2fb91868d87069423d86bf924e545216ec0b505ba0f3a35dcfef2bb102f605e897e8d732624506812b17591ade89687a68d6b3bfc3b7864d072a113c26491bd0a4a06f440046b3a21a38f4a8184228d5f1584083838c8d5b118c30f46ab985216fc61646a9aa1656da353d2dd17551a7e08d91008d370d3c3ca44af8ca61204335940b095d1a5ea14865b18651a2e2df857e8c870f7483b463f825e04c4019463982aa490a31bc5cb2699181e25b92ca8bcf195c34245e58b1657021f6c3ed2b710ac62e182b08bbf07fca8c44498892234a2eec0d727c50d5608183548bb703ec9a145b1832a3f722d7c5412ad902060c380808b5b) (q (ReplayFast.packedGroup 6 0x26f617d82f501b924de1b0928100e20dca1a2cb8b068a2e322c1c5f30a820c8c33194dc868b002c4de8b8702a2166c32587a90d461ef438889fd126e19548cd886b09662d9c5648345069a4f742e895ad0b060b8c05083e106e617ec2fc81fb01b90d161829515068a3bf40d181a5051e02845c18483058e547a49bcb8702a226f42cd864b0f521a8c4358b5106c24a042e884452b5a2b24171858307c20dcc05081fb126d26f65c58b872a3a2e342cd864b0f1a1ebc4bb94bb170126ee3bc878527f926a625f8c88934f050c3f245658ade1594ac2491983ae0582203ca5d130a25da200c26902e2005e00b89190802101c6af4985865e2d424a0c361002a217249bc5fb01b924d65c68977098e2e02498c4c718d924be26e8fc286571f94195492787b6461a492c289229e0a1a482c289050e01348a74275ab7a09d20a5c64102951c1632086450e0923ee28384488fa303d4056400980121f4239bc0090e6d1e9600487a489130024244440980121022168c00905a118fe004863e8c73002431c437580120dd21a3c009068d0bbe00482ee85ff002417f40bb801202ea139c00904e523c6004923c836b00240da41498012052246ec00920e51bfe00486fe91a30024a694071801201c2466c0091f9923260048dcc91770024a3048b9801246ba457c0092b2922b60049568914f0024a584883801254da433c0092a1d0406004810090bb0024a524833801252b22f7c0090bdd1ffe0048e3e8fdf00247ce47e58012512a3c8c00923651e2e00491fe8eb300248cb46f9801246222c3c009226d145600490f68893002480143bb80123f3a06ec00901b900ce0048032863f00247ca42c3825625da0a8c5cd0b8a2c22005c1512aee054400582c3077631f40e38c7f0b7e0c7a1ddc00b02a20b0c0e38503170e2e34666851508920eec5c0444991ba321c64d8b030ca639ec224859315110eee2cd86530355071e2f183f1038e20bc10e863b05b20532161c00b058631f463585cb063f140c641859b18ee3334a1642c38ffe0eec0a88b67063e2e1c27e82c287770eb40a8800b063e178c11e8503199a13945c3857907721e2c63a87931616288c0518e4a877349749ba80ac85870eec2cd869d0ea2161c1dc82c3060a220c46945798b9a434a161cbed17ea0b0c5f843bb8b9616fc63943b998e632a402f8c8a82a3002c0a883b9077631f457e889918fe4a149f8822515050eee5c5800b02a20ee42818b67063e166ca8e8fc309662e1c34e875107762b245c08479106602842bc92808b0f166c5838aff15be14cc23c83050f210eee28583bb071e46145c043bb87e24e547fc43b982a20c7c2cd87ff0772320463e8c6b18f617149ea8fc3096643521dcc7ff02a21f947e184b316fa18dc3ac83bb191a11e498885870ea6329c3bf81470a62487c1dc885d0fdd0eee31b876f0eb2197437c83bb190e1d4c23c877f0b0e051c64d8531243e17cc1dc9285202a37f442ec7b306451f9618f859b194231c464c8c8908a61f9425a90d487774c449468c8682a32d9c005831f0b362e1c43388a7190632ac2e28503193a333464784790f1a48ac3b7838f0a3e111c7fc8ca916160a540a885d1250221741dd48a797162e1c3ff8ccd0b8a166c8cd8653170122661f8832290ef166c8cd4867970e0c7c4338c8118d6320c3ff8c7b199a114c2e2859b2336491c32a85d125022fba433c3ad0ffe11ac4338c7519561e4c64e845309ca33347bc48678ffe2e1c18f8b8b199a17142cd919b0d3a18ac329877d028e31b23ffc50300151e2e2cd869d23361df43158655028e2fb237cc39d0b8a47640efc76f2519002e004800b03be1be43c5801503691e2e004823d1ece0d8494093f70be2183c3088373231e243a37ccb7f0016077c37c8ccd0966118c3b2c52f03fe109237cc1df0df2236464b85e90892164c9408a8706622fca37ccb8d063e077c5b3847b170e27f43b286f9047a145430d47658caa2b242e688768df32b7c2e6861a8a9732bc30e45158b9a16fc58343818a82526a0efcb7f17160e0418f8b670df2077c2a58b8283bf0cb432e8f9706c24a04a0180d7018a14540ef94da8a9754742a5847b0f161ffc3b2483396a20c14433454b88f6166c2a546f99706002c1c08b67106625dc4fe86f91709219e2cd8ac907760282419c0091f860cb432e813712ee20cc1b0928127ee1424294852706e648bc16a8eaf01ba396407a80210a820f9a419cb5113fa1c545c047ff80ce1fae1ed83228f17186c5084765860a166c27c89ef0776288230dc59b09f10ac615888fc87030e045bf45ad8efa18d42a7454b89f2287a1c0c38117190eee29985c50b063bf43d185d111710e0618f800b07022e2c5c185c50b3611ec3d486a30a960d8494085d100ce491c30583db088e0b8c1b983bb0831152e2cd85c516a219548cd84b917010b2e165854b1e3915e62e885828703328c650951d0702194c644448fa35250c21c0c59b091e466a075c5911ecd002e075957700150ac6158878281d7002c18f80eb18de31d461a8c6b18e211ec2f48809250231cc5f685330caa23c450d41a98a821facaad40eb80160c7c0d488330cc617a44699281069a0d8c3ff8381192a2fcc18280ea8703234c1a685e925020e0463f8bef060a219a1c0c47b070232a41ee84f10eca1e2c2d643818012) (ReplayFast.packedGroup 6 0xf347ad40d381a63d7a0bacdd902ea36226e6c3d307923bb26cdc4551b35372e4b084c51559372608191709b8f174c1794dbf850242822d6c06d0b5923b61cc931b11d936b6a4e84450a2d36862278cc89b374f7c3064d9788a20e5473b47f387324fb495e45ad88a21fca074c5c50c9a089421685ad01d1235e32687a90efe0e642a6863524551fce1ca812b07b2533424d47ed91ae1fcc26187ec81ef36541d28f6325f6014405480c901ee0ff47fd4d7b88c655743bb907c9aeb136c26189c8891f1dec3c3848f11d50dfe2418d5f06fe13fa0a0c141233535c632984bf233535ae1c780749acf570c6ca91c3025e04c445c4cd18b1e156a10ac7af0f621dec10a42cb8e9e0b2a657d5650c3531f62c58618989f14e46684aff95fe133c2618ba095ff2e0425c8b7e95bf170c2de8ad88ff732bc5d084bf1749121e63e8ade83ef570c1d2957127862bfa0cec4df095606743fd8c4e833b137c25381a1033a121c0fb81629ac30d3c95b4d5f890633ba4dac295054639024d2c9b5098626924a8c9510986253a6aec28f2ac1158e46d85629ab7113c5cd4d598146114420742c3858627f26abc6790b861e3234bc6530d2d12be25f84ae84e700a41394d51897e3fd2699c463084532960058ca497eb14f45fa469f86321a7a694c4852829349e2cd93fe89f319f427c46218cf2469a128c4cb04a10856325821483e719f40f942bd8cf60af21bac30906e9050631081409a4319249bf4273803a09ca68bd4891c051cc639894509a1716fc9934883ab66220a355c6ab0b8a16f46134cdb8b1e326a1c8c3910a6a153258ec28d0ad20a12398d4550e62135458e4c498b1e157a605c63d0e092f8626784c3181528665e68be107f1268e3238383094252aa226c67d0c5218cc33c8a19189211344d14c43a532140c9d64af78cfa19e457b8d351432028c6214cd786622d825f5c67d0cf22faa668c6630f49331e0af94f3090e129a4e5c48109f11d063a08cd309a6272a583cb07099613644c84caf89964ee2653c1ff03412a662de8a98994707b42924ca18ca6195460a4c9f834204440cf4c7388721802633c0a3034a480a606ce672ab2388477c4a7b8cfa19e453d4b0ba65a2c2a583c99509a63032576d0390ac52bae5838aeb0b7e2bb2583c5c30b9a309a57dcc6715f617045834c678b86173c639435786ae319a64dc539291d3256a098b6099272964199895899170bf430f944d27ca535c21c80c706d211b2643d4c70f9d290e26f8a4298db321c6368ca6990f16f42e48b06990318cc24945778aee185a63fcad1158e0a6c4f44c7d8986133c667424d818e0934a174bfd8aae2ff257bc67d0cf22bda5f6cbed0c3d31ee1be855a98f320ec89a85f907ed0df629c882906fa4e1a1b3c3670be2381261dc3a3187531de105819898df121c6284c2d849e20a429c8c2d291931b62e18b0898d730b46284c5d8cee19e46904c51845a08ac0194c37863e30da627c1a1207214ba620c35d064930fe0c383ce987b035c0628302987714e41d58b749873527c9c44c378c7e46aa17bc2f701b930d633e8c4c98670d7c5814c2d86fa156a5fec49d0c8d2fe60c18e3d0ac52fde3e6822e97eb0e842ad47918ac60e843c8480fa9160e94407855b0a7f14fc31f4bf388ce117c06e4bf188d2187a4d0cc4f098e26824dbc953136e028c4b64bef896611dca0c408b88f23f848f491ed024a04fc0454a518cfa29425f6c6f906e50616a238325030a129a5f0c43d1799087610e85b697bf066c0cf80491f7111b623690d102060dca5eec4df21652f560cc95d709512f3624195809787112430c4255818a4f9a0acc667064e0ca412a815912012ede4c1833514d12ea624186469733094cac24b89809212a25bac31f11752c2ea0d8cda9607055c19243438ca60d0a4aec4c309b62572580caff094e12941cf863e95ff121418f863f074e12aa57ec51703c213fa121c4190486107a56fcc89097231f256bd34101412a860fb819e9523558c25349c589b6324218ac3150972131c4e24a6b890629aa089c11303652a364868d029513111494043418b9e0d02543c47901d12a0e17d837295030c24a49443186f610c22ffc2530b0917f62ff85fd01b929ae9b0911c94a319e462e479582aa00ca226c4d308990a6e1a78795034a0a6a523cb8d0c37002c3248b51171e2d9c5c3859b1442186c3de4a4383fe4702165c47b059528861a78f990f2906be24181ff09be06bc29784ff127e0fc49844a1f982615fa35bc1a50d6d286e14a823e942353fca414a09851e0b2221dc00b171d101e1a787ca82a30544a8e8ca0871717d42fb80dc868b17d4711843b230d002e1a284fd068a0e2c203800a89eb0a5427a44078cba4cbc3528406919305341b183650bc60c041b588c88437086c15149ef8c963bea180c30120310e2e5c68b870716186e2e68ac887170d1427e861b170e19241a2800b0b362d9c3de871116a20c145648b83090627040508533052a472c1a483db0715186e30d8b669383178c331854129ba556a30dc9fd0c3612045c0461b8c92186a497c50b0a1a1124456470f92820dca27ac3dd0902069480684f482e705cc38747fd89d6476a0d4c1a902990d165c5800b068a1a944bb800b068a1a9449789fd170e166c5c293a703da1ff24dfc1a526f524be005892f0689)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x296a6dacdb50b9e381e1988b529c0b1924701c24116d137fe56484d515a537ee22893b1170937b62e385c915951d665ef81e50eb1061ea6a8dfb1bda2f7426f81ff17be40e40c384aa9bf737fc19883351bf625ca6ffcc931bf7137c0ff89d29bef03ec04495d7010a137c6fb4df98a1223ea6fbc131095537d61b981e70a3121160fc88448eef18742978777029308040a44df397ba546c21b846f01fa07fc26f92669be34a746f7d3ab233537b671e90a12981356652f8a4514ba35644ed4dd581422eac5e78b610cf23752610c137017e00020efc64923361e3432a8b5303be2d6a58fcb1f08192fee61084d517f537ae5e784d5171537a69b28b949bcb2efc26a8b829433039c50c4dd7a34a4a6a646d41709aa4eba3a5c74b191a131c4d74dcb86e2372c1428191094d372e1b88fc505091c3e141807f0e1d12267f793cb09120eba6daca5f0b9e2912640cc810f190fde083853b27963fbc51885fb07ee0a741314b0f87b617448dd4afb95f6133c5874cb3899e3c72524c5cb0b9a2922159c267056531ee2609028989b32cc0518b22949f293c2e78a9698333f4c6da4bfd869e069435f4a31907646ec14e80db1c3128be6828a3518a60a6c60c4a2597fa475a4efc649008a28946db89df149528965178a311f5e2892022c653008923e629c8c7a917312d462684332336194c47c479d91721e92151c79d0545350e2f9883a9a8303149cd4d258bc6198ca6f49bb937623f22fcc5fb0bf20372633c3052b2d30a66148c1d251a3002602c36329712bbea7f952494572bbc2e78c049453198c2f983230d2a10f41b2851092d325a4514848114552aae1718122954b23842cf4a938b9217145274a75844a37824b7cab51ae22aa24b5c96f237525a623d8479145d03de8ea80f689b325ac26c84bf12d125ae4b584c7164d277e55289df15562a4c6338a749a1b0fc440c4b1785ce0ac2428c851162e171c5a44c5f8bba3fb22d7cc5f0b5d27d64fa8d0c9a33139c8124cc19a3216fc9544c4d923e242c25a8022988f0ea42b046e989ae1ba25f8d3d12b011e4e6608792960716e42d985fb1fd9244e70a8e790001214e7d482390d291e7614e8fff01ae036c2fd879c87ef007c00e85fb0bf20a741fb85b88a8f16d42db854707ed21462e785c9199121362e895ac809f4bec027908b0152106406492ea909735042cd8d43079a34921c1c3831bad212600c8b02908f130c26a8912908702a45f84343a75a38c44258849108e214442988430686213247acb1911e92c0e01583b3292d0b86a1385190b0e2c0a16cc2e105b216d20a3c6770cfa18cc62381471899193e327919a9b1f18ac6f04d0f8a62379a62fcfa72b252be62e68aee95eb2bd42e285cd15f12bd657a85c918bd343668785c9166925be7e983808353178c0d4496d92da25ba661c5cf23352a1e14781a3058d244649f958291eb330c2e78b40897719dc33d8d0c8933363c48883d311e9051e1ce8499028d09a625d8a8682cf372c00b816704d13616222851893b30e5c9cc49d793aa275c2e989d89a37346c5a485c5167d1aa6a7b86a897e3118c21195d50e3d2cde8538fbd17e127d62e685c5166d274ea2792669393008c4e4496d93a617144b648dd8a821b1c7f685b8911b108c210956b01fa23723e0c5c50b9a27d23d5cebb06263c5a2bcc88d1d7912462ca92d087df1ea48de922b0efe12420e8c54703a20fba1e5c67721b9018e031919a878f1f041e38f7b07963dd21e8c5790f5631c21e3c3d1078e3e12670cd8501a533066f28cc119c132162199257190912261fa84892b6d379e2dc82db0b6533061ca8399198137961cb8399196533fe6298cff165936e67c68db880c719dc912806319c5378e49f8bcc9bc3192c9854cbf8b263cd4aad85e11e612cf60178b3c98af15bc2da4c558cf619f462b48ff8cf619f462a44b591fe242c49984b5123d2cf61fa95b687df0fbc2dc4b158cfa3182588cb150b92171c2e28b10962b2c5459e85cf197d2c562e585cd162925be4e9896e837f1b6c0df4d1b8b92173468d49d38b9217344e94ddf88aa30126eec28d0ae60a126edcdcf0e41375632a81aa9b5336a413582651e5536de3fc8265181936a66d4825d1b6d0f261e48f4283e307540f84dd3886e11ba6e7c0db01920c0a085c10b0259097e12f87f89b5736ac6c64dcd8b0e18726dec8b30ff20f2470a80011b7a06e47364dcb9d46578c74d4dbd9cfe0f2474043d79b7a0f5c1ea83d11bb50f5e6e783d71ef537061cc8ff09b7b3df47c583d31bb936e66558c7508a63272508c5e12ab6284479a4db58bc20e0212fc7c704be30326d9c225068136ae77983d31dd50a6614c86bc9b0f53fc2b7883a9b0b0c4c6b9cd851b9a35cc6c34d6381820334181495d9b12368a3ffc95d1b9516ee7e993850b75098e08387ff226907c613181f091c33f4c2b691ba81ff03fca4c42db85b60a7246ccdab1e8e0f347a248cf919e097c6b182ab1b79233e7968e3505563d3a460c0570765211610085ee83e33c7c7888e4d03e2373a408c8e1119e230442288111c222362068c0d104c209946e040d19b7209b47a9406980d20342069c0d31b65080e06380d7040510d621a87209b4b09b413582651e49368e6d28da9078a368a6d9cdb31b6d0ede1db88fc9b6736cc1e28db49b130994069c0d307a6) (ReplayFast.packedGroup 6 0xc5632483150f5e19ac31493c8862b1d3c64040bd89363c7405e429f8cfa048a0f1c7b30b65061e5669185159d06161ab940081df3ff414f802d2765036e0c380db01a212cc0778669030a4c64666831503c62a2461e82ab0a210c56334818701de034406d83611512061466684b306e60aac7e44185830e03bc06880db2632140c94085d106c212cc334831503c606146e48764862b2c4c33486492b920b843a593ad248e114449a42d184ee067a155c49d2b0508261d184a481b70344646820901b6061c0f1818581a212cc0c393191ac637246e7852f05a20dbc0c2420981b60b8c06880ef15f60aac4d683150cf208243a082fd04bd0aae0688669199a034406d84b305560bf417d8dd321650aae06884b301b64c646e490b28413174c09140db830e087c06d414f83f2536206dc0db01a2061c077814f0fda19a498c85650ac5036e0c3821f030e03bc06884b3029e536c26d86691a2e4c642b183ab07460dfc06d41558906375c5d440db8a72036c10d8b75108e20420a7c0ef01a22bec334814f199a4c640c380d1096603bc3248155135a0c543a086510ba60f2a0aac1ff0a5e10dc23780fd04125434142414f8cd20344666818701de0344259825f03fe14bc5ef843722fe05546fa838d0ee61abc81c8ca681a34c6429c80d101de061c33494810436078c6b1814f031730ec2b1414f81a24c640c386e303c637240778b130fa2062c0a741e38cce0fea0a7d2810ba2301429c94810cce4c6417185490cd2358c18188af01f6078c09b84ed089a1c14091856d0ade02fc6108e8d1d2a35dc7528e8f1d420aac1e6814e83c7078c08a87728317061c333818b07f7163c127837d1891062e0c380ef0a721b8c281850903623014544928101a252043e88667263219a46b18dc9115e581c1fd813709d200840c587051b6236642b6856f1292253c46788d887f74c6406886e3180a0c0c06f81870a122a246b19607115e03bc28183fb03624a041b087d1061a19a40b288e50ac615bc35d8325027e24844b489de92431f1c71287f9272e3032371c0d101de4c6458982e30c924a6449087a9233615fc35186531a0632dc3718cf4924303bc94c9319162603442bf82e30c92466c3298a8d196e563c6484705826e3dac7a58e551d4e0aacaf241d783ae0c9237ad4f709fd159629c81a19876036c10d40d1830e199c29c80d103420d84940837311ca15842b783ab064a511c2d38e991fca129a0d0c187263219a410f856301de03440d083ab07464c640c380ef0a724a64589866729b615943f28ba90e8a06c410d863f00660c7c87f45658afe466c329892089f728648eb41a1830e087c98c8b13034103460c380ef0a724c645898667043e13ec1b0928110a60dcc0f4824503b623942b0856f1fde53dc19294472b6e3a649d68e312b8e15947e380d1149915961b095c9004113ee0c3821f01de4c645898669253213ec1c7856289f719242bf87c323361d543168493175d087e2c794a284370c1c10f40db8cce3ff41508fa90436036c38244dba9b607fc26f8bdd086e098c6fa849da9ee4792244c517290a111430e426389be2f74ac190e4831736c46cc894a81ff062c14240ef81fe3234077418b83160dca077c187233e19a408380ef29aa162c29d83a32b660eac3f28aa516ea3eac2f985d1117612741298263005a199c4d187df0366511c1a6836d0f3e36c45074263830e56cc08380ef07560e8c3f2848323f103bea6a866901fe333407741a18afe4bc2077c1071fde4f2c07f853b233e061c33486bb0fbe162c333846b146203bca3f830306d651ec062883b2b2215bca238dd7064d03be272919f020e16840d08e3d04c6080c14e883b1c6215bcaf280d11d2e3a947468e9501de1bd2131d5b329b20dcc0828fff071620ea0d0c53b0cce56cca6d81a103f60e2c2d9946507020fcc1e141a1820e0dcc0d08fff009a098a0f1c4e5034103fe083919f030e078c07f43f792a2136c2638a1c85c3269426d893084bf567ca5040ff8cd203fc25981072b661aec5188489009a329c21240ff81fe041c8cf818703c714ec1d595b307461f94708866716ea2ea44b582530aca17d417040ffa9aa0fdc0c3853b0cd24c643ef8107071e56cc8cf86490d764f2c7f78a310cce12240268aa5070217442fb856f053a16e41ed8c0301fe13ec0f1825f14ae279c54e8a7f0cfa01d2601cc03069a0db41af879f035a29c412fc25f141d300e1b9832503fe07e40ae43f78a060fda518c53b279628c42fa85f71c320a742dc4ae195a62f4c0378b7094572b845154be98cf619f45f44a998bba0a82368c30506910ad6147883a83bf37b456c85cf1735061e0c38a9916aa4c640ef8a9929aa335c3688c031be10ace15982b49533061ca6a833114c24c640ef8cd715324a7419886552a9a466a601c5bd0b8e300a6accdfb081d077ea6a81df19af335c53641dfa9aa061c0838d5916aa38745ad84cb03bd38765a985c716aa2d4470884cf0afe2d926acc655066229841c78d5914ba1ebc9744ae18b92171c5704e1784822daa70ac5030ded384628383230a0638626acc73f14be29b42e38d589c1f4b245334db58cfa29da0c3c18729aa36d4706d4870662304a6dac18703bf53540ef8a4506622b120efd4d51b6a38341988b4f0cfa077c98c8b609c1b296432a919b0cfa)) (q (ReplayFast.packedGroup 6 0x17442f982e305f62944091893901b90bb62bd80ef01b6040c00282150c922c4417692ab0ede0bb432a8c28859f03bc3318457059d18de33e8c5a8af7040c077800501b6002c25cc4d517950bb6588919b0cfa2dca167c10301b64d5a081c0ef01b600140818215162219241768ad3179e2e5450283ad01461f0c3a182ce85db1354005410381b603bc10a81030c52194c1768b9282072c4408142ed85da002a1d6c67d16e1085617e85e90e2d040e33587af042a002c1cb8e0481df0014077810301b623d406d8d1318c219f46b88cfa8207036c07783ad000a32e40818b111a4231c2081c00501b603bc1d68cb90972040c2bf44b981b6135463843ad800a036c07783ad084b109426a89a8884b4dac64c43ad800a036c077857f103a173c3db8b350eea4dcc58242cf972a501c6ac41c5830205ec0e240ef81de001464641f1997e2e6a081ccbf167503be0778b9f263e0bb45c740ef919e15fa002c0db0cd20014077816503fe0b3c25c842506c2140c37692812b920b5418187d1020603ec5ee859f00160eb440f857b03e1109625c82cf01de07fc06d842517ba10dc31b8df5187a146231bc4df1bc61fda2efc6490cd61ebc70b86371c0512e600284fd059e03bc00280db084a07fc5ee84df08c22f7c0ab8263127e1462212c0db084a2f6c56a8bb5172e2e9c33b86510972330a212c2cf119e2bfc2bf8a71177a2b745cf8baf171e017c9729422859f03bc00280db14622c4416783610a12140c9408a892b9210942e882e305ea0374461812311290b3e06d800501de28c416781ff17ba137c21b8287033e177c0ab8de30a310b3e06d8a31162226fc57f8649258215fc3ac8be4848b0e642b240ef800a036c077824513a20d8428192810ba22edc35482ce93a34bc433b8bb70c9227444c3896312b225e44a682e71b6527463248335149e29b452292c10f6210b2122c0051346091222bc36112d110961008a828687272c4e8424581de036c58889e7048a262c5cf8bbd0ca6131ca5d919b042a0e5c2cd424581b603bc588824512fa15fc2618976848b036c0778b110cee19243e1857f0db2131c0c0817b172628049a48ace81df001406d8a490a064a0411e85d101de0b3c5db40ef800a29241b38509047a0d8407792810a06036c33482fd08ae0dcc1228529108a10941a14a49800a036c5188a4925e1293e19a84c714c529265db88cf0cd2199c3f680a10dde15fc1708397126928c64278004943b35d42bf49e793062ed45ed84c70afd277e5cb85cf15a926fe5d38b9709362e1a4d1c3610cca25a6127944128ad2406396804d23ad115e17e83610a122a241b38373040214a448080b508ad213e17e85932945001600289a303fe26fc42780db12d24d2a4e7c4cf0c3525a606d8005109e335c2e295a712d227167038a5e909f00144278df3134526fe26f89bb97ba10dc14389d2936719243288677203e477c4d6c34d05c657224d2c677100d268e06d935701b600141e8cc950b8a268c28193ab0dee0f448cd49a3992a171497e86770afe0f461e8896ba88a186a4b3c3970c35213e00280db1622213c5d38969172d213e00280db12ce2c44427896b15fe37c2427c84f000a036c5888baf12d22e7a427c9a3000a036c58886490cee186c99b8b9113fe2b34228884e9347001406d8b11175625a45cd496b8cc6141c2f986a906ca2504080807f1bba0e024b4c49b0c35259e0028c9501b64d5c324875905e24eac33541478c62051a4a8c4df23ca40e44e947bf8cee4c7a3acc7af0b8a085470b839d1c0517b619984c716ad0f463248333030205ec4fc8ac5264a2d4a1dfc33309a62d52143c0fd08dd040617d82f5002a0372002c0db07a217b42f480050e9204043098bdd077d04063a481ff06e6079c1b4400587a2178417e8593051a0a1c3508ffd000a04041a685e90ba21d6403f80150b0d1d6697e89670f3d04062c982fd002a0dcc30f81f902010f4606d894f07a2141c469850912820054234883287a31efc3a481ff07a2137c5ee846117be00540f2844887a31efc17c83bf87a21d240ff8669002a291c1df8a710afe12cc3ac90b28f7f1d240ff866906e60d3430e8a470f7e137c5ef81e708511efe1e883bf0f7e29c24a7c2fd0e2d252e0ff893092930bf400a884512631a4c1b943d187a21c141dfc33116a62d545b283bf16b91d266498335254d14ae3a483730a56187222bc4a71522115c25247498e9218742308940921b13044df48f389062cf210dc5450435019624280648c1f183c721408b8cae022a0d3c08f034d0566184815891cb19f435b45678cae159a464c36125c51ee691c88c8839f073c3dc48d98cae401a467c5cb0b9a2b2a167cb3b014214cc46788d92236089452f8a6314ca0b3c52d48d993760edc14a8b6907ba2dba467cacb13d22b3c56882cf158d16a63c385a8915f0b9c1a046a98be64f7227dc4830d5213ea423c241188920463ee957b015a475ca1347ed9832556a3b2c3710eed1d2e4f48c7b159d09c6138935d172109c6a1182708e8313549b947059492293a371d5bd128d159626793ce8a7f199c29c95b3020e30ec1838b9889b7493c24191e52a0e30ea24ed24f090622ea24dc4cf072a0c52226d24712190fee91f88f28757191c29f84a6871b47948eb863f09d50d5e1ab84c7098626ca1abc9c5139d) (ReplayFast.packedGroup 6 0xa743288677073a1d240ff84df23820aa21cec05f002a194433b8149055321bc8cd429d853a0aa432885492b4e32bc050429d853a0aa41df839c891f173453a43bfab4e132c707439d80a60a74154881d0f5e19dc1ce8331075b4d7c522439d8f6e1dd43d787610e9e19dc9af839c853b0aa4029805f0a921d24ad3829d19ae186c2e284cf258e207214ec1ff0d06118c8e084b3284e3e6c2e8861d1e6a0be414e801d10850aa61d687fb075a0aa402f8549077e02843538581139e2b321dfc3bf0966118c85989cf12f50eb6154868b01410bb602f881d0f5e118c99d85d1091e0282154c05305da19a42a4861b0552333440e42a98f5e1d3c33b935f05510bb600a805f02920bb41d685df24661b323bbc975129a23944bf43ad85da15244b342ed8ca219dc14bc5df2335052617e84630c3a1ddc2e8814909664e743cf423f903a1ed435187af0f0e171432894110ba60de411f860904ce0a5a03bc1ff12a22f72029c2ed00be152441887890bbe0eb40508835090601dcac0857f096647949848deb00a656d241ac0a10bbe192c6ea85d30b02422456343ad85da177c02f83f1106a017c1f882ed0bbe194433b864b0afe4ed40d58b6b075a42223c4c2ed0a9226a44b789ad0966560c8f2861b17f60f6c1c784d50f12307a4d6c2ed10de15fa4b7c2ed10de25ba4d4c2ed10de017c1f8883512df19a4966857e90630bb42ef8831014225bc24180772b020f6c2bf84b3138647941c7878892df2bfc2bf483185da177c418805e92cf2f8430d483187e215fc25995830d4e0bc441890b290df171457c42ed80be259c3a4886f0c960f4417683312586291445880a085db152457582ec87a3118c1e890b30ba212cc7cd49678a92186c437864b12ce25bc0508ad70ca21a0c33b868123361c6c26a8ae092df21bc4b385490c36152457586510cee466c26a8b5a92cf0bf402f89398b261ab2437c05f109b0fc4aad4835ab061b9c259931c8ecb48a45e242a9959a0aa4568418795922b341cc81868eb30a3c1a445df8b8a177a373c48307e20aecadb838f005a343c2a646e188c61d948e045df8b9a2b622d1c4630bc6489c284850706020be406e457b8c961bdc3c6452b88c60d661f8835887d34a9423a43d188c6141492d83010c3a1c7c1f48448875b17448c3439d93d62ba45718ae709961b849e381b70a41017e2a4805e85530e64659414983f20522140cc051fda564a0f8cbdd088e18344d6901a83a70d34ae4405f80be074c5a98655000a0884140805f03a62d4c4e28b950caa07c48178b7c850302846f4941083a7233c02f8b53000a08844e2833312f221bc5a98655000a074c5cf828115fe177a0e9cb530caa0aa45cd8005044221345c881d316f90aa656582fd197e164c10a95c9014218645cf8b69069a0a542e885a280bf15ec02f839d000a088421d83970b960aa41d68fd6873b0014118852b0dce0e74002822127e2028414083d0873b001411085cb1c2a3f5c1ce93468dcf14ac2e5800504422f9497e94e903fe12cc99a8add014626ec1108baf22060e746968fd88a570bf437389490a551b9e2e5800504422dec33e86e708751aa689494ee8af719dc2e580050442259c7eb405f93f219543ac8a0f0b960014110805f014214cc47e87790f0a15ec5029371001515ee28186a913f5017e3ac8a0f13f20ccc4a6805f0662276c00282810af62812140c1ff17ba137c283850913a604041408835050d017e2e58005044227fc1ce85530f0228043aa805e8eb31d6400288f5844221be9f880a08fef327c782475993f20ccc4a683310cee172c00282210eb21fdc4268a05055227f2426cbdd1063111c4d947f78b964d4c4ff475993b632fc50541e38c82078a395c3db051e16e2382c67716291b2603f80dc8d53280c43789e8859f1744a9241039e6a53fc6924005859e036c08180050d921aa45b980db172e2f5c588867d0eb11aa600280db0d520b3c3648b97140e2b5405185cf0c922dcc33e86810dfa0acc14a80a1047a2f6c646857e8d930b3c06d81030d52001455a8a970e0a2c4455f84530d9219f453c46c98c92491c36485d125022b02382c10301b60b3c41886a9176e0014382896f0cee19ec560892f15651b2655a857f09aa2a2a354c10301b64d2c167c0050c920b3c46786a90d921cac3c687990fee2e6c6f4857f29d22e7c133884d25011fde0818005059e233c35486c90e561fdc154875917151fde0028103059e233c35486c90e562f3c3acc0db0cd219242cf846b1bf6477c1338f488e5719dc33e8679014255d45bd47178cfa25d2364c103119e001416784fd08ae37a41678103000a1aa427e87bf119e1c5c324869d0efa115c26a86491bfe27f4112958b0d911c5e08182cf000a13f43df80db0c922814ad18ad327e21b2603986c901411aa60818a5f01b6001408182cf119e1c5c39586a90c9229c4536928108a617442f98a7b248d1cae32495a3152a2ae44f094eb27e212cc55b872b2aea2af2395c6771fae0e3c1ce8a9f23ca29dc55889cb154d1c5e08182cf09fa29c40028103119e1aa6a43857e859f040c4e280051c1e036c167857b8552002a167c103287a19444e285cb000a0b3a22bc57f0e5653a2176ce0d0afd0b3e706857f263e466a081c0ef180a036c0818215059e0bb4127836125022a2461980ff1622))) (q (q (ReplayFast.packedGroup 6 0xe4c0ff86690afe1ddc940836115121424ae48449126e23342cf80f50b5e0f9a1c9c1ff17ba137c21b8bdf02ae24dc28c42ed81fe15240948231000a0aa457f80ff0a9204a411880050552140c2bf87768553137c17682a8825304a407f84cb0726233c24485de872704a407f84cb0a9206bc1c985df07a2233a1c9c5cd0b8a16fc2a48b19168e2d2c1f6852a825303fc1c981290966091e26590b3086e091a094c0ff099604a227ed5c9069a1f2a265c361151214244de95c889130bf423194272b920fa62c3933a8727152407f81af03fe0e4c25990b30a0214144de95c906ba1fbc36280050fee329a1c9c0ff0a0604a62bf8128860f0fc47fc88151bce0074845412981fe15240d7825902ca0c3409442d18ca655e20d7c1ff17ba137c21b81af048e142449b424783fe37d428c8c3302ae0b4207fc66901fe091c18385cd0bbe0cdc56e8731103a1ebc3a785cd030d0cde497829c860f091c3fd8306853b0d845448fc90a2213f414e4307860e03fc2a494e92b462b1c33e8d71159d0c1e07f854929d2568c1128a630dce296a123c2470b9a37fc12385df0b9a059418384fd15ba207419b87af0ec22b4456794b7158d0c1e07f82470bbe15241188005109a2b5a123cc8d048d0866183866504322322123c0ff048e0e4c07f82470a9208c4002845725020d8454488ad047a3f242888d410c26243c0ab9047016a2f521c9c45706a30d845448fc9053a14421a3ca53149a1b84525424781fe115c497854901fe002c32594e9048a568c2898629205d09165e78b770dce2ee207fc66901fe17341238731048e03fc2e68165068e1e541f48244868f03fc2a48351125e4a041b092970bf6089c1a34245964a2cbc1228b0c848f03fc2e68dff01fe0594123879507260fa640e87af0ec2173419b848905fa0fa45988b27296e2bca1f4c65107d21f2a244c5cd0b8a152457a8b2b296e2cca1c9c5cd0b8a16fc5a38cbf1695091e07f8549048e0d463c485df05fa122219bc9f313da20144f8880306a103fe07f87870ff503fe2bf80fe844f07ec54140ff81fe1aaa094d4e9175e228444f8add066e283c5bd8315044e088c384867d07261a64094814081ff1cd41b08a890a1a26f412784cb01fd1e1e646857f0f0e1aae3ca8bd3177a1aac5e44795951214443c4c24f18651e1e2a48735048f19941b08a8914d6143400289bd07da177407f824716011dde2a48baf177a29c421d83990ca61ca4a714351903a1edc3ba87ad1f32194434485e706a211d428f94f51c251d962a48baf11ae10ea39acbd3177a2dec373c67d1ae11b86329902e8d9b41f438f46ab8cf635c2353c7ef258a108a345c6670fca0c9c19482530f2917761b98193031a02d44d383288b67011c8a280fd08450a26482828917122492290c4a5187e12aa265c22129d1116e4c3833514d908d6014801904690eb685792c0873b30e496c841c861733a46698cdd0d124a9429042d9805a0c1c12391408493092494a42cb842610241858946853b30f41b9429783ce0b641b4405f8a92186a029c29d052e0b2c02983ad191a017c00a84b3066615244b58bdd03fe1424283846507390eb62a4861b09862ef2165caff052f0a7432a805f052e0b2c2ef866b0f5e1dec2bd86e7253a466a165c29d0caa1524165929d15ae466a165c05f075a0b2c00a829d06621ee40e385e30c761bdc18085b307d6177442e80dd03b60dcc35582fd0b9a29121d6c29d0caa014c98f86a723350a5e14e8297014216fc94e93a88597132c3458748852f0a7432a8297059619ac3db87750f5e017c32585df0af6116c120838f0e6a2dc2165c29d075a195402f81c70dee466c32a864b0b9a19ac5668ac715a20b2c3d7429780be0eb493285a3053a140c37b8655052d1a9e2e68adc875b014c5bd867d175e152456e861b0b9a235a176c3f12b050a7614e8c13075a1b3435382ec8d57193c3dc46a7875a1b3435386aa8d9b017c2a4886f15d6198c3dc46ab97d637ba353c89900bd0a762a4829d0c36130c5ab42ed97d237ba14ec29d17d20bb45af85bf1bdd1a2e231925b0a12141c224894b1065132e231894926750e761ce83bf88522f7a1d6c05316c90e76284885d02025722176c0530b062d92154c4df17ba4c24ac1429d80a6140c5b241f189be14ba029c2a900a607c414e857f0cee192c2a4861b1bca135450286b716e10aa614e80530b9a31fa14ec1f1143e1734562423f8ba2111c99d41f185da07c4259805f053a014c328864b047e02842df82a903fe2f748e08447286a0e745e242a985da08fc05085bf0666014c33b864b12fe253435b8974847f07c402f823f0a9212cc0ff91c10c36130c17686ab05520a7211fc23f03e10bb60f884b300be0a74029864b0a92005437082ed0666177c3bb8bdd0c36111c2618bb113660e7633b8a0b0d6e2dda176c05f053a07c425980150dc21524437823f0c36130c154cbdd088e26cc60b423f8bda25ca0f8c1f105520a7402986510d06017c050936f071e08fc1768cd70e92137c6bd42ed855207c4050823f0b7e20743d780530c960bb43b2423f9ac208fa0f8c2a906660cc440e87ad1f321ed435187af00be0a740298677002a0eb4328864b0292177c3b281f10eed0aa6154829d00be0e74050874903fe137c8e093a119ad0e76154854905da1aac2bf42a980be) (ReplayFast.packedGroup 6 0x152468d8553071e12a407384090e5a0a1417d947b0b7616241c5835f12d113660508be317ce2de450d8ada8943152468d91bd07322e32244c6570961113622681548297152417e86670b26213c1ce814b0096447222eca890a21115ea2193b2889b1904a629477253510d6333896887d703241f5845d0e3d0ece26e9024848f0dcca6c835d0fde06fea1386cc827308dc354802d0266475a05dc6770821001e0038095017652fc44e40bb800e00a404a8549250a01f48a9891f128624cc06780c100560064325854911d211cc22a82bd1252493c48583b309ca0e640df4007800e02ec04a8549025252fc5d694bf0a92346c1278c330cce132c3a3864b0272105412384b3083a235c210cc8f1a4e32a220ec4210a3110561278c330cce2a040d684cb07da14041e189bd083a57248d0835d058e1a9c3008fab252904e6333824f0a92132ca5f87470f26105420e8139084317d4a6f441d986626f4ae4828506ba1b2220ac5490f26346c98a414388f212dc9ac407d85fa213c1ce807d046d001e0a180068823171446b43ef8cee30d21f1c45511b10e7e2e284550a3e1e84304433d8cee4352003c0bb012a059412c830d067a1c2c38386c10c9615249428ccd1a36001c11387470f7a1a747cc87570ea20e7c95e8bba873f32746478cad0d1247bc23c8657146612c2113c24f18664a041b082270bf9001e2a48d1b199a192c6738c8319be241c4848c4b08aa19f451692d50de2491c8ef81eb0ede53d4003439d8b263bda1abc3db20ed0c9e7e984150841092e1f8882c84670fbc318863324f2154210dc6310c66166c46a9350837f1154a1b4187889e3fc20c0cf3b1e7e0f346d140bb8a9206bc05d415982ae2a8205dc143017606040c381bf06c205620dfc12f026223c40ac835d049e199c10d81bf046606542904233849e23d414241bfa08e06fa10dc38f027106fe1ce85891fa610d420e4159849e515ca23818902b212920c3c0bb0a92061c1b08a89049e30cc1928511031224420c3c0bb025e04c4333824f11e230cc0aa850e817702ec0a1c54902530bf4333824f109e164c540828b00fa08dc4788031291902ee04a8181037e1dac0c38d230a92330432587a90efe02ec1108553071e04a205dc667049e2a0469480bb00fa1f940198745043502ee691864b0d3a1d6c333824f150234a4142948104362c0401984b3028611dca2380bb069a18bc67f865717cd06fe0c081bf0cca0d84544824f064e511c9498c33234a13fc28841bf8cce093c2878a81186606b407f418786c22a240c385111f92055c63b418795120d843328d2923b614344de85dc830355d42878667049e1504619815482f736e468a8da119550566098839f09421f9431c8186829320bc01a91c504aa078439b41398dde0282094c64b23ae12ec34e875b095212ac23b84b31b1e02ea07fc483253502ee3228f9f215604fc1a684b1203e341204ac549017600a404c8019004e025406080cd02520524119817b02b2497c09c80ff000a495492d80011d120c0c930417b90420cd43f141498252268c05d8129107e17340ac864b1146025c065809b004e05740a484ff016a0d3471d87ca82b302ec41f85cd0c96493c0a4c8c3101a219443f89cb10f504a605d80190052152411b80ff000a496c09485c50b9a215a094c0ff0a9202ec00c8029046e00144248549003200a411b8005025212cc859844724b6493c46180cb0136192c2a4826306c2002cae484c305c6477c48e41298a9200640148237000a212492788c317ba111c065809b04c64a042e88549003200a411b800524b6192c226919a81ff03fc05d8549003200a411b8849000903fe93880ba81ab230c25f88c51246272c40b40bb81fe02ec2e682ed0176173406a80ff0a92268c56e85df119e052456b40bb817604a407f82f0817703fc09484b30176056452785490c9625f40a084c30875056606a85490462001407f850123ca476cac1841107c614bc100836d02b102ee06a8129096603fc3258549017606fc0c0817b098e28045d881f316d906fe07f80d5134604a425985490176192c0a083568177120c8f291db2b062a441f1802d046e0014208852f040202ec1258dca8253035407f8129066a115c4ed857f25e2140c531852b14b6194c0d28481281213cc0b4816d037e1da222bc0ff13460b462bf8bbd05a22dea11ed1d707b62f32094c12908ae03fc17693fb01aa4a041b08a890a1253ac22d8449108a0dca094c129103a1ebc33b9164828319dc4ba897d129a272c4bf412981fe268c4c540d581fe152406a85cd09b204a456e85df047a2b5a094c0ff01aa17345698963103a1edc3ba874a81ab03fc24489ab091203fc094854d066a17ec5d28b7101aa19f40a045fb8cca0d84325896914b6276c33e937c8a9b260438b8d7112f9122607f89c70912192c37b854d140a2efc3728b708a9b1bdc32590d51ae253a48cd869d0f7a111c110862b0c5a1df43af80050a9a0e3c20c83db09e22ec22dfc57f17a514ae532833512fd122607f8669025219941b0850d0ffa433c194830909d60f8a176c963066a2912094c12901fe271a0c3c24f267904a62bf873481ff152407f81290462001417685cd0bbe290c0c38add07a337e44564187963620743d7874f030d0bb607f812905da0e4c57f812905da152407f8231000a)) (q (ReplayFast.packedGroup 6 0x9be3268baa82ab2fd429d919f0292122c62841278cc2001c1868f67204a12cc1c49285202208c40938165083603ac04e815525020d8400595750a6a17f42b78a5101be07ec540832506e606b40c4818f01ea248451b8513147906363c6868124561bf40204155800e0e245e5812702aa001c8128389250a4044330841b14d202747b3818d0d42063c137837321e20c92137c0070e0a0d341ae826f252e2c442a0823503a222341e7804d117509be3c687cf04de1a2467b8b29277e3222137cd1d194a4efc5a0418d824e05540038389250a4044330841b14d20274075823104de4094330800707121c1420d9011250a12cc7b3837306720d340eb85690ae615bc11a81991bfa4a5c09284770f1a10cc3e78ccf0d12338a0aad0250cc2404494280eb031a0db405a83291bae573a093cf6702aa4a041b0856f024d055681284e720224a1405b8f670cc214840aa426f9b9e145a0aad4d902a909ae1b58c3d08ad08d62a08fa718ad012e025818f065507763e3825d1819034e12e80d283af0c740c7833881d309ac1c340bf88a236a2052c3a107521f9204ec64d174d0256231890e800f02fc04a889d014a03a404e80bf000e02542a48a6f141a14241b0850304622b6cae48b79178e06c41128df9034a167c78540e9812a02fc0038a6f15b608942e68b8d17ce19dc052809d0a9203a49078bac828f120403340eb987a536a074c1ff09be2f745ef843702ae098c28c82a9127d0296075809d017e001c04a8a6f066e2b6c5f382250cee2b6c2e6864b141a4fc43e18de101421d9c29886352ab63cd42f083db051e13c403980e880831e6437982e7070a183415b8041014a1ac40ee826e813b02fc04a8a0d03ae2b6c2e6800714de03ac0a380a128b214ccac587790f061e1437e85ab05660f6c04e80a324b22e720ebc0bf012a2de433e8a0d15b62f444c4935f0ede31ec5dd414781d6199c3f640eb812a02fc5f1800714de17143258adb044a0b9c0758be70cee16040508541028d03ae94085d101d62de20a3c5c50c96488c7d187990bb903ae120927e81d32e744178bc6817f4044075809b0a9202fc00c902501823d9c0038827010a12cc11a8d63067215bc9409187089a4fc444740bf8ed640440eb86610ce613740a384a101d2075c3308673094203ac26e887509660b0c05f414781d6001c41340eb8cc219c42c880ea823f050c05040eb823e198433984a1297e03ac24a84dd01d309c4003854901d21f0488d8a010fe627f2074c271000e0fbc2ef80e9076e2e2c3f98bb881d304ac259854901d20d6405088ed0b762b2458b8b6681d304ac0a3841101d22b221f7c54912da052c4be87f312ed09c65d585c507de56843258549159a2ebc2c087a91fae02843bf835904e103ae07584d086b30fb4293835889a3047c00386610ce6137425994bf0942298426887bf11ae27744ad8269150916ee1128ac8892b198433885910b76047a05fc62d017e12543a6875f178a2ddca5a8a0a8c5b11ec23c8bb085873164a5f85c50cc219cc25982c28bf717cc1c045dd851e51a430545bb8cc219cc00384dd096652fc25085bb076e02fc2ef8bab19da12543a9877f0aa60e645c545bb98b2192c2e285bb0587192c46b87c30eaa0b0c64245bb98b22e8c4ff8b6b13962e82250d4bf0a1212822a8cedb09610f661cc881b07b11536915863513dd0f6639993f907b114d694b8b110a8217cc001882f0a2108ce32582328a5717343f944d997661fcc5d243b795b20894536411f800e152481281d7046219842598f670c96047c26c852b25020d845448337053a002c2e883730a1a177c39091590be615b42b780f501f6212c5409447064a06b4adb81890f8e0f6c1db8a390a2628fa295c00703ae047c26c90250cc2106c25990110bbe192c295859b07de0e64119452b8eca192c6f0862b0a560d3480f452b86e614866e78c3d0a2d136681285490462198420d816509663d9c186911b09b24a041b0829d06e614348ac856f01be03d407d8a81064a06b40c4892089b34044226c44d0e52089433b8ac9159a177c46b444d89a229c433b844c823f047c0eb44d18b8a1734529411fa04a3d9c0c681f50cc20db41928329016a15bc08f92812536573a24ec49d1b2605c475b41d7a022075c0038c3d1b9e145c250cf6725020d842b7845683af075c68c444d94c2235c52e41d783ae0dcc1b094d91ece19840aac50f089a15a40aa43879d1609b46b641d7870e0db40eb43879ece15bc94080b684d7099c1358d6e83af075c22b433986720e1a24ec16d02fa35f21c3cda51122367a19cc26704ba09ac6d7414ba7f6258a073c0e7070d049ea2190c30649001e04a8007250a2272003c007024e4ce404a833902961ae219cc127000e025465f80a1267226245c6814b175a13444764285834a2f1a093d285000e268c04a864b0a92346c0938d230f7a1e1426c4127a50a02542a48d1b000e268c12c864b061a0a1409286b90e8e1a74333824f0a821df4ac2864509520e3c29089ef008614d429b889b112e262419c8a0d0e12049c34c4285a50a025400389a3050a1d1c04a8bad000e26c42504435931228341348bba850b4a1404a85491a36001c4d1864b0cce093c2a082d90e8e28345bc8bbb13962f1c479843514d612741b5890105091486333824f0a82561432285a705b2) (q (ReplayFast.packedGroup 6 0x3445f38adb0a72199c16c8373069a00840d0903b231a060c0c581b3053a0414a7385190b0e46ec22085892182059c72c815105ce275c15f42d9816603a403d81550599059e4b0816715350b360a785390cce06848c6815d053a0b3425487e102650b361b680b4853b1564433820d06f9068629c853f0342158a123c667092e0e9415c818b048e30f46e790870786108c97d80710701091e333814f048e41b4211832725f61fbc2fb8380802f288c5138d89002d07360a795c906ba0732138d3350fba158a135c0a9003601443c84245a272572211fc0eb03fe2f7426f84370a320aa41388dc917be0c84ae4422781a22f9c33b84351759073606e84611b9905561c480e882a325546de89ae81d301ec0038bd90166001ca5f90250766404425084b30e0a03a45888ba7120605444e48bd7170e2e5c2d68a0681d302cc00394bf07662e9c1188903026e001ca5f901109421c140a8902509663d9c333852901d230f4757826b046a15a494b80211cb22722074c6b301d1054655f8aa912be278c549826881db118417b407b81da0a7c03d80ec824f321c34340ffa66a0a32056c0ad12e103b610f80b301da52fc14e40ed843e03fc07689a3000e2e1c4c18bb517b62e9c26286771206008a07fd2851a3503b6059800707662f62056c9b9026e1ae405687c512ad03461848be2816702cc5c280d1000e0a7c5c340d181a202cc07f80ed1702194c1b084bf0cd61eb43ab833b0cca001c5c3859b1ae211d463681df03d2092c1b98c3d08b903b606880b31702166c6b880ed17ca172456e40ed8b3635c425f865301da4e0c7f98605161103fe09380ff0166001c14f8c98824f087c07f80b3000e326207fc0ff053e087c07f40ed8b3612fc6b887cb1f3611d47f985c90b9e0b340e680ed0856238c47390d881ff03440598007194a03fc64484bf1fe608fc7cd40ff800e02cc068859b02a235c464440d1824e2e34059c0ff01662f3c003829f179502ce06880b3114e03fc0aa80b32aea06167c9824481a30344059815501fe001c5db833717ad034611380b381660a7c333800702aa02cc26a86490e0a1fb456b83ac80f7093c2c9866705fa213c094839d285e0b6403d82368167055426a864901fe049c0038d030cd61ebc3d687b71f321dd41ac845b01d62f5c29c80d109ca143c0c2831d01b6077c059881328a502ce23588e10ab202cc7de830b2872211a0c2cc5d03090c7629c882f04aa0e2a0c2c4d51a0619ac3db919b063a2d0a068c00701fe05541ac8bd709aa340c33587b70eea03443a08b9b1a0619ac3db87750f5a3e643d78761092e0e940c284750a3e409c0f48447069a108c843837286b303fc333824f06b2163c47c4359800e2f5a18ec31d1642181c595431d8b8633945a1860719f905560aa812701fe34540038d11053f199c9b3858b063a0a7a0aac15501fe049c5f1800717b2096414fc66726ce162c98c837d00b253b214ec00717b1055607f8127000e0a7c5ec8a6f17c60a742cc8a0d15b62f9c33b8bbb06b24acc5d683670c0e2e743e181550b8602821accbbb097a4da456d948b06b20e345ce838f0b9e113c9b991d31ced092e29d824a870b173c35a4367897a173c1a8c44f06790d1e29d860e863b093c1be429f81fe049c5378be3053e001c14e8bd8853f001c5ec8a0d178e2f9ca6b8b790ba206948568bba853b16641b382fd06c22fb210cc2fd26321664a6b853b267e08aca47860e81ff0c7407f821915a60b9c56985c9191a16fc94085d1053e2dc210cc0ff024e0a7410c83510b921b84567429d863a03fc12c8007053a0e14332834703160e1a1dbcd6701b50e1e002902f1ace194c5da4385853a03fc26a8455063a09641c284d501a10e160038ff317b50a7618e8259053a08621a3c3350c92096417687170709086607f84d508aa40bc7f992be81ff049c5e880ff063a180c0938219068e0e1caba8cc4870f0d1c1a8c4552502174466693df25dd0d1e0038455076e096430183470b9221446628b2307e244d43638fed0ac60e3c7f88b2c868f4acc1a38455169a1cc419e43478e8e4efa10cc31d04b20a74093831d01fe0864184c5c915b5086625d845525664efc25d92b30e62435207fc12701fe2f420c5c483068d03fe093831d06a2120c0038455076e096430180ff0cca08641a3818a81ff180c18e8259024e0d441c380eb0906001c22a83b701fe47e418481ac876f0964301859f04624bdc68d8b3f2a9e0b9c6a291de870f001c5ec84eb09b50e162e493be86a30c74301825906a2143a068c4830cce14e41a391c301a10c7618e8127070a2aec52685c9154e194c2618db523350e1618e838707090eae41d80a0870f180c1c3821f844e087a1c3c00713ea33c432984c30c6e466a1c2c31d024e180c1138007043e34421a3d36127010c761c284d50c920c743018347205e17243148512870b0c740938a6e86b30e949e183ed07190cae333858f18590c761138603063a087e333858f0a724e2c12785850886087c17a860106fa457210fc24f0a72199c2c785a70b0a31ac10f432580ca1c0c6379570863b0c74113c66506c2089c4b4431d824e001c97b8455063a12f438283250b924352192cb411fe62cfa18ecb2919f633e42e48d20858717242bf42b78a7620ba159c5c9245a4f62138c48323ca2a441d187e50755) (ReplayFast.packedGroup 6 0x16445084151800e014a0a7c4bf260904ee2c58a1082730e5c3ea87d90aa5048623c84b7024104a615b8c2e821b09d41e140ef82ca105c25484ab27c214b472c40eb960e2672074c823042503562f994de81a7208caab40cd928e4c5a059cd41289101f63fc80b3079a22ca015c59926320bf459b828a804f365406d4017805a006c11b4007802e03ac00380d31cde01f401383611ac65722013c017004e0064075800701a639bc03e80d5027656cc06780cd0c0203ac0ff85390cce005c06780cd018200ac00c8085078606642c483032a19035673780cf0182570c2378bdc80fb034c1c480170196026c013807d096a03541b0845d113a21ec329866b0f5a1d5c19d95b681ab034c1c4801700fa12d4ad9889d114648d4074857e80fb005c06995b32b8a570c92780e9113a192443d865301aa466a003c32b002e4a140148007118e01f497b893b22a6237c12087af122a03b6329930681d7005c069838901d6005c069824f0cce163c71c882881d7209c44e83350fcd03a691f83fb0b8224f2069c017000e221a028c05125f503269d88b8a817f244c45983c501671f2478187c91c3639c2053c0d312b9029633b8d71270612fc3028ff280f719ec80e40799aaa466a031c4df186e0c7c104402189be0c9200bc063053e008403d80eb00c602cc0ff80170cd20294281928106c22a2449b86ed0ba257245ee90b305c6233403c80f52aea029c9d68b1301b6048c81d918d05ae12340cc91f9063629b46db8a0a814b02cc010806300f6005c11f8aff014a077c16840a5816601ec0108063047e005c0758669014a029c27e80bf1685029e05385630b660b5c8438ca70a4e108a052c07b0042005c07580a5017e4a64a168bbc817f199c03180b300f6008400b83eb03a20f0c1c0838b08ca42cc0df804b0496004c686823508ee0f3c0539447027e075c0228aae814b15fc00b406380f602cc010801700c60f441188005000e290c243864917b61c1440e87af0f1a199c3f68ad680c7001c03d801715aa2f5c2e48021016608c400280a5090e018c281928106c223fc2e88aab2b91018e56a85c90e0a018a052c2a9072501ee059802100f6029417e933f08d20732052c21f00f700840948007002e02cc01084cb035e1c14243807b1622018a03dc007002e02cc01081af090e132c3828667049e1054619841d252e018e2bf941d2335008605980630a12005c00389a325020d840108bb680c7005c031807b000e0a7c5db407b80c6005c03d82ed08b6172497886510cee466c2e486770c921a0436d8005044219a417083f7014622bc0e287ff12ed01ee0598007002e018c5db82ed08b61724978824704be15fa031c0b3002e01ec17e814f017e03bc0318599267e2cdc23480ec80c703bc99a8221000e2f6c382865113be018c00389df0ca202948cd40bf816601ec17e893880c702fc5d381371206000403184d3136d02fe9b08138814b19240038bb51342131c1a1895280f7087c00b800717ae001c56a8bdb170e001c2e48a1c80970fc4a2940418b9e4e7c1ca8b1e802f055405980e900f6010433285090a064a041b08a890dda00840ff95c9126e23ec46682d52c0e03d45ee80df0a7255d4487918b0096156c2b1856f0ada0b5c052801713c902966db8dbd151d012e29c8165061a3fbc35d913b0706066418d88290ab224844f28a41144602fc51340218cca56342ba856f004215741088328808302cc03d80e902aa054414f823f014a012c0648dc91b9e0b8c42892b301d607fc3a381650a360c3485984b30a3201e4020812505ae1b2c0c4810707862fc4210847705ba12646b9830301be42d408687c308661b645168c4d038501e68789607031e3102020c29f01d61464428827125661d1c0b2819922fe1abc110903b078601e495987470f521a8c29c86670082347c2c44079969229041a08cc8808314e42ad92b30e8e0a7c8bf87a90df61e3409f830d046a0c6c8fc847714de01e42108dbd13ee010452040c9853e07fc13880eb1fde1aec9e5815d194e12cc0d68dcf019214620aec0fb2bad03261c7885102ca14e41868199027e01e423b86f52b6e47e4506913928fe234418d892101be0c0a03cd2b30e8e1f0c915875d19aa1224675404b81d20a7c0aa80a510a201ec059815104e208fc07585390cce01e42b1855b044240ec8c682d7035a0324887926f009642ca064d2b303fe1d1c0b2830d194e0664259950d048a11dc5378db713ee29040c68a2c80f357240ff838f1fde1aec9e580790332057418c86fe80f3575c07e80c900f10576ae481ff0e8e329c0cc84b3048a075c23b922b154501e60fe851900f20dd43ce40a5816601ec0748151053e03ac29c866702aa02946e780a70ac640ec84383c3084601c40128588814f0e841d4836b0d15029607585392b920d743f790b3037e14041f683c301ba02942118419014e13dc45d40a5896614e433383a9014a1e9445d936d04a611dc2e89541267a343409f81d7155a50ac561415181d20a7c074807b02aa089c29c866702a2373c61e851909062ea40c587e106ea158a0a8c0b300f6055411380e901a22f9c5dd865702ce111c0a78247102214e433382cd03420dcc81d918d0306062c1ae8fb10366057414e822911ba31cc2c490c11cb20544a1a89d482cf02cc0a7807b02aa089c07482471022))))) (q (q (q (ReplayFast.packedGroup 6 0x1a60348007133a06ec0298999132e14eca47898f0b9e2592077c67f00d2001c000899501de265c0dd89990a76523c4c7898d06ce25920ddc0070b862592077c0070b9a2592034c001000e01a44cb80ef035613b44c88995131a13240dd82fd0c3e25944ce87e91aaa3dbc12485cf055e263c72a846704d509261e08250837726444ca898d099219344cd8d5512ca06162e4851281df00049eb406980024f5c003805313390006807806900022622034c00700a6092c0008649129a25cc03482d1130e258c2e489750cfa03bc281897f034a1ef43888c670b5e0282077c00712e625d4182867d12c60b444c385c90c92262c1a786b712fe0aa477e80a080d300044a6800700a6092c002933512ea25e433481ab12c6028c1158221000e25cc33e806925fa03bc4da80a081df258c4bc86490a7645741848b0280d30c1433e85cf0c920d3c84480731dfa174414783aa8057001c3a49475000e1d245374001860e403c56d8319060e403c5dd82e100021c545d6400186320c1c8078bbb028a0cbc53782e10056326c03480ef0002001c12682a11dbe06141538fed1db903be350828b04920a32034d00f06320c1c5dd81bb028a0cbc537800705f601a482386a1015203bc00d83a7171a057c6d541bb898a24d2034d00f06320c1c64d8bbb028a001c0008069198e3bd2034d00f06320c1c1978a6f05f62eec0a282e1000e2e3415080691cc605e40bb81bb1b1a3b1475a827d0bb607e4a44828880d309ec2d88dab0a5a01a2150d473123253cc7838e7503723a1a000c319060e403c5dd8145000e382ca7e94f31aca05e4000402b86320c1c8078bbb028a0cbc53782e1000e2e740518b79060a00ac15082f50fa20c6c18e42a1a01e0c6418382e1065e29bc5dd814516f20c1407f802b17c62e740518007171a114418e824d05410c765c68b9d17b20e5c7058e4d2a16057a18dcbe3173a0a842288b8c81ff03c407f42a196f219f45ce80a3054245741c788072a2234aa150c0a328b20a84a888e0080572de45ce80a31776001c17e86eb0142516427a8bc70906544427d80af1c023e9c0154319860e0c36807830b800e2d8a184c3db1ad50c1e80782e1000e0ccc1838723026e0ab42748ea6860f0ccc0038053201e0b843a485ed27562d74a6a8c9b158a2d4c99a85cf014634d48cd42e185c20ccc50642e1800e27e2156c12b16a906ae00387491311061676782ad1dbd00860c28021060e016e2f98c050cc6016a010cb77058a2f1450581a5000e2d8432a80a1060e00845d5847b0cf62b6456f8c6703561c645e7876705c10c1e1628bc517ca2ddc0038b61069e282c0d2940517710b1656c830701422ddc14a8a0b060e028433c82c5030a036c1108b9b0c9201cc56c4307830a0b1406d881907b62b645cd80211756282c5dc804117150b160c282c517162ee429d802117560c1c1c78564858b00845d592dd16ee001c5b083050caa02841848be5103a15fc1a787af058a1e7a184c0a10cf200845d58adf0356140c5e74021830a0084176c00719ad00865c58a0b00422e6c56c80a3000a4cd41768bcf089e11ac17bc58f1ca50bb60c28021112a036c00382ed19ae08ac1168062804300840c2c15117ad00861d28021179e06140098bc5029e2ee2010cbb9074a22540c2810705da0084ab38131212e270cac98be505ee4b020c2c309030a0e948f284df05d90c260c282ed01ee0e9426f813100ca004697d80a9260200420a7c6531aa2053c22383db1ff50bde3d68f990f5e1d840098bc50902215458784f085db001c64a42e18a0613cc5e242df8cd6001c32a897285bb261c168d011000e26243a480531306535c2e885e905a2262a16cc59705ab19c433a863b291e139a168c0070e92014c17e8983267e25dc223846313021354123897c836b1f9c2e281b5130d03964bd9283130625f4942897702961fca02dcd432ade3e9c605952e8063373c02d401f8062007c11b405b86062174989403d80b60f540729049007905fe57e850e807b00f40bf42cd888a037208bc1370266045c25242b18f9a0b7a154cd0d233d0a760038053269508961738225056109d632c834f0d0e1f3c3899561150e1e9a138c4cf1701097e22a9076835f19640d742538cae174c342424f8b7a50d2122c245047d00de01b803f1af1092e0039356848f40142f3424594c60cbc4be423f800e2d5a114c33117750276325809c844f0074a9e421f91161cba108c00700290826277850e83fb29bcaa78ada83af161c0f384690a2d07460038a46839b0f6c2e891bb0141032600381cd171a186c5a8833312ee0cc452e8b8b0c9221ac2cd94d50a72163c116822b159217240648b8500c62dfc34e87510ab60e3c4408b80819307345c680071716032456485c916a2195443b40c98a3607345c6800716a20cc452e861b1592163c29c864910d6166c2598ccd064a156c5be80c9084e27f20e6c00717162d4432f92851f7e4b4c52e84b3170e10ec4c285c50cb225dc20d8b8116fe11e40e881cd0f361e5c3ad8f9909620c4434441d1a50a29741738ac8839b182c2e885d3038b068405041bf8b924f620d9c4e11f7d06be037834f216d0686a9294ff29bd026e04d83f50c7e475a0c6c0f92bad06260038b5081d703ac5838c0f099a308a0b3ca1301462ba20adc089010e031400d815a82ab) (ReplayFast.packedGroup 6 0x261c2e2898b12fa195ca1a40bb817603ac4c385c5131625f432b80e513024e9c7fb85d10e1a461c1ab897e81cb197c0bb40bb92ee03ac4c385c50c9602ec4c5811f076625d44b9834f01ca0502077c0eb130e262c4bb811702ea260422a865f0b2a25f496986571306171408f80ef1fee02842e88541068a12448b383c282eb045c0ba80ba82ef4a2405d41758cbe16543374117817603ac4c38989022e260c66d80d682e3171c6cb40bbaabe262c07589870cee25f432b80bb13120bc433587b102d102ee4c580eb130e25dc969898312f6273405d4169885a258a075c2d112f2262c1ff80eb130605a44bb83ff01d6260c324866901b605c411080a1129a0ffc07589830cee258c0398175056905c64c4897702e2192440e87af1aae258a0bac98902e219242f080a1103a1ebc16895bb12f105c608b84d5130601644c04169a5a6262208fc98112f2172c325844f274e0cf2075c549130625e42e581171312192c80484b301d625ec26e898106a225da075c983022e26242c8897d12ee4a147b38a11023d039624180d51316171408b89890a9213748f091e512fa0e3c32b80e50d0e0bcc3e784470ef614bc4759175014213fc8e2893e81cb045c4c484dd0a9217442e980a10e1a24fc8c340d5822e26244bb85490fce06d494280e512b205a406a897912c60b9c075898108aa18343cc877b2b16028444c857a81d7301426e80eb0a5e05b628487ee82d3261c16e859d12f2035606a898312ee0e5c2e5882b12e9045e2a4807881b3015408b40d792f225f42e3864912ee03b43d7824112e902b6a22897680b3162c0568503015a05b40b880d700b200bcadb4059815a05b40b885010a0a52540b4805905fe4cfc30c81d706e501660b4800700b2149c23480d913a6000206cd14515d901660b6816926324d9c02c80d9075d035e96f80d682e3120c8e440d782da038c9e840cf800e4402058d3eb0ab902b605685990162186499f84690422161c0b4837281630bf4056c58b015a17947378169019e185c0f2852717be0002056c5e5284e4c648a280b10bca3614a1380d702e2079498c816d02d2404416b81991cb202b20b8c58b02d203660f8800081af179422281690c2637d2058ce6f0162162c2f280cf01ae03640f3817102da036c81d8169053e50349db861306e505c60b680db02d214bc29c9367096644ec02c8f9b045e17fca1e40cfa84e43941dd40b18162033c06585190ba25412058c5d10162165cae59330816305c42e8817505f205a40bb85150a4e18540f28bdf17f202c44c441778ba2162c30b417585f205b406d8fbd02d205d430b85150a4e07940cf800082eb05b406d8615231a3ef40b480070e9207c416b945e82e3174463e416da632118c92d80e302da107c69983e7087a156428284490d5905b623190870b16187a0b4c16d0b3207fc0b480f882db07fc00041698b2e05a4296867482d3165c071933102d224b417741698b2e138c000414b8a7a158207cc0f9035504e6003836881c751f40714135aa96296206ac14b130500ae0b280d5005503e60b2802a81ab05945c680f917b2001c5b180d517ce19645bc834f026a166417e933f29ae030417084470ba2135c65191eb0d0d04d60038b6301aa2f9c5bc834f02ca2e3432c8be3026a030426b8455200d04d607c858f17b103e607c8be3197e04d207cc0d517ce2b6c33b80f9173a173432582e1171a028c4ec40f9800e2d8c06a8be715b62de430181350b9a192c33b82e102721adc2e880f882732de40038adb01aa2f9c5b18659069e2f8c34387cf0e26558414882930f4e1f4c351877b0b9a04d444b82f30c160ba41528b8d0272154c2258391173a0e6c13a81a7178d04d60038b6301aa2f9c5bc834f060a2b6c2e680a128da14cc10385d10ba6253c5f140d5826a227406a80eb840207e4602850701b903560038b6301aa51b40b280eb15b6198c4298bbb2a22051475c817d02ee360472d8dbf05061a8413c413597a205a45ec8adb0b9a4bdc075859316f22f8c09a8b8c81ab03ac331823501a905a62c780ea826b1ba417040eb82ca03aa07cc70d178d03ae0758057066603040038bbb028a0b840f695111d8903ae02b8333000e03040008bbb1232051426084eb1de9030602b8001201e26041998bd080af000402b80b9800e2d6a02bd00f00ad020e003898514e5015e02b830b00f3001c029935680d330242298c3080af403c03c80690002001c015805729ae0bf430f944d0872030423688a72089015e034807902ea0004003846b0192135c07580b9026a03e40b48ea502e2015c88b817d018a020c6ec416982f205dc6ec825b1e4504d6000915d026a05a488684eb07ad05a607c8f791ca210147c440f9800213aa05cc00108d601a405c80f91ad104d698784eb078d03e6026808301f2064409a816d1d8205a4741416d82da05dc72f41919de205b479140b9800211ac0348175017204940c881351b1605c20c8c0c9000211ac034915d103e4c3cabd840082eb001c5a94171800e3c8c752905903223bc40b8817481d7113c6ef407980020b54000807900d2032426b800705c2326c09b82ad09da3a9a03cc0690002001c16c82e1193604dc07582ad09ce3a9a034c0071326001c0008995201e267425f865300d213ac03c40ef88aa093a034c00700d20cb44c980ef133d)) (q (ReplayFast.packedGroup 6 0x3e400389190b2201cc197800725b60ed45b040a782ca0cbc02b80f91f7e001c11381370946047c26e82031fbe06eca37825701560ce405386151bb5047e0b2800729e64284251822728de127408f814514b9047e003832f023e04d20a2c165000e53cc85084dd048a128c52c814500e6276c52d81ed121a15e45328fd3179904c632c816882530a145bc41238302368c1e983c8822f1b3c0c8410f95be0282080c1db059903f6a1486971a0903c624190e481cf45a40c695d7208a0dca05ec4bd07c502e61fc95b6816b07fc4778ca723e6011c6d840ab81ce0f0a052c64b14d100c601884c315fe323405281ff096602ac05a81e503ce0f840cf827d0416080430d40b595fe32340528bdd086e07fc25980b7016a0dcc4a0836101fa274a05ac0a5191a2bfc0558bdd086e001c08040ab95fe323405284b3015602d4a6d8df702b102d65ee81ff016e4a041b089372b92184c6b140ab814a2bfc6468bdd03fe12cc4e99039095604c47dc403195fe32340528bdd086e07fc25980ab002a02d405b926701fa250406e837305f20bd40189039286502d60558053191a2bfc25980a503ce07945ee81ff13a60f8485d8df704fa09dc100821f182902ae0528aff191a2f740ff84b3015602dc0ab815906be02d41059039094902de5ee90e504c64c2415540ab991a2bfc62180a517ba07fc94083610a1224dc2e895c9122e0b8c309913d02462472032c06504e22e84032c4c301723232008c06501ee0e9409891e5002102964e382f1096601e410080010ab202f204fc2b9009d01868cd8007253d01762f780dd0d2a0b4c30e403d807a09841328d82807b35fc1368ed0807719f408b400f8cae1a0c33b851b0c0602941ff85c708a604a40a485d70bb200ec21f901f0f7a1f0c2b3901d098212f41a987110db21d0c0f7919907fe11c412a800f0a2e10f4220805d0372103c1c7803d06ee1eec0788dd080bb0174030917f1e2a10c478940619dde10c4776405d895a41aca958f12801f0ffc0f081e500c23acc02e95dd20d6070c007810f014605aa030c1b70372073c72f80ab1c1100ee05283ff0b8e114c0a485d90bae146c32b81290c061a0c287847109de027c0f681ef03d6018401d85171a9607840f2834f1a7a073c69b4061887a11046a78d4d012601841bd8298813f1a0c28d850f09de02941ff860308e218942e38453029217642eb86570252148c69f876f0ee21db4a1f80b70daa1cfc3ad8f99087a11040b2919920361a6c6a78d4d06a601841bd83e50e721cec84090710d7a0ef404f84bd20c612c20a4c6571fed04a630186830b42174c1e584711b5a354a052c1290c96171432b83cb0ba602940504129814a04a45c38455097a036446c834f000e309a052c0a50496195c2a080030cbe068432585c502920f2a0d0c0a50cbe092c001854102522e1c22a84bd048e05262e891670786124400381a0814b092c09486830a36150405283f10e1a05242e8863d0c8a120c1218ccd088e091a052c0a504821dbc3e7869b049e192c2e281790492325a127c0071855090605286770ec20904a5b8d088253092c0528603049e0d3c00380c908aa12f406c82470a3e17443b78761296e4b4c0948c1a849f180c12788d908aa0322127c60304a1092e125824e84a312f4064424f8c06032433b8455097a236428f834f0ede09040038c00849b12f419e424ba5a60294301851b18ea05ec25e88d9069e001c603424988aa12f428f42418c964452112c4bd0a25027e04f81ef0381081e80880c884031c0c06d41f9869e4f020fbc5550229063e2b782b082b7063c0ad4187872a061a0f8c0072879075e2e7840c8377001c4c241b58b32471a0d5d5c30649069eae1880e832300845f1417d83ca518a001c5f5000505e633d89ca82ef173c73b41758b824fca0b4c5bd1b8d055627194bf0a5e274c7dc8bdf0036494a08fc58d0abd02e602c80c880eb37141328f5880e701cc5e892850cbe01d4569800716b605545e785c925a62f2cad18b850172260420d84d881730cbc533407580e62f445698075179e02e453380a116e208949698bca817301cc9428bd080eb01cc8088bd080e701d400380b9023e01cc8ae858f1c1d047e02d80b995a619a43248a0501422dc42e186790d3a1a043d8871b017206945df800716b619543358e0f066612cc4c08ccd03ee0aaa05ccc67017101d60a88bca80e72b4c5e98669023e02842e18073074a33342bf407381b608845ca8ad3023e02842e1838f17a6194433b8649140a01d403985a50795047e1c78ad317a619dc324853b140a05a45ca80db0442047a0b4cad317a619a41d28ccd02d2001c65f8e0e82d30b0c5e74141800e383a08fc0730e5601d208bc5c90f8503be409881881cb1ae4029890281b3174c12340d78cc6062a065c0cb08ba005206ad1c301b502f606c84aa815b035c06a8983017a02b42b88988815b035c4ba867d05ba258c2e48649015a42bc16f40bd817a25ec4e68976817b0394941853912f6557c4c482df0f5e1ec43a78117017a0e3c077855a822f039406b82dd11324a740b440d781ae260c06ac0d501c9035e06b89870fce229c07240d781ca035c4c4832d01ae16344c440ef8b1e03e2075c66901f1039607780f9017703ac4c380bb01ca33cc4c040bb81764b4c4c140bb822e02ec050411781d6) (q (ReplayFast.packedGroup 6 0x3c9c5ae40d7801a404400684e300e6047c27080d70cda12cc12c8007019204fc5d58ba708aa17141cf851f1b3617443b782670ef623f40e2413f801a138408f84e300e6032409b865b01561204259813f17ae4d44685874d01423e643ab84b1062228a49d2413f8cb6120422a8f270a3e1dc43ad84b106222dcc3618a06826f2ee45da80a91741047e969800c81a7079c04740458a72001c12c80250cc6141c086869325ce034c6fe400d896602ac33d8259000e04ac08f84df03fe0234240800d06620a749d58b5500b20bb491881210aca04944e2838f0ac616cc0cc813f0089003612c811f011a137c095830b175a04dc02c800c826f2f640fe852b15b504d632d807317ce401c28f83110aa1047e12c80ab025601cc04684e502020c2c06ec481141a037408f8be681bb096418580ab01ba0092080c007053a35440a781008257001c5a883311719047e14d8b7881af096406b829d0256403c5c681fd17b22b6c2e6811f04b20a740fe823102e62a64a368f32823f137c08f8bac8257035c055900f0192096414e84b3032204ac5ec85c5026a2f4422a8bbb0902196c97a90770a3e366c1cf876f0ee2099c17282eb085e1dec3ad83910a9e154c2588537073615f209ac259053a06445ec85c509be2eb45dd81fd0fe504ae12c8123853a0c2a08fc7f30119046e173954881ff19442f281f081af12cc055867b04b2001c807808d0902035c07f93ab16a2046c26f81ff00b22d540c892310aca04940908045071e271409f95af0409046e046800709ca05040d38d510203113c4e240ff861a035e0558259201e023424080d701fe009428740ff81560cc406ec34d16f21afc0948a0c81af403c19884df00b22eb4006c3310156283409480d100190306821955704e6157a05cc0070282308a055c0ab066202e40488bc6817302ac19780ad01560cc45e38b831f7e13842718ba300e63c9c8088bc48157001c5ac40a988aa13241ec4091a5a62f0203ec50b0a1a1122038d03b231a02e2032c0652335009604880a916f201f44698191004a2f44376807103d20dc45378bc718aa2b6c506812901a20b9c0068d3b175a13e40f98bef117d01c603e88d3004a0dcc61e8dcf0a21009604888d3015203e403e800703fe0dcc0468015187a373c5e3848103622de407c800716c62b6c50681290cb60c1485c86bf0ed20c3c188871b2812319c1a484b301420a3c8598025110601c42db8871046208ea054c8d3012201f4053c0070c920bb404680a906622d644fc8ac5014e2d3a054c64914ca276c5228a5b014f12042e484f8814b001c7064093897a2e32048c01d000e0cb480a80910c2217c400a8373020207ec056409180ae4fdc03e94a90a22023e61e83e0811b08fc1148a6280fb001c00a805700fa07d40fd8087980a142c06e407d803a02b403e8503000e021c048808d065a023a048c007202a023e27289d2811b021c003837300fa140c2b7835522b218442b680c501ea0324933808909ca19b404681990ad6058a046c007248a452c16b86cb011a57640fb88c0811b001c670842302461abc09a4089800e1904245946303321e3c3b995d90246338409a408786e601f428180fb010e1394774832c810f0dcc07d80850092006c003819b0a1a058a03ec00709060dcc03e84a502ba274a03ecc050d4a142c927850d089203242818ddb000e0374b0380f5010e475c0cc913b23e6058c03e802d0036046c627829d1419021e24184a32b023f4c40f80d711b500ee01d8743236100d62a0803480832e7450680a315b500ae0208007005619a4324808f0122064442f88630cfa0c1441e85c9233900ae003804101260234048805300560bf404388b50b3206d4a6b936905b639047b4841301fd021e0208053010e1954442886900b201cc26a866a8057010401583311049021e3d780070e26023c048885f0da2218a041c64b255901b63a1871880af007405640418082226c7df84dd09c6015c00e87f080af3efc2718057003a1f6a02bc0570dae1d44056886110f1015e047808d038604ac0564041808201cc44d80571f7e12cc049887910d2404412f889280af015c00e87f480af21f47df84e100ae1d8c3a8887910d221cc240935125a6221202bc08f0126464c7c888f68083010444d886300ae01cc4508879001e202a02bd011128a232c02b80071179015e0478091060a0d3c1a5871b0fae1a2448d404180e6226c41e880b1f7e12cc32e809300ae106c43c867110e621a4431864d008219f443681851126071c2cb80a10286221202bc80b011e023404880ad03da0704369871110c60d24182802b800e217a00ec01d00ae0ccc942802a803b00744ed8a4500da015c1999011005501b600e8a5d14da01b42e48057066600ac00e92d3014a1ba452d406d80ae0ccc015801d00e601b45318fbf09ba2974530901125a629b453485c50732020c3a9877f24f618c413489da8107015c036801d066600ac0398fbf09ba2984531886113b501b602b8333005605942ca80c080af059402b801d000e29640b292850b1e01e4015401d800e059412c832f00da4444910808703060224850801d0036031c0628257035a07744fc406d84b20cbc0b2800713f2029c0418e5928e606ec03687f902be058400d80c50151020e1978083014e059407c8fbf0a523f7c0b2832f00ae) (ReplayFast.packedGroup 6 0xf6022832f015a00bc00d8007001a140c2a08296805f00f412c802f008a0cbc056803700de001c006804700932a9444440479f7e19b4285810d111100f6039803700de028401e819117562ee423c80c91a1616345eb403d80de0324039806f021e4a7412c8037007a163404692b3044900f6037810f253a01cc04e8225026d00be039804500360d34037802f25320284087803d019201245f292d3008d012608780a100e601245dc81d90261012634480bd0f9e09bc3c6403d80360d340378045066206445f38adb0ba60b9c15f402f807e00bc00d806f000e0fc4822909108e61c7a017c07300360d34037802f1f7e12cc01e804917ca23645dc404980e600bc01e806f0192077c0248baf177a2b745cf82e7015655ca024c06f1f7e0324259807300360d3401b88d90b1a04da017c07300de01141988191005e02d201fc045065e0034056403d80de03249d88d5a805b02a4039401b800e00f412c8025008a0cc407e808d003600b4024402f88a62e72016c03d008a0cc412c802517ce19dc037832f015a00fc00381ff141a0dcc1718adb01a2023c5bc81ad060a0d3c3d58837025206e403b8bad256611e477f8efd25161e8c3e78a090141006e01e8045066209640128be70cee22740378191011a001c07e832f015a00b400d802f00d607fc61b8373175a4acc56d80d128f62de423c82b30f1a0c141a787a30ba61f3c16480a080d700f4024c045066209640128be700de0644046804900e500f601f8259004a01bc022832f1f7e00f403580ad001a0dcc00d848b09c6023c94d813d220a0662035c0371f7e19b4022803f04b20094037832f000e02b400681b309c6032401e8373011e373c6ed81ad253604343208089032a039c7de86a1017e030c2b0911a807b3efc022832f015a138c039806f036612cc01f8259004a07d4906806b17ca2eac5dc808b0622145c6e7803c80d7011419780ad03ea0964012806f1f7e138c03981b3019200fc22a92d3026e011c05e830f06225214769404797b602a45d7403f808a0cbc056803f04b201bc003808f02c500fe00d8119022200fc022832f015a011c0a9811d04b201ac8528371067101ae022832f015a0964012806b25360032035c373008a0cbc0568259004a0cc47cb8be716f228341a790bd1c49011e022832f015a096401280370662011c035807303fe28341b990bd03b901ae022806f06620964023808d03222f9c024cb79001e2832023c66d1f7d00fe12c918c806f01bc022803f04c209741878047006e01d47de8f6c806f01bc01f825d008a0c3c0238259231a00dc01f8261008a0c4c0678ede806f01bc01f80450626099412c800705a630f46e78d6306de0c0cb0380df01ea36346b2914b007e09946ce8045065e35e401b81bd009236440e4810a809300fc1328045062645fc6c6404784b23d540ea8f3905a640da01fc06f007e01ac6e182591e5e0114023821f000e30f48c68162808f00fc035836b1b8500fe6dd8045065e096400380ad008e38dc0248fbf02b6065c0ca8ed51e323a440e5810901c206f401f812c8093011419780ad1b76001c06b8049018e03140fd80fb2061012612c8dbb008e38dc0228331228a021405d80491e323a440de8a0c81af01bc0c880450662227419780ad001a03246dd8259004a140c1b1807308aa1b147b040b584b202340228331175a333423c813480df404412c80b50462001c0378025002a0d94022832f015a0cc40fe85e9001a021c081830128da08e402083b91c5d01be022833120222e3405a8bd9065e02b40068adb00de1784aad870d07b62e741cb94230f021d0c0eb8a0c80df01141988adb04b202d40fe8be717b2028447e87790e2201bc5bc40bb83aa3d540228259000e0dbca80821e816b011419780ad0b1640440228331016a17945f340b5808a0cc456d800d00b228345c68073016a2eb40d38b9d00822de422785cf14421cf40bb840b071e08f205ccbcd23ad02d602c80730cee01141988adb04b20e145ce804b014222dc5bc40818cee201c9948340808b062404080b50d06007402284030175011605a86770102096400380f916c6011414e807700b22d541628ac5099e172440e8eff0f5d02d60038b650102096428180b5008a03aa05ac01d000e2d8ca5480ac810302d4040800720222d8205ac259000e03e418580b50ca2011405c8e0d0cd61ebc003825906160a7433b8649158a355c18b80a1138a0adc11f85d1270502d612c830b0c9203e40408007008a0a741628e0d03e203fc3358b4f0f5e1ec433e869d0c92001c56285cf1aae27140e380a0810309640038081017211541858649169e19f408d8ac4815752cc3cc4081a5a60964003801d053a2d8c0408093836602b2040c073000e2d540548b5c801b02ac12c800d1f7e011419880dd0119011612c800d1f7e023406b809300b209640068081000e3efc05580ed142a02d406981ff13a601240428045284d034e0ff800717ba034c1df40ed819219ec12c80070c920bb407687b1085a2b12049c00d1f7e02ac12c80070172024c09584af1aa204041e2856516a9024e0068fbf061502067df800701023e3c0498bd081033efc00381ff00b2032426184b70102303a06bc259001a3efc091408197ba06744e9808117bd003600684e109c6047c06b8073000e40440648b5516c2)))) (q (q (ReplayFast.packedGroup 6 0x81c0138b8700322e340648007001a001452e94d716a22e3c56480a10ba206bc5b3401980320742013cb8d000e017a00cc0071592006403780c880332e34064801916a200941988a5c804b14ec2ae822b23a20d1c0da4019807a14ec32480d5044201bc2ad948f071e2e3c4fe808116f9005e11680368017133c01740098c8a4694ade8cee800b006400280170012001c014800b0a7a009c2ab8025009e03da013c027004900a600b8005003200a40058663004a035407b81ab0456045424f943a805300140358009000a005c00c8029004e019201fc669014d009e06a8d67004e0e9404f40298032001400b8663231a00a407b8055026600fc008c49f002100a681d8019000a005c331800901d208bc1d480508033016c00240178cc6001400480db000e005c29d8b030f661b8c10982a318f1005e0028007002e01640144017800e001400c8017008e00a600493ad00622c4c6f740198012001406d8c5f0cc614ec5818c79000e1b8a00bc0090c924eb400b8b13000e03243c6876f00322e9426a87410a2632c200cc4cf0936466c32a8b52802f0854002806b0012001406d8c5f207631e49d68b13000e19240a089c505da0294420400b800a00544534005800e002402980050be6341c2f492970ba2002c0508b730c920a54310862b00e1002e0298ad4800b014c0058507000a002428480150b5e2f0c01888ff19421162005c009000e014c47f8005001616bc00b82150539005e94b8018800b01e400285930539001600380530016002447f8005002e006625c8649233619545eb85131839005e2c19296800b19a42cf80070cc6002428381ff002a1c3c08685fb003200a40028df304fe005cae491011e0a0662014c663003e2f7420c950906b5007e602816c80331b8c1fe4009803217a400485032502014c21280092502014c2818bcb00124a040298ca10cd61edc3ba8019003e493c03e854a803f00642f480090032140c286850b2502014c650801516162f2c33587b70eea147c22388328033002414e82110032049400485030cd200a4003801f0ffa039200fc0070a1614344de807f03f60dcc0428198803301dc0028281001201dc002850b0032012400b9513003e4cd428689bd1abe3c14014807f03f604141b98199126e4402014c50d010d006603b8005001200a400c823680ef0024281866900ee025c04c924f292a0b1c94e84771cfa22e203bc151009202240188009000e328403b866a8113142c28689bd07e202240fd885d0bf21c9a044c37306c61a4c10e40858d2205f40b1869f002e2c743234077801229443d78649252e1e32038c0312335012603c80098012140c33484e5009217940048065800e009694e8024809300f40328669000e163c6c3804880cb140c00487fb0012019429d919f16060fc48cf853b10262c0a032c009000e00546aa88a7004b00943348116804b4eac03240098a0619a4012800909d60802004d361004a493c241850300e2476c8f295710746155c00482272b022864117850d07e61a3434889bd10760dcc1018fec80e301dc012d24f09060edc012855923ae47940c9812f2b0201c41b08691059501c62ac91d7008e120c281850b06e61c84823827f2422519cac98070804b140c02381a708d6120c01282ab010a475c0ca9581261e207c0644025876e45744798025076e493c11580850c7e476a012d36109064e0484b883b0d1e0092042c3b7008e143402d84a3074a1f742ac84b316260dfc57b91a50c9e289203bc6690a0613aa037c59900dd01d626589a280df003452e406b9cde229a023c059114e493c065404586d6234a01fc055270100f6ad988a6806f311c06d403590aa094c0e68f90805f13545d2402b80561a62016c02b2099006e72c8199015900360228331005e006c5f3806f032200340398a0d16f2003c114401b803601141978092801b006c022832f015a096400380770019006e022832f015a003403780c904b2001c00d94ff005a06445d58fbf25a6138c5dc8bd700e6061c23c8d0b173600d4050402d80de0324022832f015a00bc198803717ce2ebc7df92d309c600b45ed403780de0324022832f015a003412c8007003653fc1988677006e07fc0aa8bad256602340908b9d006a02842e982b315b500de03780c904b2001c00d94ff00e6115401e80371f7e403c25981370ade15a406c85b5014100de0228331006d00f603780c900e6115401792d3016900be01f802f00de032428180730036096400380250cc6555c10b854517520114198832d0182064401bcbad01522f62017c259000e006c012955700de032428180730cc6085c2a28ba927d208d412c80250036001caab8663042e15145d4850300e601bc050929d021e00bc969809d026e144c5d5814317ad00be087929d03224acc289401b80de0114198832f04b2001c01b801b069a02b401781b3032200f45bc8305007e120c03b80730192167c22a86630a72016c56d952703160284a3691c31dfa11ac6a4403d808a0cbc056800d00de011419780ad005e06cc19880d100de011419780ad005e06cc12c833116f22f9c00d8007208a28843cb909100ee01cc33b81910f7a032423984551a8e0984306402f805e00f40508045065e02b40ff801b069a01bc1988259000e0034281815517ce03f40c891e70ba61f4c56d86a3037d) (ReplayFast.packedGroup 6 0x2fc959800700fe0d3c32c901e8183019403e40bf8b9a17240648059032102ee02b84030015019609280bb00ae2f748d5806501e102ee2848125000e015c26f842911dd02e600c8246816706cc02b40958062129a026c08b00b2013c064404580a602040308047001e00d402283a5020e023440c83db00be06940bc8f91215a189c3b482cf0e361d62022c08100c2011c00792f7009a02540bc808c806b00d4022409780c2003c32c8687012a239404040958ba200d402f918680f3141c19186e31149006625e801880df13bc28c403d89fe00f202fc3f100790176282803c80b7003404b404d801e19dc3c687cf0099012e22a8018801f02fc02985cd0192162c02985cf01161734064800f0432002403080470096016a007c00f0141016e01e805d0101003e2e18052800301cc000805b00c206440238081001e023202dc019017e064444c803d00b6115497b82bd0119000605f80810cfa028403785d1006a198c940869500fe0d3418294790e221ef433180bf03224bdc959853919b6017c000406f8182028405f8191010219f4039801908aa491c30486230b521e62022c0a1010201840d7804480bf062c8e1405d85360112026c1f9008b001c03f401b808234ba005c00d007d002600485e9008a1872004c66311a6270480885e9008a31f4ad5816f180a0d84026800b0df21b1402b80b30012274c06684e5179a02e400d950b24a50126024829500bd0136469836b0bd218642c8858b019205bc30e845f11a6119c3c58f35014214cc33c8593009a2fcc03c848f00dd01361b188d28017140c026800b08c6496c33185070a12025402e80f301ea24c4854400b8026002c045404da472168c33185030351002e28183ff0cc6141c00585e303c60534a9385468017002c00980590192140c01e80a10a660f7405d84f10ec61df44548018801717a428183ff00162024050400b8cc61a541ff85a10a064f6c283803d07ba004c02c80c900320e5c00586df0b261b747bb400b819200641cb83dd07fe08c40138f3d23e244ac3c0800b1e821d0c1d88175009a0f346d34021849a0062000c001004103260008bd88053000401440c5800228ba020c0010081030e00080fc81830004a3640bf8002034205ec00102f502ee0008cd8816b000442840ab80021d1a054c0010e39029e00086b8814b0004a0f40a380022d1204fc0011139026e00088968133000442c409780020cfa049c00119a902460008d00811f0004629408d80022eea045c001173902260008cb4810f000465d4085800228ea041c00113ed02060008b7880ff00045b1407d80022eb203cc001107101de0008b4880e3000459c406f8002216a035c001199501a60008c6880c70004632406180022f9a02fc00114f901560008b2c80a7000456d404980022952023c001141900fe0008a6e8073000451a403580022f9c02a819080670e840a54031890600f2000c007000100961ca8018804328345bc8adb28b24a74050803d153204a463392910e360f740418681173a2f649598d39022603da00bc4b70031004e0248fc2801712142a18dfc800b140c01e400180a60064009800100b20014259800b0356005a002c01300a600042cc8057000a069c00bc047002b01642cc8c8a800b004c0298001000a0094050400580b216648e881b50ba2111c0028073253e0bf433c866b0f6e1dd429281e906e60d348cd879f0b862b72000c001002e005400280a1004219a40c88ac515ba358456340218b86018200bc0010061005600292988003014c00995b30a76005401080db0002163c29d80ee800308ac00b80630b1e0002010c01300a6336c00280210e4a2d94334865503222dec56e867d278900860298aff0042194433587ad1f321ebc3b08033007a00d41618ace8067194433587ad1f32473a00ac0190042005432a902f00e50056010801300a6006400a84b309aa002c0d58bff08d6059c22887df05ed005600a8053000a008429d8013003200cc6088af10b920c541c78cd0806720743db857f0b922b8c574860715c90056029801319b6014c2358a2b0afe28ac0028af1184a302403487df142e028c69880608027005401c800503e2194402b800d0032004c33587b50f5a1a8c7cc80a1006629b42de93cd23ce0de422a834d05c657240a04033807219a400281f10ca219ac3d68f9900a614e498c858b26ce40ec8c680b10066083404687010aed004e00980398cd20064261808c802719a400281f10ca2015c02980190cd61ebc3b08013007e023401c83a5057600f408081410276137c06940398cd20234029803902760bb201cc9c500a6015c1db800503e2194400c80390ba220ec8dd805f041e0f6ca41855901363e4401e403f801a2982009c669000a07c4328866b0f6e006400981410c0e0232009c669000a07c4328866b0f5e1d3c029801900b202349cf89c5007e004c1c78f1a80cb079426f88ee80a7014c5ae86550032019433587ad000a2f6c5108b7280cb130c5da405f831e2bba02ac5d30141013e1cb8018807b001c01e804f178d01460b88018809f00645ac800517922ec45b784c3080d00962cc8024807b3efc01e804989c6015a01ec01900ae06cc01e8ba3176240445e284551b82024201ec00d250a2ac201bc15117c500be1cc8018805331a463285d318c5009e14e81fc8033)) (q (ReplayFast.packedGroup 5 0x5400380c3001601cc03f80c10032574a00ac0030016018c5b8808f00d2012c00c80b920ee174449380288007002c0078015000601d200ac00f0062001c00580b508d602f4057801b0029000e00180228017001c005859323a2471c22385d1011a018405c80728017014c007800b07be03242e692f700420284aad83db00be051c0624021801e002c1ef802727e2032200ac02b0119002e005859305fa005497b80c9007e32f4010804f017d008603580890042021a00ac007002a162c98c800700824d9c29c80b117ee46341be85770c7a17ac9c782090079010665f813a807f02a407180a2807701dc923403580ae137c00482fd2b92079c05b402b80c201fc2b38080804700c402f817e801f008c301800f000a020405280670191003e04080530046180c01a80610cee4acc007800700fe19641a787bd29c21c446ae82ce8047008c0c8802b197e038c118402b83220284040800900c2014c9598007116201fa011c00d00fa008c666802a804700fc0c8801d015a0bf4ae481ff013e00ec011852f08d2161c4a7402383220024293805d00460fa201dc0090076002429381e700de111499d403b83ce029a015c191003a4c64064802f001202ac007803b00a608cc9158043044611f423f809b00561c2402d403b801e46f201cd2a3005e1532012c05f0a82461c2dc85d1051e049a002c03b000a146c040867d0072022c03e8479004900e6040803b256619f400480930112024402a92370e86014401c403b8076023201ed513007900ee04080050a3619f406580090322022c02380790062021491b807b00a6010436c81c30076068c1ed803c810b0024002851b017a021203cc009000a022c03c8190810b0104057809680f30064229864320ee1fac050400580f20284040800700e60014029808b00fe023418284f5008d01e60398007000a198c03c407b8f861dd4092807b024a00c404a84a909660e3c05e8801037a10fc042407b88a639cc03d80c68197002405a40c780624d8a060c0730096064205fc06100a6269402340018012000205dc49719b6463204bc46b1a5d019e029809f012e0004033801f80ae007c5ee40978cfa003c325878d0f9e0184023800700fe0d3c04b40a580ce336c005406780a6000400292b3014a019c1ed832301960282033c005001e019a012c07d001e3334012922a814f14740374033a07600ca03bc071009601da011c0c70271005e00b802280eb00d4029406581764a1405d8065014e02fc060809f008e020403a807f0a12001428386c3137a074a065c0bb013e01d403f8005008e0694046805318ce1c643b390b8817f0184040806500a6) (q (ReplayFast.packedGroup 4 0x2c001809d17ae00240009285000e4b4c002809d176a2e9c56a8bdb14d2172433b82e7002e477c032804b00e500260008fbf002601cc00484b317ae2b545b985c900960032003c0070017404400040078002192c00e80ad080601cc00385c500160004002804b1f7e12cc5b5800d8cfa4352005c5c5005e086c01c4007800200147df84b317722eac23c802f09261d4c3bf80070b2a29b44558ad8800f403c000400581660002001d2d30003003c0018005000e0004331853919b602ec24b80f70066570c4958409002254e2000c00b04b2032497b8003000a003c0048037013e007c000800300aa01c400c800900ee026400380a10cf2045c0418f010076477c0f781eb0baa0b04016400b8006198c00388530142002411880270b3e3ccc0068048800f160c001c00f0016000c00a80070016000c00d8f352ab60a3c1ed805f01160184040805300fe011c026956100da075a00dc1910016003c0018603011a018404080750cae001c03f8305069e00946f98056802b015c26f805d016d002e005808d002a1fb4333848100c202040238bfd00fd0056001800b00b20324046800f014200d40138081008e069485c87630efa23f2005c00b008a003a005c08b001e000c1ff805709be2f740ff8df3086e029c14381588007001c00180c500c2) (ReplayFast.packedGroup 0 0x7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33476 : (runProg 6 (evenMask 217) (s33476,get4 s33476 0) p33476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h64 h94 h96 h100 h107 h111 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s33476 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4048,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z804 96),(R (R (R (R Z4943 u26 26) u78 78) u90 90) u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1925,Z5458,Z1925,Z1925⟩,⟨Z2875,Z6905,Z2875,Z2875⟩⟩,⟨⟨Z188,(R (R Z4286 u26 26) u90 90),Z188,Z188⟩,⟨Z1012,(R Z5127 u100 100),Z1012,Z1012⟩,⟨(R u57 Z2095 57),(R Z5669 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7075,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4568,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1228 96),(R (R Z5250 u86 86) u100 100),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u111 Z2429 111),(R Z5814 u107 107),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3546,Z7300,Z3546,Z3546⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4792 u26 26) u90 90),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u115 Z2661 115),Z6752,(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3782,Z7818,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4124 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z4998 u78 78) u100 100),Z864,Z864⟩,⟨(R (R Z1975 u110 110) u118 118),Z5491,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2933 57),Z6933,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z263,(R (R Z4311 u26 26) u90 90),Z263,Z263⟩,⟨(R (R Z1073 u86 86) u93 93),Z5151,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2171,(R Z5695 u100 100),Z2171,Z2171⟩,⟨Z3328,Z7154,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),(R Z4620 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R Z5274 u86 86),Z1386,Z1386⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5870,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3611,Z7469,Z3611,Z3611⟩⟩,⟨⟨(R Z598 u92 92),(R Z4820 u93 93),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1744,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1744,Z1744⟩,⟨Z2719,Z6795,Z2719,Z2719⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4196 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u51 51),(R Z5054 u78 78),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z5530 u93 93) u100 100),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2961 121),(R Z6980 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4376 u93 93) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),Z5182,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2249,Z5741,Z2249,Z2249⟩,⟨Z3422,Z7197,Z3422,Z3422⟩⟩,⟨⟨Z499,Z4720,Z499,Z499⟩,⟨Z1461,(R Z5302 u86 86),Z1461,Z1461⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6375,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3675,Z7546,Z3675,Z3675⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4865,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1791 u51 51),(R (R Z5391 u26 26) u90 90),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u62 Z2780 62),Z6835,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4256 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z5078 u26 26) u90 90),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2064,(R Z5576 u93 93),Z2064,Z2064⟩,⟨(R u121 Z3048 121),Z7049,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4500 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5211 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2284,Z5777,Z2284,Z2284⟩,⟨Z3471,Z7260,Z3471,Z3471⟩⟩,⟨⟨(R Z544 u107 107),Z4766,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u96 Z1586 96),(R (R Z5324 u26 26) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6726,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3735,(R Z7625 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4914 u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1894,(R (R Z5414 u26 26) u90 90),Z1894,Z1894⟩,⟨(R u115 Z2852 115),Z6885,(R u115 Z2852 115),(R u115 Z2852 115)⟩,(R Z3982 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4058 u26 26) u78 78) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4948 u26 26) u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1945 u46 46),Z5463,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6912,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R Z192 u100 100),(R (R Z4297 u26 26) u90 90),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1020 u92 92),(R Z5131 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2126 121),(R (R Z5674 u100 100) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7083,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4583,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5255 u86 86) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2437 111),Z5826,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3582,Z7307,Z3582,Z3582⟩⟩,⟨⟨Z576,(R (R Z4797 u26 26) u90 90),Z576,Z576⟩,⟨(R u65 Z1701 65),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u115 Z2665 115),Z6759,(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3805,Z7833,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4130,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,(R (R Z5012 u78 78) u107 107),Z887,Z887⟩,⟨(R u7 Z1984 7),Z5496,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),Z6939,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4332,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1080,(R Z5159 u107 107),Z1080,Z1080⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5703 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3353,Z7173,Z3353,Z3353⟩⟩,⟨⟨Z447,Z4644,Z447,Z447⟩,⟨(R Z1390 u92 92),(R (R Z5279 u86 86) u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u111 Z2487 111),Z6031,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3644,Z7494,Z3644,Z3644⟩⟩,⟨⟨Z618,(R (R Z4840 u100 100) u107 107),Z618,Z618⟩,⟨Z1757,(R (R Z5378 u26 26) u90 90),Z1757,Z1757⟩,⟨Z2741,Z6801,Z2741,Z2741⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4216 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u115 Z947 115),(R Z5062 u86 86),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z2035,(R Z5547 u93 93),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7011,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4408 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2253,Z5750,Z2253,Z2253⟩,⟨Z3428,Z7203,Z3428,Z3428⟩⟩,⟨⟨Z514,(R Z4733 u78 78),Z514,Z514⟩,⟨(R Z1472 u30 30),(R Z5310 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2560,Z6473,Z2560,Z2560⟩,⟨Z3691,(R Z7559 u52 52),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z707 7),(R Z4870 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R (R Z5396 u26 26) u90 90),Z1822,Z1822⟩,⟨(R u62 Z2787 62),Z6857,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R Z5082 u26 26) u90 90),Z982,Z982⟩,⟨Z2076,(R Z5586 u93 93),Z2076,Z2076⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R Z4508 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,(R Z5215 u86 86),Z1198,Z1198⟩,⟨(R (R Z2292 u100 100) u107 107),Z5787,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3500,Z7267,Z3500,Z3500⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4775 u86 86) u107 107),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1605 u93 93),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u115 Z2643 115),Z6732,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3741,(R Z7676 u52 52),Z3741,Z3741⟩⟩,⟨⟨Z758,(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),Z758,Z758⟩,⟨Z1899,(R Z5423 u93 93),Z1899,Z1899⟩,⟨(R u115 Z2856 115),Z6889,(R u115 Z2856 115),(R u115 Z2856 115)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4076 u78 78) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z4954 u78 78) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,Z5472,Z1951,Z1951⟩,⟨Z2911,Z6920,Z2911,Z2911⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4302 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,Z5138,Z1025,Z1025⟩,⟨Z2145,(R (R Z5679 u100 100) u107 107),Z2145,Z2145⟩,⟨(R u111 Z3256 111),(R Z7105 u52 52),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4594 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1347 28),(R Z5262 u86 86),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z5841,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3589,(R Z7375 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z583,Z4803,Z583,Z583⟩,⟨Z1715,(R (R Z5363 u26 26) u90 90),Z1715,Z1715⟩,⟨(R u115 Z2697 115),(R Z6777 u52 52),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4168,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z5025 u78 78) u107 107),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u7 Z1996 7),Z5507,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),Z6955,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4344,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1098 u30 30),Z5165,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2212 u47 47),Z5714,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3375,Z7179,Z3375,Z3375⟩⟩,⟨⟨Z481,Z4662,Z481,Z481⟩,⟨(R u28 Z1403 28),(R Z5285 u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2507,Z6083,Z2507,Z2507⟩,⟨Z3651,Z7508,Z3651,Z3651⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4847 u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1761 u100 100),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2764,Z6809,Z2764,Z2764⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4232 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u115 Z956 115),(R Z5069 u86 86),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨Z2042,(R (R Z5556 u93 93) u107 107),Z2042,Z2042⟩,⟨(R u57 Z3019 57),Z7027,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4474 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5200 u26 26) u86 86) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2257,(R Z5757 u107 107),Z2257,Z2257⟩,⟨Z3447,Z7216,Z3447,Z3447⟩⟩,⟨⟨Z519,(R (R Z4742 u78 78) u107 107),Z519,Z519⟩,⟨Z1568,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1568,Z1568⟩,⟨Z2585,(R Z6683 u52 52),Z2585,Z2585⟩,⟨Z3710,Z7581,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z719 7),Z4877,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,(R (R Z5401 u26 26) u90 90),Z1829,Z1829⟩,⟨Z2825,Z6864,Z2825,Z2825⟩,Z3883⟩⟩,⟨⟨⟨Z163,(R (R Z4274 u26 26) u90 90),Z163,Z163⟩,⟨Z997,(R (R Z5087 u26 26) u90 90),Z997,Z997⟩,⟨Z2080,(R Z5657 u100 100),Z2080,Z2080⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7063,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4540,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,(R Z5221 u86 86),Z1205,Z1205⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5796 u107 107),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3506,Z7283,Z3506,Z3506⟩⟩,⟨⟨(R u28 Z554 28),(R Z4782 u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z5333 u26 26) u90 90) u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u115 Z2647 115),Z6740,(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3760,Z7798,Z3760,Z3760⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4928 u78 78) u86 86) u107 107),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1905,(R (R Z5445 u100 100) u107 107),Z1905,Z1905⟩,⟨Z2860,Z6894,Z2860,Z2860⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4100 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z4975 u78 78) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5479 u107 107),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6926,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4306 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5144,Z1046,Z1046⟩,⟨(R Z2161 u46 46),(R Z5687 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,Z7145,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R Z4610 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R Z5267 u86 86),Z1379,Z1379⟩,⟨(R u111 (R Z2453 u107 107) 111),Z5858,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3595,(R Z7421 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R Z593 u92 92),Z4809,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1726,(R (R Z5369 u26 26) u90 90),Z1726,Z1726⟩,⟨Z2705,Z6788,Z2705,Z2705⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4184,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5038 u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u71 Z2013 71),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2948 57),Z6973,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4356,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,Z5175,Z1129,Z1129⟩,⟨Z2245,Z5732,Z2245,Z2245⟩,⟨Z3386,Z7190,Z3386,Z3386⟩⟩,⟨⟨(R Z490 u90 90),Z4684,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u28 (R Z1416 u26 26) 28) u32 32),(R Z5296 u86 86),(R (R u28 (R Z1416 u26 26) 28) u32 32),(R (R u28 (R Z1416 u26 26) 28) u32 32)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z6245,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,⟨Z3665,(R Z7537 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z654,Z4857,Z654,Z654⟩,⟨Z1765,(R (R (R Z5387 u26 26) u90 90) u107 107),Z1765,Z1765⟩,⟨(R (R Z2770 u118 118) u125 125),Z6814,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4245 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z970,(R (R Z5073 u26 26) u90 90),Z970,Z970⟩,⟨Z2053,(R Z5565 u93 93),Z2053,Z2053⟩,⟨(R u57 Z3031 57),Z7038,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4484 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5205 u26 26) u86 86) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z5766,Z2261,Z2261⟩,⟨Z3456,Z7229,Z3456,Z3456⟩⟩,⟨⟨Z531,(R (R Z4752 u26 26) u90 90),Z531,Z531⟩,⟨(R Z1578 u32 32),(R (R Z5319 u26 26) u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2602,Z6715,Z2602,Z2602⟩,⟨Z3718,(R Z7603 u52 52),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z739 71),Z4903,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1844 u52 52),(R (R Z5406 u26 26) u90 90),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2834,Z6874,Z2834,Z2834⟩,Z3914⟩⟩,⟨⟨⟨Z178,(R (R (R Z4279 u26 26) u90 90) u107 107),Z178,Z178⟩,⟨Z1003,(R Z5109 u93 93),Z1003,Z1003⟩,⟨(R u57 Z2086 57),(R Z5664 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7069,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4556 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1217 96),(R (R Z5232 u86 86) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u111 Z2334 111),(R Z5805 u107 107),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3522,Z7294,Z3522,Z3522⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4788 u26 26) u90 90),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1666 1),(R (R (R Z5338 u26 26) u90 90) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u115 Z2657 115),(R Z6746 u52 52),(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3775,Z7808,Z3775,Z3775⟩⟩,⟨⟨(R u96 Z794 96),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1920,(R Z5450 u100 100),Z1920,Z1920⟩,⟨Z2865,(R Z6899 u52 52),Z2865,Z2865⟩,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4053 u78 78) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u78 78),(R (R (R Z4944 u26 26) u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1928,Z5460,Z1928,Z1928⟩,⟨Z2878,Z6906,Z2878,Z2878⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4288 u26 26) u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1015,(R Z5128 u100 100),Z1015,Z1015⟩,⟨(R u121 Z2115 121),(R Z5670 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,Z7077,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z370 71),Z4576,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1231 u86 86),(R (R Z5251 u86 86) u100 100),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u111 Z2430 111),(R Z5815 u107 107),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3547,Z7302,Z3547,Z3547⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4793 u26 26) u90 90),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1695 65),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u115 Z2662 115),Z6753,(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3783,Z7823,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4126 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,(R (R Z5000 u78 78) u100 100),Z871,Z871⟩,⟨(R (R Z1976 u110 110) u118 118),Z5492,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2935 57),Z6934,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z267,(R (R Z4312 u26 26) u90 90),Z267,Z267⟩,⟨(R (R Z1074 u86 86) u93 93),Z5155,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2177,(R Z5696 u100 100),Z2177,Z2177⟩,⟨Z3335,Z7158,Z3335,Z3335⟩⟩,⟨⟨Z436,Z4624,Z436,Z436⟩,⟨Z1387,(R Z5275 u86 86),Z1387,Z1387⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5871,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3613,Z7479,Z3613,Z3613⟩⟩,⟨⟨Z599,(R Z4822 u93 93),Z599,Z599⟩,⟨Z1746,(R (R Z5374 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2723,Z6798,Z2723,Z2723⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4200 u86 86) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u51 51),(R Z5055 u78 78),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u71 Z2022 71),(R Z5538 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z6988,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4392 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z5192,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2250,Z5742,Z2250,Z2250⟩,⟨Z3424,Z7198,Z3424,Z3424⟩⟩,⟨⟨Z500,Z4724,Z500,Z500⟩,⟨Z1464,(R Z5307 u86 86),Z1464,Z1464⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6383,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3677,Z7547,Z3677,Z3677⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4866,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5393 u26 26) u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 Z2781 62),(R Z6837 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4259 u26 26) u90 90) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,(R (R (R Z5079 u26 26) u90 90) u107 107),Z976,Z976⟩,⟨Z2070,(R Z5582 u93 93),Z2070,Z2070⟩,⟨(R u121 (R u115 Z3055 115) 121),(R Z7051 u52 52),(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4501 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5212 u86 86),Z1182,Z1182⟩,⟨Z2287,Z5778,Z2287,Z2287⟩,⟨Z3472,(R Z7263 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4768 u26 26) u86 86) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1588 96),(R (R Z5325 u26 26) u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6727,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3737,Z7639,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z748 71),(R Z4915 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1895,(R (R Z5415 u26 26) u90 90),Z1895,Z1895⟩,⟨Z2853,Z6886,Z2853,Z2853⟩,(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4059 u26 26) u78 78) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4949 u26 26) u78 78) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1948 u46 46),(R Z5464 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6915 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z194,(R (R Z4298 u26 26) u90 90),Z194,Z194⟩,⟨(R Z1021 u92 92),(R Z5132 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2128 121),(R (R Z5676 u100 100) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7084,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4584,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5256 u86 86) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u111 Z2441 111),Z5836,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3583,(R Z7318 u52 52),Z3583,Z3583⟩⟩,⟨⟨Z577,(R (R Z4798 u26 26) u90 90),Z577,Z577⟩,⟨(R u65 Z1703 65),(R (R (R Z5360 u26 26) u90 90) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u115 Z2693 115),Z6760,(R u115 Z2693 115),(R u115 Z2693 115)⟩,⟨Z3806,(R Z7844 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z894,(R Z5013 u78 78),Z894,Z894⟩,⟨(R u7 Z1987 7),Z5497,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z6941,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4336 u107 107),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1082,(R Z5161 u107 107),Z1082,Z1082⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5705 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3355,Z7174,Z3355,Z3355⟩⟩,⟨⟨Z453,Z4648,Z453,Z453⟩,⟨(R Z1391 u92 92),(R (R Z5282 u86 86) u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u111 Z2489 111),Z6033,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3645,Z7496,Z3645,Z3645⟩⟩,⟨⟨Z625,(R Z4842 u100 100),Z625,Z625⟩,⟨Z1758,(R (R Z5379 u26 26) u90 90),Z1758,Z1758⟩,⟨Z2744,Z6802,Z2744,Z2744⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4220 u86 86) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z948,(R (R Z5064 u86 86) u107 107),Z948,Z948⟩,⟨Z2036,(R Z5549 u93 93),Z2036,Z2036⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7012,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4411 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5197 u26 26) u86 86) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z5752,Z2254,Z2254⟩,⟨Z3430,Z7204,Z3430,Z3430⟩⟩,⟨⟨Z515,(R (R Z4734 u78 78) u86 86),Z515,Z515⟩,⟨Z1473,(R Z5311 u86 86),Z1473,Z1473⟩,⟨Z2566,Z6581,Z2566,Z2566⟩,⟨Z3696,(R Z7562 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z710 7),(R Z4873 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,(R (R Z5397 u26 26) u90 90),Z1823,Z1823⟩,⟨(R u62 Z2789 62),Z6858,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3880⟩⟩,⟨⟨⟨Z141,(R (R (R Z4268 u26 26) u90 90) u100 100),Z141,Z141⟩,⟨(R u28 Z984 28),(R (R Z5084 u26 26) u90 90),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2077 u100 100),(R Z5653 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7059,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4516,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1201,(R Z5216 u86 86),Z1201,Z1201⟩,⟨(R (R Z2293 u100 100) u107 107),Z5788,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3501,(R Z7270 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z551,(R Z4777 u86 86),Z551,Z551⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R (R Z5330 u26 26) u90 90) u93 93),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u115 Z2644 115),Z6733,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3756,(R Z7683 u52 52),Z3756,Z3756⟩⟩,⟨⟨Z762,(R (R Z4922 u78 78) u86 86),Z762,Z762⟩,⟨Z1900,(R Z5427 u93 93),Z1900,Z1900⟩,⟨(R u115 Z2857 115),Z6890,(R u115 Z2857 115),(R u115 Z2857 115)⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4084 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4959 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,(R Z5474 u107 107),Z1954,Z1954⟩,⟨Z2914,Z6923,Z2914,Z2914⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4303 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,(R Z5139 u107 107),Z1028,Z1028⟩,⟨(R Z2157 u46 46),(R Z5681 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u111 Z3257 111),Z7106,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4596 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),(R Z5264 u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z5842,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3591,Z7378,Z3591,Z3591⟩⟩,⟨⟨Z585,(R Z4804 u107 107),Z585,Z585⟩,⟨Z1720,(R (R (R Z5364 u26 26) u90 90) u107 107),Z1720,Z1720⟩,⟨(R u115 Z2699 115),Z6779,(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4176,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u86 86),(R (R Z5026 u78 78) u107 107),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u71 Z2007 71),Z5508,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2943 57),(R Z6957 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4346,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1100 u30 30),Z5166,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2242,Z5715,Z2242,Z2242⟩,⟨Z3382,Z7183,Z3382,Z3382⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4668,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 Z1404 28),(R Z5289 u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u57 Z2512 57),Z6087,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,(R Z7510 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4848 u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1762 u100 100),(R (R (R Z5383 u26 26) u90 90) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6810,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4240 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u115 Z958 115),(R Z5070 u86 86),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z2044,(R (R Z5557 u93 93) u107 107),Z2044,Z2044⟩,⟨(R u57 Z3021 57),(R Z7029 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4476 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5201 u26 26) u86 86) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,(R Z5758 u107 107),Z2258,Z2258⟩,⟨Z3451,Z7222,Z3451,Z3451⟩⟩,⟨⟨Z520,(R Z4745 u78 78),Z520,Z520⟩,⟨Z1569,(R (R Z5316 u26 26) u90 90),Z1569,Z1569⟩,⟨(R Z2586 u52 52),Z6685,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3712,Z7584,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z722 7),Z4891,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,(R (R Z5402 u26 26) u90 90),Z1831,Z1831⟩,⟨Z2827,Z6865,Z2827,Z2827⟩,Z3884⟩⟩,⟨⟨⟨Z164,(R (R Z4275 u26 26) u90 90),Z164,Z164⟩,⟨Z999,(R Z5090 u100 100),Z999,Z999⟩,⟨(R Z2081 u100 100),(R Z5659 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7064,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4544,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u32 32),(R (R Z5228 u86 86) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5800 u107 107),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3509,(R Z7285 u52 52),Z3509,Z3509⟩⟩,⟨⟨Z555,(R (R Z4784 u26 26) u90 90),Z555,Z555⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R (R Z5334 u26 26) u90 90) u93 93),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u115 Z2649 115),Z6741,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3761,Z7799,Z3761,Z3761⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4930 u78 78) u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1911,(R Z5446 u100 100),Z1911,Z1911⟩,⟨(R u115 Z2862 115),Z6895,(R u115 Z2862 115),(R u115 Z2862 115)⟩,(R Z4016 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4108 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4991 u78 78) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1972 u110 110),Z5486,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2927 u118 118),Z6927,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,Z5146,Z1049,Z1049⟩,⟨(R Z2162 u46 46),(R Z5689 u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3322,Z7146,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R Z4611 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R (R Z5268 u86 86) u107 107),Z1381,Z1381⟩,⟨Z2454,Z5860,Z2454,Z2454⟩,⟨Z3596,Z7461,Z3596,Z3596⟩⟩,⟨⟨(R Z595 u92 92),Z4810,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1728,(R (R Z5370 u26 26) u90 90),Z1728,Z1728⟩,⟨Z2707,Z6789,Z2707,Z2707⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4190 u26 26) u86 86) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5040 u78 78),Z917,Z917⟩,⟨(R u71 Z2016 71),(R (R Z5524 u93 93) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4358,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z5176,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,Z5736,Z2246,Z2246⟩,⟨Z3388,Z7193,Z3388,Z3388⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4688,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),(R Z5299 u86 86),(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨(R u121 Z2538 121),Z6249,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3670,Z7539,Z3670,Z3670⟩⟩,⟨⟨Z657,(R Z4859 u107 107),Z657,Z657⟩,⟨Z1787,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1787,Z1787⟩,⟨(R Z2771 u125 125),(R Z6816 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4248 u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R (R Z5074 u26 26) u90 90) u93 93),Z971,Z971⟩,⟨Z2055,(R Z5566 u93 93),Z2055,Z2055⟩,⟨(R u57 Z3034 57),Z7041,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4486 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5206 u26 26) u86 86) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2262,Z5768,Z2262,Z2262⟩,⟨Z3458,Z7234,Z3458,Z3458⟩⟩,⟨⟨Z540,(R Z4756 u100 100),Z540,Z540⟩,⟨Z1579,(R (R Z5320 u26 26) u90 90),Z1579,Z1579⟩,⟨(R (R Z2607 u118 118) u122 122),Z6716,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3719,Z7605,Z3719,Z3719⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z4905 u26 26) u78 78) u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1871,(R (R Z5407 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2839,(R Z6876 u52 52),Z2839,Z2839⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨Z179,(R (R (R Z4280 u26 26) u90 90) u107 107),Z179,Z179⟩,⟨Z1006,(R Z5111 u93 93),Z1006,Z1006⟩,⟨(R u57 Z2089 57),(R Z5665 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7070,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4560,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1225 96),(R (R Z5247 u86 86) u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u111 Z2336 111),(R Z5806 u107 107),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3531,Z7295,Z3531,Z3531⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4789 u26 26) u90 90),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1672 1),(R (R (R Z5339 u26 26) u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2658 115),Z6749,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3776,(R Z7810 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R u96 Z801 96),(R (R (R (R Z4938 u26 26) u78 78) u90 90) u93 93),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1921,(R Z5451 u100 100),Z1921,Z1921⟩,⟨Z2866,Z6900,Z2866,Z2866⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4055 u78 78) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R (R Z4945 u26 26) u78 78) u90 90),Z811,Z811⟩,⟨Z1931,Z5461,Z1931,Z1931⟩,⟨Z2881,Z6909,Z2881,Z2881⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4291 u26 26) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1017 u92 92),(R (R Z5129 u100 100) u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u121 Z2117 121),(R (R Z5672 u100 100) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7078,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z386,Z4578,Z386,Z386⟩,⟨(R u57 Z1248 57),(R (R Z5252 u86 86) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2431 111),(R Z5816 u107 107),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3550,Z7303,Z3550,Z3550⟩⟩,⟨⟨Z573,(R (R Z4795 u26 26) u90 90),Z573,Z573⟩,⟨(R u65 Z1698 65),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 Z2663 115),Z6756,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3801,(R Z7825 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4127 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z877,(R (R Z5003 u78 78) u107 107),Z877,Z877⟩,⟨Z1977,Z5493,Z1977,Z1977⟩,⟨(R u57 Z2936 57),Z6937,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z269,(R Z4322 u100 100),Z269,Z269⟩,⟨Z1077,(R Z5157 u107 107),Z1077,Z1077⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5697 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3337,Z7163,Z3337,Z3337⟩⟩,⟨⟨Z440,Z4628,Z440,Z440⟩,⟨(R Z1388 u92 92),(R Z5276 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5975,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3620,Z7490,Z3620,Z3620⟩⟩,⟨⟨Z609,(R Z4838 u100 100),Z609,Z609⟩,⟨Z1755,(R (R Z5375 u26 26) u90 90),Z1755,Z1755⟩,⟨Z2735,Z6799,Z2735,Z2735⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4208 u86 86) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z943 u51 51),(R (R (R Z5057 u26 26) u86 86) u90 90),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5539 u93 93),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2963 121),(R Z6990 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4396 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5193 u26 26) u86 86) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2251,Z5747,Z2251,Z2251⟩,⟨Z3425,(R Z7200 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z503,Z4727,Z503,Z503⟩,⟨(R Z1469 u30 30),(R Z5308 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z6395 u52 52),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3689,Z7548,Z3689,Z3689⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4867,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1819,(R (R Z5394 u26 26) u90 90),Z1819,Z1819⟩,⟨(R u62 Z2783 62),(R Z6854 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4260 u26 26) u90 90) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z978 28),(R (R Z5080 u26 26) u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2071,(R Z5584 u93 93),Z2071,Z2071⟩,⟨(R u121 Z3057 121),Z7054,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4502 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1189,(R (R Z5213 u86 86) u107 107),Z1189,Z1189⟩,⟨(R (R Z2289 u100 100) u107 107),Z5783,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3495,Z7265,Z3495,Z3495⟩⟩,⟨⟨Z546,(R Z4769 u86 86),Z546,Z546⟩,⟨(R u96 Z1589 96),(R (R Z5326 u26 26) u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u115 Z2640 115),(R Z6729 u52 52),(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3738,(R Z7641 u52 52),Z3738,Z3738⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4919 u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1897,(R (R Z5416 u26 26) u90 90),Z1897,Z1897⟩,⟨Z2854,Z6887,Z2854,Z2854⟩,(R (R Z3986 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4060 u26 26) u78 78) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4950 u26 26) u78 78) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1949 u46 46),Z5466,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6918,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4299 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1022 u92 92),(R Z5134 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z2131 u107 107),(R (R Z5677 u100 100) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u111 Z3254 111),Z7091,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u1 Z398 1),Z4588,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z5257 u86 86) u100 100),Z1341,Z1341⟩,⟨(R u111 Z2443 111),Z5837,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3585,Z7320,Z3585,Z3585⟩⟩,⟨⟨Z579,(R Z4801 u100 100),Z579,Z579⟩,⟨(R u65 Z1704 65),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u115 Z2694 115),(R Z6762 u52 52),(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4144 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R Z5019 u78 78),Z906,Z906⟩,⟨(R u7 Z1990 7),Z5503,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z6942,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4340,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1088,(R Z5163 u107 107),Z1088,Z1088⟩,⟨Z2198,(R Z5707 u100 100),Z2198,Z2198⟩,⟨Z3357,Z7175,Z3357,Z3357⟩⟩,⟨⟨(R Z461 u26 26),Z4650,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1392 u92 92),(R (R Z5283 u86 86) u107 107),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2498,Z6071,Z2498,Z2498⟩,⟨Z3647,Z7497,Z3647,Z3647⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4845 u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1759 u100 100),(R (R Z5380 u26 26) u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2757,(R Z6804 u52 52),Z2757,Z2757⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4224 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u115 Z950 115),(R Z5066 u86 86),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z2038,(R Z5550 u93 93),Z2038,Z2038⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7014 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4469 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5198 u26 26) u86 86) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2255,(R Z5754 u107 107),Z2255,Z2255⟩,⟨Z3443,Z7206,Z3443,Z3443⟩⟩,⟨⟨Z517,(R (R (R Z4735 u26 26) u78 78) u90 90),Z517,Z517⟩,⟨Z1553,(R Z5312 u86 86),Z1553,Z1553⟩,⟨(R Z2581 u52 52),Z6633,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3707,Z7569,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z713 7),(R Z4874 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,(R (R Z5399 u26 26) u90 90),Z1825,Z1825⟩,⟨(R u62 Z2790 62),Z6859,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩⟩,⟨⟨⟨Z161,(R (R Z4271 u26 26) u90 90),Z161,Z161⟩,⟨(R u28 Z987 28),(R (R Z5085 u26 26) u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2078 u100 100),(R (R Z5654 u100 100) u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3105,Z7060,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z343 7),Z4524,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u32 32),(R Z5218 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2294 u100 100),(R Z5793 u107 107),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3503,Z7273,Z3503,Z3503⟩⟩,⟨⟨(R u28 Z552 28),(R Z4778 u86 86),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u115 Z2645 115),Z6734,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3758,(R Z7703 u52 52),Z3758,Z3758⟩⟩,⟨⟨Z771,(R (R (R Z4923 u78 78) u86 86) u93 93),Z771,Z771⟩,⟨Z1902,(R Z5443 u100 100),Z1902,Z1902⟩,⟨(R u115 Z2858 115),Z6892,(R u115 Z2858 115),(R u115 Z2858 115)⟩,(R Z4004 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4088 u78 78) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4964 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R Z5475 u107 107),Z1957,Z1957⟩,⟨Z2923,Z6924,Z2923,Z2923⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4304 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z5141,Z1032,Z1032⟩,⟨(R Z2159 u46 46),(R Z5683 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7114,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4600 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5265 u86 86),Z1358,Z1358⟩,⟨(R u111 Z2451 111),Z5850,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3593,Z7383,Z3593,Z3593⟩⟩,⟨⟨Z587,Z4806,Z587,Z587⟩,⟨Z1723,(R (R Z5366 u26 26) u90 90),Z1723,Z1723⟩,⟨(R u115 Z2701 115),Z6785,(R u115 Z2701 115),(R u115 Z2701 115)⟩,Z3825⟩⟩,⟨⟨⟨Z35,Z4178,Z35,Z35⟩,⟨(R Z914 u90 90),(R (R Z5027 u78 78) u107 107),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u71 Z2010 71),(R (R Z5521 u93 93) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z6967,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4347,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1101 u30 30),Z5172,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2243,(R Z5723 u107 107),Z2243,Z2243⟩,⟨Z3384,(R Z7186 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z488 u78 78),Z4680,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 Z1414 28),(R Z5292 u86 86),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u57 Z2515 57),(R Z6095 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,Z7518,Z3661,Z3661⟩⟩,⟨⟨(R Z651 u93 93),(R Z4850 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1763,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1763,Z1763⟩,⟨(R (R Z2767 u118 118) u125 125),Z6811,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4242 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u115 Z961 115),(R Z5071 u86 86),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z2047,(R Z5560 u93 93),Z2047,Z2047⟩,⟨(R u57 Z3022 57),(R Z7032 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4478 u100 100) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5202 u26 26) u86 86) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R Z5759 u107 107),Z2259,Z2259⟩,⟨Z3452,(R Z7225 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z522,(R Z4748 u78 78),Z522,Z522⟩,⟨(R Z1574 u32 32),(R (R Z5317 u26 26) u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2589,(R Z6695 u52 52),Z2589,Z2589⟩,⟨Z3713,(R Z7586 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z733 71),Z4899,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1833,(R (R Z5404 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2828,(R Z6867 u52 52),Z2828,Z2828⟩,Z3885⟩⟩,⟨⟨⟨Z165,(R (R Z4276 u26 26) u90 90),Z165,Z165⟩,⟨Z1000,(R (R Z5106 u93 93) u107 107),Z1000,Z1000⟩,⟨(R Z2082 u100 100),(R Z5661 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7066 u52 52),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4548,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1213 96),(R (R Z5229 u86 86) u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2320 u46 46),(R Z5801 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3517,(R Z7288 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u28 Z556 28),(R (R (R Z4785 u26 26) u90 90) u93 93),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1659,(R (R (R Z5336 u26 26) u90 90) u93 93),Z1659,Z1659⟩,⟨(R u115 Z2652 115),Z6743,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3762,(R Z7801 u52 52),Z3762,Z3762⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4934 u78 78) u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1914,(R Z5447 u100 100),Z1914,Z1914⟩,⟨(R u115 Z2863 115),Z6896,(R u115 Z2863 115),(R u115 Z2863 115)⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4116 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4993 u78 78) u100 100) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1973 u118 118),Z5488,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6928,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4308 u26 26) u90 90),Z247,Z247⟩,⟨(R (R Z1070 u86 86) u93 93),Z5147,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2164,(R Z5691 u100 100),Z2164,Z2164⟩,⟨Z3325,Z7147,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R Z4612 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5270 u86 86),Z1384,Z1384⟩,⟨Z2472,Z5861,Z2472,Z2472⟩,⟨Z3609,Z7463,Z3609,Z3609⟩⟩,⟨⟨(R Z596 u92 92),Z4811,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1729,(R (R Z5371 u26 26) u90 90),Z1729,Z1729⟩,⟨Z2710,(R Z6791 u52 52),Z2710,Z2710⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4191 u26 26) u86 86) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R Z5044 u78 78),Z938,Z938⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5526 u93 93) u100 100),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2956 121),Z6977,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4359,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z5177,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,Z5739,Z2247,Z2247⟩,⟨Z3390,Z7194,Z3390,Z3390⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4712,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5300 u86 86),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u121 Z2541 121),Z6273,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3671,Z7540,Z3671,Z3671⟩⟩,⟨⟨Z663,Z4861,Z663,Z663⟩,⟨(R Z1788 u51 51),(R (R (R Z5389 u26 26) u90 90) u107 107),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u62 Z2774 62),Z6825,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4254 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z972 28),(R (R (R Z5076 u26 26) u90 90) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2058,(R Z5573 u93 93),Z2058,Z2058⟩,⟨(R u121 Z3045 121),Z7045,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4488 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5207 u26 26) u86 86) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,Z5771,Z2280,Z2280⟩,⟨Z3469,(R Z7236 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R Z541 u107 107),(R Z4759 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u96 Z1584 96),(R (R Z5321 u26 26) u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6723,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3722,Z7607,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4909 u78 78) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,(R (R Z5412 u26 26) u90 90),Z1879,Z1879⟩,⟨(R Z2848 u51 51),(R Z6879 u52 52),(R Z2848 u51 51),(R Z2848 u51 51)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨Z181,(R (R Z4283 u26 26) u90 90),Z181,Z181⟩,⟨Z1008,(R Z5113 u93 93),Z1008,Z1008⟩,⟨(R u57 Z2091 57),(R Z5666 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7073,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4562,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1226 96),(R (R Z5248 u86 86) u100 100),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2339,(R Z5811 u107 107),Z2339,Z2339⟩,⟨Z3534,Z7298,Z3534,Z3534⟩⟩,⟨⟨(R u28 Z563 28),(R (R (R Z4790 u26 26) u90 90) u107 107),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1689 65),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2659 115),Z6750,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3778,(R Z7813 u52 52),Z3778,Z3778⟩⟩,⟨⟨Z802,(R (R (R (R Z4940 u26 26) u78 78) u90 90) u100 100),Z802,Z802⟩,⟨Z1923,(R Z5452 u100 100),Z1923,Z1923⟩,⟨(R u115 Z2868 115),Z6901,(R u115 Z2868 115),(R u115 Z2868 115)⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4056 u78 78) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z5462,Z1937,Z1937⟩,⟨Z2888,Z6911,Z2888,Z2888⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z4292 u26 26) u90 90),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1018 u92 92),(R Z5130 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u121 Z2119 121),(R (R Z5673 u100 100) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3233 u64 64),(R Z7080 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z387,Z4581,Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5254 u86 86) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2435 111),Z5824,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3581,(R Z7305 u52 52),Z3581,Z3581⟩⟩,⟨⟨Z574,(R (R Z4796 u26 26) u90 90),Z574,Z574⟩,⟨(R u65 Z1700 65),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u115 Z2664 115),Z6757,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3803,(R Z7828 u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4128 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R Z5010 u78 78),Z883,Z883⟩,⟨(R u7 Z1981 7),Z5495,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2937 57),Z6938,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z286,Z4330,Z286,Z286⟩,⟨Z1079,(R Z5158 u107 107),Z1079,Z1079⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5702 u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3351,(R Z7168 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z441,Z4636,Z441,Z441⟩,⟨(R Z1389 u92 92),(R (R Z5278 u86 86) u107 107),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u111 Z2485 111),Z6029,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3642,Z7492,Z3642,Z3642⟩⟩,⟨⟨Z615,(R Z4839 u100 100),Z615,Z615⟩,⟨Z1756,(R (R Z5376 u26 26) u90 90),Z1756,Z1756⟩,⟨Z2740,Z6800,Z2740,Z2740⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4212 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z945,(R (R Z5061 u86 86) u100 100),Z945,Z945⟩,⟨Z2030,(R Z5541 u93 93),Z2030,Z2030⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7001,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4400 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,Z5748,Z2252,Z2252⟩,⟨Z3427,Z7202,Z3427,Z3427⟩⟩,⟨⟨Z506,Z4732,Z506,Z506⟩,⟨(R Z1470 u30 30),(R Z5309 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2550 121),Z6429,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3690,Z7557,Z3690,Z3690⟩⟩,⟨⟨Z705,(R Z4869 u107 107),Z705,Z705⟩,⟨Z1820,(R (R Z5395 u26 26) u90 90),Z1820,Z1820⟩,⟨(R u62 Z2786 62),Z6856,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z981 28),(R (R Z5081 u26 26) u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2072,(R Z5585 u93 93),Z2072,Z2072⟩,⟨(R u121 (R u115 Z3059 115) 121),Z7055,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4503 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1195,(R Z5214 u86 86),Z1195,Z1195⟩,⟨(R (R Z2290 u100 100) u107 107),Z5786,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3498,Z7266,Z3498,Z3498⟩⟩,⟨⟨Z548,(R (R Z4772 u86 86) u100 100),Z548,Z548⟩,⟨Z1597,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z1597,Z1597⟩,⟨(R u115 Z2642 115),Z6731,(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3739,Z7659,Z3739,Z3739⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4920 u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1898,(R (R Z5417 u26 26) u90 90),Z1898,Z1898⟩,⟨Z2855,Z6888,Z2855,Z2855⟩,(R (R Z3988 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4064 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4951 u26 26) u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1950 u46 46),Z5471,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2910,Z6919,Z2910,Z2910⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4300 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z5136 u100 100),Z1023,Z1023⟩,⟨Z2136,(R (R Z5678 u100 100) u107 107),Z2136,Z2136⟩,⟨Z3255,Z7103,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z401 1),(R Z4592 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u28 Z1346 28),(R Z5258 u86 86),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z5840,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3586,Z7323,Z3586,Z3586⟩⟩,⟨⟨Z581,Z4802,Z581,Z581⟩,⟨Z1712,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1712,Z1712⟩,⟨(R u115 Z2696 115),Z6764,(R u115 Z2696 115),(R u115 Z2696 115)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4162,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z5021 u78 78) u107 107),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u7 Z1993 7),Z5504,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6947,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4342,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1092,(R Z5164 u107 107),Z1092,Z1092⟩,⟨(R Z2210 u47 47),Z5713,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3359,Z7177,Z3359,Z3359⟩⟩,⟨⟨Z470,Z4658,Z470,Z470⟩,⟨(R u28 Z1402 28),(R (R Z5284 u86 86) u107 107),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6081,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3649,(R Z7499 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R Z647 u78 78),(R Z4846 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1760 u100 100),(R (R Z5381 u26 26) u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2761,Z6807,Z2761,Z2761⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4228 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u115 Z952 115),(R Z5067 u86 86),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z2041,(R (R Z5553 u93 93) u107 107),Z2041,Z2041⟩,⟨Z3018,Z7017,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R Z4472 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5199 u26 26) u86 86) u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,(R Z5755 u107 107),Z2256,Z2256⟩,⟨Z3446,(R Z7213 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z518,(R (R Z4739 u78 78) u100 100),Z518,Z518⟩,⟨Z1566,(R (R (R Z5313 u26 26) u90 90) u93 93),Z1566,Z1566⟩,⟨(R Z2582 u52 52),Z6653,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3708,Z7574,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z716 7),(R Z4875 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,(R (R Z5400 u26 26) u90 90),Z1827,Z1827⟩,⟨(R u62 Z2792 62),(R Z6861 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3882⟩⟩,⟨⟨⟨Z162,(R (R Z4272 u26 26) u90 90),Z162,Z162⟩,⟨(R Z993 u52 52),(R (R Z5086 u26 26) u90 90),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R Z2079 u100 100),(R Z5655 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z3118 u122 122) u128 128),Z7061,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4532,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1204 u32 32),(R Z5219 u86 86),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2295,(R Z5794 u107 107),Z2295,Z2295⟩,⟨Z3505,Z7278,Z3505,Z3505⟩⟩,⟨⟨Z553,(R Z4781 u86 86),Z553,Z553⟩,⟨(R u96 Z1640 96),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u115 Z2646 115),Z6737,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3759,(R Z7728 u52 52),Z3759,Z3759⟩⟩,⟨⟨Z773,(R (R (R Z4925 u78 78) u86 86) u100 100),Z773,Z773⟩,⟨Z1903,(R Z5444 u100 100),Z1903,Z1903⟩,⟨Z2859,Z6893,Z2859,Z2859⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4096 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4965 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R Z5478 u107 107),Z1963,Z1963⟩,⟨(R (R Z2925 u118 118) u128 128),Z6925,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4305 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,Z5142,Z1044,Z1044⟩,⟨Z2160,(R Z5685 u100 100),Z2160,Z2160⟩,⟨Z3318,Z7124,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R Z4608 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R Z5266 u86 86),Z1378,Z1378⟩,⟨(R u111 (R Z2452 u107 107) 111),Z5857,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3594,Z7414,Z3594,Z3594⟩⟩,⟨⟨Z590,Z4807,Z590,Z590⟩,⟨Z1724,(R (R Z5367 u26 26) u90 90),Z1724,Z1724⟩,⟨Z2703,Z6786,Z2703,Z2703⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4179,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5036 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z5522 u93 93) u100 100),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2947 57),(R Z6969 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4348,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1102 u30 30),Z5174,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2244,(R Z5724 u107 107),Z2244,Z2244⟩,⟨Z3385,Z7188,Z3385,Z3385⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4682,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),(R Z5295 u86 86),(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨(R u57 Z2516 57),Z6213,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3663,(R Z7520 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z653,Z4853,Z653,Z653⟩,⟨(R Z1764 u100 100),(R (R (R Z5386 u26 26) u90 90) u107 107),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6813,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4244 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z964,(R Z5072 u86 86),Z964,Z964⟩,⟨Z2052,(R Z5564 u93 93),Z2052,Z2052⟩,⟨(R u57 Z3030 57),Z7037,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4480 u100 100) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5204 u26 26) u86 86) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2260,(R Z5760 u107 107),Z2260,Z2260⟩,⟨Z3454,Z7227,Z3454,Z3454⟩⟩,⟨⟨Z525,(R Z4749 u78 78),Z525,Z525⟩,⟨(R Z1577 u32 32),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2596,Z6713,Z2596,Z2596⟩,⟨Z3716,Z7600,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z736 71),Z4901,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1836,(R (R Z5405 u26 26) u90 90),Z1836,Z1836⟩,⟨Z2833,Z6869,Z2833,Z2833⟩,Z3886⟩⟩,⟨⟨⟨Z166,(R (R (R Z4278 u26 26) u90 90) u107 107),Z166,Z166⟩,⟨Z1002,(R Z5108 u93 93),Z1002,Z1002⟩,⟨Z2083,(R (R Z5663 u100 100) u107 107),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7068,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4555 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1215,(R (R Z5231 u86 86) u93 93),Z1215,Z1215⟩,⟨(R u111 Z2332 111),(R Z5804 u107 107),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3519,Z7293,Z3519,Z3519⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4787 u26 26) u90 90) u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1663 1),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2655 115),Z6744,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3763,(R Z7806 u52 52),Z3763,Z3763⟩⟩,⟨⟨Z791,(R (R Z4935 u78 78) u86 86),Z791,Z791⟩,⟨Z1919,(R Z5448 u100 100),Z1919,Z1919⟩,⟨(R u115 Z2864 115),Z6897,(R u115 Z2864 115),(R u115 Z2864 115)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R Z4996 u78 78) u100 100),Z859,Z859⟩,⟨(R (R Z1974 u110 110) u118 118),Z5490,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6932,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z262,(R (R Z4309 u26 26) u90 90),Z262,Z262⟩,⟨(R Z1072 u86 86),Z5150,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2166,(R Z5694 u100 100),Z2166,Z2166⟩,⟨Z3326,Z7153,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R Z4616 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R Z5273 u86 86),Z1385,Z1385⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5869,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3610,(R Z7466 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R Z597 u92 92),Z4812,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1743,(R (R Z5372 u26 26) u90 90),Z1743,Z1743⟩,⟨(R Z2718 u100 100),Z6793,(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4192 u26 26) u86 86) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u51 51),(R Z5051 u78 78),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R u71 Z2019 71),(R (R Z5528 u93 93) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6978,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4364,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z5180,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z5740,Z2248,Z2248⟩,⟨Z3413,Z7195,Z3413,Z3413⟩⟩,⟨⟨Z493,Z4716,Z493,Z493⟩,⟨(R (R u28 (R Z1420 u26 26) 28) u32 32),(R Z5301 u86 86),(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R u28 (R Z1420 u26 26) 28) u32 32)⟩,⟨(R u121 Z2542 121),Z6329,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3672,Z7541,Z3672,Z3672⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4864,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1790 u51 51),(R (R Z5390 u26 26) u90 90),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u62 Z2777 62),Z6834,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4255 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R (R Z5077 u26 26) u90 90),Z973,Z973⟩,⟨Z2059,(R Z5574 u93 93),Z2059,Z2059⟩,⟨(R u121 (R u115 Z3046 115) 121),Z7048,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨Z334,(R Z4492 u100 100),Z334,Z334⟩,⟨(R u71 Z1174 71),(R (R Z5210 u86 86) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2281,Z5772,Z2281,Z2281⟩,⟨Z3470,(R Z7246 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R Z543 u107 107),Z4762,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u96 Z1585 96),(R (R Z5323 u26 26) u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2610 u122 122),Z6725,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3733,Z7613,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4912 u78 78) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,(R (R Z5413 u26 26) u90 90),Z1893,Z1893⟩,⟨(R Z2850 u51 51),Z6884,(R Z2850 u51 51),(R Z2850 u51 51)⟩,Z3978⟩⟩,⟨⟨⟨Z184,(R (R Z4284 u26 26) u90 90),Z184,Z184⟩,⟨Z1009,(R Z5114 u93 93),Z1009,Z1009⟩,⟨(R u57 Z2093 57),(R Z5668 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3188 62),Z7074,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4564,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1227,(R (R (R Z5249 u86 86) u100 100) u107 107),Z1227,Z1227⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5812 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3545,Z7299,Z3545,Z3545⟩⟩,⟨⟨Z564,(R (R Z4791 u26 26) u90 90),Z564,Z564⟩,⟨(R u65 Z1692 65),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2660 115),Z6751,(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3780,Z7814,Z3780,Z3780⟩⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4942 u26 26) u78 78) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1924,Z5457,Z1924,Z1924⟩,⟨(R u115 Z2869 115),Z6903,(R u115 Z2869 115),(R u115 Z2869 115)⟩,Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33476 ok33476)
