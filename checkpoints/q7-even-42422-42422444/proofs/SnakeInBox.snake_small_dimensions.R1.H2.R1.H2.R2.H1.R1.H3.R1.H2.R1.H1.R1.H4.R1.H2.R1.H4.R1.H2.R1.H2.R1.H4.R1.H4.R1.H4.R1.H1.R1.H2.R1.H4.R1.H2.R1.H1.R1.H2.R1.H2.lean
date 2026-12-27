import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s38108 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128653061865496) (lf 999887084515311648) (lf 155653)) (node (lf 7449468967) (lf 7527091322972686172188) (lf 7449468967) (lf 7449468967)) (node (lf 9076798002144061571222) (lf 9150611993433217990732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 7674521149379438624776) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 136351656640566) (lf 6979928106) (lf 29139004465171)) (node (lf 171531867422744) (lf 8412553061706957799468) (lf 171531867422744) (lf 171531867422744)) (node (lf 6510338139) (lf 9150666044325327929434) (lf 6510338139) (lf 6510338139)) (node (lf 3260685) (lf 81368826675212) (lf 3260685) (lf 3260685))) (node (node (lf 972865490711117960) (lf 6641530511643681980440) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 56630687948871) (lf 8486421107193269551156) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 1130512368188047382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 7969669061156398088212) (lf 3359035) (lf 3359035))) (node (node (lf 55528894275589) (lf 8633995044390051610648) (lf 55528894275589) (lf 55528894275589)) (node (lf 62128917192721) (lf 8412697182392592056374) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 138000521297968) (lf 1974385) (lf 1974385)) (node (lf 3457383) (lf 855766396733571094) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 792723701350400036) (lf 4630683653)) (node (lf 3959840803) (lf 8412634117704157593628) (lf 3959840803) (lf 3959840803)) (node (lf 12691900403601495457816) (lf 8855419056655101018196) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2056379) (lf 7969714090555602108424) (lf 2056379) (lf 2056379))) (node (node (lf 98966516727957) (lf 126457528238156) (lf 8191291214212866113584) (lf 98966516727957)) (node (lf 4094124077) (lf 9150539918246993887276) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457315920) (lf 9150666053121420951658) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293463) (lf 118753161592844) (lf 3293463) (lf 3293463))) (node (node (lf 33537051025421) (lf 7527046284777389129752) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564237449) (lf 9150548929844295155764) (lf 14564237449) (lf 14564237449)) (node (lf 66527500755045) (lf 138002668584986) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162439) (lf 7674566191972782178324) (lf 3162439) (lf 3162439))) (node (node (lf 15436529831) (lf 8855401009271242670104) (lf 15436529831) (lf 15436529831)) (node (lf 5839151123) (lf 9150639002936354357302) (lf 5839151123) (lf 5839151123)) (node (lf 9445818464107209818288) (lf 1130522267014070342) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3359091) (lf 999881587628425238) (lf 3359091) (lf 3359091)))) (node (node (node (lf 42333143932933) (lf 131952938975276) (lf 8191210143922015158310) (lf 42333143932933)) (node (lf 134152566751380) (lf 9150593952646429409308) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564368537) (lf 9150666041026793046100) (lf 14564368537) (lf 14564368537)) (node (lf 210014640652382) (lf 891787497708011528) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14362787991) (lf 126458199326806) (lf 1071964470836527172) (lf 14362787991)) (node (lf 17248542897) (lf 8855464070661142249516) (lf 17248542897) (lf 17248542897)) (node (lf 1859683) (lf 1130512367248523272) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 107756703268876) (lf 3195173) (lf 3195173))) (node (node (lf 6375612447) (lf 8412526029114077249560) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 8855491096656953032756) (lf 44535388921925) (lf 44535388921925)) (node (lf 137454927306978) (lf 1130500274499485732) (lf 137454927306978) (lf 137454927306978)) (node (lf 3391829) (lf 1071938082556952596) (lf 3391829) (lf 3391829))) (node (node (lf 10994520702001000833058) (lf 8634112137980363456536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 119311307530389) (lf 8634058113476532584506) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056439) (lf 1130534362850115672) (lf 2056439) (lf 2056439)) (node (lf 3391869) (lf 130849266024474) (lf 3391869) (lf 3391869)))) (node (node (node (lf 5435957261) (lf 1080962874132037639) (lf 96761989693482) (lf 5435957261)) (node (lf 135802505322647) (lf 8486313016404165951532) (lf 135802505322647) (lf 135802505322647)) (node (lf 137453719216338) (lf 8855491115348650704982) (lf 137453719216338) (lf 137453719216338)) (node (lf 3252619) (lf 8781541966586139164680) (lf 3252619) (lf 3252619))) (node (node (lf 2214797321) (lf 131956428636256) (lf 2214797321) (lf 2214797321)) (node (lf 46734412128323) (lf 8855256909476329340980) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604255219359170628) (lf 138001460477964) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3522861) (lf 936856480001851404) (lf 3522861) (lf 3522861))) (node (node (lf 10805813401) (lf 7527109335172172431384) (lf 10805813401) (lf 10805813401)) (node (lf 5436465223) (lf 7896161326730020814902) (lf 5436465223) (lf 5436465223)) (node (lf 7584211047) (lf 7852343338) (lf 7584211047) (lf 7584211047)) (node (lf 3490139) (lf 720658405899059222) (lf 3490139) (lf 3490139))) (node (node (lf 11068316684945203691532) (lf 8633850931400998748188) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 65426780905495) (lf 8412670172889455689804) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007269) (lf 74773770108936) (lf 2007269) (lf 2007269)) (node (lf 810731499300257799) (lf 999917870841004058) (lf 810731499300257799) (lf 810731499300257799))))) (node (node (node (node (lf 286739) (lf 94568469331996) (lf 999887085186564128) (lf 286739)) (node (lf 1369121227842879504) (lf 8412535038512355262492) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287348821) (lf 9150639015030982262860) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 8781325793804024987656) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 119859250413626) (lf 122052770775082) (lf 46731190542357)) (node (lf 33539064422427) (lf 9150422824656682041388) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087639) (lf 8634112177562782056544) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 82465117093900) (lf 3244303) (lf 3244303))) (node (node (lf 32437673615379) (lf 7822122132363240767512) (lf 32437673615379) (lf 32437673615379)) (node (lf 12027736550504854511622) (lf 8043735278220454035508) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143526567) (lf 1130525562327777302) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522875) (lf 738671705165348884) (lf 3522875) (lf 3522875))) (node (node (lf 12148121765) (lf 8043735262827291246616) (lf 12148121765) (lf 12148121765)) (node (lf 12396716473473078771728) (lf 9150566945342316298294) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129454063665) (lf 138001460576318) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359083) (lf 82470351749142) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 810742494416699399) (lf 936838887815856164) (lf 319495)) (node (lf 12550856883) (lf 7896161312436369653788) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043093) (lf 8634085149367948017748) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056429) (lf 8191093033839028895752) (lf 2056429) (lf 2056429))) (node (node (lf 954862087519273109) (lf 117661971955796) (lf 882809985535868990) (lf 954862087519273109)) (node (lf 4094009373) (lf 8486466138791496826924) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401054597152) (lf 138001460928574) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244315) (lf 87963749056524) (lf 3244315) (lf 3244315))) (node (node (lf 10478020867438799962124) (lf 8264916047727113371672) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 118760544960648) (lf 8855419039062914973748) (lf 118760544960648) (lf 118760544960648)) (node (lf 1621361844068098150) (lf 16845176858) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3293511) (lf 8781370836397368541204) (lf 3293511) (lf 3293511))) (node (node (lf 11879620745) (lf 8486484142194890063896) (lf 11879620745) (lf 11879620745)) (node (lf 14698586323) (lf 8486421110491804434490) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 1130534361642156102) (lf 958547) (lf 958547)) (node (lf 3506547) (lf 855771894291628058) (lf 3506547) (lf 3506547)))) (node (node (node (lf 139271) (lf 918833285130780679) (lf 891803990651093030) (lf 139271)) (node (lf 4228309043) (lf 8634112140179386712092) (lf 4228309043) (lf 4228309043)) (node (lf 136904298930329) (lf 8855419057754612645974) (lf 136904298930329) (lf 136904298930329)) (node (lf 1720439936224313406) (lf 1071931485487185928) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1677910037) (lf 123159932829786) (lf 8781650087062056714310) (lf 1677910037)) (node (lf 17181425840) (lf 8855491092258906521644) (lf 17181425840) (lf 17181425840)) (node (lf 6778806307) (lf 1130522262853320712) (lf 6778806307) (lf 6778806307)) (node (lf 3211559) (lf 122052099260428) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 9150395792063801491480) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104516) (lf 8486340043499488362550) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726061) (lf 1130500274633703462) (lf 15906726061) (lf 15906726061)) (node (lf 3359063) (lf 7969849205141493235732) (lf 3359063) (lf 3359063))) (node (node (lf 1417261) (lf 9150638986443679940632) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 9150593969139103825978) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056419) (lf 1130534363252768862) (lf 2056419) (lf 2056419)) (node (lf 3506557) (lf 999903577189629978) (lf 3506557) (lf 3506557)))) (node (node (node (lf 3288604689) (lf 112162400469046) (lf 1071953475719790634) (lf 3288604689)) (node (lf 1107989974220161174) (lf 7527091331768779194412) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853197) (lf 8486511200076538052698) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 74773770616840) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929301) (lf 128658162139236) (lf 88520954929301) (lf 88520954929301)) (node (lf 11953940565911115702338) (lf 7896044232040197341236) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 130307497435301) (lf 16844931084) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260721) (lf 118753161986060) (lf 3260721) (lf 3260721))) (node (node (lf 123156108116120) (lf 8264979098121896673304) (lf 123156108116120) (lf 123156108116120)) (node (lf 6375989323) (lf 8486457137089800208438) (lf 6375989323) (lf 6375989323)) (node (lf 7449960551) (lf 138003608223786) (lf 7449960551) (lf 7449960551)) (node (lf 3440993) (lf 792716001010728982) (lf 3440993) (lf 3440993))) (node (node (lf 129754184655012) (lf 6862999529118679597084) (lf 129754184655012) (lf 129754184655012)) (node (lf 119311441748167) (lf 8043744298613848326220) (lf 119311441748167) (lf 119311441748167)) (node (lf 991351) (lf 666607514460258312) (lf 991351) (lf 991351)) (node (lf 837753097467133959) (lf 1071978764487606298) (lf 837753097467133959) (lf 837753097467133959))))) (node (node (node (node (lf 872488965) (lf 918820090991050759) (lf 90164919877668) (lf 872488965)) (node (lf 1450157) (lf 9150404801462079504412) (lf 1450157) (lf 1450157)) (node (lf 53332287348761) (lf 8412679184486756958292) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164312) (lf 891787497707880456) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801187861) (lf 128655343566906) (lf 855780691190202416) (lf 46732801187861)) (node (lf 11584834534455804051498) (lf 8486421102795223040044) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15034212570) (lf 9150666047623862812768) (lf 15034212570) (lf 15034212570)) (node (lf 3424531) (lf 936831191234035724) (lf 3424531) (lf 3424531))) (node (node (lf 10404368998033204142098) (lf 8412417942723020161048) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 14027382981) (lf 8634031088580233429044) (lf 14027382981) (lf 14027382981)) (node (lf 135805189808295) (lf 137999849668634) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277119) (lf 936830091722440724) (lf 3277119) (lf 3277119))) (node (node (lf 125356406571173) (lf 8634031073187070640152) (lf 125356406571173) (lf 125356406571173)) (node (lf 16175079633) (lf 8855446061760190873654) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792259289136) (lf 138001460822078) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 3506539) (lf 8781505945485701529622) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9739988966106397196292) (lf 112161729380396) (lf 1071946878650482724) (lf 9739988966106397196292)) (node (lf 3557187605) (lf 8486457122796149047324) (lf 3557187605) (lf 3557187605)) (node (lf 123709622509721) (lf 8634103163766457532500) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007277) (lf 747672309900558344) (lf 2007277) (lf 2007277))) (node (node (lf 84023517438318590189256710) (lf 125358553464916) (lf 999903577189728318) (lf 84023517438318590189256710)) (node (lf 4228341807) (lf 8855419034664868462636) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961569) (lf 137997836189704) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490077) (lf 999887084514967564) (lf 3490077) (lf 3490077))) (node (node (lf 10738704532) (lf 8855211858086892765208) (lf 10738704532) (lf 10738704532)) (node (lf 50032947060803) (lf 8634085131775761973300) (lf 50032947060803) (lf 50032947060803)) (node (lf 58830516477995) (lf 1130500274231050272) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342667) (lf 738671707715567636) (lf 3342667) (lf 3342667))) (node (node (lf 11141415048) (lf 8486511163792654336024) (lf 11141415048) (lf 11141415048)) (node (lf 48933972369477) (lf 8265096210403906191418) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 138003608223818) (lf 811091) (lf 811091)) (node (lf 3408249) (lf 90164919828506) (lf 3408249) (lf 3408249)))) (node (node (node (lf 253959) (lf 117659824472116) (lf 999890383050194982) (lf 253959)) (node (lf 4228309015) (lf 6715425585324827770924) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 8634085150467459645526) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952545) (lf 8781505937789120135176) (lf 17248952545) (lf 17248952545))) (node (node (lf 1677910025) (lf 128657491050586) (lf 122052770775114) (lf 1677910025)) (node (lf 4765294659) (lf 7527091336166825705524) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 137998775795724) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 96761989693452) (lf 3326247) (lf 3326247))) (node (node (lf 53328528777241) (lf 7896026202248525037592) (lf 53328528777241) (lf 53328528777241)) (node (lf 121510062301381) (lf 7822338321638029361206) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 1130517866820010022) (lf 15906676941) (lf 15906676941)) (node (lf 3178841) (lf 936830091722833940) (lf 3178841) (lf 3178841))) (node (node (lf 33538124898341) (lf 6862963500321660567580) (lf 33538124898341) (lf 33538124898341)) (node (lf 9003002017000365523092) (lf 8855473085556978401338) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859763) (lf 738665108095467528) (lf 1859763) (lf 1859763)) (node (lf 3408255) (lf 108856617779226) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1812111379) (lf 117659958689846) (lf 891820483057057834) (lf 1812111379)) (node (lf 3691421721) (lf 8264961094718503436332) (lf 3691421721) (lf 3691421721)) (node (lf 15101304989) (lf 8486529214475047567450) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 999873891047030792) (lf 3211529) (lf 3211529))) (node (node (lf 119307817394327) (lf 131956831289446) (lf 119307817394327) (lf 119307817394327)) (node (lf 14295867589) (lf 8633913994989921583156) (lf 14295867589) (lf 14295867589)) (node (lf 1099008066820014244) (lf 137998641610772) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424565) (lf 999913472794427404) (lf 3424565) (lf 3424565))) (node (node (lf 3422871587) (lf 8855274908481676066840) (lf 3422871587) (lf 3422871587)) (node (lf 7449862223) (lf 8043744286519220420662) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 1130507971886301232) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391845) (lf 720658406570197014) (lf 3391845) (lf 3391845))) (node (node (lf 3288719403) (lf 8043591149838238384156) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 9150548943038434689100) (lf 119311441649815) (lf 119311441649815)) (node (lf 974951) (lf 666607518621007880) (lf 974951) (lf 974951)) (node (lf 116558433779736) (lf 1071944679626719264) (lf 116558433779736) (lf 116558433779736))))) (node (node (node (node (lf 1409392645) (lf 117658213859356) (lf 1071946878649974820) (lf 1409392645)) (node (lf 1466419) (lf 8486340029205837201436) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 9150548947436481200212) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905708437720) (lf 74773770223624) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 99516339658901) (lf 117661435084876) (lf 936845484885622832) (lf 99516339658901)) (node (lf 137451705688242) (lf 8265096202707324796972) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332690018385) (lf 9150666049822886068324) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 2818785292) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 9150287705672744402968) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027382921) (lf 8265105214304626065460) (lf 14027382921) (lf 14027382921)) (node (lf 1108012517094375590) (lf 104461456883738) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457347) (lf 6051252713483388846100) (lf 3457347) (lf 3457347))) (node (node (lf 10847144912192639614982) (lf 8265105198911463276568) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107603027) (lf 8855464076158700388406) (lf 6107603027) (lf 6107603027)) (node (lf 141303419117745) (lf 138001863475268) (lf 141303419117745) (lf 141303419117745)) (node (lf 3408241) (lf 972859988790296598) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1253513) (lf 123156845821996) (lf 972868784883056678) (lf 1253513)) (node (lf 33538661720085) (lf 8265105201110486532124) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272277) (lf 8855473099850629562452) (lf 15101272277) (lf 15101272277)) (node (lf 7986864223) (lf 8781397851398063046664) (lf 7986864223) (lf 7986864223))) (node (node (lf 12215058583) (lf 136353669906516) (lf 8781650082664010203198) (lf 12215058583)) (node (lf 11732412989545260630046) (lf 8634085127377715462188) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9445746397716005191840) (lf 1130494775062216712) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244321) (lf 90166933094412) (lf 3244321) (lf 3244321))) (node (node (lf 120957017759892) (lf 7822230218754297856024) (lf 120957017759892) (lf 120957017759892)) (node (lf 12175256455500821782594) (lf 8634103146174271488052) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1630361895557480490) (lf 1130522264463933472) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3211601) (lf 81368826855444) (lf 3211601) (lf 3211601))) (node (node (lf 58827026571307) (lf 8486529178191163850776) (lf 58827026571307) (lf 58827026571307)) (node (lf 12544308436063486623764) (lf 8265105217603160948794) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056437) (lf 999913474338046032) (lf 2056437) (lf 2056437)) (node (lf 3506553) (lf 999890383049900058) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9961593105864873607174) (lf 1026919677798285319) (lf 999890383721447462) (lf 9961593105864873607174)) (node (lf 34638307581975) (lf 7896017206044386557996) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 8855464093750886432854) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 891787497976676360) (lf 3187075) (lf 3187075))) (node (node (lf 2214797333) (lf 136354072559706) (lf 999917871512141912) (lf 2214797333)) (node (lf 5570650179) (lf 8264961099116549947444) (lf 5570650179) (lf 5570650179)) (node (lf 1876069) (lf 137999849668620) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 104458571202572) (lf 3260715) (lf 3260715))) (node (node (lf 87046200935750735069642768) (lf 8486322012608304431128) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129756332400836) (lf 8412634131997808754742) (lf 129756332400836) (lf 129756332400836)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 972858890352525332) (lf 3359067) (lf 3359067))) (node (node (lf 26941055082509) (lf 8043555121041219354652) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 9150666026733141884986) (lf 52232775721031) (lf 52232775721031)) (node (lf 958565) (lf 891787497707765768) (lf 958565) (lf 958565)) (node (lf 12214255623) (lf 118753161986074) (lf 12214255623) (lf 12214255623)))) (node (node (node (lf 5570256915) (lf 125356540198966) (lf 1071965570347876394) (lf 5570256915)) (node (lf 171527438237720) (lf 9150404810258172526636) (lf 171527438237720) (lf 171527438237720)) (node (lf 8265136760400524181660) (lf 8634112174264247173210) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326217) (lf 81365605449740) (lf 3326217) (lf 3326217))) (node (node (lf 720660063086346376) (lf 136355146301546) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125358554316997) (lf 7896125296833490157620) (lf 125358554316997) (lf 125358554316997)) (node (lf 65427989127207) (lf 1130494776001740822) (lf 65427989127207) (lf 65427989127207)) (node (lf 3178809) (lf 675621309711040532) (lf 3178809) (lf 3178809))) (node (node (lf 1351717) (lf 8043699234030272217112) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 8634040096878999814198) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957436268774) (lf 138000521052208) (lf 131957436268774) (lf 131957436268774)) (node (lf 3539301) (lf 8191093041535610290198) (lf 3539301) (lf 3539301))) (node (node (lf 3154468903) (lf 8633886960198017777692) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 8412724216084984234060) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 6493929528659879837704) (lf 7986798647) (lf 7986798647)) (node (lf 1008889885857349639) (lf 882793494874718240) (lf 1008889885857349639) (lf 1008889885857349639)))))) (node (node (node (node (node (lf 286725) (lf 131951596797976) (lf 87967910150176) (lf 286725)) (node (lf 7449600047) (lf 7822239228152575868956) (lf 7449600047) (lf 7449600047)) (node (lf 9076770979996205891734) (lf 8634112166567665778764) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 7969669054559328321544) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190509587) (lf 112162668904506) (lf 130849266286634) (lf 46731190509587)) (node (lf 1531963) (lf 8486340038001930223660) (lf 1531963) (lf 1531963)) (node (lf 6510338135) (lf 8486529217773582450784) (lf 6510338135) (lf 6510338135)) (node (lf 3293453) (lf 936830091722391564) (lf 3293453) (lf 3293453))) (node (node (lf 32437673631771) (lf 6715317487938654404632) (lf 32437673631771) (lf 32437673631771)) (node (lf 12027664488512300269574) (lf 8855355988668131672116) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 108203214782563847118798886) (lf 137998776221718) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 675621314945531924) (lf 3391803) (lf 3391803))) (node (node (lf 10773132750418740527108) (lf 8855355973274968883224) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12396644407632502292496) (lf 8486484158687564480566) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856913489) (lf 1130534360165761072) (lf 62129856913489) (lf 62129856913489)) (node (lf 3178857) (lf 82468338483222) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630814725) (lf 128653330300956) (lf 855774094120435748) (lf 4630814725)) (node (lf 3959840787) (lf 8633995046589074866204) (lf 3959840787) (lf 3959840787)) (node (lf 12691900407449987481624) (lf 9150566961834990714964) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 958525) (lf 720650714149552136) (lf 958525) (lf 958525))) (node (node (lf 116558702772373) (lf 128656551526476) (lf 8191327243009885143088) (lf 116558702772373)) (node (lf 4094124061) (lf 8043744281021662281772) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738332016672) (lf 16845283354) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326231) (lf 122052099129356) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 7822194189957278826520) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564335753) (lf 8265123228703135580212) (lf 14564335753) (lf 14564335753)) (node (lf 66528037642343) (lf 138003205521434) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211591) (lf 7969714097152671875092) (lf 3211591) (lf 3211591))) (node (node (lf 11879637157) (lf 9150548914451132366872) (lf 11879637157) (lf 11879637157)) (node (lf 6107586627) (lf 9150666024534118629430) (lf 6107586627) (lf 6107586627)) (node (lf 1153054011731607728) (lf 1130525565549002822) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3391859) (lf 1071939182069088278) (lf 3391859) (lf 3391859)))) (node (node (node (lf 42334217805837) (lf 136350985551916) (lf 8781505954281794551846) (lf 42334217805837)) (node (lf 1098977826827436180) (lf 8634103132980131954716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762026649) (lf 8412697199984778100822) (lf 136903762026649) (lf 136903762026649)) (node (lf 210014640652350) (lf 74771757088776) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1253401) (lf 128657222615126) (lf 1071965570347909190) (lf 1253401)) (node (lf 17248542881) (lf 9150611975841031946284) (lf 17248542881) (lf 17248542881)) (node (lf 6913040483) (lf 74774643032072) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 4966400012) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 8486313005409049673752) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 9150639001836842729524) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177963) (lf 1130525563267301412) (lf 16175177963) (lf 16175177963)) (node (lf 3424597) (lf 792714903244111892) (lf 3424597) (lf 3424597))) (node (node (lf 10994736874783114616866) (lf 8855473066865280729112) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 117112149942421) (lf 8855419042361449857082) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 122053643272286) (lf 2023651) (lf 2023651)) (node (lf 3416479) (lf 96761989693466) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2214731785) (lf 131953475846196) (lf 972874282441244714) (lf 2214731785)) (node (lf 135801968320663) (lf 8855247897879028072492) (lf 135801968320663) (lf 135801968320663)) (node (lf 137453853434066) (lf 9150639020528540401750) (lf 137453853434066) (lf 137453853434066)) (node (lf 3260675) (lf 936823494653067272) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233353) (lf 1117015860944044039) (lf 48930482233353) (lf 48930482233353)) (node (lf 55530505150531) (lf 9150404814656219037748) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134604255219359170596) (lf 138001997414412) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3178801) (lf 107759119400972) (lf 3178801) (lf 3178801))) (node (node (lf 123705863938201) (lf 7822257240352062128152) (lf 123705863938201) (lf 123705863938201)) (node (lf 6376005711) (lf 8043735279319965663286) (lf 6376005711) (lf 6376005711)) (node (lf 62129856897103) (lf 16844931114) (lf 62129856897103) (lf 62129856897103)) (node (lf 3318163) (lf 738672804676976662) (lf 3318163) (lf 3318163))) (node (node (lf 11068316686594672459788) (lf 8855211860285916020764) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 103367511432038939215151174) (lf 8486457149184428113996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007253) (lf 5534689829625983565832) (lf 2007253) (lf 2007253)) (node (lf 98966247473176) (lf 118754235842586) (lf 98966247473176) (lf 98966247473176))))) (node (node (node (node (lf 548883) (lf 98966515908636) (lf 1071944679627227168) (lf 548883)) (node (lf 1369155862660497452) (lf 8486322014807327686684) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 66526426882133) (lf 9150666036628746534988) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147497) (lf 747672307484540936) (lf 8121147497) (lf 8121147497))) (node (node (lf 46732801155093) (lf 123157785346106) (lf 1071978764487606314) (lf 46732801155093)) (node (lf 34638576115739) (lf 7896125292435443646508) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195735) (lf 8855473106447699329120) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260687) (lf 82466190835724) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 7895909108658213191704) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217821735768159698950) (lf 8265096207105371308084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 1130534358420930582) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162431) (lf 81366679240724) (lf 3162431) (lf 3162431))) (node (node (lf 15369347237) (lf 8265096191712208519192) (lf 15369347237) (lf 15369347237)) (node (lf 15101206733) (lf 8412724203990356328502) (lf 15101206733) (lf 15101206733)) (node (lf 1657386792662138960) (lf 1130517868430622782) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3391851) (lf 792716002755739670) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 98967589650476) (lf 972867685371691044) (lf 581639)) (node (lf 1482805) (lf 8043735265026314502172) (lf 1482805) (lf 1482805)) (node (lf 119311441764505) (lf 8855446078252865290324) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056413) (lf 747672307753074696) (lf 2056413) (lf 2056413))) (node (node (lf 1237015) (lf 981901273039798279) (lf 891817184790626366) (lf 1237015)) (node (lf 1564735) (lf 9150548925446248644652) (lf 1564735) (lf 1564735)) (node (lf 123710025179345) (lf 138001997799494) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277083) (lf 855771894291628044) (lf 3277083) (lf 3277083))) (node (node (lf 10478020865789331144716) (lf 8412490000317058220056) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 118761216065672) (lf 9150566944242804670516) (lf 118761216065672) (lf 118761216065672)) (node (lf 1925227) (lf 138004682096666) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 738671705568083988) (lf 3342663) (lf 3342663))) (node (node (lf 96768164659336) (lf 8634058094784834912280) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698602707) (lf 8855355991966666555450) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 138002668585034) (lf 974947) (lf 974947)) (node (lf 3539315) (lf 87965896540186) (lf 3539315) (lf 3539315)))) (node (node (node (lf 253969) (lf 112162266251316) (lf 8191246172719034187814) (lf 253969)) (node (lf 3691405351) (lf 8855491083462813499420) (lf 3691405351) (lf 3691405351)) (node (lf 16711884953) (lf 9150566962934502342742) (lf 16711884953) (lf 16711884953)) (node (lf 17249018097) (lf 792708306174345224) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143619768329) (lf 125358956118106) (lf 999913472794427466) (lf 18143619768329)) (node (lf 17181425824) (lf 9150638997438796218412) (lf 17181425824) (lf 17181425824)) (node (lf 7181492323) (lf 1130525561388253192) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 6979665932) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 6863008534118911098904) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920104460) (lf 8633913996089433210934) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177957) (lf 1130507971215212582) (lf 16175177957) (lf 16175177957)) (node (lf 3408215) (lf 855765300040679444) (lf 3408215) (lf 3408215))) (node (node (lf 26941055131685) (lf 9150666008041444212760) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406084) (lf 8855464078357723643962) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056403) (lf 138004682096744) (lf 2056403) (lf 2056403)) (node (lf 3539325) (lf 1071961172301299738) (lf 3539325) (lf 3539325)))) (node (node (node (lf 5436088337) (lf 954863182198259719) (lf 882809985133166634) (lf 5436088337)) (node (lf 1107986125593821334) (lf 7822239236948668891180) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853149) (lf 8634085152666482901082) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 8191327221019652587528) (lf 3482023) (lf 3482023))) (node (node (lf 84122774184073) (lf 131956697071716) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953868503918561476612) (lf 8264979113515059462196) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099008066820260036) (lf 138002668584972) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309873) (lf 122052099522572) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 8412553050711841521688) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 8634031089679745056822) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833839) (lf 16845176874) (lf 61030076833839) (lf 61030076833839)) (node (lf 3490145) (lf 82468338352150) (lf 3490145) (lf 3490145))) (node (node (lf 15839133869) (lf 7527082315773431414812) (lf 15839133869) (lf 15839133869)) (node (lf 119311441748119) (lf 8265105227498765598796) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 7305577260705321746440) (lf 8121147495) (lf 8121147495)) (node (lf 102264782405656) (lf 738678304785334304) (lf 102264782405656) (lf 102264782405656))))) (node (node (node (node (lf 1409359877) (lf 112160655638556) (lf 972867685371428900) (lf 1409359877)) (node (lf 16174686381) (lf 7822257242551085383708) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882073) (lf 8486466160781729382484) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284696) (lf 74771756957704) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46732801122309) (lf 131953878499386) (lf 882802288954474544) (lf 46732801122309)) (node (lf 11584834534455804051482) (lf 8855355984270085161004) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15034212566) (lf 8634112179761805312100) (lf 15034212566) (lf 15034212566)) (node (lf 3178773) (lf 82470351585292) (lf 3178773) (lf 3178773))) (node (node (lf 10404369013426501156891) (lf 8486204919017992585240) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 14564253893) (lf 8855392017465150701620) (lf 14564253893) (lf 14564253893)) (node (lf 1108016365720846534) (lf 7852081178) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3309887) (lf 972858889278275604) (lf 3309887) (lf 3309887))) (node (node (lf 1368103) (lf 8855392002071987912728) (lf 1368103) (lf 1368103)) (node (lf 131956429430988) (lf 9150593966940080570422) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192107185) (lf 1130534361105285182) (lf 132507192107185) (lf 132507192107185)) (node (lf 3244399) (lf 882787995303313430) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1188959098322862084) (lf 116559775957036) (lf 855775192826593318) (lf 1188959098322862084)) (node (lf 4094074917) (lf 8634031075386093895708) (lf 4094074917) (lf 4094074917)) (node (lf 16711885015) (lf 8855464092651374805076) (lf 16711885015) (lf 16711885015)) (node (lf 2007261) (lf 7969741112153366380552) (lf 2007261) (lf 2007261))) (node (node (lf 84023517546408279848181766) (lf 126458065109076) (lf 104460584566846) (lf 84023517546408279848181766)) (node (lf 4228341791) (lf 9150566939844758159404) (lf 4228341791) (lf 4228341791)) (node (lf 123709890896033) (lf 1130485978969063432) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522845) (lf 90164919828492) (lf 3522845) (lf 3522845))) (node (node (lf 120957017759892) (lf 9150359763266782461976) (lf 120957017759892) (lf 120957017759892)) (node (lf 58829979623499) (lf 8855446060660679245876) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545429098570) (lf 1130507970812559392) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457357) (lf 738671709728833556) (lf 3457357) (lf 3457357))) (node (node (lf 11812520072) (lf 8634085116382599184408) (lf 11812520072) (lf 11812520072)) (node (lf 46734814781461) (lf 8855392020763685584954) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 16845176906) (lf 811059) (lf 811059)) (node (lf 3424633) (lf 91262283989018) (lf 3424633) (lf 3424633)))) (node (node (node (lf 385055) (lf 119858847760436) (lf 91266445033510) (lf 385055)) (node (lf 3691307031) (lf 6862999537914772619308) (lf 3691307031) (lf 3691307031)) (node (lf 50033349713947) (lf 8855446079352376918102) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105585) (lf 7305793433487435923464) (lf 2105585) (lf 2105585))) (node (node (lf 48929945346057) (lf 1080983764853276679) (lf 1071978764487606346) (lf 48929945346057)) (node (lf 5033730115) (lf 7822239241346715402292) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 16844537868) (lf 15772459235) (lf 15772459235)) (node (lf 3162411) (lf 972874282441244684) (lf 3162411) (lf 3162411))) (node (node (lf 53328528777233) (lf 8043600154838469885976) (lf 53328528777233) (lf 53328528777233)) (node (lf 130306155323589) (lf 7896125297933001785398) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 1130522264866586662) (lf 15906676909) (lf 15906676909)) (node (lf 3227993) (lf 972858889278668820) (lf 3227993) (lf 3227993))) (node (node (lf 24741897609229) (lf 7527046286976412385308) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834291348) (lf 9150620990736868098106) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1728691) (lf 747672307484426248) (lf 1728691) (lf 1728691)) (node (lf 3441023) (lf 972886377069330458) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1812127763) (lf 981884780365135879) (lf 107757106135082) (lf 1812127763)) (node (lf 8120623157) (lf 8412535047308448284716) (lf 8120623157) (lf 8120623157)) (node (lf 14832804045) (lf 8634103167064992415834) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 8781650052977196253192) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507017) (lf 136354877866086) (lf 119307280507017) (lf 119307280507017)) (node (lf 15369609413) (lf 8855274923874838855732) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 855765300913094676) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 999917870841004044) (lf 3473717) (lf 3473717))) (node (node (lf 6644097059) (lf 9150422813661565763608) (lf 6644097059) (lf 6644097059)) (node (lf 1712209) (lf 8265105215404137693238) (lf 1712209) (lf 1712209)) (node (lf 132507192090855) (lf 1130511270421233712) (lf 132507192090855) (lf 132507192090855)) (node (lf 3424613) (lf 720658408717680662) (lf 3424613) (lf 3424613))) (node (node (lf 3288719399) (lf 8264952078723155656732) (lf 3288719399) (lf 3288719399)) (node (lf 135804250415255) (lf 8634058123372137234508) (lf 135804250415255) (lf 135804250415255)) (node (lf 974935) (lf 675614712641273864) (lf 974935) (lf 974935)) (node (lf 963853888912556039) (lf 792721500313878560) (lf 963853888912556039) (lf 963853888912556039))))) (node (node (node (node (lf 2483134469) (lf 119857237147676) (lf 792723699337134116) (lf 2483134469)) (node (lf 3691421747) (lf 8633913981795782049820) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 8412697198885266473044) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200461528) (lf 720650709988802568) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 117108525703317) (lf 119860458373196) (lf 972874282441457712) (lf 117108525703317)) (node (lf 16778772667) (lf 8412670155297269645356) (lf 16778772667) (lf 16778772667)) (node (lf 53332690018337) (lf 8855491124144743727206) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211543) (lf 104457765601292) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 6641602569237720039448) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564253833) (lf 8412679166894570913844) (lf 14564253833) (lf 14564253833)) (node (lf 1108016365720617126) (lf 138001460477978) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178821) (lf 720657307058569236) (lf 3178821) (lf 3178821))) (node (node (lf 10847144912193109417990) (lf 8412679151501408124952) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5704933443) (lf 9150611981338590085174) (lf 5704933443) (lf 5704933443)) (node (lf 1153054011731837136) (lf 1071964471306338372) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3441009) (lf 8191327228716233981974) (lf 3441009) (lf 3441009)))) (node (node (node (lf 24740957921293) (lf 125355869110316) (lf 1071947978161602598) (lf 24740957921293)) (node (lf 93091568025196665124454420) (lf 9150548916650155622428) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930389) (lf 9150621005030519259220) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986864191) (lf 792708304429465608) (lf 7986864191) (lf 7986864191))) (node (node (lf 14362542231) (lf 119861129461846) (lf 999906875724611652) (lf 14362542231)) (node (lf 12819325111) (lf 8855446056262632734764) (lf 12819325111) (lf 12819325111)) (node (lf 9445746397716005126304) (lf 137997836435464) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277089) (lf 91264431472652) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 7896017195049270280216) (lf 2214846491) (lf 2214846491)) (node (lf 12175328513094859710530) (lf 8855464075059188760628) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1126030764565946594) (lf 1130525562998865952) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3244369) (lf 972858889278406676) (lf 3244369) (lf 3244369))) (node (node (lf 32438613270563) (lf 8634103130781108699160) (lf 32438613270563) (lf 32438613270563)) (node (lf 12544308434414017740820) (lf 9150548933142830039098) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007267) (lf 1130525566220091472) (lf 2007267) (lf 2007267)) (node (lf 3187075) (lf 104457765732378) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1140957193) (lf 125356405981236) (lf 8781650069469870669862) (lf 1140957193)) (node (lf 105015642841255) (lf 8043591158634331406380) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350227) (lf 9150611998930776129622) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195139) (lf 7969885227341442498568) (lf 3195139) (lf 3195139))) (node (node (lf 1677893641) (lf 125359358771296) (lf 8781650096957661364312) (lf 1677893641)) (node (lf 6644392003) (lf 8412535051706494795828) (lf 6644392003) (lf 6644392003)) (node (lf 57731139264581) (lf 16844668940) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309867) (lf 936853181466918924) (lf 3309867) (lf 3309867))) (node (node (lf 10625756950164884652048) (lf 8633895965198249279512) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129757137731789) (lf 8486421108292781178934) (lf 129757137731789) (lf 129757137731789)) (node (lf 62129856929895) (lf 138000520839210) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391835) (lf 8781623037976501747732) (lf 3391835) (lf 3391835))) (node (node (lf 33538393350157) (lf 8264916049926136627228) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775720983) (lf 7896161338824648720460) (lf 52232775720983) (lf 52232775720983)) (node (lf 958549) (lf 74771756843016) (lf 958549) (lf 958549)) (node (lf 16643981319) (lf 122052099522586) (lf 16643981319) (lf 16643981319)))) (node (node (node (lf 82814444134824463330082835) (lf 126456051843126) (lf 114354578604074) (lf 82814444134824463330082835)) (node (lf 171531867439156) (lf 7527109346167288709164) (lf 171531867439156) (lf 171531867439156)) (node (lf 1826911) (lf 8855473103149164445786) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 738671705165299724) (lf 3178765) (lf 3178765))) (node (node (lf 972865490711134356) (lf 1117024657037197319) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1630279) (lf 8043699249423435006004) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 137998775959574) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227961) (lf 5903633724897170210836) (lf 3227961) (lf 3227961))) (node (node (lf 55528894275619) (lf 8265060162915189489688) (lf 55528894275619) (lf 55528894275619)) (node (lf 62128917192781) (lf 8855401025763917086774) (lf 62128917192781) (lf 62128917192781)) (node (lf 16108085482) (lf 1130517867491098672) (lf 16108085482) (lf 16108085482)) (node (lf 3359079) (lf 747680006481952790) (lf 3359079) (lf 3359079))) (node (node (lf 4228243499) (lf 8855247889082935050268) (lf 4228243499) (lf 4228243499)) (node (lf 122609976533143) (lf 8486511192379956658252) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 7231799291609604079624) (lf 7986667575) (lf 7986667575)) (node (lf 123155503644696) (lf 891800692116209696) (lf 123155503644696) (lf 123155503644696)))))) (node (node (node (node (node (lf 548869) (lf 136349643374616) (lf 936836690403262496) (lf 548869)) (node (lf 1450033) (lf 7896026204447548293148) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 8855473095452583051340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 8191029983444245594120) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122323) (lf 116560715481146) (lf 999917870841004074) (lf 46732801122323)) (node (lf 34638710399003) (lf 8633913990591875072044) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338127) (lf 8855464099248444571744) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 81370839941132) (lf 3162383) (lf 3162383))) (node (node (lf 50029859676187) (lf 6862891440528599253016) (lf 50029859676187) (lf 50029859676187)) (node (lf 12027736546106338197510) (lf 9150503893848021368884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563297027211302) (lf 1130517865746268182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 8781325800401094754324) (lf 3440955) (lf 3440955))) (node (node (lf 10773348923200854310916) (lf 9150503878454858579992) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12396716465226540220432) (lf 8634058111277509328950) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856913457) (lf 1130512370872401982) (lf 62129856913457) (lf 62129856913457)) (node (lf 3228009) (lf 936831191234199574) (lf 3228009) (lf 3228009)))) (node (node (node (lf 73735) (lf 131951865233436) (lf 8191210142822503530532) (lf 73735)) (node (lf 12282405043) (lf 8855355975473992138780) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509781) (lf 8412724220483030745172) (lf 123709622509781) (lf 123709622509781)) (node (lf 25502318652) (lf 738665108498317320) (lf 25502318652) (lf 25502318652))) (node (node (lf 116560313385109) (lf 131955086458956) (lf 972874283515314224) (lf 116560313385109)) (node (lf 4094074925) (lf 8265105209906579554348) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315872) (lf 16845283370) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162395) (lf 6979534860) (lf 3162395) (lf 3162395))) (node (node (lf 33537319477261) (lf 7895981166252251250712) (lf 33537319477261) (lf 33537319477261)) (node (lf 118761216065732) (lf 8412697181293080428596) (lf 118761216065732) (lf 118761216065732)) (node (lf 66528037642341) (lf 122053643190298) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227975) (lf 8191075026037589147668) (lf 3227975) (lf 3227975))) (node (node (lf 11208532105) (lf 8265123213309972791320) (lf 11208532105) (lf 11208532105)) (node (lf 6107586579) (lf 7896125300132025040954) (lf 6107586579) (lf 6107586579)) (node (lf 1153054011597390000) (lf 138001997692998) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3424627) (lf 738678302235164698) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9887652997286160605188) (lf 100067638165556) (lf 882796791396335654) (lf 9887652997286160605188)) (node (lf 134152566636692) (lf 8855464061865049227292) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711950553) (lf 8486484176279750525014) (lf 16711950553) (lf 16711950553)) (node (lf 210014640521278) (lf 972852292208640008) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143619768341) (lf 131955757547606) (lf 972886378143219782) (lf 18143619768341)) (node (lf 17248428193) (lf 8634112148975479734316) (lf 17248428193) (lf 17248428193)) (node (lf 7181475939) (lf 137997836697608) (lf 7181475939) (lf 7181475939)) (node (lf 3309861) (lf 114354578341900) (lf 3309861) (lf 3309861))) (node (node (lf 4228112411) (lf 8633886957998994522136) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 9150666023434607001652) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 1130534359360454692) (lf 15906726117) (lf 15906726117)) (node (lf 3490133) (lf 792714905257377812) (lf 3490133) (lf 3490133))) (node (node (lf 10994736881380318609451) (lf 9150620972045170425880) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 121510599237781) (lf 8486511182484352008250) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023635) (lf 138003608305758) (lf 2023635) (lf 2023635)) (node (lf 3441021) (lf 104458571202586) (lf 3441021) (lf 3441021)))) (node (node (node (lf 3288473609) (lf 136351522422836) (lf 999895880608120874) (lf 3288473609)) (node (lf 855784546461073558) (lf 9150395803058917769260) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305051) (lf 9150666042126304673878) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 972852292208902152) (lf 3293443) (lf 3293443))) (node (node (lf 5972959257) (lf 136354475212896) (lf 5972959257) (lf 5972959257)) (node (lf 55531042086981) (lf 7527109350565335220276) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604253569890156580) (lf 7852343308) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211569) (lf 108856617779212) (lf 3211569) (lf 3211569))) (node (node (lf 15100813469) (lf 7896044216647034552344) (lf 15100813469) (lf 15100813469)) (node (lf 7449747535) (lf 8265096208204882935862) (lf 7449747535) (lf 7449747535)) (node (lf 7584211023) (lf 138002668585002) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 747680004065935382) (lf 3375457) (lf 3375457))) (node (node (lf 130304007577765) (lf 9150359765465805717532) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 8855392030659290234956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 666607513386516488) (lf 2007221) (lf 2007221)) (node (lf 819738698689216519) (lf 1071975465952673818) (lf 819738698689216519) (lf 819738698689216519))))) (node (node (node (node (lf 548899) (lf 100066027552796) (lf 747687703063347236) (lf 548899)) (node (lf 11216124826914795126800) (lf 8633895967397272535068) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106603545) (lf 8043744303011894837332) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147481) (lf 74769609474056) (lf 8121147481) (lf 8121147481))) (node (node (lf 29139004465157) (lf 125356808634426) (lf 130849266532394) (lf 29139004465157)) (node (lf 34638576050203) (lf 8043699245025388494892) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373654) (lf 9150621011627589025888) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293455) (lf 882787994900283404) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 8043483061248158040088) (lf 50031738707987) (lf 50031738707987)) (node (lf 15503909063) (lf 8412670159695316156468) (lf 15503909063) (lf 15503909063)) (node (lf 135805726941383) (lf 137999446966298) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211583) (lf 855765297221812244) (lf 3211583) (lf 3211583))) (node (node (lf 15369412773) (lf 8412670144302153367576) (lf 15369412773) (lf 15369412773)) (node (lf 16174948557) (lf 8486511180285328752694) (lf 16174948557) (lf 16174948557)) (node (lf 1657386792662138928) (lf 1130522266477199422) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3441003) (lf 855766397539041302) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122313) (lf 100067101294636) (lf 972867686445547556) (lf 1122313)) (node (lf 4094074931) (lf 8265096193911231774748) (lf 4094074931) (lf 4094074931)) (node (lf 15101272279) (lf 9150593983432754987092) (lf 15101272279) (lf 15101272279)) (node (lf 2105581) (lf 7010510420318724866056) (lf 2105581) (lf 2105581))) (node (node (lf 47832447000599) (lf 119860995244116) (lf 936853181467017278) (lf 47832447000599)) (node (lf 34638576148511) (lf 8265123224305089069100) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025179297) (lf 138003608412254) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293467) (lf 87965896540172) (lf 3293467) (lf 3293467))) (node (node (lf 10478020867438799912972) (lf 8486276976612030644248) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 118761216049288) (lf 8412724202890844700724) (lf 118761216049288) (lf 118761216049288)) (node (lf 61030076801099) (lf 1130494776672829472) (lf 61030076801099) (lf 61030076801099)) (node (lf 3195211) (lf 6493992585651732906004) (lf 3195211) (lf 3195211))) (node (node (lf 11812520100) (lf 8855419023669752184856) (lf 11812520100) (lf 11812520100)) (node (lf 119861130461395) (lf 9150503897146556252218) (lf 119861130461395) (lf 119861130461395)) (node (lf 974931) (lf 138003205521482) (lf 974931) (lf 974931)) (node (lf 3252619) (lf 972865486348091418) (lf 3252619) (lf 3252619)))) (node (node (node (lf 385041) (lf 954862082686615559) (lf 936839987327483942) (lf 385041)) (node (lf 3691405335) (lf 9150638988642703196188) (lf 3691405335) (lf 3691405335)) (node (lf 9150593986187843240088) (lf 8412724221582542372950) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17249018081) (lf 855758700957646856) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214797335) (lf 126458467762266) (lf 999917870841004106) (lf 2214797335)) (node (lf 140750240481440) (lf 9150666019036560490540) (lf 140750240481440) (lf 140750240481440)) (node (lf 6913024067) (lf 137997836943368) (lf 6913024067) (lf 6913024067)) (node (lf 3260711) (lf 130849266024460) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 7527091320773662916632) (lf 6375858207) (lf 6375858207)) (node (lf 1495237412451287052) (lf 8855274924974350483510) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177933) (lf 1130512369261789222) (lf 16175177933) (lf 16175177933)) (node (lf 3424599) (lf 882786897804951572) (lf 3424599) (lf 3424599))) (node (node (lf 33538393350187) (lf 6641602571436743295004) (lf 33538393350187) (lf 33538393350187)) (node (lf 9003002018649834406036) (lf 9150611983537613340730) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056371) (lf 675614712372756488) (lf 2056371) (lf 2056371)) (node (lf 3359103) (lf 107757106135066) (lf 3359103) (lf 3359103)))) (node (node (node (lf 5436219409) (lf 116560447045686) (lf 104458571202602) (lf 5436219409)) (node (lf 1107989974220062870) (lf 7896026213243641315372) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305045) (lf 8855446081551400173658) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 972852293282758664) (lf 3514795) (lf 3514795))) (node (node (lf 119307280507029) (lf 136354743648356) (lf 119307280507029) (lf 119307280507029)) (node (lf 11953940561512599404548) (lf 8412553066105004310580) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1099008066820260004) (lf 138003608223756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326257) (lf 6979928076) (lf 3326257) (lf 3326257))) (node (node (lf 2885984291) (lf 8486340027006813945880) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 8855392018564662329398) (lf 6375989319) (lf 6375989319)) (node (lf 7449960527) (lf 130849736343594) (lf 7449960527) (lf 7449960527)) (node (lf 3514795) (lf 972859988789903382) (lf 3514795) (lf 3514795))) (node (node (lf 15839109284) (lf 7822230220953321111580) (lf 15839109284) (lf 15839109284)) (node (lf 122610110881991) (lf 8412679180088710447180) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147479) (lf 666607516607741960) (lf 8121147479) (lf 8121147479)) (node (lf 112160387203096) (lf 747685504040091680) (lf 112160387203096) (lf 112160387203096))))) (node (node (node (node (lf 2483101701) (lf 954848888546885639) (lf 999889283538305060) (lf 2483101701)) (node (lf 16174686381) (lf 8264979100320919928860) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769429) (lf 8634040113371674230868) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754200477940) (lf 972852292208508936) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 83417800140907063963435012) (lf 136351925076026) (lf 7674728336952530599984) (lf 83417800140907063963435012)) (node (lf 11584834534455803985946) (lf 9150503889449974857772) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14967062742) (lf 9150621013826612281444) (lf 14967062742) (lf 14967062742)) (node (lf 3195157) (lf 90162369609740) (lf 3195157) (lf 3195157))) (node (node (lf 10404369013426501148690) (lf 8633778871607937433624) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 13356277897) (lf 9150539922645040398388) (lf 13356277897) (lf 13356277897)) (node (lf 1108016365720846502) (lf 16844668954) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3350935) (lf 81370839990292) (lf 3350935) (lf 3350935))) (node (node (lf 10846928735012479320070) (lf 9150539907251877609496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 8486529194683838267446) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 1130517868833275972) (lf 132507191877809) (lf 132507191877809)) (node (lf 3285391) (lf 7674728322658879438870) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188963496369373188) (lf 117659287601196) (lf 882796790993469478) (lf 1188963496369373188)) (node (lf 4094074901) (lf 8855392004271011168284) (lf 4094074901) (lf 4094074901)) (node (lf 14564384921) (lf 9150611997831264501844) (lf 14564384921) (lf 14564384921)) (node (lf 1941725) (lf 8191102041038283653128) (lf 1941725) (lf 1941725))) (node (node (lf 84023517546408279781031942) (lf 128657088397396) (lf 8191327250706466537534) (lf 84023517546408279781031942)) (node (lf 4228309039) (lf 8412724198492798189612) (lf 4228309039) (lf 4228309039)) (node (lf 9445746397716005191888) (lf 137997836304392) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178785) (lf 972867685371379724) (lf 3178785) (lf 3178785))) (node (node (lf 14765260957) (lf 6715425574329711493144) (lf 14765260957) (lf 14765260957)) (node (lf 58829979639883) (lf 9150593965840568942644) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 1130512368859136032) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3490125) (lf 747678906970325012) (lf 3490125) (lf 3490125))) (node (node (lf 11812503688) (lf 8855446045267516456984) (lf 11812503688) (lf 11812503688)) (node (lf 48933972254741) (lf 9150539925943575281722) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 138004682096714) (lf 679987) (lf 679987)) (node (lf 3449251) (lf 91264431472666) (lf 3449251) (lf 3449251)))) (node (node (node (lf 647199) (lf 1008905279020367879) (lf 1071947978161864742) (lf 647199)) (node (lf 7986405415) (lf 7527082324569524437036) (lf 7986405415) (lf 7986405415)) (node (lf 1558297154224275530) (lf 9150593984532266614870) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2105569) (lf 882780298721918984) (lf 2105569) (lf 2105569))) (node (node (lf 5972893719) (lf 131956025983066) (lf 972891875701358672) (lf 5972893719)) (node (lf 5033746499) (lf 7896026217641687826484) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 137999446966284) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 96764002959372) (lf 3195179) (lf 3195179))) (node (node (lf 53328528744465) (lf 8264961083723387158552) (lf 53328528744465) (lf 53328528744465)) (node (lf 1062970472298815684) (lf 8043699250522946633782) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906480301) (lf 1130525563401519142) (lf 15906480301) (lf 15906480301)) (node (lf 3277145) (lf 999880487445544980) (lf 3277145) (lf 3277145))) (node (node (lf 33538124898317) (lf 7822194192156302082076) (lf 33538124898317) (lf 33538124898317)) (node (lf 1761367) (lf 8855491099955487916090) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 74769609359368) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3473791) (lf 999907975236206618) (lf 3473791) (lf 3473791)))) (node (node (node (lf 3422740499) (lf 119858981978166) (lf 936856480001851434) (lf 3422740499)) (node (lf 8120623129) (lf 8633895976193365557292) (lf 8120623129) (lf 8120623129)) (node (lf 14832803997) (lf 8855464095949909688410) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 1071931485487693832) (lf 3260681) (lf 3260681))) (node (node (lf 88520954912905) (lf 1080992560946429959) (lf 88520954912905) (lf 88520954912905)) (node (lf 15369674949) (lf 9150422829054728552500) (lf 15369674949) (lf 15369674949)) (node (lf 61029942616135) (lf 137998775828502) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506485) (lf 118754235842572) (lf 3506485) (lf 3506485))) (node (node (lf 3422904355) (lf 7822338305145354944536) (lf 3422904355) (lf 3422904355)) (node (lf 53331750412365) (lf 8412679167994082541622) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268774) (lf 1130512369932877872) (lf 131957436268774) (lf 131957436268774)) (node (lf 3457381) (lf 720658410730946582) (lf 3457381) (lf 3457381))) (node (node (lf 4228259887) (lf 8412526031313100505116) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 8855419052257054507084) (lf 122609976631495) (lf 122609976631495)) (node (lf 974903) (lf 6124994647185017716744) (lf 974903) (lf 974903)) (node (lf 117657945423896) (lf 855771895097180192) (lf 117657945423896) (lf 117657945423896))))) (node (node (node (node (lf 4630618117) (lf 123155772080156) (lf 7969786163542802956324) (lf 4630618117)) (node (lf 3959857203) (lf 8855274910680699322396) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987498068) (lf 8486484175180238897236) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056427) (lf 7305631303900850290696) (lf 2056427) (lf 2056427))) (node (node (lf 117110136316053) (lf 123158993305676) (lf 999895880608333872) (lf 117110136316053)) (node (lf 16778748082) (lf 8634031084182186917932) (lf 16778748082) (lf 16778748082)) (node (lf 53332689952801) (lf 9150639029324633423974) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 107756703137804) (lf 3227927) (lf 3227927))) (node (node (lf 33537319477275) (lf 6715389545532692463640) (lf 33537319477275) (lf 33537319477275)) (node (lf 14564335813) (lf 8486466143189543338036) (lf 14564335813) (lf 14564335813)) (node (lf 9076870067985174806694) (lf 138001997414426) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 7010483405318030360596) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120685952352403462) (lf 8486466127796380549144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 8634112154473037873206) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011731837104) (lf 138001997447238) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3457393) (lf 972859989864153110) (lf 3457393) (lf 3457393)))) (node (node (node (lf 42334217707533) (lf 126455380754476) (lf 792724798848761894) (lf 42334217707533)) (node (lf 99517816152213) (lf 8634058096983858167836) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493337) (lf 8855491114249139077204) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986733119) (lf 855758700152176648) (lf 7986733119) (lf 7986733119))) (node (node (lf 117659959230615) (lf 123159664394326) (lf 8191291225207982391364) (lf 117659959230615)) (node (lf 12819316918) (lf 9150593961442522431532) (lf 12819316918) (lf 12819316918)) (node (lf 9445746397715736690848) (lf 1130500272620437512) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293473) (lf 91266444738572) (lf 3293473) (lf 3293473))) (node (node (lf 2214846487) (lf 8043591147639215128600) (lf 2214846487) (lf 2214846487)) (node (lf 12175328519692063694914) (lf 9150611980239078457396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 137454927315179) (lf 1130534359092019232) (lf 137454927315179) (lf 137454927315179)) (node (lf 3342673) (lf 999880487445282836) (lf 3342673) (lf 3342673))) (node (node (lf 58827831877675) (lf 8855464059666025971736) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308436063486509076) (lf 8265123232001670463546) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007251) (lf 1130534362313244752) (lf 2007251) (lf 2007251)) (node (lf 3219847) (lf 4966400026) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2214731789) (lf 126455917625396) (lf 855780690384781354) (lf 2214731789)) (node (lf 105015642841239) (lf 8264952087519248678956) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126021967399051474) (lf 8855473100950141190230) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3219847) (lf 8191246156226359771144) (lf 3219847) (lf 3219847))) (node (node (lf 48929945329673) (lf 126458870415456) (lf 1071975465952804952) (lf 48929945329673)) (node (lf 97322144410151951708749891) (lf 8486322028001467220020) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731139264549) (lf 138000520839180) (lf 57731139264549) (lf 57731139264549)) (node (lf 3375405) (lf 972881979022753804) (lf 3375405) (lf 3375405))) (node (node (lf 10625756950164884619280) (lf 8855256894083166552088) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 129757137707204) (lf 8855355989767643299894) (lf 129757137707204) (lf 129757137707204)) (node (lf 7584211051) (lf 138001460477994) (lf 7584211051) (lf 7584211051)) (node (lf 3440987) (lf 999880488116797460) (lf 3440987) (lf 3440987))) (node (node (lf 11068316686594672508964) (lf 8412490002516081475612) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 48934106488855) (lf 8043735291414593568844) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 972852292208394248) (lf 958517) (lf 958517)) (node (lf 85772107743256) (lf 6979928090) (lf 85772107743256) (lf 85772107743256)))) (node (node (node (lf 1220629) (lf 128655075131446) (lf 118753161986090) (lf 1220629)) (node (lf 1405189058061565976) (lf 7822257251347178405932) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 53332690034775) (lf 8855491117547673960538) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 81366679191564) (lf 3195149) (lf 3195149))) (node (node (lf 972861642219094152) (lf 136355548954736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 56630151012419) (lf 8265060178308352278580) (lf 56630151012419) (lf 56630151012419)) (node (lf 65428391780391) (lf 1130500273559961622) (lf 65428391780391) (lf 65428391780391)) (node (lf 3277113) (lf 675621310784782356) (lf 3277113) (lf 3277113))) (node (node (lf 29140078338053) (lf 8412634115505134338072) (lf 29140078338053) (lf 29140078338053)) (node (lf 53331750395921) (lf 9150548930943806783542) (lf 53331750395921) (lf 53331750395921)) (node (lf 16108085478) (lf 1130522265537675312) (lf 16108085478) (lf 16108085478)) (node (lf 3408231) (lf 8781397859094644441110) (lf 3408231) (lf 3408231))) (node (node (lf 7449468971) (lf 9150395794262824747036) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571270) (lf 8855446073854818779212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 7305586267904576503816) (lf 16712130791) (lf 16712130791)) (node (lf 125354526933016) (lf 936836688792600608) (lf 125354526933016) (lf 125354526933016)))))) (node (node (node (node (node (lf 286727) (lf 774704900767711239) (lf 972865487422292000) (lf 286727)) (node (lf 62125695672337) (lf 8264961085922410414108) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 9150621000632472748108) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 675614717875765256) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 117660227125306) (lf 118754235842602) (lf 29139004497941)) (node (lf 33539064487979) (lf 8855274919476792344620) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510338079) (lf 9150612004428334268512) (lf 6510338079) (lf 6510338079)) (node (lf 3211535) (lf 1071938082556772364) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 7526974227183351070744) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736550504384708614) (lf 7896161325630509187124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143526599) (lf 1130522263792844822) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473723) (lf 720657306387431444) (lf 3473723) (lf 3473723))) (node (node (lf 10773348927598900822020) (lf 7896161310237346398232) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 101553901350691461298487312) (lf 8855419040162426601526) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856716849) (lf 104461456982078) (lf 62129856716849) (lf 62129856716849)) (node (lf 3260777) (lf 972859988790034454) (lf 3260777) (lf 3260777)))) (node (node (node (lf 188423) (lf 136349911810076) (lf 7674728330355460833316) (lf 188423)) (node (lf 12550840499) (lf 9150503880653881835548) (lf 12550840499) (lf 12550840499)) (node (lf 14564384981) (lf 8486511196778003169364) (lf 14564384981) (lf 14564384981)) (node (lf 2105595) (lf 6493992579054663139336) (lf 2105595) (lf 2105595))) (node (node (lf 116560313417877) (lf 136353133035596) (lf 999895881279586352) (lf 116560313417877)) (node (lf 4094074909) (lf 8412679162496524402732) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457250336) (lf 138000521404464) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 738678302235164684) (lf 3195163) (lf 3195163))) (node (node (lf 10478020867438799962132) (lf 8043555118842196099096) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 114362498449544) (lf 8486484157588052852788) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621361843598311524) (lf 138003608223770) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3260743) (lf 720657311219318804) (lf 3260743) (lf 3260743))) (node (node (lf 11879637129) (lf 8412697165899917639704) (lf 11879637129) (lf 11879637129)) (node (lf 14430150867) (lf 8265060181606887161914) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 1071965570817966150) (lf 974965) (lf 974965)) (node (lf 3473779) (lf 87963749056538) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9887797112474236461060) (lf 102266661453876) (lf 7674728331454972461094) (lf 9887797112474236461060)) (node (lf 1499191) (lf 9150611967044938924060) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 8634058128869695373398) (lf 15101272217) (lf 15101272217)) (node (lf 210014103650366) (lf 999873890375516168) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 13745439023113) (lf 136353804124246) (lf 999907975907491910) (lf 13745439023113)) (node (lf 12752126112) (lf 8855473077860397006892) (lf 12752126112) (lf 12752126112)) (node (lf 6778806339) (lf 1130517864806744072) (lf 6778806339) (lf 6778806339)) (node (lf 3162407) (lf 118753161723916) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 8855247886883911794712) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 8264979114614571089974) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 137999849701414) (lf 15906726093) (lf 15906726093)) (node (lf 3539285) (lf 855765298027413524) (lf 3539285) (lf 3539285))) (node (node (lf 10994736881380318601250) (lf 8855491081263790243864) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 119311307415701) (lf 8855446063959214129210) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023603) (lf 1071978764957499486) (lf 2023603) (lf 2023603)) (node (lf 3473789) (lf 972881979022753818) (lf 3473789) (lf 3473789)))) (node (node (node (lf 5435957257) (lf 102266795671606) (lf 96764002959402) (lf 5435957257)) (node (lf 1107989974220161190) (lf 6863008545114027376684) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853205) (lf 8412724223781565628506) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 999873890375778312) (lf 3318163) (lf 3318163))) (node (node (lf 5972893705) (lf 126459138850916) (lf 5972893705) (lf 5972893705)) (node (lf 55531042021381) (lf 7822257255745224917044) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134604255219358924836) (lf 16442277900) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3244337) (lf 114354578604044) (lf 3244337) (lf 3244337))) (node (node (lf 15100813465) (lf 8043618169236979400728) (lf 15100813465) (lf 15100813465)) (node (lf 5302214727) (lf 8412670160794827784246) (lf 5302214727) (lf 5302214727)) (node (lf 7584210991) (lf 138003205521450) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 82466190868502) (lf 3408225) (lf 3408225))) (node (node (lf 11812577444) (lf 6715425576528734748700) (lf 11812577444) (lf 11812577444)) (node (lf 103367511432038389123694614) (lf 9150539935839179931724) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 6124985639985762959368) (lf 2023543) (lf 2023543)) (node (lf 100065759117336) (lf 122052770775066) (lf 100065759117336) (lf 100065759117336))))) (node (node (node (node (lf 9518817198302440767492) (lf 102265050841116) (lf 8191102056431446442020) (lf 9518817198302440767492)) (node (lf 1369155862660497424) (lf 8855256896282189807644) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769431) (lf 8265105231896812109908) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032793) (lf 855758700152045576) (lf 8121032793) (lf 8121032793))) (node (node (lf 46731190509573) (lf 126456320278586) (lf 7231979457584931782704) (lf 46731190509573)) (node (lf 32439015923739) (lf 8265060173910305767468) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373654) (lf 9150639026026098540640) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326223) (lf 82468338319372) (lf 3326223) (lf 3326223))) (node (node (lf 10404224882845128286226) (lf 8264843990133075312664) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 15436792007) (lf 8486457135990288580660) (lf 15436792007) (lf 15436792007)) (node (lf 131407143297191) (lf 137999715434522) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244351) (lf 81368826724372) (lf 3244351) (lf 3244351))) (node (node (lf 125906229502117) (lf 8486457120597125791768) (lf 125906229502117) (lf 125906229502117)) (node (lf 132506252353741) (lf 8634085132875273601078) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792661942320) (lf 1130525565012131902) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3457387) (lf 8191210135125922136086) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9739988966106397196292) (lf 102266124582956) (lf 8781650068370359042084) (lf 9739988966106397196292)) (node (lf 3557187621) (lf 8412670146501176623132) (lf 3557187621) (lf 3557187621)) (node (lf 136904298930391) (lf 8486529211176512684116) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105565) (lf 7305658325498614562824) (lf 2105565) (lf 2105565))) (node (node (lf 84022336846697872777953286) (lf 123159530176596) (lf 972881979022852158) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 8634058105779951190060) (lf 4228341815) (lf 4228341815)) (node (lf 123710025113761) (lf 138004682154094) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440925) (lf 972865486348091404) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682645) (lf 8633850929201975492632) (lf 121506840682645) (lf 121506840682645)) (node (lf 50033081294923) (lf 8486511179185817124916) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 137999447048224) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244363) (lf 7010501419716539875348) (lf 3244363) (lf 3244363))) (node (node (lf 96768164659336) (lf 8412724187497681911832) (lf 96768164659336) (lf 96768164659336)) (node (lf 1744981) (lf 7896161328929044070458) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 122053643190346) (lf 974899) (lf 974899)) (node (lf 3375481) (lf 999887084514967578) (lf 3375481) (lf 3375481)))) (node (node (node (lf 647185) (lf 116560312827956) (lf 972868784883318822) (lf 647185)) (node (lf 4228309031) (lf 9150666010240467468316) (lf 4228309031) (lf 4228309031)) (node (lf 1794139) (lf 8486511197877514797142) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 7969849198544423469064) (lf 2105593) (lf 2105593))) (node (node (lf 48930482233367) (lf 1053962166686400519) (lf 118754235842634) (lf 48930482233367)) (node (lf 17181311136) (lf 6863008549512073887796) (lf 17181311136) (lf 17181311136)) (node (lf 6913024035) (lf 1130534357481406472) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 855780690384781324) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 7822239225953552613400) (lf 1318945) (lf 1318945)) (node (lf 1495239061920055308) (lf 9150422830154240180278) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177901) (lf 137999849963558) (lf 16175177901) (lf 16175177901)) (node (lf 3490135) (lf 891794097059708948) (lf 3490135) (lf 3490135))) (node (node (lf 26941055131661) (lf 6715389547731715719196) (lf 26941055131661) (lf 26941055131661)) (node (lf 9002984002601856041108) (lf 8634112156672061128762) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1859795) (lf 74768535617544) (lf 1859795) (lf 1859795)) (node (lf 3383707) (lf 107759119400986) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543675923) (lf 963870381587218439) (lf 1071961172301299754) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8043600165833586163756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 9150593986731289870426) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 8781623031379431981064) (lf 3178761) (lf 3178761))) (node (node (lf 88520954929289) (lf 128658296356966) (lf 88520954929289) (lf 88520954929289)) (node (lf 11953940565911115702276) (lf 8486340042399976734772) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1099004218327990436) (lf 138004682096652) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375413) (lf 130849266286604) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 8633913979596758794264) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 9150539923744552026166) (lf 7449731143) (lf 7449731143)) (node (lf 7449960495) (lf 138004682096682) (lf 7449960495) (lf 7449960495)) (node (lf 3375461) (lf 999881586956779542) (lf 3375461) (lf 3375461))) (node (node (lf 129754184655012) (lf 7896017197248293535772) (lf 129754184655012) (lf 129754184655012)) (node (lf 122610110881943) (lf 8486466156383682871372) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 7969660047360073564168) (lf 8121147447) (lf 8121147447)) (node (lf 954846689523597319) (lf 87965896622112) (lf 954846689523597319) (lf 954846689523597319))))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 90166933143588) (lf 4630585349)) (node (lf 1974449) (lf 8412553052910864777244) (lf 1974449) (lf 1974449)) (node (lf 53332287332377) (lf 8855401042256591503444) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153058410315284696) (lf 999873890375385096) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 83418980732527781374738436) (lf 116561923440716) (lf 891809488209231920) (lf 83418980732527781374738436)) (node (lf 11584825526706189451290) (lf 7896161321232462676012) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1843297) (lf 9150639028225121796196) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 91262015455244) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 8855139800492854706200) (lf 1286173) (lf 1286173)) (node (lf 14564335815) (lf 8043744285419708792884) (lf 14564335815) (lf 14564335815)) (node (lf 1071983720075411622) (lf 138000520839194) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3547567) (lf 1071938082556821524) (lf 3547567) (lf 3547567))) (node (node (lf 10847144907794593103878) (lf 8043744270026546003992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839167571) (lf 8634103147273783115830) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 1130522266879852612) (lf 132507057660081) (lf 132507057660081)) (node (lf 3375473) (lf 936831191234461718) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188963496839159814) (lf 119858310889516) (lf 91264431505446) (lf 1188963496839159814)) (node (lf 3557072917) (lf 9150539909450900865052) (lf 3557072917) (lf 3557072917)) (node (lf 136903762043033) (lf 8634112170965712289876) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058959936815324) (lf 747672311913824264) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 118209782161559) (lf 131955623329876) (lf 972881980096708670) (lf 118209782161559)) (node (lf 4228309023) (lf 8486511174787770613804) (lf 4228309023) (lf 4228309023)) (node (lf 8302034753247350751392) (lf 1130491476527284232) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211553) (lf 999889283538255884) (lf 3211553) (lf 3211553))) (node (node (lf 14765236372) (lf 7527082313574408159256) (lf 14765236372) (lf 14765236372)) (node (lf 58829979607107) (lf 8486529193584326639668) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545428901930) (lf 137999447310368) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3178833) (lf 747678908983590932) (lf 3178833) (lf 3178833))) (node (node (lf 32438747504683) (lf 9150593950447406153752) (lf 32438747504683) (lf 32438747504683)) (node (lf 12544308436063486623812) (lf 8043744288718243676218) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13651122103079349665842) (lf 1130522267685158992) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3473785) (lf 972868784883023898) (lf 3473785) (lf 3473785)))) (node (node (node (lf 647215) (lf 123157382692916) (lf 972868785957175334) (lf 647215)) (node (lf 30239992635415) (lf 7822230229749414133804) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275482) (lf 8634103164865969160278) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162371) (lf 882780300735184904) (lf 3162371) (lf 3162371))) (node (node (lf 18143619751945) (lf 1117012562409111559) (lf 999913473465630800) (lf 18143619751945)) (node (lf 6644359235) (lf 8043600170231632674868) (lf 6644359235) (lf 6644359235)) (node (lf 128658297356515) (lf 137999715434508) (lf 128658297356515) (lf 128658297356515)) (node (lf 3244331) (lf 882809985133166604) (lf 3244331) (lf 3244331))) (node (node (lf 10625473221738958618640) (lf 8412535036313332006936) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 120960239378628) (lf 8265060179407863906358) (lf 120960239378628) (lf 120960239378628)) (node (lf 8855504637150434525356) (lf 137999850209318) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342681) (lf 81370840383508) (lf 3342681) (lf 3342681))) (node (node (lf 33538393350181) (lf 7895981168451274506268) (lf 33538393350181) (lf 33538393350181)) (node (lf 48934106587207) (lf 9150639005135377612858) (lf 48934106587207) (lf 48934106587207)) (node (lf 991349) (lf 792708304429219848) (lf 991349) (lf 991349)) (node (lf 3506559) (lf 114354578604058) (lf 3506559) (lf 3506559)))) (node (node (node (lf 3422773267) (lf 123157516910646) (lf 108856617779242) (lf 3422773267)) (node (lf 8120606745) (lf 8855256905078282829868) (lf 8120606745) (lf 8120606745)) (node (lf 14832738461) (lf 9150612001129799385178) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 675621309442588684) (lf 3293449) (lf 3293449))) (node (node (lf 119307817394325) (lf 131957099724906) (lf 119307817394325) (lf 119307817394325)) (node (lf 125908377247941) (lf 7822338320538517733428) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 1130491477466808342) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522869) (lf 122052770775052) (lf 3522869) (lf 3522869))) (node (node (lf 6644129827) (lf 7896125281440327368728) (lf 6644129827) (lf 6644129827)) (node (lf 62127843434573) (lf 8486466144289054965814) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268774) (lf 96764875587632) (lf 131957436268774) (lf 131957436268774)) (node (lf 3506533) (lf 738672807227195414) (lf 3506533) (lf 3506533))) (node (node (lf 7449485359) (lf 8486313007608072929308) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631447) (lf 9150566957436944203852) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 675614713715015688) (lf 7986798679) (lf 7986798679)) (node (lf 119856968712216) (lf 7969849211738563002400) (lf 119856968712216) (lf 119856968712216))))) (node (node (node (node (lf 2483200005) (lf 125354795368476) (lf 8191147092427720228900) (lf 2483200005)) (node (lf 3959873587) (lf 9150422815860589019164) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438565912) (lf 8634058127770183745620) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056411) (lf 720650712136286216) (lf 2056411) (lf 2056411))) (node (node (lf 117110136348821) (lf 125358016593996) (lf 96764003172400) (lf 117110136348821)) (node (lf 4094124085) (lf 8855392013067104190508) (lf 4094124085) (lf 4094124085)) (node (lf 53332287299617) (lf 9150666050922397696102) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 4966268940) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 6862963498122637312024) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027366537) (lf 8855401024664405458996) (lf 14027366537) (lf 14027366537)) (node (lf 62129454243941) (lf 16844931098) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227973) (lf 720657309206052884) (lf 3227973) (lf 3227973))) (node (node (lf 15503646887) (lf 8634040080386325397528) (lf 15503646887) (lf 15503646887)) (node (lf 5839151171) (lf 8855491097756464660534) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919390896) (lf 1130517868967493702) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3482023) (lf 8781623039076013375510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 24740957888517) (lf 128654404042796) (lf 855775193632063526) (lf 24740957888517)) (node (lf 134152566751396) (lf 8412724189696705167388) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711885013) (lf 9150639019429028773972) (lf 16711885013) (lf 16711885013)) (node (lf 7449862207) (lf 882780298319052808) (lf 7449862207) (lf 7449862207))) (node (node (lf 117659959230615) (lf 125358687682646) (lf 999906876395864132) (lf 117659959230615)) (node (lf 12819243169) (lf 8634103141776224976940) (lf 12819243169) (lf 12819243169)) (node (lf 9445746396616225063072) (lf 1130507969201946632) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326241) (lf 104457765732364) (lf 3326241) (lf 3326241))) (node (node (lf 4228128799) (lf 8264952076524132401176) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 8855473082258443518004) (lf 1679437) (lf 1679437)) (node (lf 137454793089250) (lf 137999715483684) (lf 137454793089250) (lf 137454793089250)) (node (lf 3375445) (lf 81370840121364) (lf 3375445) (lf 3375445))) (node (node (lf 58827831894059) (lf 9150611964845915668504) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307530437) (lf 8486484160886587736122) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007219) (lf 1130525566756962392) (lf 2007219) (lf 2007219)) (node (lf 3375485) (lf 122052099260442) (lf 3375485) (lf 3375485)))) (node (node (node (lf 3288473613) (lf 128654940913716) (lf 882802288551657514) (lf 3288473613)) (node (lf 105015642742935) (lf 8412526040109193527340) (lf 105015642742935) (lf 105015642742935)) (node (lf 137453853442267) (lf 9150621006130030886998) (lf 137453853442267) (lf 137453853442267)) (node (lf 3227907) (lf 891787499989942280) (lf 3227907) (lf 3227907))) (node (node (lf 5972893717) (lf 128657893703776) (lf 1071978764487688286) (lf 5972893717)) (node (lf 1613893) (lf 8633895980591412068404) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 104461456883724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 107757106135052) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164750401552) (lf 9150404799263056248856) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436465227) (lf 9150503894947532996662) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929839) (lf 138001997414442) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473755) (lf 1071938082557460500) (lf 3473755) (lf 3473755))) (node (node (lf 11068316686594672508940) (lf 8486276978811053899804) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 52232641372183) (lf 8265096220299510841420) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 999873890375270408) (lf 2040053) (lf 2040053)) (node (lf 94568200896536) (lf 999913472794427418) (lf 94568200896536) (lf 94568200896536)))) (node (node (node (lf 29138736029715) (lf 131953610063926) (lf 122052099522602) (lf 29138736029715)) (node (lf 171531867439128) (lf 8264979109117012951084) (lf 171531867439128) (lf 171531867439128)) (node (lf 53332690034767) (lf 9150639022727563657306) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244301) (lf 855765297221763084) (lf 3244301) (lf 3244301))) (node (node (lf 972865490711134344) (lf 6346382606463792283672) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 56630687883331) (lf 8412634130898297126964) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 1130507970141470742) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309881) (lf 675621312932266004) (lf 3309881) (lf 3309881))) (node (node (lf 55528894341157) (lf 8486421091800106762264) (lf 55528894341157) (lf 55528894341157)) (node (lf 62127843418129) (lf 8265123229802647207990) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040935654) (lf 1130525564072607792) (lf 16040935654) (lf 16040935654)) (node (lf 3424615) (lf 792716001010860054) (lf 3424615) (lf 3424615))) (node (node (lf 4228243495) (lf 6863008536317934354460) (lf 4228243495) (lf 4228243495)) (node (lf 8191327264458147414166) (lf 9150593979034708475980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 675614715862499336) (lf 16712130775) (lf 16712130775)) (node (lf 126454038577176) (lf 972865486348435488) (lf 126454038577176) (lf 126454038577176)))))))
set_option maxRecDepth 524288 in
private def p38108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187c68b8147027635fc87c8d3082f735246ad816f040200a412381950d9619843448cdd00c20d9402c91631a2e051c6bf86cf0cce1ca41b280290c3e12541ea83fb1aea13fc184400780a218840bd80070cba0af412f819f23622b04668814319a51976028800703fa05ec310861f23360af4123825f033e19745608cd11552072c66b81a5196247241b2837119d643e46764ac1839e2aa630e883f0ad220f232ec1fd0c52189c30f8cdd19fa009c55490f90b4235ec030836500b22b043438cbd0cba069436a8d411b02074c0b68583038615a45634aa999fa07f46bf837115822aa465e4ac1804e004402d80d123552aa66bf8cfd0c52189c2e585c90b8216e40d28d410b3a13b46c081d31582137c6b983151aea10141ef84f51551001e0288d5b19b646bc8cd805f03ee18848e782bd048e097c67d80072392076465d81a51a7d46be31082bd04be46ba8e8c69d015d473e30f836506e2359487c8d68a39b01cc68a51cb80e646ea8e4c02700ca034402c86850d121964330866f0d3a471e0178001015d471602282090cfa1b963de86e4969b188430e8b4d14ee06f45cf51c3a37e01628ddd1bb00b147063d6869ca37f1a748dec7ad0d1146ee3459115015d46e633386eaa36f46d4693814b19e946d60a181471a1146ce0028304800f07dc10491770dc6001c013865919f61b4c0e1852f1a0546c668b814319f946be68a814319f546b63dd86989583187455f855d158146ae017917180b245c433751a987be02d28d3c7950d55469633086cb04a645ea8d1c1f3005245da8c3d1870d8d46860a180aea33f1b8c104519d8f761b1a8cdc627059d33be3de86a680a30144108817b8c5207aa028cd6f00a205ec15f8d83039e33ba8cbc7bb0e414646353917d8f7a1a1a8b0c1f11a8b01a48c9417b9a7a05ec8c8919682f735bc8b0817b04be35640fc816f0052091c69e917d018603946e080bb07de37248b78d45230b01648c2868ca32f35bc8b0817b04be35640fc816f048e34f48be8d45232d466631586210c3a04d441181bd101d465e0148195232b055c36387bb0d69464e0ab805922e21ad20bdd161048e34f48be86270b9a17046858027019a09ac167817b015e1a6432c86b52322055c03181a7199d4646695811b19dd463e3308673006d463634f87950d99462e057802f23131a648c3c7bb0cdd45e635b86958f7a1a52028c61f00a220da8b2c31907f901460288d6e83031f3c3d0405180a2188415e824704be3564014816f03f2065436386590dc645946c181810411459615f8d3d0c5633bc09a8d2b023620226a2cd3d00ba33ba0c0cd8300be33ba0bdc0731a5501468c38dc91a1601448b2883b0c4217342e082ab057a091c135819f1a5601cc0c0817b1b6a187419b883e82f701cc0bd4181804e187c05a80af07aa033406a848f22f234f20bdc0270d321a6c32c865d0df2196c8c58191231206046a2817b001d462e2e6822b047e09e40d280d1199d06060c89189030235128c4c27904f6298406a852122d5461e6da84511a5546160ca91838cce1b3a8c0c7d10f171f0c3c5517f8d9e0164333868c80a345f469e82bf00a2360a8bec13b1a55014631082bd00a6012c10486e30cb21b1c3908050a2f705bc0ca4051848e015402980510c3e34ac0a181471a16372412f84951ab20f541fd81951b5200341815179895a37028bbc20922eb01648b9c6e322e31eec342516f86d236d28b2d1650c4e17042dc8614a2db1f543cec58d0cd719ac3ce516b8bd2190c873d0e70c2145968b286290c4e17242dc84eb108645ac420831d0b3545ae6e585b90c52172427585c10a4620f41898512a2cb459431385c10b72184c421516986e60d528b3c18d047d45966e0860f1b95458e2e685c104d5458631082bca2bf18a4313861d042e15fc2ce515d8bc60bc423983ca8c2f178c2148616a2b7177c21f86128cdb19b43dc515982a212928abc0b704d545560838126a2a717a432251518132453e2f282250481450e31284a722861f028a6c6012275452e2ef864b0c25452625285db072e1da43a183b8a28f17d432251458e82450e3e18766a283026c099510d8bc60e9c215847501360f32378c625221a1bc289fc397225544f62ff84332277193c89947a58f4a16da89cc6af0e871ed43a151378bbe17f430a51358e7e1d663e78758a267177c309513187c644be39f87498f9e1d22896c7b50de144ae2fd8411225302b41f245bb8b9216ec87b42eb85d6003c38d87bb0cad449e320858b224b1f343e78796a24712843d987b50ed144862f084eb0c6a0f2a88fc46d02d144762378168a23708f4050423f8bca08fa30dc64d0c35446636387bb0dc50a76310829c8e171eec38551178e4e44563ca869ea227089c11f51118bb2139c887c6250ee644363da87c4a21717fc24751098b86173c20051078c9e186a30cc5fd0c310e1e1af8386a20b12042535103889e43e46655101888a186a87fc5df0c3543f639087bb0e6d332e6628451199543ee2f2818d09e10ffe18883fea1f312bc24850f788ee18da87ac33308aa43ce312875921e31f3c3df4537866614da877c7b10ee31f0c3b850ed83ba43ae31286df0f3e1f1a874c5d30b8a067c13550e78f5e43963e787cc982f305c615840b18a5305e2078415182d438e23e90e1873a1152308c5d70c21) (ReplayFast.packedGroup 6 0x13cc2b0857700a147b61088d1b23da16e42e685c90b8218a430e82af14ea085c56482670346067c69484ed158a147c55f51ed8c3a18841088a84a3d715ec28a51e98f5a1b2c8bd47018e02328e30e862111212b7e10785810ae91c0656f87010f9e1efc1508ca29a1f17cc24186449947328c3124cf19b120dac6c94adfa3d2345415581b7055e0acc68781c90b7217342e086270c3a2b7c5a681a9034632d41338d110c2a34a4012917b17420b2c36782770c1e1d8c4ad8d230d4203c407b8cf119e92d3631382c895bf189c16485b90b9a1704313861d0346099c30a8d2915be2e8410b818d169a14945cb4d0f9a1e074c66951e985420a4c14a821f043a06dc8f48cb519a6074c0e78d0f0352345a8f4cd1b004a47a415f8d0d00c6038413c86ff0dfa1d8c3ca86770d9a00bc8bd80151a22068c68751e99a2e073c66951e7843e0abc14947cd8f9e1f348a951e59a2a14bc68f4ccb999632d28f1c61f23c3189c314861d21f247528efc0732345457e8af820502f6189c314861d23b215ec0d991dd863216928edc1f103e6351a8ecc5c90b82146430e857ea39b08140d9515f840a05ec30e8621057a067c8af8576a353009c6b48d5f239a052c8d451d786d2353a8eac5a50af535066a08cf5027633da678c0af00e601bc67851d380b245f436a51cf8f761b4a8dec05911ea45ea8d9c7ad0d9546c635c86738f5a19ca8d7c36b1a9d468e0138059237e02d28cfc7cf0e0136960e186598da619648cf4d5782d6065a6a0c13d028634320bdc17b000e32ae31085cd0b8209ac15e42079a9e13fc6ce417b800e05ec1038d4e919f1ef433e420780a2081c0bd84f71b6513f627f84f71b490836123917a82f7081c003805102f6344427b8d2882f701441068207000e05ec29788cf1aaa1974105cd4d09ea355a0bdc051041a081c0bd82ab09fa13fc6a0820b039a466c655865d195943c62db862521e21e828cdd1630c8945962eb915322c7189487887cca20743943b74d999b3e19746dd420b82de14bc0fb81c30da619643718561041535ce27181818b6e06043b74d41840e0144106852f119f18a4313861f0c3a11442b0859d18f90836103805102f607dc0038d471a2a00a427f8d5f0cba233c6b18d6906d6051c02c86850cb21b8c2b0820e840f01440bd81f7000e083432e82071a8e35a468a83710cc319746b481470052198402c88cf80da01946b283191975198601486210d121984365819b0ae3091c15e4207841a1974028817b03ee001c10385710a5e336468888cf1aa93366014816f19a2070c3648ac18f7a1b52467c051000e05ec10682070ae214bc30f861d0b921704228851518f115c632e8d1f1a9e36c40a38371234601b40328dab06323312103c65d03ee073c2b88207119e347c6a78db1028e00a4668837122fd23d68de86ca919f187c30e852f19da23d40148d41119d23d61b58ac08f27059416745718cba07dc66c836b0a5e15c43c986610d9623d46aa8d6b8052334247ac6290c4e167430f861d11ea31f46688d4188a2344266cc1cf19d1326e87c82ce958333646698ced22c63342333c6210c3a15745e7420d800e35cc2e085c90a3a01440bd81f70c52189c310861f041a336c6a38d5f00be0dbc3338cbb00722b042d08d650b0e31ec6a08bd0958318ac31486270b9617042dc831f064616746b586131ace0f2c2c28c391386106464f46678022366401981970cde003432c87210609083600385c10b921474028817b19362b0410686669b7f1574563420d80720832560c61f00d2019402f8cd5196243e45604c9b993601b402f8cea8ccf07dc30f861d0cd2199c0348065196e32d466291030a5e31e2334c36b06de3672333cd730c42187c30e86671a9a34746ce8cd10a5e1b2c5e78c790cc2042c6df46678cd233443678d990cce33143948aa88cd3188430f861d1a22353c29782d5179e31e4182810b0e560164334868e9b331b1c36786590cce19bc3948d98a2c71b2c0a386611b7f1a2402c4db780b21a1434486590cc219bc3928d99a36600ca6cbc059060a1a246cac7ad0e49350631082bd048e083c37186590d0a1b1c02c819b1a8108366b985c10b9214740fb862b0c52189c2e585b919360c7c191859d0796184c6ca85851386083461c8c9f0dc6106432c8d530d8e33426cacd731b4a36646ab836f05a233441828d318d9e1d8c3944c9b9ae617042e4851d0c52189c2d08d30841b188430e8c9b17a206f41064d73805200ac6a64d3183ee188430f861d1a620d942c38c9b18f62f440de820d0dc6196434286c700b233446a0c10b1a2134c66a88d9f19a20dbc36786670e520c1466bc2d51b552b06036804903ee2b046aa8dbb19a20c8c3638dbf1b8a196430785850f0614a2560c06d009207dc31385cb0b8216e45608cd11aa235341918d570c2a354c1fe860f07b2317a668c16f032d2b06036804f00921b1c36786590cce1e0c3948ac11b3e0c8c6d08da50c1e16142944ac1860a0c2416883d915820c7c1918d96958336541908db695530b54182465d8c3e19720bdc62102f60af232ec3fb092905ee003805102f635ec6a48d5b02de08040148247032a1b2c330868919ba2b042e685c10cba016402e8d31155209aa560c36b1af12aa666e861f0b96170487c8d7f06e2016402d8cbd01de0c8c8b280ba8cbb)) (q (ReplayFast.packedGroup 6 0x16434387bd0d4e1b546b4852f051a05d4926c1c70012043a920c52d21e146d6070815c9b27352c15f8d2d01c2055a524c61d0aba15843338107149133460288d928d1b04342288db51ac607f48b78147004a1a3402c806300ca34dc6bc82bf23691a3608684511b6a358c0fe8147004a188434487ad0d3a1b2c92a8d89057a091c3468d4f19a2001a8dac63f1b11334612f82bf24ca492c69b468d804a45ea086d2410d1a36c4086802d0c3a18842bd85951afe35a46688145236a363c15e825f036533460f880650c3a15fc27980251b6e368c9108d5502de334416d86cb066a1eb436b81c69b6f01941b38db6a4831a346dd8067004a1874310857b0b0235a49208053028a46d409d8d8f1a760af415f824704be35fc6aa9119841e44648bd52418c3a15fc279868d1b620d7c03380250c424a046c782bd249a2aa46d192211aaa07e49204aa986be009455452818c3a15fc279835f00ce00940fd80590d0e1a243de87ad0d4e1b5439286cb249e49f46d1922119a2355293ec025060949361238db106be019c01287250e4e1eb43ca86890d3e01640f881f91afe355415f825f1a76492c9324cdd80ca016c66e523b86da48ea375c0590d0a1eec39b83848d1b11440a380250c3a49342bd857f0b0216542798d631af201940f8820f0dce1bac3d687630d961a3466880591a9e0db493dd2211b39493630e857b021a4934228862b0c4e18846c48dab24f60afc25d8d37093a222a93dc6270c52169293ac61d0af616546bc86290c4249d2926c451021a18a430e8621249a15ec2ca8d631af249d667481eb039e20ba926d27503f611440a380250c3a36ac033836300b21a1434487bb0f5a1cdc39286cb0af615fc2c084f3246e36749108cd11a9d48de1b18067004a0e2423e830899570f5406180ba821b042c083810d246e32ac684861d0c424a046c782bd048e493469d82bf1afe35a403280d103e2471c3b186eb24b315ec2c0820e995749ec30e857f09e615ec2ca925908a248dc0858d891af2019465592211ac636740f8836d1b6d49ee92c8451246e0434083810b0c4249946c48dab057a0d8c123924d1a6e0afc6bc8d6303e2472291bc10b004a1874310927d2502363c15e824704be355493d857b0afe16042ca84f3246e35fa93dc621057a091c0128dbb00ce36c46dd835f24f635a2940c28d1ad149f6012861d0c42114492c925b057a091c12f927d0af615fc2c0859509e6353c6bc923780ca07cc91b527da4b2114408592751b560d8c93e527f8b92170430e8621057a15fc12f8518a4fb00943108d891b56019c15e824704be353c93dc1f9237949661469258a4f315fc93bc4f305b549d62288d62a4e718742bd92211aea16546cf52719ab616546b2526f851a0452936ccff1a0649ae9279256a43f18fc90f526982ee3572933c68f00b132b631f8db082eb0a34297845108a607140e38cad0c760aa40ba52659a12114468152639b9211446da52619a160dac681525f9abe488492e521da43a07ec0fe8d852442364a90ecd5d1abe488490e525d9ac60dac6b7518fa31e1b5a8f2d21d23c9496e6c784511b1149666b184511ad147966ae81fd1b2505de9298d6e82eb05dc0ba90f09a571c048f28d2aa4af14bc19e52558c7e36d2929c63f1ad148760fd921ca4a30aa487852218c3a4882927c1fb051a002c0068115066e071a6dbc0251b6d474606580730f5a4742926c0cb23fd492e06592048cd319a46d483671b6949263428058a48f009401b5245a44607d46ae52439a2a49060b782daa47f0da468f517380b245cc107523da47a08041018d4aa47b35640ff8d92a477016434287bb0cde00ca31cc63f1ab90b66144828f0c720b628bfc52f17810b6e8bf819685b30b6416d90f0a47303448c55237a466066a91ac52f1ab948ce88c820e8f471f0c3d185b6a4630344902522f8c3a48b610b857a802b009400a522b851a0ae2914d171006d489e1ea8497091d005600a802ea44b0094018522383f607c46b852218a1e15fa90fc52f1b6148761018d6ea437189c31485810b3a143c6af8d751b0a07ec032820ea43312741c4518b804a471c3b186cf032a0024001918aa38f009433b86a1238d45be1b8916e91eb23d40cd47118f2a1c4290bcd7104b233f28bec00f00b245f432d52158ec61b6a907d20f1a55484e3928302a4230fbc05d520f851a35ba356c1450d591c7e3d6871e8e571c5439546ad8572043c38987630d5948361b08d28a4171a1c02c5191851a01648c8810ea413356c1468d709a0f46c40ab4cb39966341a903c5c90b8218748f5520580e602ba901c39d08fa115a900c7d10e071f0c38151ff804a018c09e8157015e470435c51fd8f2a1b628fdc3d5091e349a8fcc1c3008a1b6c3b18682a3ef0afc68b494582c204ca48ac915128a2c4404489f8922b2454043808b146524564c88091122947d60a782caa3e71d8c3324d398c4a1ec43e187c0996734e467b80e3196534e606980cf196d341e6838d39019633228f8c2d5060547be2ca857a8cdb19b43a251ed8fa21d6e3e1875a8f671ed43d94d298d1a0162564c74f0eda1f5a3a0c7c30e812b1631382ca8e031c045a6870122be345a380c70123da188415e870123da16e42e086270c3a084410b8ac91a2a47bc0cf86151a522b142918acaa3df187468881f919b2) (q (ReplayFast.packedGroup 6 0x1c943d6868900b204ec0bd868d8c3e1a3239dcd8b09563632347c2fb23b11a366c590f91a65199e082861f021a124424b849507aa0e1c01283610cce364c66880071aba35c40fe858707121cec39e87ad0e2a1c94347830900b2042c346466786c2041430f810d0922125c24a83d5070e00946d98cd1242e199c0858059244e4a12333c5c105f6172428e921b0ccd36ce0128d92820b0bec30f810d092212541c380250b8218842e581051b6619ec87e8cd10cd249740fe929500b2484c6c492551b554a56310813b1a8234cc947c25f0579484e16a83d5004a1a243d69212a4bb187c24884950b8218842e58d651aba495625582bd04be100a87ec62b0c4e18742bd8595085a12fa6d9c1050c3e04342488497092a0f541c380250c420d846c98cd11b6636246b182bf057a07f469b824704be04ec8ef8d029b670e1c012810d0c3e12541ea8491092e364c66883610c3a188416a83030e421c943dd87ad0e6e1a241c483830666159c02c810b1121364e1b0861d0af615fc2c08ca389e643f2082c2fb070e043401291d919a20dbc6c992551aa61c943d6868900b204ec0828d370cf7187c87c82bf1b1504161c382fb23b233441b78d9324aa00940868d530e4a1eb43448059020a042c09d87210f7619ec315861f0c3a18846d98dad0022011c1998ca3143643e409a4d5386de0bec30f849507aa00946a982d524b949560fe82011a8d354e1b78d529b270e1c17d91d919a249549478025021a187c24a83d50922125c1c382fb23b2334492a928506de17042e4851d0612199c390810b020e1eec02c86b51b254a3e17d82068ccf0dbc33390fd861243f41c4528586de0bec34487ad0e4a49761038308a4ab0e1c17d91d919a20dbc2e085c90a3a187c0868491092e12541ea802505aa0c0c39087250f761eb435a87370d120e2492a810b020e01646c9c2011b2549562c0856117a12f565e8856117a9489e34487ad0e4a1a143dd8737004a187c16a8aa9060613fc1ea8d49091e161c92e521b89fe1a346a44bd18c42199c5e8521783ee08046a4467d80220b541a180470cfe19f43d687bd0e4a1ce49134387821a0e1c8d8c06300b6019c30f8ceb21f233526d9c2fb0c3e17242e0861d0c42476428e8db321f234dc69e8d2d0a5e05d26d9cdab1b7a14bc6514dad8c3e33ac87c8d2e99470bec2e485c10c3a188492a8d50870f485c0a2810d004a187c1c3849509220f5424b8db31946367432e83ed1a0636b403980d301621a643dd86b5236248846da83651b5643e40ae8d36a363340c0fd928f1a9d328e90b8387051a0cd46514dc18d3243e43dd8d3d19661ad40ae4db38c3e124424b8145004a0d9c1b08dab21f212ac69b8dad01c600dc8d8815c870f485c0fd8145021a009430f80590d121eb434e8db3070e4a246ce865d1a06125403983d507da02c40698dac870f36cc90b81fb028a009402c86890f5a1a7434287bb0e6e1b8c155810d0c3e12541ea8d0b1b3235341c392791b3a19746814d998c3e124424b861d0af615fc6cc921a9a17187c24a83d5004a36a468583ed00e602c40698dc09b33081430e92730af616041c443878c3e04342488497092a0f5490b81fb028a009402c86890f5a1a7434387bd0daa1a143dd8737051a11ec30e8d4d02de071c19992791a1649dc2ba8581070e0e44682cd991a0949de01292769a1736a432e8d0aa4f30514942524f804a187493c4db3a42e07ec9279289028a009402c86890f5a1c9434287bb0cde4a4c93e84f51b654a4e012800500654a26146861d0c4249d62978890a49f485c0fd8145004a016434287bb0e6e0a34086861f0c3a493c6da857b24ea12442c08dab24bb125c1c4524fa42e07ec0a2802500b21a243d687250d0e1ef436a86a7021a493c6a95227804a187c18192270705485e086928924ba4a4c1018145021a009430f80590d121eb4392869d1ac6485c6af865d19f6125403983d507da02c40698d66a42f0b546a9c0250c3e4a526a6c0250c3e353432e8cf9092a01cc1ea83ed0162034c6a94d7d804a485c6be8cfd01a602ca94ac49507aa0c0a946c203028a009402c86890f5a1c9430f8d631a8e4a546af865d251a33ea94ac0250c3e0b5427f830b07aa1252949c10d251235ba946c49500e609641ea91a2a5130514012861f0c3a124424b9289244215ec6af928d0b0247c439087250f761eb439b8689071201640fa9270a513187c24a8145250e4a2c944928d0cba0fb46a38d6719f64a46069928f84b2462a946cd5f06ce358a945c1f503fe3522944c145004a016434487ad0e4a47c46af861f092a0f540a2865d1a8e4a1467d51f18c3e12541ea802523e2358a943c61f092a0f540a285c90b821874102857b0afe146432e8d631a8e49c467d81ff06be4a1603982592345492e6e481fd06de009431080590d121eb434e92851aaa001c15e82bf048e097c684cd3b24963422942c1fd06de00940b784ff05b51a3631386290c3a18841b985870b4215a45ea410d8d1a043402d8ceca50735546e485c90b8218743108da324ab14740bac4ff179d0436086868d1b9236c41b580250c4205d46c78d6903fa49546aa8007057a0afc123825f1a7603848db91cb24c94956086868d1b9235a40fe817b237b009431082bf057a34ec123813b237905d6086868d1b920dac01281450406) (ReplayFast.packedGroup 6 0x14012810d23ca016434387bd0e5a3424696cd5d19a232cc6c44d09800a187c31088890c7e483a086c373000a18ac30f8629021a33841ad8d8919ef0d0c44d410d8c3a15fc2798005004a187c3108889021a0ac402c4cf1804a3422103c02519e207f402c86850d121eec3d686b50d3a48c41034cf1804a33c46978cfb23a21ae2659c2d524ad2aa60828621057a097c12382ab057e4a540128d2f155233ea5dbd24b1ad1081e1038cf69553032c90286990f7600de33780368e77187c3108bbd09062eda16cc52f05b21cea1c1c6890f5a1c948f84201828a051c6c7410d8d121eb439286870f7a1a9c554927d021a3622082c5cd0b82188408282bd04d608046598d0b23b219741c14d0b80a245bc1b586690cba36c2659c37321fa46fa100c105000a187c30e8d2d0402354431e8d4f00a223442978d468403041431085c10b9a0af413582bf000a187c2e4922f00a2080409d8d0b092a0fec6598d3484030414917820100a134b608282bf000a18ac30f862706e643f425d8d3b1a5a35546a9c49d119134ee15f8d0b0556187469d922d19a135360128d528403188415e8247004a080402c86850d121eec3d6866f0d9635346a9c0e1005e000c0ca4d3b8402009402c86890f5a1b2c6a68373057e18ac31384bb1a7646f46b44d4d8c420af412382bf004a45ec6974d3b804a080402c86850f761cdc002861f0c3a1274635855d243123d647a80589a17051c09d8d3a9a0b07e48bd4cf19a5e081e24e91b4820b04141038d8b000a18f4671ccd119c6362216cc2d91781338e30f861d246a2342659c4ff0a3a233231ec61d23dd081e08280050c3e17342e0861d028a081c31e84950922477c24b8cb30cd219741f6826f24c2338c8d782590ada2e12671c02d0c3e36f46e08d0a99670bec334463d870645bc6e4836b1b610e0e30e857b0b2a36ec1b48daa840f051400280250706477c91e80590d121eb4392869d040e354c6a68383020a0514012800523be48f402c86890f5a1c9434e82071aa61a143dd86b50c3e124424b849507aa11ec01692791a0a43e4255863d0cba33dc659815c8c7b34d46d080e302b2046c67142078c3e12541ea8025040e342a1c1c145020a0e0c002861f0c3a188431e9253051a487c5e0463d800a187c3108d9f1add0e0e30e857b0b2a35446b281ff02de493a03bc16f1782044c08a81c10a6218f403c807724a10416678838306ca0d7c0828db487070e0c6a58cf1000a009430f8495092204141ea8497247a33446c6861f0b92170430e82fb23c613fc28e872118f21eec2ae91d4a4371ef4396438399e200141c1836506be477c6da4383828a33c400280250c3e12541ea91df247a016434386890f7a1eb435386d50e5a1c9434e91e30706342c6a6865d24f249b494643838c3e12541ea800523be051401280590d121eb439291e30d0a1eec39b8491092e0e0c6ce834319c5478e0128206a3bf187c31092871b3f0a344444cf1800a00948df8d9f1b1e352c0a38d8919e248f466880590d0a1a1c3dd87bd0cde1cb4949873a99e318742bf84f31aba07e467851bf86c60d7c6d84d9f9b3e48f40a2802500b21a1c3de86a70d0a1eec3378145000a00940bb828d2363045400080329b3f051400280250c3e187431091d90af615fc2c084f31b3e35546a381fb051a0164342830d0f762edc39b84830711367e0a281ff19e3009402c86850f7619bc019800305b51cee92b8d5c8ccf356427d8dca840f0bec181830905aa081c6da43878b9a170413380be821b0514002800b05aa04541468d62800b04348d8810d0c4e46fc39d8005000e478c16740058e7646fc00283871b0a35c4910924519e2199a39dd1bf0e76001430f810d092212541c3802d0c56188433d91df057a097c6cf84ab196603fc3f58135020e1f726cfc62b0c4e367c1f684bea3bf081400291bf0e7649cc1c38cf1243546fe8ef91bf244e15640bd5227a37e1cec002861f021a124424a83870c5617342e086210cf643f425582bd04d60fec05b8d351b42338c09a80e302361f728dfd1df0ab20e1c67891bea3bf1cec30f810d092212541c38cd123be1a3464dc61f0c4e326a8efc62b0c4e18748ec867b07da15ec2ca84be8e77001430f810d092212541c3873b242e33441b291df000e35c40fb8666a3bf0e1c086861f092a1244002873b242e33441b2837307aa18ac3138621244e0af415f824704be4a54680c4bf07da357c68081fd23bd489e1c3810d0c3e125424880050e76485c66883652437487433352178b8218842e592211b0a0af412f9213885a100a39dc373021a0e1c39d8cd106ca46fc87e817aa3ab1cdc1c451bfa47a199a87ec61f0922125431585cd0b82189c31082bf057a12fc1f7826a9b1b361432e83ed19fe3634039814301a636ce02c91bf01611cee082810c8d1f0dcc346c6270c5218748ea4667800a043430f8495070e00946c2865d07da33fc6c6814301a648a2082c61f092a18748ec830d0afd0016086861f092a0f542488387004a0414333868f1b663344003836f1ae21cec34681f70276038c02c86850d121eec3d6866f0e4a00c400283029b670bec30f810d092212541c385c10c4e18a430e85cb0af615fc92e84f30b4a478c2559295080649fc6b892231b6e3622347c667020a0e1c08680250d1e33441b78d53242e)))) (q (q (ReplayFast.packedGroup 6 0x1de0ff8d468017001468d863d000a348400280770016015e9108d1c8017187431e800b0afe13cc02b81fb000a1c04012862b0c5218846888d1f06b60d7c19988830566490a03bc61d0c7a002c2bd85810afe13cc02b81fb000a00941b08d51000e016434286890f761eb439b8725246e349a033d1970cdd015e0028d14800f05346934005800e3374002800700b6018c15f8cd4800b001c02d800519c100c66a58cd10c3e17242e0861d0a3a361427f8c78800b188430f80051b3e001c02d8ce1000e016c03180671b5a05dc018863d169900c6003800b80ce016c6754007820a00c40bd80310016001c082861d0c420af42bf857b048e160403b8115033e015c64d82d90706475c6aa4383804a446216ccd7906d235fa03bcd651ac60da464d8d6880170414018817b0062187431082bd0afe067c30e8105001601dc0f882d90d1a15ec2c08025193635540a3917285b3002c03b81f10062188415e8247004a18748bd86c70f761b8c92c42078b0215ea03bc0310c420af412382ab000e009403b922104be49741038d5e80ef002c08280070062359430e857f09e6188415e8247004a17242e08d47193614648ed88f50cc246da01bc02500b21a143dd86e30c3a49dc56f4031820a2d32005c105001605ec0058007020a35ec012861d0c420af42bf8d5b048e13cc01892731a92326c0fc8d7f028e23d2018cd790c3a15fc279802505f60b5493f830519fa1c843dd80d1006d002e0828005004a35c40a2800b1b06080c02c86870f7a1a9c36a872d1af249ac6ad400b820a35c40a280070062002c9394031820a35c40a28ca7000a009430f861d0c424a2c6a480590d0e1a243de87ad0d4e1b5434e80311aea35e41c48d5b241201dc6bf4031820a35c40a2800b8016356a003c1050c4e18a41b980070b4a0d941af8db50c3a15ea003c105006205ec1b981050c4e18a401885a1000e0014012861f0c420b648f285cb028a016434487ad0d3a0e0c2c3863f178634ec1468d6709290e0e01891e5004a00141b981050c4e18a42d082d90b96051402c86870f7a1a9c34287bb0cde0e0a31cc587041d172e30f861d19a235742c385ca8707483c1c142d986e6041431386290062168400282d88713187c24a83fb07aa0fb46be4115820a1a32003c373020a001430f85c90b82189c314861d05f600c42d08389000e014428e8115021a352427f855d18f10e261b981050c4e18a401885a1000a009430f82d9071205141008cd1092a12442c3811507aa125c65143898062001408283730c4e18a42d082d90c3e0e24668858711a90e2601891e5004a016434387bd0d4e1a143dd87370cde001408283730c4e18a42d082d907120a341c143898c3e35bc2c383890c7e125c2488d68822b161c0864031820a1a3a005c025020a488c02c86890f5a1c9434387bd0d4e1a143dd866f000a482408a800b000201cc1818031195633f22e5cd890a5e31f21c1c005004a46c216cc61f0c3a18849048d83178215745e1420785f635a46b18cfb05aa46a41ef86a30e560c0a086c61f0c3a31f42b48c7a820b001430f861d040a0414086820705b2497c939838319a215b44684383800a0e0a16cc20705f60d9c6d5863d0cd1081e1b0836506be49ec6da410d820a04341038145252a0afc33d8200840f04340828205000a18ac30f861d0c42081c16c82bf057a091c12f927300a2172c46881350a5e206c69b811b19d1172e6978cfb019601cc8ff811b19b50b66103810d020a0814002802524e6487402c86890f5a1a746718d8d05b20e0e30f86211b3d0b6631c8d6e840f043408280050c3e188417d820705560af4123825f245e01441c1807305b22edc24a925d07aa07f48d142d985f617042e5847b080a0b621c1c207020a188415e825f000a009467d81fd1a060164659921b0d0d0b6630f861d00e60f7c623856f2345081e0868005004a081c8f280590d0e1ef43968d2d070604346848207840a009430e857b0afe18f493884f31b16335c0fd8d96821b0414002861f0c4204340a28143252a0afc1008cff092a0fec4448d8519c23624081867c821b0dcc082862b0c3e189c310810d05560afc15e824704be0b64103873b00a22aa424a849107aa3402554c0251ad233c40fe91c28e77187c9108da3092a485c248420785b204340828621057a097c12382bf05560dcc002862b0c3e189c23d8207097633449108d531a690b6608681050c420af412f861f0b82172c17d8aa905b248bc92584952426124216cc10d15520bec0828621057a097c12382bf05560dcc002862b0c3e1704313861d0b9611ec10384bb080a334439d857b042a23440de8836821b04140028025021a487402c86850d121eec3d686e30e6e1a7416c8ca919c63636002861f0c4234ec24a8d9f1acf0f540128d5f07f60fb467d8d6700e6034c0584d3b8c3e18743108d691b920a348bf8db0995348846cc8da285b30094082810d243a016434387bd0e5a001430f861d0c4234ec6848ca91aba334416c8d889a770414002861f0c4248846c28d9f1abd04360028025021a34ec8f280590d0e1ef43968d2d07071a243d687250d0e1ef439686a7000a009430f8d8d092a0f541818383001649ba6c6c0051b9235a46598db09a77354469d8d8e9aa3009430f849509220f5424b8d929a7735a49408db0821b) (ReplayFast.packedGroup 6 0xb660a281ff05b2392c7c58ed101a2016c8c542d983fe05140598f831c86019491c40b383fe00a40a280b3245509be31782c8841740fc8488e4d1f1a07cc03280d1040f050c129918a821b093c1288f7a80ef3ed47e28e131f863dac0ff825900ca03440a4918a80a3001c31082bd0416001c2e085cd04d60afc31585c9026a01dc38082070cba476428e8051042e187c30e810d04de18740838a49149509be30e862117a9081e380861f0b92170430e82170352002c28a8051040e1144086c10d0ac231e2103cd551ad233b46a18dc503f2074c27b8cd880ef001c2e085cd04d60afc31585c9026a01dc32e91d90a3a0144695852f1a8e34bc66d8d5f023613fc41040778c56001c15f86210c4e18a403b8d0d1a4e34546958cd30c7a0d6c69084bb093a0d0c5d381bd04222a3a03bc007057e187403b8d2f0a5e48b402840778c5604d430f862100ee114440d88890236336c0de8211106d01de30e8d6900ee081c676420d8e2a1cc2105c007057e082c00382bf000a32dc65a862b0c3a04d4658811b1045082e0028cbb196a32dc315861d0a5e333c09a8cb1040f15ec08d821523322022100c38d06a906e63dd86a482ef003c8f986ce815f01bc06280ae80ef01dc6b4400b8c3a002a003cb4d02ee001c00281a7196905de0bb8007169a00140d38cbe82ef2d3400381b902ee069c14680050c3a18846629275199d06e600380050372069c66241b9800e05dc0d3828d000a18f4663862b0c521884658835b0686220a0bbc007000a069c65d4175861a100a08ad1d3038d041622990f080ef14bc6e440598d160162003c0071699015e127922a80a71c349154031888e12fa003c5c90b8218743108053000e34ac0a28143040236246a58d5d19a233fc32e852f0a3a361401884ff02162f3a003c0771a360524003805719e901de0a28143040233fc02bc65d23b1014e02985cd0b82015c13780771a56041408a8d891a96334467f852f04a601cc0b780290c3e18745c2925b092a0f5405a869f0f2a1b340ce84f71b2104562e685c104de05d4127811482eb0a343108866822b094467c410580ee34ac2e685c100ae09bc02980050c3e32ec6ae8d631a8e33ec6b7825906d60414929849507aa49e418c8d6500c2336a082cd6f194a187c2e485c10c3a18846af851d022a2d245c18b9d05160a14229863b248101de2e685c100ae09bc31586290c7a05d43808d1b1a3e344467a8d2104b201dc082417580ae187c30e817523b215fc0bb830d092905de31e85cd0b8209bc315861f0c520d6c0bb8d8924b6362c67b8ce082ef187c30e8621051a219c44488911106499419982591a9d05d631e85cd0b8209bc315861f0c5218746ae8d631a8e33ec12c887d10ea01de1ad833310d1015e02b80771a5605d4103805700ee34ac0bb865d02ea06e46c4925b19a214bc18c8d8f1a6618ac30f86270c3a12ec6c5849d18d506e632e8d2b03724a2465641b98cba498c18c8dc90c56189c0dc417782ea05dc103c0ef0b9a170413380b882ef17042e4851d0c3a05dc6c48d4b1b0a334427f852f11dd05de2e085c90a3a18ac30f8627051a05dc6a78d9d1b6a13fc31f8bd11b62124424a83ef037f0e4425f4177851a17042e4851d0c56187c313861d0c4205dc248849507de12fc0df852f179e13f410541bf8b82172428e861f0c3a18846ac8da91b9613ec5df8bcf06660e2c5d44177851a05dc297863f250505de2e085c90a3a36a46e4845102ed06e625d8dbd0c3e1884146863f177a127469e41778c3e1884146863f0cce2efa0bac0050c3e17242e0861d0c4232e465f8cc5199e0a342978bc11996197428e8175198101de02b80050c3a2b148ec857f0cba01dc0bb8cb480ef0c3403b4177800a187c3108ccb1b3e32fa059d1e90e1d01de077838680af014c002861f1976358c6a3802900ae35bc1b592690cba12546af83d505aa045418587290ec606a43678d571a7d015e0028cbb0c3a2b1407791d90afe0c3405d405380a607ec0fc8d4a80a701dc6ae400ba40e15da002c00b000a188415e825f00ae187c6a091b702ee0afc8f04005816600146888d17000a015c02580530016187431081771a2a0af41238207070502ce02b800b000a17342e08621057e0af41358d0d0282349c32e91d902ed015e16c80570c420014380861d02ee34540f881bf0372345c2bd8215105d015e005820d0c420af412f8247000a347c0bb8cf501a202cc68b91c906ce015a059c00b0c420af41238005004a187c15f863d1a1a34841af80590d0a1a243dd87ad0d6a1a740ae80b3092e12748fd420d841a0b660328063001600148fb8d0c841b08340028d1103f23452106c2d9000a347c688820d06d20d7c6938c9b1a410836002800b004a188402c86891a2a1eb4365820d05790b660058005004a17342e08621057e0af4123826b1a22343416c8059245e342a16cc6850d121eec3d6866f0d963532005c0050016346a01bc0252355002e0bb800505b2015c16c800b2516001430f8d171a3a34440328037092a0fec1f68cf51a4605249484037800a34540b78d1700ca001c693923f006d0b6600580050c3e187468b8d1f03ea1a342bf84f31b6e04fc00390f91a19002e0058177800a34aa08acd6f09fe351a005c63d000a3484005863d000a0416315861f0c52334c1ad8cf71a3d)) (q (ReplayFast.packedGroup 6 0x3a3c00c811f00892ede0b781f102d219f40e78eed11ea3a3c259820f0dce46cc5d4c195174f091c03b44b39d0216247738323063e12cc77483d31dbe0ed43f84b4d803201125a4c0eb15892b7e1c685a4958b23d47b94aa9a21e1392525c36d1a51292627d83088b770bcc2a885bb09d523d612986a5231a1a8a3e7c16f0cf91f2e34086bb02ad11fe3ac847f08a91f2633992248eeb1dd47f680691d76046c001c1cf03e24714001867c8f8f15240f547c5803605b48fc477580a63aec02f81cf03e21dd479a811f003247123e1c2770fbd1dd675d87c31c62004402f81cf03e208243ba86e68f871f0c806905301ea017c0e781f1058619f400191c5022e05a43ab80a3014210e40c4904f0c1e210a3e1c05f039e05b433e47c1a44a462435147bf8c9643fa3d2c2c30c6d1e3e0b682370386060c0e2c6c30dad014e0298247038a1e943c747bd823e1e523d2c7a5058d1eee36d87ad8e6e12823d2c053038a1e947618265048e1eb40d947a1822e047c79c80e90f411ed639686da8f5b017c7de906d028a07cc014800701de42043d5907709f61dcc2bb836120fe41ec257826f05b11eae18c907b0b12083c37180bb0e2e0fec3d4c57720fd1e960e281f300a6091c0b787a51d3e073c136c26d03851e960b781f304da1e923d3d1b30d491e960e381c3051a073c76c47a1a2361e7e05d860704cd12ee0cd84bb04fd1e5603885a08f1f42447e1906103f60a340b781c704db1b5c8d9819484cb09942e3826c8f1341dc16884fb03361e1669883048f03162410786e70dc61bec38b877f06c241f418d90768eff037c3bdc60f04fd071602982471f6a40fc81b903d051a07ec75d81cf038a1b6438886a68eeb19cc019400183f6000216dc02905b51dce01488f48b4307ec2d0476d8ca644da3b5c47722391d8e23a911e815f04f4057476183f233623abc5df220100ce0128032806b009401a44e58bb213920cac02903290c1e0158306860b00ac182430380560c0a185c02b06150c260158308833300a40cc419d805206720cbc029032d066e014819a816b009c05a40b1804e02c23aac37b069108ee2ee823a877b176c1de43bb8bb60eea1dcc5db07710ede2ed83b689cf176427344e18bb21382271c5d909c517362ef85cc8ea71ed43d2407b8f6a01ea3a7c7b50efd1d363da874c8e8b1ed43b946d58f861b5232fc7ad0cbd1cf63d687848e771eb43a946fb8f5a1bea361c7ad0d851a5e3d686968e2f1eec92446578f76195a384c7170e111bde38b86f68dc31c5c37046b38e2e1aca39bc76d0ed51cd63b687608e671db43a747318eda1d12396c76d0e691ac63b686b085bb1e7c16e47258f3e1e3a390c79f0f011c763cf87328e331e7c3ba46658f9e199238ac7cf0f111c4e3e7877a8e1b1c543ab47018e2a1cf237fc7630dfd1b163b186c48dfb1e543aa46e58f2a1bf235dc7950d75196e3de865a8dbf1ef438e46c18f7a1b02312c7cb0c491b6e3e486248dab1f0431246d38f7e1892367c7c70c491b2e3e286248b6f1eac2db46c78f5216da348c7a70b6d19963d085b685bb1c6416e407b8d2201ea007c665001d198e331800e8cbf197c007465b8cb6003a32bc657001d1aae031802f804a00ba353c28d028a07ec15c46a580523412351c073004e4682333c13b0ccd1a7e2fe915a8c2f17fc30b461b8bbe186a30cc5df0c311a762ef910689db178427642438bca090a1e6c5e3079914fe30e853e88bf187c22f44618c3e118222ec61f08b913ae2f084ea89e3178427844ef8bc213ba1e9c5e307a50f3e2f183ce8797178c1e543d18bc60f4229ec61d0a79150630e85408a77187429d42418bca0902122c5e5048918562ef86148537188414d42998c420a62231c61f08c51a662fe914a8d1f17948894005800a3322346c00519891a2e0028cc08d13001465e4687800a32d2342c005199919f60f88da480a7014c0d9402f9a0e00ba33dcded023e376a334c0e90171199e0388119021d19863cf86de8cbb00948c7465989fa055a156c16f005200cc33787bb0d8e1b4c8bd82ad038d18f60ff863b82de015e14681c70daa1ef4386814500ad014e0298077058d15de1b1836d0aed173621985cc8c2741dc18a90728b9b17fc30945cb8b96046c08c8e808b973ab408f8f1e80030a340e386db0ec61a0c2d08001008902ce12780b28b430514146820b8416043a28ec655059113f635d86b70f2a1ef436c86a724990e2637286d480ef03bc05c405380ee014c81f909120da3e340b781f300523b640e781c3234a1b5a029c3891f8640f48308f8b028a0a340ff816f04b2014a1c4c51d07123ef47c18ec300be09640a2802903ea13f406a907d06460c6c840907b20ee0d8427d88f48aef41dc18c907a871307d40b7857707123daa2bbc16f005207d412c85a104b205bc01481f5051a15dc0e345a19d3e073c0e18577a3d21b5a28ec1f5206e3ed475d828d00be073c32c81c489fb09641c386990d3e1eec3ca86e30df21b3401481f504fe066c25d806d20f60c8c83e860f210112ee107852321010e2614681c70dae1eb4365802903ea04348bd4387828a00a412c920480a7071c36a87bd00a50e0e25681688417082c0e342d98922124c1d58460841747f4355407780ee082c0a2810d05b240f481b8e311ef607d403280d12456471c1b5c7630e25) (q (ReplayFast.packedGroup 6 0x1dc05d824707aa1a94368872b01620c2204ac0c303f200a418d909b01be3d0c334824701761a941fd9183213a051c694406583f2019484c8319213e425c27d8d6b0da202ec395809480cb019405d40ef83f200a40a180d504a6426c35283230636460c84c920d212d00760298fc3207a007472580ef1fe604ec1bb8ed081df4184077805b1da103be47a8f8b02de07e40148d77248e19bc338919d119e1a543528d6b048e095412586691e8601c40098657099a3b4408f8097008e0e6c170869105ba02c627d909e803b014c0588ff3207a418400e804f00d603ba00ed03d1f863fcc09d8ed1023607e484f801d212e13ec8ca8d6a803b0c6418d83152132426c849849f068e00740ac8047119e1ada058c05320c240f4058804f03e73b4403080efa1320c7c077909281e7074c3c740ef83f20c6484f8b49212d02c60299061207a3f0c47a8f8b01de02c402a8147213a427c03b82470d4a1b4439580bb07aa0fec5249096816303bc0fc802900ee091c35286d123061cac694909f017602561ea806521320c7c18c9093212e0b4427d830680cb0d841b1909707f6427202cc01f046e0252029c775005207cc0588fbd00a6030c02c8e4300ca039c068907d1f063b0c05d921100220fc483f9077028e48ea02cc0c31f7a07cc02c8fef00d204ec07280cd20fa3e0c05d80b924220fc4123907f20ee0db45de877280b332947de81f31d86016402a81431f062e9c840820f01e641ea107c31f06321e2483940f383e6162410786e70dda46cc380819b070a13ec1a3861280b33b0c06181f3005201647c18ba7210203cc3d5907681e7358c27d877306c215dc83d907f095e05a43bf90f880b307cc01480d520fa0c84839908106460c6c83d9077068e2f52029c77501623ef402980591fde04ec0798e431d860dde008811b0d5503ce7f78fbd027601a40f982ab1d86046c0ab86b90d7a46cc37d91b909763ef47f7806903e632a45e88f830276046c0ab86b90d2e1adc4678cef00521ad438b86bd2372083c10481db01e6091c05c40f3823603ac0798f3920fa01c400c8667008e025c3838377076a1c741a44cab979e0a42654c13b00d246b435a815702363b0a02cc0b100b2329602f8ec2977b13ec840405980b206ca3bfc46b05b11b8e16e86908cfb134c29f405980a61dd40588fbd03e6016402a8147028641fc7c180ef0cfa19a4123826101760f541fd90770f02066c69883088cfb03bc0f98f39210201dc12382610f02066c366919d0dca1b8c10785890efe41ec2b1c32320f901660588ec30eea3ef402982ab00b203bc07a8f830ac63ce202cc0b100a61dd47de81f300b20c8c18c907d20ee420430784fb0cfa3e0c03b8261227627244e286a389aa146233ec2530d4646340cd40598162014c3ba8fbd03e641ec33e80590cd2091c13080bb0f021dcc1b087ff061a41da3c0d08109f641dc18d907d2276183c402405983e600a47c182530d461a8488a918300b2066c1b0908109e620043f390770b120c3c303826b10061a0e2e885430a7d19f683d8ec31f7a07cc01482ab1e72158c7c19081174e1e022b1c019023e01c46b081f304a61a8c34d86a1119e1a546779183008a025404b8111021e06540cd908103b608c41cc829102e613e45de40b18eea05bc33e8e9f0eea07cc01480b100d204ec2b180c301ca03347748e8f017202ec908824707e23bac35286831dc9158e034813b03e600a46528ddb248e19bc33b919d0ac61c5a652cbbf0276053c6528ca7822e172c0758c9a994b01a40f9802922c2055c35c86bd2366158e8dc8d6b041e13cc2c085630afa3bba651c0b90176484412383f11cce1a943418e58993702e4050824704562ede5db86a497ab16241b086ea97a3094c35147c583a61f12333c0710cce025410e82908eeb3ed43ba90368cc744543314bcfa33e1b4a5e1c4fb0ec12ef638485b6975318b41674b4d818600a407380d11ffe3dcc05c80bb2422091c1f890010d4a3fec3e7c1470d07460c52540b1816200b40d940b18eea05bc05886831d5a19f60e7805f0cf91a0e0f88683009e01b402f8ddb1dce0c7c76f8eed06322ea477286d109f60b4439583048d0705bc3418b4d1bb51a0e06181f117862ef418f832306321f3c0e78eed1dbe3ba47728ba905a2035427d86d11d1e1cac34180ba978707c43e781cf1dda16249198ba982de06545d482531d1d2ef60b78ee7169b073c33e4b4985a213ec3c28d6a8d070f5418344b38052050c12980d50d4a3ffc8c1831b1a520d847fd40b18eea07c4058804f00da017c7738ead1bb62efc7768ba9063e1b4476f83190e563b9427d82d106090c062a481e881631dd40b781f101623ab470f81cf03861b5c90a91b30d0606541238301169223d405c8f7286033ab42e58b4d1e3d02c60b7802903e212cc6ed81cf0ec2070c27986d7242a47048d98683032a091c5de86691bfe050c03980b11a520f54180830f1cb12ef66ed867b169a37b2259c1f1096603d45de81cf177e3bb43348ba9048e1b348ce86e50dc6083c2c4827f1dce183c1918ee8977b1f7c3e38800976f1b343728278896707c45de8bb70f9e073c5df8eed096648cc5d44bc1872216925d4c16f175112ce2c084b30b123b9c09b876b07252ef60778bbf039e2ef25dfc8f51d1d2ef60b781f10386485434188f51dfe) (ReplayFast.packedGroup 6 0x4c02d8063009a00bc00e8ead0c76016615f8ed880270004017801d0026384c0328fc51d3e0174089404b89be0712009c001005e0074009804b00b20afc08680eb017206a4105c25d047e081e05081c7814a05ce23a81348097012c02ccddb00ba0afc70f404b82de012c0268029057e172c0b9807104160a3c14481a9038e01746728eb3003e016434981b9233a195c08886a51ad60e8c2fc84cd21e1071e75680951fd5066e0cd805d00d63b9a0cdcead00c23ff2086cbbf00ba2b12022c7530eba1152009c013005e05bc000804d008a013c026810d1fea01ac856831f21660c648548b49215504360b7804d00ad004e009801d005e05bc000804d008a01340d4810d1db2408c85980610036074c0e290ad09be0c7c854410d82de0a340e386d72366043435282470cd105ce78f805d1d01004e017816f003a0004026801301ea06a4087c63b1e8e3b6404a902281eb39343ca8dec802703d40b78057002503d607a80b31db101e60b7804580ae3932009cf4702323fd2000c001003a01e40098fbd1d860afc7f7801582760dda009c07900023ef4017801d210241b40ff824f002a40441038f83028a358410280131e723b0c00892250cde19c40dc919d119e06540048173008a043c14290ec82e7046c7f787a10cd1004e0ff824f002a05146b0820500e2004c912866f0ce206e48ce88cf0d2a06540cd817302e213e4761811f021e04440228097050a0e640ee86e10b6d00560b58015230e065203cc001005e007403c827f1c850b762e1861484ff3ef4761827f1f0606a4808816b057e3fbc09d811b02ae1ae434b91b300b23ce407580b9048e09843c0819884ff06a4808816b2102094c5e886a123061bfc0cc84fb20ee0c6c3bd907c8213089411f40798002390c00e8001005e3ef48368079049e05140ff802902d606548c18d29049e07fc0b581950d9a44541c38f830dca09e413f823721023ce430780eb20fa48443d4405980e2016203cc1a9202100060178001021201e2136cbcf052504260b781f90cba071c14192470cde467413640ef8de208ea03cc00100f200bc7e28e9f00224894337919d0d0101e6000802f03f205bc014807901de05143338d871db20044912866f0ce246748e788cf0d2a1a946b581c7048e17e41478103021219a402386571e8e133404b839b05c21a4416e84fb21650bf6162863681df00bc00080ef00f1092e2a3853e81df03bc0598ed906ee3fd2077c1f902de00a40598d871db20044912866f0ce206e48ce8717119e1a543528d6b048e17e412586691e8e01c408f86570222011c04b84cd05fa0e8c17086e280f307e40b780791f1a0a340e386d70ce648940088e8e80f307e41034001805e007400080ef1c2601e47b581f9035208447d88e9f03a602543ef80eb1e1d044e15f8faa80f33a7c129807881df044c15f8e1f1bb6046c09d81f901de055c14186b9236609b62b886a483071654731411383f2060c15f826d194e1f140d48feb0276044c7f5426d857e07e413687c5060d11fe26984ea860f06a447a8f7684db046c5624183977e0afc756813b194e044e01c80b9048e044a000c02f003a00047e280651c25044e0ab87a70d7101e603c81f902de074c136407983523ec2032c1f902de3a7c0d48fb103a61b42000c02f03f205bc014801d00ca19ec3338183060e330c7268e1f051a168400084fd038e01e40ea81590db22b048d3920b0da611fc089430783f21f1438581f90f8a06a41838fea830707e40b781170236172c70f8ff5051a071c36b91c10d860e1c7b980eb035202847f5822b0036074c0c1467b83f205bc07a867b1c9a0a343de8711038d19ee0fc87c50e1607e40b7828d038e1b5c8d9810d0eea01da07ac1f902de045c08f80f51c9a19ec32cc28d038e196436c40f58c7a3d1c07a88f519363e32086c10d0d491c4636c8ded0cb31c4432c4775848e1a92385c1a92045019601781f902de0192368c1c30dae46cc340c24f0d49199e0a2813b1fe9019602b8ed8805f00747da80651c623aec33386d11fda04ec340805b002200ba376c7c90d711b4600e82bf0ccd16662cc85970c6d1af602d86b780224892340c11b057e3fb2333c0651c623aec02d8011206e3ed481f8667097619bc91246679f6a40dc0328e311d76016c008922502363fb408f8f35207e19bc38586598d4e091c334810c8c2704ec35544bb851a07ec0dc91cf097600240e344bb851a0514087430783f60a340774185857e40fa032c01d206e01940c242558f9601120c2cfed1d7601747da811b027606a4806816d0036074c82980450cfe1a0436186bb030a056426f904506420c7c826849f209d07160b681c3038a0612107c57d0af607ce26a853e81e7109c1d3915c81df04ec32c40b185a20c0a032c01d057e019204ac01901e5019681b8fb5003a40fc75d805303524032029c145051a07ec0b6801b03a6071c36b8ac10d86061482984df208a0c5418f9049209a00ac030836124150076029903d1f86418401481f9003a030c0328e4b01c2039c06880db1fe6426c7c58f430cd23b4412392110176016c352909d07e2460c0a38a4b212d019681e8065009e07cc8304065818640f4830816f03f201947f9813b01ca033484d8f8b242202ec84e83f1213e425c27d836d05b5019681e80c301de3e2c0328095212e))))) (q (q (q (ReplayFast.packedGroup 6 0x274120479588da019a3c7c46d07951e2630087858c9618523c1c55d0c851e0617984ea8eff44e41dc477b85ea13aa3bac4eb05be0eda3b0c3cb0e57173c27547118592185415585e70c851c2e1d483ca8dc7193c31b46d98a8618da368c3cb0b8a44ca366c4e10d8b1d143c646c38c9618da360c54b0b491a86367866b0b211a5639886da8d2717fc89946818902129233ec46707520f3233dc227053919be3a0877109c2199e2d883b68cbb0e5c3a083b68487089c12146598bae1b5231ec5590c8118ee269857e8b6f19042d0c5590ae112ce11284b28aef181c13445718ca6085c2ce456385ea14e61d383ce8a4f0bd41e9450d831a091225ac655096906fe32881be8a0f00e408044fd8d9e1c9429c44f9874e0f3226fc651097b153410b8ade896f10e41e544b38c0e02dc13444598caa0fee2f2863687e3194431b43a389a614ea1cdc65502ca0b2a1c3c46b08b90dae21a840086371d9c25043078c0e02dc215840085c30bd489042db80720cb215cc75d055b1d0c1dc428f8ca6085c16742858d66189213fc1890211082e1d4845c83f710e425a419b842a0b3a0cbc6d3043a467c14b41879a7218420c2c227053105de10e8296827310fc8a541158c221ecc3c6411384220b2204ac37b069501e6262853880cf195431b40658732116202cc4770269015e234846080670b5418280670065014e26a853a809707d4694836b057100be2388138805315541ae401f89aa15ea00ec447097a18bc25b401387561194245845c801b151433e4001803a000400690370026390c06180e701a241f47c180bb24220f541f8907f20ee0db4761801100b600cc3379197177a0c22009c0c3035240440b580131fde0394066907d1f06484483f908106420c6c2bb907320ee008c26f84fb05a20c1439187290d82460c0c382710331004e00f907b00260184761401f835240440b5831f20e6007c191831920fa420483b80d50c1e137c27d8f830a4e19a43c18247233a066200fcf3901be158a009c1a9202205ac0148fbd20f6004c79c8ec30036420400f802f1f0619a4123804b057e41b2025c02903fe05148c2402f805201cc12980d520fa0c8418d907320ee13ec16881770331007e061857706c241fc83b831b20fa035404a8f82802706a4808807101be007c11b907d064241cc0d4901121020c6c26f801320ed003600e800d005e012c031805b1d5a3a7c31e80588097012c017805300ae387c02e8dda80af00bc0068001003a06a418c832300ae01740728ee880a7012c0cd802e809700bc0298e1300963a7c0308fd680a7003400e82bf00ca01e2017c001005e014c08980e11f55044e029802f001a00040fc80e11699043e283850d0ba9014e017800d0002007402981f90052030c15f8fc51d3e039c068824f00223f647b586a52306484405d8fdb055a0fc4694836d1fa1014e00e802f001a000402981f902de00a406182bf0cb2039c06890af1f1a19a405d9211048e0fc485886a50f9e42aa086c4d70ba903d607a80c701ba3e6207aceff01a63d4a029c2bf03f218ec06d8f46805f00340fc80290002030c01780531c26387c09d80e5019a39946518dfe816711d431b409587f602ea029c00d0002007402980951f560c8c0728fd8812b06a40fc83190646015c07280b302363ba202bcead1fd6400c7fd81d31785014e00681f902de000406180531f563f5c7ee80e5019a3f647b5831b1fa2484427d83611fb6050416d4053803a0004061800d012a06a40298057041602e2059cee90f8a40aa02bc1f900ae02cc0668e8f0f8a3dda059c057019a046c747405783f23ff42598f7280a706a40fc816f00ae014a04ac0951f5603647874095835207e42e580950f8a3cc406c8fea812b3a0406c8eac805f00340fc816f0002007401780950166012e006801d063e06a40fc80651d3e3ec47e68fdd0036074c0254095812a384c15f8078812b0434787832301be3f62017c01d001a07e40b7802f012a02ce0598e1280f307e403c40b3857e19647264095801a07e400e81a9012a3ec47ee8e9f0036074c0e2876109be13ec7e683151fa1025600e800d00cb06a405982bf00a707e476c90232166006c0e981c50ec2137c27d90a9062a42aa017c01d001a05bc0148001018600bc0328e131bda037c7328053022e0afc07a40538706399c15f814706c6014c7264065803a00340fc81a900ca3c3c7d880951d3d019600e81a900ca0032086c1a900cb0afc0fc810e805f07e47318f51035240a404a8ee6801b00040178e31001a03847f6400d805e38c4006805b1d75003600080c3005e38c4073904f01a23dec00e921120a202ec1f8904906da3ed40a383d5004a06140fd805324ce00343958302809b07ec8c8402f800200bc0268fed00d6413419180e5209d00be00e8001018606a4806816d1f6a00bc0268fed02760394066904f1ef60c6c1919049209a00ac1b08053207e02e405d825d084e08fc052405383f60a3408a404d803a06a48068fb51d76014c0c2402f803a00040d4900d1e6a3ed4038816d0352403400f823701be414c82783210636411482484df0056004e16881870d8a003a000c001002600bc721805b1d8500be0098001009e0134017801d1d86018483d81a9063e0c64808907320ee42040b584fb05a21e140cb40138002004c02d8e9f0002) (ReplayFast.packedGroup 6 0x1b9437e82810122108221bc0b9086e0a8c44080c1020e23641d5846308f632d62fa919a886f176c2ee8cdf1a3222e4432811f013a33ca1bbc005197a02e40608d07196a10dc1bb4d078c9e0dda65accbd0182001465a4cfb8d9e19ac2c54cf7852e344c5e74ce5914e0e4c199837b1fad32de2a781ea8e0f06f414b85350e4a1c1a3cec79d0d9d32d63498377855e2202002cbbf197a001465a8cf719f6341c1bb82ab196e33921bbccf705460dda684c6cf0e3213821bbc2ab0c6a175c107853d196e34041bb86250e120a5c0de82af1059341e0028cb50556085c1374ce58182041c6724d059d323e9c0918f0a9a071c9429a4d01855e21f267ec3431145339667f8cfd19ca0eac1f7846299ff0abc43a4cfd8026119c1578cce80670d9c0194cfb800a33e631a8ce099ef0abc4064cb5800a2efc65e8cb5101a17bc10f86350bae33b467a8ce1101133d6406821f19d6208c678c20f0a7933b631a8ced10120a8467588230a7a1564677d1630c8533b631a821503d533ae1508caa996b001465e82bd196933a608388d099c308440f54cb5996a32de3178ce0996b18d43178cb50546175c05c80c104da053c0b383770db61b5431287370fa21c241498107196e09cc42983ab08c611ec8a94cb790ee21d41d5846308ce11ec66784a4996b0b2c1648669048209141bb85d10a7e14340c48179040a0a8c2eb82170d9e189438c86610e120a4c65a883f108220ec262852509c532d61518cb503c623dc474811f0a4a3d2a65ac5d7195509b665a826c86ef086410f821d04822112002c0b9000a10d406040058182336c5df8cbd06ee001440d82bd0182336c43a84f901720abc65b4ce5851a3b1c08f8f3a996f32dc65a816719a63d2408f8edc996b32d478e811f1d5532de7e38f0d1d36334c09181671f5100161bb80b9000a19de0b3850684db32dc7d4400581820ddc27c8bbf197a02e40618ce500ee0014083826d10da333c7898ea11c2a0244047805b04f2489437f867684db01dc06084f9000a087c08382a30bae0abc1364005901a207440b8415000a33a467582ab04e6093c40582450592068c7db828d207133ae00285ef043e175c139880b0bca091428686370312207c40482a11956061c41185250a862092674c81d05860b646744ce586ee3392674c2af090242d2672c50701710dde15e837699c71c24149437799c218b41bb4ce18cd20b2a664c47b055e45921bbc0c119b60ddc6648655119133265df8cbd19c2332432a881c9993041c329865511c2083c29e82af1992237a670c65510ed33262ae8fca86ef02e4075866900fa030466d8bbf197a332404e8377101a21b443a8107073210541dc873f0eb23376240845686ef125c66d837719a60abc40d8fc71fee046c76e4cdb875611821bbc0c3055e336c0858107102e10547fb8edd06ee393a66dc497000e3f1c7d4849b05b23f22664c497000e2efc65e80c1014e0e9c2308cc9108a214c405810705b20abc2408fc8999303045df80a7074e11841e5807d197a332466bc27310e933262eb8273043a0a7c406810705e221a436d86cb0d6244b4095823b008605e40f6882c977f33445df85d701723324060910d197a058402c8ccd026204d403e809908d6335c436884510ee21d41cc829f19b310541564cd78bae087c2f78273109e212c42b8853073210541dc873f0e62199466b84c10a7e217a66bc33320fa3f6414486da99ab227420a889699a722b420a88c899a318d409a8669026d333e436841510ed3336238816302692efe05c8cbd02c202e466480c1221a04c409a80990c6a18bc315863308ee11c434988a711ca220445c8865043e176c14f8bbf059e0aac1028211042e210c47e837b0daa32ac3cc88f90b1e156429e4cbd8172030465e880f199233343348ccf112a1a4c3178134999f32f440780b9199a0264423827310cd19b633683b8999b02e465e880f199705840984cc981da03c40984cbd8172030421a80c1017232e444a85d710ce17bc65e88670c5a189c31786530caa224c15e82d9041e222c22f853d11122244240855d211642e47f490d30c8214c41248453198f1d4c3e94cbd857a32f2662c211059d330e20a8cc187320ab615686ca997f1a541db41878bae061a65ec867018202e465c88950bde175c139884705920b2c10b821102ce19a4449882f1116143412282a9111a05e42928cbd110a10540c34cbd8a7232ee16f9110997317fc21b913a996f3c340918e9a996b046408d8e7e9967047c7574cb18ad21b543e88ca6995706f46554cada1c6103c23e875b19531d9c25244ad895a124a653c5f10c851f363e687ae81eb131427240dd8b1a034e33587b6818f03d406980c701ba3e7c2978f8681a7329c0698efd0a5e3c12653cf3b0a5e3d6a386d1ed08ad19e63868678994b1cdc36d4ca38a8e14ea64dc0271b650e260f88209071207025eac2ab05312f4639a87d70ebe1c942ae85330b5619025e1c1bd0aba41ba5dfc2cb025e18da5dec2bb174f08a414c4b4d888e12e25a4c34109412b7e8728640958b112c34e4ac189061ef45248a4b855647d2524c409229123d626184e2919f0e5c20483b88f9f140c389876e8f7b0e5c3de47cb8ee2138a311c623098635ca3e4c4a50f8b1cdc3eb47bd8812343c1dc87ab8e861f4a3d4c189047d1e9e04c82408f43)) (q (ReplayFast.packedGroup 6 0x129423d827504e61f8c6ae813708be01f46764d5d88ee11ac09787ed0fee14341cc87fd05ca0eda691c49719860a842eb8135026211ac03e86db1a1a1cc420a827519db0ee41cc87f6999f001465e8817082a350c39b8ccf19da053c67a8d158c5a194c15e820f104a0abc29e8bc3104533d610f85ef0542175c16582cf055633ac411800d103e1b543d886110a4a085c4124ced882a129423d845f0902206a667c817082a350c39b8731043e17bc15085d70c6a18bc667846910261b543d8861104e633b40a784a906e60dec41282170b4933b62eb82cb059e0aac10b8ceb104a34fc292881e999f18bc31a8817092e206c23c8399076e0b7c1ac83730952053c16582ab19da33d2661c161026a04c4235807d013209cc6614cbd892e0a842eb880d1a2a333c43686db0e621cdc69187e702c204d4098846b00fa32f2691cd5d029e04d4098846b1a45357625484a508f6357423b846b10d221d41cc8cf3076e0d1c1a080c91d1d357609b845f1a4701f467988749a2b11d409a813702c2027c3f38bcf84ee2112093c6670542175c0028d15179e21b431286d3177e1acc3ac8875020e480c43883a71a46357408b84970fce05a40a8812701923d826aec3a708563a84021915d10d1348e203841b0fce45744348043025604a403e814f01f52f3e68a84970cce0a842eb8005179e189436986d50e1243943d88d231aba349c20788a91ac2334c08391e69ac30eac66484629abf11ec8b24d5d800a199c68a8d230bae0a8413a86d321ca1894384821f0bde2efc1578293020e35743fb4d278bde349c3084d5d977e357468788ba9abb2efc24b842b0922442432185590a81356e29f85410a8615f2693c5250a42356a691c5d705422f3c3128709043e17bc08b8d23177e349c67491e69a4f0a8410f81bd19d633dc0838cfe9a470a8431286e10da622d40de84c519d633dc33282ab020e0e54456805708c2225c0efc26f008608140ef4bcf843e125c2eb827304ea348c6938d5d179e22d26aec27504e6357442f8801013a14326aec21f092e175c5e7c1bd179e33ac30782511f11349e15088b111d22efc0de88cb020e33da691c00d11621ff442d87a1013a174c2e8853f0c6a11041e64d158cce10546a18731000a345469385ad0bde17b469183b9076e21c404482df0fce354e01c8435061a0ca2693c4150542175c69388790daa1ec430885251ab221fa693c005082a125c15085d71aba2f3c4748d5911d61b543d886110a46239c26a853f0a8e227c1c982bd1a4e010c1bd8eda979f0a845e78d529abb105424b82a10bae001431286d30daa1c2487287b11aa6184429285211ab6356447b4d5b9ab223c426a85410ab20abc3214d598ca6085c6a6c2bd0591345620a8d430e620ebc08b800d1a9a08ac04880a707720e54139887d1a2a06f402b8e7d008621a26a6c4151a861cc415085d70c4a1c246a688450a1a063403e823f077a174416f84ee9a9b003408b84970542175c13a8d5310be200469f818d0c5a18d411f8d4d0ba611846744d53843e045c15081bd19d60a5c1288e8b1f0e046c08f8f711dfa03dc0b44d3f801a136442f8d3f031a35462e8823e9a870a842eb86da9a7f14fc4748d5b10bd199e2eb8005105a350c4198d5110120a8c13a82730fbe20ac6ac8839082a199c4188d531a7e01f41564d5b831a13b269fc2a3082a199c4188d530bae09042e985c700ae20dc08386db0e6a480c22b883508f60daa333c5d70db61b2c39887451a7e01f4122850d02f220ec172866709c934fe1dc83bd1a7e0b7c172863521f620ea6a6c21f05260aac6a6824f04a20b2416580f71eca068c1224d59905a09d43ef8d578caa059c6aac2bd0595354e1ca839900ae20da6a8c27504e61f7c4158d4782c202640984d43905a00146a182750fbd350e6a18d471012353e04d81369a8f0a8c2eb8625177e20dc08382a31a86087c35987090526351c6a6843d085620e441a848d08fa09447b74d4d84a23db26a3c4071a8e20e46a5c1671a9300e407f4d47880e103c41a803909f203fc03e814f024d350e5df88370bae11d44048d418546041c312870923cd34fe1ca839908c220da68dc54d1a3534f61c5835a8de71c643794d3b8316079a65bc215196d34de235813719b601f446788869a6b01f409b41758c0605d2699c46d084a13e2697d05d03b23afa696c437177e1fdc04388529a573c6408d8e7a9a4f0abc43c4d238bde17ac43d4d2183a6072c7674d1f9026041c44d4d1d837a33da68dc38f06b5346626284e29a2f06f4682cd051a2e046c08f8f1a9a2f341473e81191d513456406886d10ea21f44228107012206f47854d13857a001a674cce9104534462388165026934363f8827510d9330e15085d710ae213c66188529a170ccc22a4cf3882e337e1cc83b8997b0ee41cc8874977f119c03b4437886e2efc3f180910fe12efe0448087109d10de3ee880b0116205a210cef91cee046c77d4377872e10341dc42818bf602b4206808907ca44bc1dc426d854218920e3c1c7026101de1d48460800b32f45df800506ee0af405c80c3018232e441388810546087c21b8fbb1d360a4c382912d00ee01f433480eb058e3ea4707805d00224894108867510861b940e9823b050101de05c80c301820f541368f0d01e201dc7e38e0f1d36016c00c92250cea) (q (ReplayFast.packedGroup 6 0x157e2448483119112b632782ca885f0b548be43698fee11f43fd4337820e0a567b782531f7109f61bd87ba83770f54093c065011f193c30a40658b8a124c231400f8076220441682a100ca21dc0478875177e21b42ed86db0e62020c438800f119e11ec03e845f08c611ac2e9880d0482024442240838c9e336c65c846b057a05a4165400f8542176c36d87310fb210241cb81b7029e0edc1dc802100fa04c440681510122020c09181191a0a3a7c13e81bb05a61bfc007408f90ee20b4150864f011e203409384750c2e04d409b8871029e058404f847d0fce211420885dd036f32942524127811e203443b882d0542193c43685db227a21c4093813700fa04a634a88ce824f21dc438847d10da0e642ed863508ee21a430a85c30a7e43d443e408f90ee193c08b8107011e185c65c886d0fce05a4051815101123c1a047c877089e20b4150848d10e2480c23e87351a4a1b6a032c03b1102193c0028d11101a0194227810701f621c4047843b226617f4187849509123dbc7f083dd1fa9023e688880d020e20b4436808f08de21a40218e99037a21f4006887905f23472047c64f01f63444406808f1059040e222913281f710bc349408f820e113c438849509123efc75181bd008621f468f886880cb193c43a84650026117c23082bd0b8a44cc25682ca8077344c00285d70cce0a840938cbd0206203443b80fb10da00ec43a84650026117c230887108f60e542e285cf0bda102c6a186d30daa1ccc87287b107c6190430882fb09ea1564289887a807721b43ec82a10bae041c1cc86250da61acc3ac871500ca115c01d886900860cc474c8e89025604a40dd808f010600fe33180ae80770da408387d90542137c237887f1a3e21f40de83371d323d9c67b803b007e052c2d98223044214d432d855f241503ee5df8875020e11b42f186550fb20a842eb86250d661b8438480fb108a18dc0db8c9b10fa06f474c82971f7a3d9c14a81dd007600fc1118221066a0cdc0fa814922f9326e083800d0a86151c43c887f10d214940218ea4836f041c1508179047e091410c807d19ee074c09540fb8bae0a8431286f7043a09dc67b87e7037a10f40b3887d01f6003403e887902fe08ea081c0051a26199c0938cbd0206178c5df8cc3193606dc3ca88c8836f087c15085d7020e189467b8709036e0a4c0e781d3049e09447b28f6303463da264dc667024e001465e810319862efc2eb827304ea3324464885319361fda664c62d043e0a84083862519ee1c240db829303a60aac127825105923d940d18f629987001440e827304ea202c3ee8c9b887a059c04e80fa86ff059c16741038cce338c08141df82ce028a081c667024e00146898cbd03be330c08188df04e6215c2f2837f113a151c29e853f0c6e1354329857c86ff22bc46f800d11b60cfc02182e519fe0be42a188e10a4a3b8a081c667024e001465e81df19860a842eb8103116a347c44b80430c4a1c240db8107115a332422f41038cce049c0028cbd03be330c15085d702060dfc45180430c4a1c240db8ce908be34046af437f8bde175c68d88f70daa1ec41bf861104e6149447485511a7d0dfe32a8407083220040b3838b097d040e3338127000a32f40ef8cc30bde0a842eb800d1a3e33fc2a186d50f62040c452889f0a4a184420384191a961fb2081c5d70542189438486b3001a347c17c8655000a010c0db81070206118415e85d30596053c0b3812d0146090469641b7843e3a2412882928207010c15085d70daa1ec436d872d0da64394006800511aa232c1728d271d823a341a78edf1d3a106420581b700e60d7c1bf8103193533fe10f85ef0542175c29e853f0ab2173c26084d508c235a40d080431ace1b4c0838cff1a2b43943214cc39a26207468a88171986204c67188231a3f151c69e4bc3855e2f0a671c21f0bae333a661c21f0bae330c4118ccf855e33aa661c2a10bae1b2c3a286db0e62003440f82e504e6202c2f286370a862094292911109c205e42d8824500fa0eea0efc21f000a199c0938cbd0bae330c232846f19c606f40ef881b10260ccc6678f8283bf087c2eb81bd054233ac3128cf705561b840ef8d1e99c7199c0938005197a330c23784650c6a087c2f782a10bae35946ac8ce29acb205c40d882307323592671c21f0542175c6b788a319d2010c744862504a2338a6b7c5ef0bae003429f84c109aa06840008d6900861b2c8788d670e8a114c45688d5119614946b5c2e509c135a644b90f10732226a6b3ce8904a63a5a68ec2e51d39330e31a821f0bde0a842eb881d115e330c23488c90732041c68e88df1acb14fc26090f09a3b087c1508d1c998722bc40e821f0542175c002889d008609cc42b8cc311be06f47458ccf84a233aa661c635001a14fc6ac88db0ba22384172823f0a4a05e48884cbd9a2221dc6678cc31a2232f443b4d638d8e343639883b699eb1cc43634ccf9a2211d409a8161197b09d43fd41278cce00140938cbd199e343467a8d6188ea35760b0813499eb199c0938005197a333c6868bbf0542175c68a881b0db61cdc139880b0f4202742e985c71aba33d40a784a508f611f4220840110313576203803901f9348e19990e29a1b343413a87dc9a1b11d409b809f04ea33b613987e2999f001465e8ccf092e330c6918d0d082a053c6a187310e6e) (ReplayFast.packedGroup 6 0x146a6b4c4ff20b2412c27a905a89ff13fc86384f7219113fe27d84ff21bd359e56f87648f5b1eb43eb4d658c02023a6aac46b0265350e6a1912a9a9b11dc0b44d4b89a214626a1c7490ec934fe1cb8d3f225e44aa69fc08b119d34f605280a108ea0f2a69bc4d50a8134be09f91929a5b03a405d419d83f206722d1c2f9078e0caa2cfc59f0c5a168a693c6cf0e4a14ca517cd271a5a24440458a2e9a5b021c048898c9a4f25044fa80891619349648e80431205199e02182a90ccd348631086369a3f17ac3084d1d874e346e30385d49a0f0c3c1944d01887e457267fc4c509c133de2408cf70b6216b429991810c8133de2408bd10f4133a62f48610876716c41d984e4999f0aa44334bc38c6a04d2443c4d109d5219e02187d98d9e1c741a747b58c0e0ff2366c4c50d9a14ca3d0c48108a91d563da87548f37156c26585328dff15540f54667825a44e41dd4663859208142c644b18e8a1e6a140c5fd011d063e2a9818f03d90916108818903cd049e3278443226500ee32786fe801f00140078867105e00ec44a85d70bde3564449827304ea211c3f58127111a14941228885050218443d884b11996203c1548186848b149404e87a1048a174c0bc8ccb101e0aa40c39111080e0b7c1e744b18132203c251c2a90da90a0620384151a96222a093c5d7031a143411f807d013202742e985d1101e221415486cb0e8613bc27682df0c6a0eec23083991111019601c81b48077003c3278667024e00ec30a8867000a17fc032910b110e0af42af82510cc500ee3278667001e219c0028281226617f465e888f057a22442bf856900750a06007864f050217344434281880e003c093888b10ce00142fd82810962128c21f8884896311ec23e8c9b1111128e1cb84b1029e0f943a5874d0e821d6c3b48d3707720edc251888900fa0b7c1b990e3026e1a4c23b8882896304c409a807d08ea11ac4428889072e233c23e82958e7e1d241f24281887e003c09380050896221440787eb02d2028c0448420824f193c43380051a2203ec4078887024e10ec224888501461fac1cb8089015a0a0477c8eff084211ec22884b108be2222093c64f01f6221c3338867000a44cc2fe8cbd111e15fc15e88910ad200ec05687eb0107059c165403b9f22093c7be400f800a003c04186551a2200ec07d8667024e20d43ec9133197a0a5441f47d9901210ec22480a310661f7c1cb8089015a0a0477c8eff084211ec22884b108be20da14ac52b000a17f441e857f057a15a41578f9104a6410a093c6550cce34440028295199e208c0de82bd055e049a14ac6550cce03ec00287d9089e041c2229133197a0af424a8295178606f424488c297873ecc1278fba8fb3195415787d9037a2f0c667c103197b170c2fe8d5a978703ec46888c3177e119422f8461116a11ec1ca85c5050244cc22488008fb3199c00282bd024d165e0448376824f40cc1298f808077020c688800f0076210c413812709be11bc47e8d1f057a15ec5e188f8866f11bc68f4127800a229c0218127037a23e400683370fb2236219bc8ed114e2efc45c82f9057a0b941578ed6824f001419b40838076020c689800f043e049c2cb8bbf11b2210c65e882708ea04dc04d809f100a33261388864997b229c00280430fb3041c7448251057a3a6a2cbc4730b2e23e42a3870585e20d722cbc473177e236442182a1037a33dc2cb81070bba209c432809f026d165e0de8473177e23642f182a10d9e33ac67b86610556341c0838827026e18dc164809f0aa2081443288ed02fe0772093c03b0106210c150800f043e22e42ed81270e0a1f642cb88f88fb3151c29f84c109aa43c42fc88f28e0b0e541cc805711b1165e2ed81bb843e333a093c03b0106210c00781270726165c47c81bd114e22e42ed82a1043e06ec3ec8705040a43b2382c6530b3a152c16488ed05560b94262829109ca1d1438247d98ca616546a64597914e22e4006854311da0be415e853d05ca0abc2ca906b1dae073c84741bb8076229c45c8843001e06ec47c800d0a8623b417c82bd0a7a0b9415785951a4241aa0ddc03b114e22e4421800f037a06ec2b8854b0b2e23b417c82e520be076476041bb800a16540dd81d9066f3a2c12882bd1d7d06ee0028f7f04a20af46974127800a00ec00780831086239410f81bb024e23f410b86531172176c2d285430592332447c4127914e22e42ed837b066e23e4000800d11da0be41728126866f087c19b41bb914e22e42ed821f000a356447e837b03760be400688f9066f06f467582511f0906ee0dd82e511da003447c81bd1d8a0d1483d41bb9dc241d40e781d3212a068c81340838c9e173404141278d26094c8234083801e06ec0938083066e20d445e88a905421f642ed8cbd036e0e640a788bb19c711ac09a47d98c9e105c3ec87f4997b176c0db86db029e1cc4098807d07710cde32784750c2e04d409b8161013e1fd41388850810706ec32780830b9a2062041c1270376193c333800f000a020c2e688bb091a0cda093ccbd0107020c0934cc9855633aa65ec64f037632f2661c4c30bb243c265ec6150bfe22ec24088bc993711ac22f47d982c2355237fc44b22651a4e3498e9106823a32349c343068a3e52333d137034106ee1ea800f000a06ec246808f0bfa068415e855f055e198e7c782532081)))) (q (q (ReplayFast.packedGroup 6 0x12243205107a1ee2e42880c27712a943de84090f69ec30e747b050fd8be6190a87bc55d0a6616ac3214d358bba1b2c8968d35047543b60a78132a1cf0dec021834aa19305fc88850c78906456285cc273177a2e3a85ac4c31cee1dbc38c90e50e261edc7728d8707b23ce2859c2bb059542c63ae874d22552b7e36985f10ac2120c56f50af83ee45da856c481233542ae15289e0a0d70a940bf906a9887120462150a98752340284fd12d0b6608ea84dc2a513c94266244848118a9425e2409164a12b0a742e3851292af09dc4ab5093854e0a944ee50918bc61534239851aa11f171c14c508ba1de1842840c2ab053541f62448c4ca0eb174414c506b8d9644b43a2823b20d61392707c3911c1d41ce1398b56a0df152c443506d8c061752835c2df00fa0f427d3cfa71919417e8918ce8a0bb14cc8c08d7c849b103c1264d0d9f4e460482247779a1a1dda82dc399072e312a126c47d21c61d743a68753049a0f92829c2a50db5414613a8940a09f17a46278481082a1cd43ad87d70ece3ef63208fbd094141361728cbea09701f411d50478c4243da800d0010f4541162b485f10c81410e1cc8cbea08309cc538503f84e62dfa81ec27314dd40e6172866ea0670aec6dec19f1b7940ae1cc84c50bd2176c62784810eba1cd43a987d7043240a65ea9152a0070a948014231846243c279dc5db189e3cec879502780720caa811c0430259403620a8b8aa00705fc7b2500184320a727ffc3910b3d0ef61de87769ffb120c3204ffb843617e43324ff78bd62b727fac415165d0b7616e84ea9fe70aec7f7c653042e0b227f6c48323353fae2e8829c9fbb18141354fd184a20f92794c6051e5132fe2ed8cbe9f93176c7e486da897b194c25e4f1d9e3a08ea7e6c607016e10027e5c273172d3f263988dba9f8f180430a4fc58c063f0e18683fc9f7b0dcc7cf4fbb84e62d9a7dcc27314d53ede0b384b89f6b09cc53a4fb38ca6166a7d8c27314d13eb6205841518993ea62ed817f1eca08ec2da860f07713e9e26585690a653e7e2ac859a9f3315642894f95880e1a727c8c7451b553e3e1528f8d84e6273a7c5c21b047536f63028dbc9f13189402186b3025937060218dc09f0f0dcc1a54f858de608ea7c1c7770ef21bdc3988f179e2e08ea7c0c5211a3d3ca60cf85189e2f16d41dd43bd8e620ef2743cf171e52046c7434a0184e628027bfc2ab05913df634a83bc9ef702441564f7785ca35c27b9c43507f93dc630185129edf120c0db4f6b881628e27b4c40b18a13d9e24081b69ecb13147b1d10f09c5349e2628d26822b04543cd4f61891211527adc5f30912466a7a9c2771375310e2418c42995b053c6564f4b84e62e627a4c5d70bb22cf218dc75b06353bfe39280789d572d1477f8b3493f33aac4fc44b5871612d27a3c27317093d0e39887769dbb2c2476e8b109e770e6420a8c4f1e0a1d7279cc5231a3d3cd62e785c307f93cc617988869e3f1584291916a9e3b16d41dc4f0d8a4a1632783c06d03ea45da782c743046a0ee277dcefb18fd0ae66278399082a0ae277fccf716553b7e2688ede9dfb130c28f8d089df743cc6274eef8f32162a774c211031607ba772c5f10ac2190276ecb1319ee2c2a61ecedd18793b860488f5e9dbf17f42894edd8ac230da61cc55d0ad230e276dc48118f53b662ae8569167d313e1cc87a08d87122462745df8bbe1b0a74bc6531d2d3b5e06080fe82ef0a7c0bb4bc5978e39dc5e246e38bbe1b8a6e5c55d1b953b4604888ce9d9f1cc43dc8ce89d8315748b54ebf8bae176c58a4ebb8ac2329a50ac29f054e2852757c27317153ab66478273171d04562f4852302293aae14f82a714353aa636a87b119d13a964fd82a315e53a8e0c584f08d8b1b142714ea18f62184274ec14f058d3a6e10881ee9d2f08541644e918e62233a746c27316d53a2e20789869d1348043214e7f853e0a9c5094e7d85560b320cbc29f032d2bb657682a313e92bc620a8409164127e657882a313f101360a2804c8f9f147c3e74d878be2361a383c2a10e0d18e603686388007017c0014e7b854645526c5c0711b1533de2ae8cf69a3b178c68e4bc18ca22f0225bc46d096d082e233820a8337194c0cd4e778a3e23d2057c027015d1d5e3268756874715141d140fb8c9a03ea689c6211a25398e2e9829c9c1f18d431681fa9bdb0dec2504dcb8a4a367a6e4c5dd053e1b3a0f0c17f03c1371621c84be9b8343ac0f04dbd8452099a6ddc08b06ed36de10282ce9b6b17cc32043ff86220ffc3da86689b67109c1e54db18bb21b4a6d6c43f0da10676269854509d905be0b7819c9b570b9407a4d8d854e0aa45324cb39b1a32cc7d64da988da0f326d2c8050fe2102c3fa4da3937a260c17289929b4323d427184c518050fd61fa8494832b05ac0ff81949b3f17a487386409b3b10540c34d99853a0af2131c5170a26098c30180c08f9f130c47a85610f9d364e6f780d11e0136462068411082630b21dbc399076d363e65284a884ab048c02e82549b1b048c08c8ea09b17006408f80969b13034c2c54d878ac214026c2c34506711a36067813d02b90146028868c9b0713442764d7f8986138228dc6531a41145e28d85c30a2d35f62f486409af70b5419c4d7982fe139a6bbc14f01f135d62a584ea9ae7154c31b4d71872e0eda6b7c519003e) (q (ReplayFast.packedGroup 6 0x35f429187d10fae2c043a0873709a20ee43ba84a500fa18d4876471b8a96194c4258333209d1b5e1e8884e8cbf022c679452d8f02197c46c852d054a210a356c1d3047514b635686d711f2101c1cc85dd0da6439436d87350a5a1b4c38a8bff066643d47d3847b2172426236bc6ad0bba1b6c82182df0da61c5487287350dae1c6c296ccdd053a08a42968333189d1c6e5ff833322e63e9c8378c908daf410c36d8737191e302477d848116911ab61e885dd21aa30b232fc7810d5a1c6c1528bbd207907060b6865f0dae070238dc71b0506225c20a8bbd0097177436d86d30d9e09cc39b90e50cd62d545c288730bd209dc4a98161051e2e1c1bd855d1b1e1284321858f027e1214034804a912f0f4460f912f0bba08a489a903318391c6e5568c6b207e0a942ee8229226a40cc63446ad8f02225c8398fb10d59195e32b871b05d93ec65de8fb122de0ccc79d516f854a3ed2356c6ad20e5458626884ee8d5b045c14184150732177436d86d304e61cc439a90e5077233742f48481010a466c32082030d59441e1868f70a0e7458483950b9861a180c73183fca0e742e42ee86d321ca1c545de9073066609cc497910722ab058414751138c0a444a8a5c54b1b0544e623d8d7ca26b2f54658511f8a9613c2889c30d0a31225e44b911307a22ef474683330bba44741528832912f0f4444b511387a222ba880c14f051d0c6e240831b0f413ec61528fb08a5b17746048b5f223a17d4240821b020a14b432050d5987e31845f350d38732115a7f5d13519b93aae2d68cbe99bb0e6466e47818aa23fac3c04e9d8bea190a6dac2a5196136ce63783991859127686a9007093a436269fc4831a7d36b6139891c87a30bd41e84d899656103c58b4d2395ae09d449e4c8195b209d449f4c7d8996156c29a4c058bde17b456a43d1977e0f42601c57b0a252fce113872b813e09021e8c3d108ea10fc6d683cb0c5a1caa214c48309022c5a1e8c42917e6300c1e8809b013e301414e82290fc631ee13a884496832c7c5818b291a462d0263ccb2316322bf45988b3317a30ccc5e84c6186664472628cc47127e104c58c4c478836103c49d43d188ea398c1e84c0596862cac58283331d55300e2a8916e97eb15746cf4bf38a9645ba563c4810ad20ccc8694ab3926610445554429977e10a2557c27304ee256a546c55d1af924be13991008e230ccc67b46d1874e36ca34fc47d0636438a2efc027239510a617a84288adb362467444298ada314423a86210d3e1c441528aaf15662ef4371864f0852177c537855115462ac42fa8a8d09061574320837b0fae1cdc25084070da11c4634f856d18a2177423a9139229624bc563855d0e222fa624185f3174f458c320471188ea1774563855d11b210a45f4837b0d9e1b4c33590e50b1e08143278710958f31fc5f984290da61b6c1bd8c4721ca1cdc2418ee5094231e420385fd110e18b4899492f8bba11d463e8c8108521b4c62490e5090641146da8c7a8d3f15b462885dd08ea120489c892f054a2e9c8a5869f0aba33dc1998a9508522ef45458a690be60e7410d86410fa21f4c3d1874d099644ac54889210bfa049a34fca93159a0ccc327869f158d2e9e1528acb138f10fc34e492fa27212042ee86d321ca452c497911d208a0ccc4e38b5d8aba29d68408646938f302c6da8c04925f177436d87370da64394365874d090211d44978ee5138e0dec8a184a1080e03941e583d30b8a026c89d89c8938f30246da8c02925f120423a8ca1085231841ce8d0f05562e9c14c8b9f0ba644ac1e58443138d15b66289139229624bc2b682a5155e2ac4546855d06f6234c551910d04ee249a469c483081e1eb46be456d8bba29d42b6855d11a6458c6be48d38bd21774241827711a60dec36786d30cd643942c5858f0c86183c10282ab1d3a363a469cbe9221a25e22b6c5dd022e2fd446986d30db6439439b8b5d1892120c2078d0f1afa129425082030ada09dc1be8d2e96bb443413b89ac94eb36f413b89aa925f2d74152892f14ea2d741528bbd223d29d667b83331b7a09dc490492f96ba0a945de8a751b7a09d44974dbd88ea026c22083d296bb12042ee86d322ca43941558d7d04e6444c88e90450aba0ccc5ae8dbd1809444e24085dd0da64594155827704e64394889862d0596053c0b0914313020dec4e351138902444c7728bbd110e2e72889c4751a9e271a7b0c605033e134428a4db58bfa221c31686148bbf152c2ef4c5198a20bd423a8db518de2ef45bf911307a6110c7b0511381363d8613889a49b6b2ef481f4c5185ea31448aa913908ea452c6da82a515762af454784290666444a6dac5dd08ea3d842ae86cf0da61c94872917317fe10a45f584891b6945ce19990f69ec32ff4648833308521b4c62987591ec145be7f584eaa2ab0bd48aa9161854a09cc5de8a70a2b70e541e55155a27217748a582730d9e1b4c39290e5177a2d5c1999106a29711d42a8835c98a331ac85c8c8f05ea2ae415285dd08ea10a462884890be6446a214c3a708520f2a8a4c5610a46162a89cc4750bc2152c28d513785ea41ba897c27316c53cc62a88f30a24717842a89046958f120467b8d0d158d447e1398a76a23b1b4c3ac84810f4216b488dd081233544662a882f709d54456241840f1b3d444e5528bd1873a12245e88454a217) (ReplayFast.packedGroup 6 0x4cc14e85d3221e41ac114824d16ba0cd681e84811b9636b40b08273234d09362ec8283049a400c13b860f0669093653a8c0d009504ce14e82270ba6443c2148133045241ac26285d91df61b1c6238dcb1a6a42446b0824d15aa2b441998cad051d34d623a8ae11a9e44d2363c4291b122b5c6e58f7882670a742e9910f20d608a411385bf04323bec69a84290266296c6e586c7231a298a099c429180a13142ec915b232a1b1c23b918d02651b1e60286c71d232b4c568833320551b1e26285d9201e0e6481587a306661d2c3e88fd115f104ce6028b1315c22c7c89a839902c204cc363807d1d21456e26285d916122c5c8ca839716521b1c8c6873122fd3f467e89146a0d741ac023829d0432174c77d8843213b11d477f506b853a089c77d88649dff13143afc5d920d508062a682f1040111565ea8f5a839b0734886915a839b2c8c2ec8b19091e0e742448dcb1666424410b8afd21ea0ccc22a909d0ebe073477f51a9883224fc0b0828f232a2cca8adc93f04ea2ef456c515785be456a564cac907c91cae3958046a23b106c2078b5d1ac2249222bc5b508ad2bee2ec8afa965701f459547018902176415282731d5206dc292814f177a0a3c5cf46bf890217641529157029e06da19ac4811b96176408b82a50daa44746309165036e1d9c19a813f094201ac0ab83850e021afa8d3c28f14ed455e24085e90bb205fc15286d50c4a44748b287d10dc20aac32082c70a5e455a6d6c2771b5946961478b12a32b15748ca4c479a6a358462350298f5e4394814514188ea45028d1ca63231a2952126c5e9226a424413a893b049a24da8b9c6530f5e1ee4872873722a6292c252513584ea251a807cb0715ee09361ce824c95f7183c801404b82fe0a94877852504e62e1c25e804a956317648078ce91d523b043d88ab10cde46341728afaa01f14947bccb2904ea0a3c0b0893c9e8f3d1c2f4903d050605fc152827321de14945c39091009536ce1478b289a6b103c5788b06981b103c20a8c0c96bb103c20a8a969687403c1298f7896570b7c1e94a758bda17bc5b8473d884e13e233fd10d18c50b9e9208a74808f011c77d831b11d9011e77d8047157a19ec59a82a5191e13142ec82e71b661b2c2db8bbd17250b9e77d8abd02fe2ef469a8b92808f011c17345b7843617d43a942e79df6210a023c5b70cf60a7411485bf0432174c77d85d905ce0a940bf86d50c4a1f4437b823b00fa022c33f804718fe2e844e48481228e058415582cb0c5e04ca023c17f0bb20a9436787190c4a1bdc11d83b3022e13147c890f10bea17c45c48047223a14bc53a467f854a11ac89a42e79df617645a18ae3098a17d48878b2b073212043a9875d0fa611545ae8333168a4634582404782fe176415286cf0e3203d417386d30e2a18943709003098a14d40f081dd0aba017c023867f0e7a14a28abc20503b9141e21a8506a1ab181c8ab4c2385ca0ef46d545b79df630b4550867b162a468c1528c3f0bb217d48d28c23090243548b986d518821f442a685b6a34b05fc69ac46b04360a9469a51a3977a2dba8c6c653231946861398b1aa3332e441398b32a32b1494362519387323e9a7b2d0390f611b162ec86c50daa1b4c7b287990e2a16340e591228d8b1b143cc87710f1634640e89122a32309cc5bc4f918bb23e42877c61121de34628c7c41908162662126c333049946362a69046a3171d341f24d158bf6086c36347979a2a1e5a8c4c7451ced185e3278616a30f264c1388b6ca30b086c2fd8752a3032c6c59c90e306662bfc23b813300fa026c4678b0c8f931f24322517f962e2c2457d917d88123dda558cb29054a2ac28bdc37b1b1d29d62ed8a74a2e7176436a87d116bb12045ae423f82f208fa53ac4810daa1f4453a46c5898a16340e681d70d8a448a6b3c5f30aba359c252516f8902120c624513582fe34d2897c4810906265a891c4c50a6936fe2b48dbea21f11ac23050f3a21e33fa876c6e10ef1340e36784c51a05434e1788dbca1730eec7a18cfe80ef11d403b4f919f221b2a858c7490da53b762ec8f649a870b941db8f4309cd100624884009a5f0e5c14a4c798bf60f9218dc31b16ab326c2358cdb09252d066a184a08e370314252431b86361c6c33d885e86370c6c38d8b4110a50f463b387d11a5d0c6e76e83d106361c6c5a0864f0b9a2d5463c43d187a23b76891864f06350f461e8831b86362d06113916687a31c6c1e8864f158a173433d8b4116aa3b725a0c429177a0e648588b55168142c667b833315a224dc57c8775159244aa5a0c947163e2b848588b40a0e70634277504f81a633a281fc4810732089c20a8fa70fa6454c15581849f4f1d0c7d3435585be0d527d3cfa707713b7657b8b0916220ccc76e4fbda1e6434a7d8c75908ad3e9e03e82408e3708ac38d8efb811e171c14e4d2f8be6120c7de4c4f89063b923cdc3330f352d56325829d0b8e18525a4c64b0b992ab61798354912f10540db47758aba17d4320471b86361b5e235829d0a5b174c230431b8a5a0c6c429456f89a20c342bd8f7086fb45240698f38863714b418d886486eb1344883431b8f0214b442b811710be1b5c38d877505730ccc20a83990902313c15c8cf706361cd43ad886106ea0df43eb876722a635f4252856f01b234ba3bac41507322c0c240855d17ea))) (q (ReplayFast.packedGroup 6 0x3f23e6c7cd19d139f624091468aef02dc7e685d30aed372e2e885c304d136de2358cda95f717a457d4db387320eea637c6050a31312e84c8c4b18dd17262e484ea9b5b120c3dd4197837a065a5efc41b17bd07760de81dc95672acc55e4097a2f2025a344d15f0d110fc631083f08ae715cc29d4d939d66406c0e790109b1336248318ed303a640726c4cd89039607647634d899d6a073c8094d5185b2117a6a7c1bd0521036e6c980db0192380a53fc2a5053e29fa10ac21503dd34d605d826a9a47173c2304d1b8bba3afa57dc5f315f532b61128d1a8f3f1e7c1324c619792120c5dd4c578e2a14d21f9cd5109d90fae1f983eb0ba918fe86e90b70c7e4362626c57f0b3d312e2418c4a87e311c41f84c49927a122449d4c47a25e269424489988d8f17a43634c1588ee00a2606c4d317e7152429f4b9f88e2019a5cbc2f906512cfe15290c8932326442058419133d2a5e54b840b0832249254bca970826248a4c8cc150826264259cc6030a292cc605c8402964b14842928b3e96230bc41c5847106ad2bee2f88c5e95af13142994abf80fa00be0b2802e94eb122453a4ab187320e5c62440dd8aba03746744a75873a44a24e4c165051d255e68880468f4f029409b4753959a05fc5a2472b8ee23bba386cfb10da51c062f98ac90c811b5e87681e28d8f17cc2fa8b7c8d7f36dc2c6460b8bfa040a296c5f309120e74386864088ab193422491328207193408143b7a2c63aea0c0c1811ced00c61c58030863709dc4d742e788ea0f32025c9af08263132023c04b0636011c77d8c87076e012c18d80471df6321c1738b2d04e62ef45c543b7844e08a41d9ceaf16590b9e025804706363bec6438bbd0f4e2e2c13a89ae808f0c6c77d804b008e325c1d98b3905ce08a47e542e78636012c02383b316720b9c77d8c97076e315c8868f52876f0c6c0258047157e0ecc59c82a505ce01dc6398efb192e175c22a43b397e60b9e5de831b1df6012c0238c9718622e5c36b8c73207e09cc59c40478a5a0b9c886831b053a08a41138047009619fa173c52d06360a742df8229044e086402385d700961b5c173841518362a6c5868481054a1b4c63090e517c22a348c68c3285cf17a42eb83b30c160e6433f816105ce120413983b70f5e0a3c8728a8d167514b618d829d0452089c023804b0a5a11d46a7867e8a5b012c18d829d0ba6443c0238229044e310c2f483b30432175c30586bf072e19fc29682e795b61b1c1738f3a8a5b0584139852c8d8f29cc1528ada8d7f46845ba4349881e0d221dbc48104e60a3c59d87751e721f4459b8741086a00e418683b705be0ca233fc67f12ae2b6a33fc27320a1182e7dd8b0c8a5b0a3c59d87750fa21d043ad918087672e041398b248693106c4cd4335881e3042099c07d0799011e18d804b1df62b0c0998b3d054a1774023829d0ba608a45cd910f18ee120463086d518021f4484887751931073613889be8267089c395404b9df60a741138229009604cc7568b308267012c14e82190ba604cc23a81cd080e0f341e5807d05be0d2419a883886930a74025822710ad07360e6906b026611d4025829d045208642e98eff20810736835813300960a741138a5d0dae0732099c3490266011c57d829d0692011c025822920810d26099804700960a741138a5d23522c2a099c04700960a7411482190266410426285d902fe0a9413990030db61b3c36986cb16ca182c39887190cca44b41d98fa88267011c262804b053a08a411385bf0432176452e8ad9161617bc36b8b23073246546b1919905ca463457e404b853a174c77d804b069211d40998407079a026c47c841b100104ce14e804b069204cc33f852d04521afa296c4750a5919fe099834908ea012c14e82290432174c2ec8efb17422b2c15285f50dae31fc240919b0ebe1b2c12882710b621d344e483e50cfd0d26025829d0452089c0238349082a3a345884349853a08a4023804b02660d2435fcfb504e61c045c24349853a012c02381330ba60e1c23d82291f6a17a42ec82a5030e09cc2928b9f23360ae610b86531efd04ce14e82270096217a02ccf6519d1012e14e82290432174c835813300b20ae4025433582fe0a947c280f4857342748868dac849b0b7c1a4404b80b241ac14e82290096106c20a8fb904e6253c8ca8161051e2db2025c0590dae41ac14e8229066a176414190030c161afc0254059826641ac14e822700b24434126841b0fc5093614e8227045241ac0998059049a0ae4528424d8266016436b906b098a0a7411482270ba209348ca82b915ae2b84848917315a23e041998add20ba156418690948573443413a87e2849b44341264059a0d60a7411380590836105452b8939232a05848d240598dae41ac14e82270b7e1b1c02c8a5b14ae12048158dcb0666468a02cc161232a36cc0b0828f232a045c58982b900b22c0a363d06b053a08a411386c714a209d448d46c7a0d61b5c14e8227045216fc36381350c5e11dc3a98e9114ea0ccc551c275126d29d6815827512711d4e8ca8b0915ae2ca455882171cf91b1e36b829d044e41ac114814f049a12943b290e52102454a126c4811a4504ce835829d045208642e9910f0266093484e86c7223a13142ec85e90902372c1398a7714da42441ce8a690ea60ccc3ae90e28d8f2a8c2078f46849b) (q (ReplayFast.packedGroup 6 0x24d44a78091120516e631985b905b118c62df8631053a07ac0074de5857e099a592cb25166e148c59d416b82d606626f1c2ab194d371623d8ee49b5308d426182371ec534262618d089b17059c1474d0b948202446164ac9984e106c4c74885882a10644d84727946e022c4fe4717882a10644da46fd853a0012376c4191335031603680c48dd308740de82968d7717d415782a319dd1ade3c191031a311a8e1028f7e8167178c059413d8bb204f20eec2a103b91a5e3378ea08d1b154c0f74687831613b62a984ec8cf310e417c46238bc6187c23386368c2712046be45998be62b24322456b8c6a07aa183c3a7060d12ee6b88397226112ae157821f0521114e1ce8d0a884702dc07e44218aba14d220fccf3228a44121e1c4d50ae50efe2a884f086a7147c2b085f1224d0cbe62f89c5081a30ea0f2c19f0359057e23983d282b7176c36a413d8a4a43ca09dc13b209213d482a413b89f613dc86140d78af61a8c2be40cb910a0244423403391da210c0bf88648023469400883c70032032c01940cf8d761ba2065c0cd01c203947014033892e00cc02e815f0d7219cc00c814f0caa11b400883c7097e469417a83110d6e03fc1d7849702be1ae439d80cb029e11b40df8d111222245c292869d1231032e7038e6d083e397a00cc46d029e00441e3803300ba469424b801902be1ae46ca867308da0f0c230865508da0f1c25f80cb0622195423683c7097e0dcc2f182cf040a166468887dd104a206c17a8757013a1adc40f882710163ce42928e691c32397c73686a105aa0d9c229860d046608b4311830481971884003928f00a20b3a00cc0e5029e195425f80c301760f5405c831100ba038424b8e5b1cca00ac16a83671c2a04ec00c815b0a561ae435a8d950e2e0c2c279856b0afe39ba00cc49702762ef40ad86b50e2e391425d81f91c9e4a3c71940118022036400c402f9cba114472c401980ba46940198011075e125c00c802f029e46ac0af86b90d2e362c0f28df2805f125c02e80110066035c0af86b90ce61ada008c14f0caa11b46e28655234a00cc017814f2356033c23680111d6a032c25581e51e023be40718612819704f406586aa819f34cc0a7832f0956079406783111bd50cbe2368eb4819f37bc6f180cf07ba242a0f2cd33017504960e781f1041100ce0a78655059611b41df83c700660274763868706a646941d78311029e046c02e8497024a0794210832f1be6038c35b86790845079632a80b90eae0b3c08481e5114e0cc60218842824b19540a784b9055611ec0929164865f0174067868c806719540a782cf092e01748d283bf078e1bb4763868706a618a42368655029e12e408d85e30b320bd4188832f00221adc33a83310dfa3f8c7ec803309e613d42be8fe486631bf47e9432f9c2211b432a814f0972125c3ab8e191c2a1bf43078727177e23f446c88a711da384c19783310a3e0c1220fc3dd083d1a1e2368655023646942f186870c6d1a3634686b90ce61cec35b841f07ba384237ec3af0dfa107c1ea83888ddb045c06180a08843017470a8f6d002204f406586ed02b90efe1df84391b510efe0a7805d234a46ac69981230236125c1df8de51e26004407192250cea1aec34680bb084146ae21e8100a3530ccc7874ec7829e19547635175808624ca31cc273128d0e265df849482db097c16340c583ee45d431c409782da072c1c4401980de04f406281230032025c0ae51a78a5e000a8d2c46d0caa053c18f8321097d468e6418c2f082a32528d0c37106ca12828ccc54b0ae112162b284850c81463605b80fea30311f4252438586be0e128bfc5430ae145e62e385d10c2a18b4276517388da0e4432881faa2b700e47774ecf872e102c76783b8a25f17640c385ab1ec544a604e8441079d1d9604f914e85730ae488084a4857317a43b290e50c8215642f482170b3e0dcc15c8efa998f331c322510fa21e24a420a8922a23b2a8455e84171265443e20d8419153143b62ae8d7d0eea2e4a86ec61d0a8e1b8a85ac55d0e563462331c56111ea406c3b882ab0f32198a84ecf650f0542560cf906b8c0a47aa831c1a103653d961558f64a0a3158473b84b11e1941063e7824f203540fe0cf8264a07b148c85a502b85421b52783c55922d50d8e1b1814d1e0d40a61088300a03b0634084463b842e194c8a5859d0c7613b280dcebb220639da809c161058d4046036836322ed3dfe26287191efe138a35fc55d0bd20b2c15587830faa19ac35f500f8ece1f4425085830c81340e2ec8d02a0071dc43a086d509ce08e41dd430386ce0b54181477b8a8a134c3bd41af832206ba7a4c2f50aa6221a3e0c4d51e91016e02d80110f813f4603783a107c93f360bf8e769f97041c9014fbb872e0f8a7dcc2f51ae93ed624090289e8f11047a34fa9857e06ca336c66d0c213dfe0bc81e89ef3112c8a64f65840a0b227a9d0751e93152429d4f4785ea1c2a79dc2f5110d1f3e2f887ce8c7307dc31c45738a8615ca100c47304013a8e2a98ea28e17119c3854f398bba3d2222ac60108a93bfe2ec81b686b3009c8dd435786b218d41ab4195849e06521f8c3f1008d3bee25087c50c893bbe186843506553b4e2ec86d49d8f11b46e24ebf81120ab275ac43909713ace21e8da89d5f0a8c36a4ead8a46061a748c43d1f6d3a3601c80b7086a) (ReplayFast.packedGroup 6 0x37f44028881057a19ec66441f98422003a0c1c46508c105be04785c702b336646fe413b8aea056202ac01900aa1e243008fc70c5a189c317864d2276083c16c853d08be01c409d8159828e056444f851f114905660ac88e111ee2b1c46a41598a3e236c47487111195051e47888dd11de233438888a082770c8c1ad405591da015447e851f11e61814038c19f1add015600c80550c3a150c29f85cf00e200e44028217196e194c5e08843032216944728323063e34f46c483cf082e22e2038c039042e194c147914f17820fec097816880ab23e45de8217196e225442181bd00aa00cc0c881e511e615fc2b4901880ab2ef444a8cb7108606f400c8581048e08ac08481a5097a229c02a85290f0e1b9413d405580e2393c02a4071a0ee13ec81b4055867e23b445c82f905ca41c427d9034805f32dc421401980aa00640178d6511e500be0388055005e13d409c851f1aca225447e8cb710860a847698fef0fa2378a09ccd6511d901c65de8055803200bc027803d09f6013604788f2807b00f42be857f1ab617446cc8e10807b068471883671ba6382c715802b027238e427a88f311de14f42a0862d0a92151c2e89133107a22846cc8055008600f40268e2c80ab382c03880731bce37d407680b8809f170c2e381a11b320a640278d5b10fa23bc44884fb055e38b2027c005034214ac2bf804f00aa04e427d887b055e223a09cce2b0a5e38e202ace3d0a5e3942027c1a11c9a37fc718813b04b221ea00ccdeb0032171c3028d98803337ac0a38d6f0032144c2e881388033051c6b78055009e00640558deb005e083c2bd85490272174c12d840502b20af20a3c055009e00640558deb055600bc0a385cf080a1e1426a84f311b223e446383dd07c20f7c7338ddf1c2e391c1b382d50a5e0ccc0a18e73114e142426f8e3511ca07e47128efa828f01540278019015637ac0178519028e174c12d8405057a32dc0acc67b050200cc0c888c707be38a20a3c519027237aa02acdeb00aa051c23140559bd6056402a8bbf0c3e0b6424985b90c6a116c234846b0c0607cc113816f0ba2366414e8d65196e23b445c88a711f2225442182e5037a38fa0b7c5190baa096c15e8cb70cf60a04421803311da22e445388f9104e0aa47c8415988ca11840a3c5c50b9e174c28c8139833e366202acbbf05f2015c23485c50b9e0eac22f85130496124c33c857a803313cc0178139003237346ff804f089e2efc02a849308ca11842e285cf0a26051c6fd82f90cf20cdc2bd414785aa0d9c1a2833880ab2efc2278dff05aa0d9c6e683d507560c2c02b872305f2486c6c28dfa809f006424884950c06013c2168263172d013e1d38425080500666f584f3005e051c1ea83f707de05bc2488e1d092e23640c18263172e0ebc1e584f90b4643e40278ddd00323882027c41d0ea21cec8cb86b906120c0c02a804f1c26376c70f80e502360562131c38b0655060e31a846f08da07cc30a88f882df2efc02b8b96828f0304249849504be11946918c6e827337ac09c8e0d1c8637dc723845104c504e66f5813904c6051c6ed8dcf08a2377a0a3cdeb04c600bc0b78e131cce0db40a381831b3202e40608cb90ba6171c1fe8481086223920c1c4f3048e181412f851701ae38c40fc877300be01840c18e4a82df37ac131802f060a0ccc0b780c10c0a097c28b8c6f01ae13543c288f882df098c301816f09aa07cc28c854904be33441408331104d098e1318d990172030465c85d308c62362131c60504be145c63780d70b9e118c3c288d882df0b541b384f307aa180c1858729230605bc6cc80b90ba617441fe826301e20a3c2bd4305805e0b541b38deb09e616541828729230605bc6cc80b90182174c2e38f7282df091c12f816f1c16114471a459585aa0d9c19c413989e600bc6f98e051bfe11441b682d51c5e07f40f88e091bf204e419ccd95067104e67028dff1be611446e683431c02165409c8cbd11b138be6ff82d51be6051c1b684511b9a13cc7128e011c5e0cf419c833f068a04e47298dfa9c5f0db46cacd950e5d04e62fe8dff1b9a0cfc1a28dfb05f2182c09c83929c4b00ac0308d969b2b36541824e1d892203ec24a4e11853635626f5cdfd0c0a37aa6fec29b001e0844089862d03d537ae0cf85190ba2099a6ecc84111ee06f44494cbd844e117a345cdd51c4a076471d4615917223b445382f905ca0ccc72a422788ca2efc234839305f20c9a017ccbd005e38446ec8e45044e185468888d9104e2efc08d811f1c3a077c6f542279c22376414e8229044e22044328d1104e2209c402811b02ce387230ac895020e3444413402f9c22390472c868b0bfa1854316862f0c9a192c0f9820f05b23984017845f1c5d32f66fe8cbd11da147c47e86791c89394e45382f91c9f0ccc5df88d88cf30e4426f832b0cf20c9a722c8ed0d16239472282d9092211a45df88a705f222e41728e529c8b384472e802f09062364719c8c70756118a65ece111c8239643458cbd0c2a18b4317864d0c96083c16c845f1cc214f40178e2f8a5e234265eccbd0c0215fc0d084f79cc213dc7174dfd91e637f489d861b0bfe237424988c1090639726fec44b08661ffc05d88c11bfa02b46b2887a8d3323ac34c88ec9c3315442754e158bba0e7419991850f1a14ca701d08b19fd37be1728cfe8c67)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe5c463830d11e641143e886d509460a9c421824510c9075630f8d50820b239445c85db05f60414249830d11e617c42658569208a1f443c587a30daa14d410c8287053a2252082c5db08c6326c2e983ab104e0a744638895081217cc15190b107c500be47c88e51172176c46c849109020e64082857b03be229c87a833320fe3bac0ea802e83bf22e41cc84810bb615340ef882705120edc44a810705463ef21dbc8271172176c33d8bbd05360a7443280a711020aac10c80910bea331c2988f548513209c7df8ec9020e047c44a8f3d0cf6029a082c8b911b20e6447284810922176c0828895076e041c4138289114e077c2a685550aa223f442188ed0aba06f41508d02851343d4199828920fd077e23b81de876f3efc7f4852f1fb5077e1ad831106b9041645c88e511b20e6424085db177a0a6c14e8881055608642e885f5228e331c3e884c511da0ce434388270946210a07dc019050244f4187402d83a6073c79640018032000407d860b061d00060168001042e3ffa000c02d09be229c082884300020f0c47c865100323444413804303be23641998ec319ce06f444a867b076e11b4690854b0b2600cc0c88d92876f219441388b9014e0d160488e8083bf137c4538d11104e010c32882fb177e1194009846108be22e446385d308f60e442f9829d112a06f47628ec3068212ec203840d097e059c4024105996e00b6000810510863444413802d19c223f40d788f90aba2ef444a82a30c6a154c2aa88ed114e176469390950666348c46c41af8a9207ca082c02d177a225432a80010032041415581af11f234dc287826505960c340b380ba835f344441388fd0a5606f42ae857b1f823b34083811f023623647a08ff1177e077a082cd11104e00b45de88950546000400c810511f2003469b88ed0ab2176418686d3118e439487e410591fa0a8c29581bd0aba15ec7e08d6d2106458c08241598bb2349a082c55d0f06191c2f98451118e004c46c402d805a231c08288d902b20aac6fe41599a22209c6fe82bd0cf621942ee82a71eb5041623284610ba60562016c001061a0062000c8f3000222042fc802d11fa147c476800d11f237f41858d110556219441387830bba0a9c8b140d7842e2f02000c0d710ca177400c88f305f6041426f88a7196e210c15281af0a5600346ad85430a7a23b401984c1178215642f882051da61894367877d0dc21c6428281e309ca064c1a28000835f085c0b7c3911899041606b8019061e004c46c88f311fa147c476800d11f215e42ad85f1020a096c4214105899621940828bbd1129041615285dd043a06f438381052105035e479901d11da147c47e802d842e0e445e0859f0a8615fa00cc16f01ae00b411287a9003219ec44a88f31086407415088ed0bb2147c47e8fef055632c476988f90fa245fc2ac8ca6805b0c2c06b401982de006401680d7035e0c2e33d8245001d06be33d8895044a067c3d4851718de06cc0d888430ab2130426a820502f223e40ee81bd18ae1b7206bc019005a0c2c1db83e10c0a067c0d78517042e035a1f0c019076e00b41f08217036a064416ac00d05a90f860b788f3076e210c1858bbd112a219447e851f11da003447c84cb0ab606f429a87251b910ede185801902de00b41088cb71a7606cc47e88ed033e147c479436d833e06ca0d7c605033e352c0d7430b861600640b7888110ca17740168dfd05560ce441382a706da0afc0da83b7196e06448cc855907bb17d467743b7861600640168dfd02de21942ee8339104e0a9c1b682bf036a05e40d981a102ce0edc0078191053a003426885c718050ede00c802d1a7607ac2a4855511da23e445383931f2222e4220832a86db0a3c47e8dfd055622046cc85f50b8e17448b18ebb0c863e6447943399a2205841478bc3026a18bc1678211001e0cc66788046861705bc4328881061309c4402416f9aca05ba182cd2b1e1109ee7538fa5023e3c62131c8c109062372027c367085d00f62a8804e803300f46b28018809f0bcc1ae4019803209ec69d8843009e23cc00688f9007a2ef444a81bd04c6390427a857f1c91098e00c827b1a76210c00688f9007a2ef444a81bd009e23cc13181a5060a15e447e855b20d23b340ec9018860b152c32984f1063e1692131c01904f634ec421800d11f200f45de8895037a013c13182d58afe4662131c04f11e6006400688f90af223f42ad826320f109ee027803d003200346b28bbd042e084447c88f3112a15e447e8843037a156c7249079034e098e27d903a809f00f400c84d11e51013632986c0807b0064026803d009e1344006829b1b32171c10b8c02809f1344343800e807b00640268263009e003c01e829c84c7096c00c404f809e096e2a98ee8809f06a402780558cf6003a027cdfd042e003c155829d22f2219442188f311fa177415283b6809b0064006804f0556096c02a867b1a7636642e3808f11f2219442188f30bba36d201ec03d0b8e013212dc04f003200342f084d11a76003c33d8d9904b6171c432884318061774152854b20de194c69083f105be1694413837306a2219c45342278d16089c6e881cb1bad089e0e781d31c4d013e1138018807b0064006857f034213dc027803c84b7003476f876d0af500f627d803c84b30c8427842278536015669d800e8033006402a803902de) (ReplayFast.packedGroup 6 0x48403e867b0006000406d85e90032014429285830ffa232c46d88b10c86106c1cc8fa70fa5014644988d511c20a8484b40198006053c00081ed0a4a200c46a88e1083e22da005c30b229e031c0b4809f0212048400c807d0bca000c0a7800100a2002c1fd87a50ca61e7c1078491033e14f409d835b06e607b4113c5210a4a23c20f6c7fd1196236c20f88b08017189c003868902f606948ec91dd0015014617e81a303520142090d01d0615031e185914f00320914084807d0cf6059405180c7032e40740bc8120832f0afc0d1879e82430594001814f000204842a685430c52383c1c8847b0712167c68e86d10ab2130416f819709ca1dbc8728d7c832f232c474889f06664172090c0010bae036c0cb852511962234090881e832f224c46a882502430a8407dc2851cf503d600088210a42207a06dc0011082149441d40c78caa0fec00382bf0d1206940bd8bc100150066097816908da028a001cbbf000605a4051846508c2174c120800302d2119423085d3053a173c2e285bd08be0e0c00980bb177e187c00c8067196e15242aa855305f208440f38029212a09ac017c30f034a0ca2014c2bd1bf90066001816908ca11842e9829d0b8a16f422f84af002602ec30f800f003200a42a1854b032200bc15f8268805f003c2cf81e50afd00a630f800302d2119422f8013017611842de85c50ba60a740078019177e173c257838308f6028c000826904d60aac15f80290aa206440cf802e80530004014819f1ab500a6155857b0aae00a427481a5065900a627782df00520c54038802f805e031c20984191151031e6c48277105500be30487ff1006369478f40298c120cac17d80290fea1fc46d285ed097500a605d80db152e2644063822680331e94134400382ca2d52000c019000203ec47280290006236401780f516aa05a207ac805177e22e420b810b026203d40a8882682172efc67180a281eb04c47918089104d00be5df844d07d20fb42314003800603ec00088e5005e32dc47e82110f8e1bfc67288f8805f03ec0178827000600a4402800111ca042c43280f501f6210c00088e50052201401788270006042c43282a50bba225410e8121117211d409b807d032e08ec37b826c832f03ec44a800111ca00a4402802f104e000c08588650bba210c019800d032e23e2090c2a5075e022c67980a51cf21d1c78586f70d59042e33d800f229e01f404f88b91fd633ca001c0fb005e209c014880500022394090889500060914421800f0542453c03e809f1172176c34a8cf2800703ec014802f104e071c07d8001005200bc090889510ca0a7c2ee882711ca2014001810b040a084442181bd0d9e1b6c330873103ba197c01988b908ea085c01e88fd114e0e4c199837b20f5042e07d802f104e00a4090889510ca0a7c10e85dd021615ac0f3813702f201f4077410b800603ec000814f10ca113c24880fb000200a40908895108606f414f821d0bba042c47287db090232ac8a1907f1d924194158806106860d7c2c486ea800703ec01780290002048422788e511f20034248848103da1f1c001803303223ada0f6c895057e08440198191202a0a34812400391f200343e3803303224054001901e8243201433d886501eb2ef41388880805f113c07d8029100a0004472811702a205a424884811d623ebc08f81071e4a225433d80a08053000407d88e5005e2efc46c8029114e0a2423a882703da23e419980f5118e123423e90e31b5e3bac7ed873502421b6a07ac001005e2efc24880fb00320c340f688f901ea0c4401783a722520c64000802907262efc46c88a706660a2423a88270c6a239418381a1062e0a742e884eb036606c41098190862f225408384811fb507b60178441051218d45df8001003207cc29f8491061e174418386fd221103d6017844101f60a2423a88270c5e18d401488a7000223945df88d906660c5c1b582df05ea23b42ec84c501ea14cc2ac859b11fa0dec3aa8fd702423b9a07ac78d0f221d1439680f5069a05e402181ed10850dae5df88d911ca14e4463848d08fa42ec86583471dd50c5e017844105120f2416d4289800203ec0178bbf11b2239424080fb005e006400080290512229c1b588e5177e124418b88fd06f63bc47ef8db92286053c08d9141104d0c5e5df88d9062e23b417a906f0da20c3a1b5c36b10ca19ec04e8895026e0a8c413436b854e357441343178bb21b5436987d10eb20c5c47c83c30a8623cc29e85f10c790c5e2299045118e0c344794289914e2efc46c88e507260c4418b83190da236f41e983cb1a0e231c413809d072a0f0c837847d10ca3ce447c82a721e900a6000802f177e00a4079848c805300bc144800101f600644728bbf11b212042398311071a0c5c1e9835d005223f401e809d0a8e064401988f90af61574817428985e20d5a143c29d001d077e1798356805f000407d88b90bb60064017861d03be11ec16c84910c6a11ac0f9853f0a7a209c47985d10ab217c414e8641112a3abc3e841df820a077c14385d10b861354187836b016e1bf2143c8e5020a2364240800d11da22e46ad8573049623f41c988a705f20dec17290bc83bf173c1d6830d1ab504160ea84630c6a173c29f402f81f600044728019005e041423d84831c65041607d88f90032000401781d508d6209c45c85db020a)) (q (ReplayFast.packedGroup 6 0x42e0a780030002175c1db88d50a46233401c8f3109a2226c3438837054a042c45686d50db61d9c35881111036058c4648cd3028b0dec2544111854a010c048812c8217110417a836b01f30e4c196405d80020174429828f076e23540068523119a09cc43a80cb8af63d82063cbbf102e102c20a88190026207202ec28f00b902161cb840b077101765df8131000201741f883f7018e149442d881f010a23a2063c13110c623dc042882480bb2efc098800d00ba218c47b8825116e0216682810b07d101760068bbf02620004291805d0af2208447788b310ba34141f4852f01223a1a02ec0010262134402e808500062efc049c0391e62141c07c81010182111c5de83930196222c441837b06d1021600685d71046202c407868710120a9436a87d105360aac2f4878280bb1344000800d177e04c400180c30bae031c411880b102e087414f86870da600e4404919f037a33ac0bb814502fa024c04281110d5206e433986b5006a386c6ea805d02ad05f62eb86cb225a08ec78d8de902fa1aaa063c4d11a0a031c68282a3000200345df80030bae1a1c0c781bd116a024436d860f0e62141c1dc83971185063e1f48d05177e20fc419810b8a5e024410340c7801a0fbc42f40038002000c0638383080600340c781df04da214c431885f0216148c098885d1016134468283ef8d0e06f4415426d831e100c1c1800300020fb4085845111aa148c4668d8322c22f0c17a80a283bf063c00181df0cf60fbc44441df831e100c0068383018e000c429885f177e042c6aa84371016077c682852f040f15ec743418f8006113c0c7820704d9063e0c78403001a0e0c00180010cf6224c4488523111e06347988d8322c2220c5e182f50666203c05183e8831f113c0c783f304db000c0988403001a0e0c063816504d90fce0c7850d0805063e2018383018e000c20e818f10c620942288bc307e5063e20e8403018e000c0008523085e028c0528bc3026a063c23884511b0613c4459883d110a0b7c150904288a30634201442f885e202c42e8bc31e7510be04f8821031a107e17a9160883b100c08b812101410ac64208dd905622292005c5510015100e1c182270806101618582250c0a067c13580bb061a01c2201c383018e0004431852510b50fde00088b70a4a22c21f8c2270002175c0f981af1a6e18d406d855908be118423d85d31afa0a743e8902b0031089e000822711d6148c4734227844e00021f7c10b07db453c185438380060a3a158c0431d863a641998107112109b6429880b1096217c19983e882df19ec15482a3048a20ba063c0c70456000c0b78bbf0562045c05083e904da080400087f70fda0ccc400800d07050fa62e581df1f56048c74f42b182de000c000827702e61f720dfc439037d05be11580a5056205ba1f0c7ff083222ca0b7c0c70006000413b816f07071ff41e185210ffd0da67908f1102363a0a158c22b000602940638001001a05ba0cdc419100105be098822b02de09dc0cd8bbd0fba20043ef8d170fd5077e2e58f0e818f08ac00180010706148c06381df014a09dc158434d854a2022158c13105621f720efc00300020e0c291813b018e05cc5df822b001a175c05081df069a0f84153808719661b4c40087ff084e1d64798836b0fea1fb41b4845287c3003441188211e620dac17a8813103a221c199837b0c6a1a7c3688818869b08ac5df81df01420034158882310423cc41b5881307262074199837b1ea10ac6006822b1a0a05bc13b8bbd10021ffc3f584d1037a1a1c3ef41df84ee1fda09dc60f0001002e23982f706b9000e000800b0276000c0b2834d001604ec0018165000214940ef87fd04db09dc00041df8aa2077c179838b1a9a0d720b2c00110c61494291885b1e622172001c13b0016000c000826d0562218c429884b0a4a148c42d885d001a134442f8687066620ac0b280a110160dac02184371d010ede00088d50a4a232a1d7c001114a149444f438d85ea1b42158c26d0016000c000816501420ac4006838d02de09dc5de87dd0fd61fdc3f68801020e46a21c6c00b014210dc1b5c46d0872149a158c13b018f00041a680010a4a031a136c13b0016053c00085d7056209b418b836b00320a7c1c685250ffa236c44f841b22f50e36005813b05620c5c1c1c34d00010dae12d82b0869b09dc40143178002218c292825b10b509b6005826d00010ac6000800b04da000c09d80010016053c1588289062e0d0e13b87fa862f175c36a876704ee200c3fb87ed05fb0dec88242b18bae215c3f18863109620ac423841b06f60a846c7413b8016000c0a780010bae04ec0b48cb705720ac442b87e310a620ac423841b05423d9a15cccb7053a1a0c02342b1827632dc1448003029e00042eb860f04ee1fec7b387f685130a7c152882e8277002c000813b04db2ef40b7c16f0fc6065e13987e682df09dc63d406d80da025a09dccb7001e0144005819101af085c06b854303ca05ba063c2770ff9014610b854b17810066000888d0a4a224a005c30b044a0c2c084812102f2453c03e80030002031c0b4809f001600642a1854d00a2065c09d81ed99a622b44688c231135065e3fd88af11be227420c8c2282770004240860f057101463fe88cb11b6106c24082b880330c2c08482450016065c31682c90556453c0638169013e) (q (ReplayFast.packedGroup 6 0x32dc0384093812601c400180f1996e085c0c88064812719ec44680710032000c00083ed06160a3c03e809d013208946c5814f1162207c46d8e7b073210547d386ae80e3000c0498039044e03c40cf81b10366032c049822701e2067c03883ec81e300040788525012621e4139830b10b501c6000860f0006024c01c81b10366032c03e80930002006400185d7013a02640c483f700e23302078c0930032000c00085d701e2218c3078d47104a05bc36583ed06160274112919307ed03c61158003012600e4113800104e621fc0cf81b10366032e10881908127006400180010bae0034078825b01260cfc06588b711ee21041cc833302160ac444988250542332c688807d19b22382085c841116e19ec0948863014e209402183448197006404980010bae042c199813b0daa1b4c3e8871521ee0064000825b0126175c09d86cf0e3a1984369871502160ccc291817d001e063c10280cb037a077429b84fd02f2160c260824d09dd032e065883c831f00042918003031e06f441e81b780720db20c7c019066614dc2c2906082fb223c065c00d0196003a09dc25b001a000c09d81651a8e01c20b2c289108e0a84415413b8cf606e4094cccd008d042e12d800d107e042c15282a110be19ec448410b801a042c00c80f1116a096c000812905be183c8214129801a1344839885f025242540074129977a09cc43e4093801a024c4518f310215024e04988a50aa2006407888b70732096c42080010bae04a444982a11e620bcc47890fb0bd6132c09d821d21e104a6000867b177a05f409d409384b600042918129012605943c08f31111d0596000815702f2175c15081bd0da61b3c38a866103ba161429a84c102c70bcc70c40938002096c09485230006175c4508039012605e40c6813b054a1b5436787d10cc2058c0078883033e47340ee4163977a0a6c43482ab0bde1e0a049c003000200e429188a104b603c40da81b1033e0c2c00783391bfa0a0c0538813057e024a0abc2f3077d04a60008523025220f209dc165109504a679888308217000447b852311dd03c6005800308820bd416d839302ce195423686d107122d3202ec475026d0066001805d0032021604e83ec8033006465b808481b73e1c2cf408581e2017400c800300020c2c1f686530212454403e817900e2021416782c902ce0aac2eb86d50fa217a48b2864308f615642ce86350a96150c22f81ed1195021610b801980ba006409083b68033048400c40718cf605bc40782a11011006633d80030002175c11383f700320c2c12283ed0212181406d807d02f20fc4150803900e2067c36586cf061a06cc3a18661040a02140ee88c281e312f402e830b044a03c48b383b681e3000c23481d502ce195409d405d80ba042c09480a719c603c209dc031000503c602e8129014e01f4000885302ae05e40b1813b0dee03c4000416380060a7c4448bbd0671055e085805d0252029c5e1828f00020edc46a8d830a462332094c10b00ba01f40018bbf0136214c40d828f025104ee1398875047608745de888882530a9c5df80030002175c1db88d50a462334365844105ea1344896912122c2174c0bc829d04760874444410b80ba000c00080f701d2042c09480a7177e214c1db88d50a46233417a84d1224209cc874887482530584001410b8006058402e807d014e2efc1008853196e206c153889b029e000441b8043025a1acc078c5d70c49017600085d700ba053c0858bbf027603c40c78cb702ae06e409483ab08c611ec0ef8163109e225c42b41638756118c23d8cdb0c6a194c5df80010bae058c0db84151066128c8a187d106e63e7c6be4163977e00042eb88af113a058c41c41df818e06dc40e41b983720a9c1a641b990160aa441541298002053c5df813b031e03c465b8157040e06e4094826d10a104a65df8285025209b445441298bae02440ef812911310a1640c826d890606da0efc0910d2a233c0b188348373215c45788bd113a207441c839701221dfc08841b78bae06da078c003000203c44318167177e22dc0a785d711c210540dc88c5072e058441282a71ef506e61d58db708c6209423d81de81e304ec078800d177e063c0dc83ab1b6e15ec231847b06ea0004291885d1166237441084150bd2403c153815a8373063c09d80010a462efc0a785d7040e06e442e88b311822374450839706f612a46c78f050ed106e60c7813b037203c2103c2070816105445e42079152103c45741b989a200345df80010af60754249863508d6118c27583950b8a174c16f8513053a0bec0dc860f0bae1b543a58cbf115222bc2f6848307c506e60dc82a705520c5c41541b990160a7c40740f1977e000c17c80f108ca111c22f84af05b503c61d78bbf07ee0be40a780010bae0e4c078846108c611ac23d81b90a4a218c4708825082a077e25282a7194906e62eb885b11d6236c40f837b082a0a9c6c740f18002089c00181b910b600e419680f121d209cc43c41b980060004292886300720cb407890e902fb09cc43f413b88d2000c0b381d482170174429810b097a000c09d8ccb103504ee42982a702fa01740a78003000206e409d88c90bae09cc0db887508f60c1c2af88ba837301740c7c167000505f644d805d10a6042c0a780010bae22b40ab881b054e32dc41b8163850a04420abcccb0005) (ReplayFast.packedGroup 6 0x207e1508d4e8d9b0ccc36646438c8608ea40dd07517e520661bd82e503c1198e28f8662902f381c0708f74902703440668e22901f0e5c15640838caa020a253c14f094d202633590110b151fee155901a8f2719543c945878546161a3f6c3e9008d191e1cb864683c7010c0f141fb88da07ea3d4c55b0b15133e26684ce837f11b40df47978bb23bf23c8d09314be0aa44fa411f8ede1de48cf86e10dee047a3c3c9e3054e298a3c0c2a1054627923bfc17902ad1d8617a843f226618b431787608e0f12742c543058b86171421f82e084f72d74552840b1531048e182827b0246046474a442988521c1c591477388ca11b41d640c586ca031224fd009093e435a1e6c04303bd038e1e6862b01c51d4647688a705ca22e23a3c8230aba209234dc69b0dbe0bb239dc3df01691ce62ec85db18691ca62a78bc0868b10e423683d285a30b441b742c7868a0b1a1b7c02b06de365a349c4151405114634984510e523a3a395c62f059d1ca61a38f96803b00740c184948e4f0e44192472385460a7c4fe470d982e3244632840918811c1e2448b18893b0d04299449b8936401424c849c8937126c24e46f3853e2742375c273127113fe27f90588dd30e0c48b8091128d1b761548a7c8db31b6436e895f0816254236ec40d08322df236cc94f16c2104c5b7402d805a077a36bca7914ca09c449943bd85ca0ef46b546b98b8e174428a46b58882057a357c5d921e51ab61bd85908d57105466f418f816e063a104c36913e1057603e8e8c819f01a410480cf02b90da61b48989012224f2354c3a70f1d1a7e34f87270112021c58a469f932a246404889488d2f15841f7468b88322f7a341cc91082e310218dc31b165919e67a58b3a8ccf3a9414f82a71439198615382a315d1197e50a89f3142a0a8c575463b855e451a2f0d19110bd15e625885e0824b17cc7fe40198bc6006202fc05f024914a62a5863a86cf0d9c6bd43fb8caa14a21fbc65307ed0d8630e83fa81630d84058450f8a1e15e215ccd11057103ae07580a08ac7109c2b142158a9e085223fc54508fd195e00082bf22be3602328c5eb1d59191e2ed8d628c87176c37846418bae3aa231ec5f314e916de2ee85b68c6f17748c241498bca32b2018c46f0061009e01381491a51186e237855107162ab229ac4c30a42102c29a461585ca105434b45279d56367204dc4750136110429345f989063bea059c54f0165178602385cb8aaa411a267c4c3099e195a2dec2df199d16e630183ab086a3f0a2d1c2170d81167624182af2335166e2b084f48a6b14d46b8411da40604748c04571869a15c22cac30f0655164e2688c02855b176c1564587820e1c322c2c18b02ad15ce32191250b1d15ae2ed8ebe87fb0c3430183a707f914fe2aa8d208a6f17846b945359e861382298c2a90d9514a62368e908a3305fc47a451389c61bcc25d45118a22327c2b48ca08a2315742b08c9c8a1b15844e0450b836245840d04509828204fc3e644fd8552010c87581e289f70bcc6ba44f78aba1cac67f44f58f2e162a274c56103c1137e23983ca8977087414f823a887710ec30d44b18a8e411a257c2af15110ec61d890f0891b126477240ef8bba105c045848d0bba022c077448d8b6a0ab20bbc1bd02ed11f68b6864687e715f41f9857e80af0ea402b445789a6092a149c7d10e061d6c22b829288b70aa41518a8888a7176c7be44518d263e4a049c09308a20224048894288a3263c0438b0e885f1574891441d837a31f2201c2e521710fee2a486e287ef153c31140fb854603ea1f9c65107d10fc636b84e287df0dec2c543e98c3a1b621dbc30d076d0efe2d682ac876f067c28b43af844a43521c2c46d097d0e0e1c18089011627ea1c1ca35010e2c4a1b4c3691456021c58443698112022c4f84351959a2af41bd8a94868b36441a284190836303a0e7c8851591072e0e78ed51d72072c765434d8c5a0b221a2cd9118aa364420b8c1886770cec86b858521410cee2c18587214d0c5e622848318d10c0e8b78c6c858f0b1c4db89950812268a163c2c7231e262a163c4151d150ac64ba897b082a2612148c14d2021078628f84c30b1612c4270411f843a0a9c0bf86e9037a078408f823a85130aa46e0415f85e2057a142c65307f509b62e185c505c1093616f8c14843f06f410f82af05420a42113c40b1eed08061508aea83b3151c2aa8046839f073c83381d32041073e0ec81cf202d07b62a3805281c7142c28885d4816b02d488b830280c7018c071922483bf000474241dd9212243c20a89188147028c8a741b38832106c612418f886a35220bed10f223905be0b7817d13aa022c4e6417d810e022452b416f924623fc048891a8277068c163410b80de0d6207ac34101ea14bc39c921b067503d61a083848127244c518808b13ed01c60ea849080330e9c8364003862213aa000c0710002152c00685e10032113c00186532332085c36080931a260ce46c586370afe41bc1a882f508f1024e03880012332085c04980028133059c1634093801a06dc2bf400180e2000c00080930a42042c04c883d042e00e40d981b5033e0c2c0c84099821601c400180390132064410b81b48133000c01c800101261484038801907da0c2c1478217097a01f404e8099029e06cc0cf80f5114222cc17283990ccd04a604f805c8217)))) (q (q (ReplayFast.packedGroup 6 0x2c1c2078b0a97c3131427091570cc92a1e1578ec094672424205890a921f243c207890a945324e420a893e85ef0bdc3854a2397c20dec61246e988da0e321b1c55d01ba3b0454683630b1504860908a4287071ba41c18992943715446c14a138ab60fba4f0c937066624f23f6c6210fd916ae20a85aa896311dc25849d1854227421c2c6550709224e31a8d228ecb193c08947398bae1ce22d3c5dd2005149e2ee8da886bf105429340f58bb21b2a027c35f01e900ae015804e877f169c1df432f915a0cba122c5dd1ff50076000801d048a0c2c3028225033e09fc80e8109229e4544819826704d605e407488a313ba0aac14789e30bd21ada1fec893082a103c514424593c2101c1858605044a067c13580bb048a028c6888885061a3cd46db8490848b0c2c1128605033e09ac00e80bb021205e4819901d13c2101c12280010eca228c4ee8d190ede43941db83fd0ab244e24f0c00106161814112819f194e099c1558f07076d1b764f082a30db9278650982a113a9228e45182a90542286a451ca8505462782090c00114462094519401d8242000400e830b0c0a08940cf826704d60aac8a7828f1a5a03a445183b70ab22a1c0518d111b6e12447e2840722d52a1e00e828f0616453c0cf82250c0a09ac69682670556109c6af83fc803b08ac000801d150e030c18582470c0a08940cf90d504d6453c04280ed176e30440cf80010bae1b3c38c823f20d52c8e2f48c17030d2a062f48a8090f73b047b280dc803b08ac00085d716460c2c1238605044a067c133826b10f6329c061803906da081415f906b229e173c076801d040e2ede8438bb720ad007600e83730d41329e1128605033e34d243dc57b076d10862f786110f6e19ac3d8878b21de1314760855d01ba1084157887a89c715743cc87d1213a163211fc4c10ba208fc2714b23810a2a1e1858605044a067c135857b076e02ea540c001030d180e1868603164528760c582110369233602388cc93bb277450b82a91501277615082a313b923364668af30542298a4f1ca87143a0a844f14a8785460aa4543488784ee25321a4c5ed110d012e1a4804a994b15740924bdb92ea104c5ed4c9d888e322e0b38c7b80723b5a31cc63912b92cc6301830d166131be21383fc98d32db420c895c94a7111c01c80a7097d00c632a8167006127a652989cd054227a2361c6c3082a106c4a74a8398d22a0c5b24c69882a103c5b04c6784e631665c8841516d90b6e22082da98af09cc4ac4a6195b2105456949f793ee0aa453046578cae2942629c2a71f1d19de223867698871054615c40b1631142e01c850a9847149433f4c15854e283a608cc3308163162607cb33082a2c4a601c5ed0bde2dd25f5c2f5223d229662188a497bf2cb420a8b0c9507102c5b9432d85f20cb250cc0a702010cd67d6833492ab17bc7fb46c392aa10645b24317862e120436149df9432277c1518a8294330aa41508a1897633fd458748a9971a10545b441b3836622a25cbc03916bb085c8314b55a21a2d32533ca6705420a7c5284a6794ce0a945674b4d8c060c342138b23874e2cc2577cd2512992b26186847b0ab22b22574c2e5199d2b2679a8f70945b10645164ac79772104c4b444e58b621392529c2a90546294a556c4410e15036e29780da94fb085c0324657854a0aa44f34285851e3fbc32b828494eb134488c4a31945609cc89a4a2b95c209dc4ae4177820e05da4d1c0a903bd1e1e3c389a3055227ea50ac09103bd0a4e52e8a5b14a60a4c4e649d185520a944f449a384560a943c3499585ea00e42208d06932308440324303a2de0c0c2448c5292270c3c19348f784221e4a477ca6105420aa4577804713ed2356152829f054e2a0c02389de8e2f1c5c615841b13252346581885f06662ca2466c2a5053e1e1c0238a8691973b6c645488389a222122c9c5451e7512fe0b3810086234584188831d1b0618d43169161033a232c25f43119b0618d43169161033a12fc188859289e313bc27885cf1105232e1898592917b1b442138467080122ee20a840b17d5016e7798e6b1f36016c7f048b7975e103c5d848939ed628b2376c8930dda3042459c91112fa010c49548ad915a304c209898e915b1064205899c8b330e44223830f204d02ae1cb84830b321ef43e4807d015635da454c9af082a2632452d07d18cd0ffe21383a70da20ffc39e4571842e15c21c2c43d02ce0e123b9cc4704ee10a232ec65d0fa10cd619a8c248c5718ac3b9810e9147173c1fc8c6e8e531ca449c8413160d1ca620584191275084e10987289137226c62984131369226e20d840f13412266216803902ce46322b5c3970ad5225e1ce84890b0d224e209840b1319224613b8910911f10e4444c0a10cf9221e24185d70daa403a442c19f2225220e31a83ca90f701b42c548758aba0fba433c2df0d530dec667429385460abc73e8481020e0a4a212c4250d5120fe1548ed2907304648f3483784220dfe32a837e9067157435147ed8166178c23a87ec8e7703440648df0829739b40688f9c80df052c037873a90631554351482f829e04b229fc33302b112c629f84b112ad060626185f703011dde0bf851280b3149402c46e38b6235aa30ac5550dc516ae17286150b5616b43bb84e0904b40e47504823899633d2410c47721b91a8e33586a30b19) (ReplayFast.packedGroup 6 0x5263b889de825f1b54271405593c64592017c41917b5005668b8189002a453c02a40159a2e08ac18582471aca005410b828f02d2027c017844d058e0004068ccbd210e052c373402f8002345c03e830b1aca005425e828f0ca605a404f812f0bca0fa41428629005e06340bd84d702920e5406881b304c23354457840311bd05ee68b807d0616359400a84bd051e194c0b4809f025e17941f482850c5200bc0c6817909ae05241ca81930f6233a4068c8b911f223b420188a6805f0634000801d19b622e447c88d911da229c1cc8402802b0c2c00a82bb03090056000830b1aca00bc04f80d1058e1134653807d1a2e063410780bb02f615d4155811702f2124c64d80151a56157c1318303203622fa0bdc2ab1aca06340bc8d5b102e05ec449848e841f091c11590b7210e052c38786a71fc5052e8d986fb0d4a09e482b81a5029503460008d170616007c0c6823f09ae08fc68b80d1061600bc00f82ab013e35940c68179041e337c34189c511f223b42f886b6841f007c09d8189013e359403e818d02f2083a11fcd1701a20c2c017801f0556027c6b2807d031a05e46ad88170c6a18b42a3823f11c2098434189c5114e0dec2f8859a84c3106c20a87f0847f05ec66d8490841f05241ca8d5b041e22e4421889505420ab2107cce90f62064e3a08cad077222d20bdc105102e18b42a38bc311c2053c0bd88b9114e23646a188ec82f717a430887b10f5e1ee43b8874121ca1cdc11f88cb09520dec44f413b8c3a15d40bd81a90d09007e1868885033e007c28b40d18616181c017809f1aca345c11e807d031a05e4134826719ca064c0d181a5033e04bc164834d0c4e0344000857d00e214f426b8149072a0fe419482df0276083c45c88f9217223b2107c3e10e2e1f3c0d9413b800218fa068cd170616181c11e826703460b24313834d033e09a40c685e507d6205c26b402f8616028c33d830b041e329c68b823d01a204ec178915d0b8a00bc69a413b81a21a74185820f194e345c0c6818902f209942e285c305b204ec155826107820004233862f1a2e00543b182ce87830f2c23082df1ab6051c1e0845b11fa1e5c47643c19136406c025413b9a2e08f40b4813b0f3d0b66000830b041e034468b818904ca179c2e185c50d3a329c0c6817905b209841e0863508ce32cc2be8cd9091e34721e0c46118e90b6634e862284cb329c68b823d017609ac0d283930b290346185820f194e345c0c68189080e0f1421f83c1078e03442e185e7177e0004247817904ca0aac3c08cfc84cb123c16c8c4b017609940d1834d0afa32cc24f42d982f202ec13281a3069a32cc45140d18616083c6538d17047a02ec230826b034a00042478d17031a06242f286850baa126c6258e711f42370c16c80d1137d126e2f486110f621dc411f89dd030d0f1e21f83c1078a0f1c203830b041e329c68b818d0312126c2e185e70c460984230800118eb123c1558179002a34840a7857d19b2312c22d8c75233634146e34cd999b234a630887b10ee2061c4efc9dd1cee277a690c48f059e18b46598cfd8afa228c625845b0a221b966e3919a802b06a415f80148c47179c2e18179017609940d1834d196615f469484930002228c690449f8a22437a24dcd170616083c653823d017609ac0d2830f07260c9a00ac48f0dca311c77b8e71201200547f3420f8616083c05142d9847e1c643db86cf08b63e044ef420f8616345c0b4820e8583068c6f2420f874e08f40c682c1059e18b4313862f02920b641078c6f0a7a135a160c60719ca06340c480f3084e05e41608d2d093e155c311849b00020e4c248857b21a232ac86b8cfd1ded126e079842708f631bc00088e10726126a24fc0f3084e187400c88170c6a000416c839311c2126c24f48e191ba236c33188e09a5b06a40d18247045600045dbd0071cda03845db4d2ba146433477990db234e421263ac7c91921232e63a88f511961912694c493041527164e28c3b082e3232341c6831395337e38b81b32036073a63acc3319be31d21decc0b1932327c1de8c409a4f06cc73b81ce9a4b26743de898e858b18bc16281349a4726bc28f89b09a43144462590de864b0e4c1924d1d8a22312c86d4d1782120c2a682cc4b0ac2325477f8c8c99eb15842c647818a8e32ca22dc78108b6287a451c8a3030d339e2f78d9c99cb04ec1334ce39f52099a66cc9e3030d334e0b48ba899a3150c2d240198c3a135400c468f82121a3c15e414b9cda03840a58d2d200d228e45190ef13b903560a580e701aa381a3a3c11b0e8d32ce2be853a902f15f429e48139ff23f3c77180151cad1b9640988168ceb030c115824704f21b9433a8cb29647278c5914ccd9cda33068038ef5002a3f8a65ecef5210e017c8524cb39cda1af477a4cad8ee21d0468c83b911611a2634482c89957437c844852f21a1004671180111bc113d62ae84f48f1f056c27141e38552078a0dec1bd15411c9e044851f077b130c1de43f58f1e45cc1fa872686ab1dc41aa8cfe98870efc0c34c258bda103c0c343b18bae0ec40c346e385be354a07ed00d16cd030603e8539018203f22d3cad315b216ac5684591855e3aea07ac7b301e9137e37185a6874b0dec1f781451bda16448d081f7028235120e0c42b074e137a03cc3a515ae01e40fe81c0848b0e741224c119886)) (q (ReplayFast.packedGroup 6 0x75c0ce800104e61b0c5418039036a081407483751152158416c40e98362143c07443ff878a314c54043c586de075c0ce80070002217c1e283ed078e00e40da820507f3157416c43ed87d610541de89f2878f1b0c13a8a28878b075c0ce8007000217a432086110f6e0eb4335881d078e27aa0ebc19d06de001c00081d70f0e0f14320840707da0fd61398c68878b0004003819d06de075c3c38b1313f6298c58180430c82076c20583c5163d076e054838303bd075e1b7819d000e075c20381db07da0fce1f0841907d70fac15382a513a90fb60b38039078a3b5a0edc3ed03ae06741b780070c1209cc0ed8277078a240c4a780a915de28521f6c19d000e000415ac5d710be17a436a82b4878b00e42b780d0856b195427141db880e322c36c41d7833a001c00081d715020f1415382a5139e201c67480dd17ea3b042ae87b7056a0adc40441d7833a001c000885f0c8217a430883ad139a03740eb81db1d710fae52b82a913d907d60fa89ea86df14a41b783e9880e08fa1f0c3e1054e0a9447f43e192360aa448043bd85520ef21e2c85f054e0f121b7c00700020dbc1e0c7870c810dbe1c8819d000e00041e08ce906de1ec40fa86588783001c0008ce90f6e19ac1e0881d0c820f1e43a83c5a156217a1e0c7b10cb20eb63d790e50f6e19ac15482a710520eb21dec2a714b90ebe1398aea875b0d8c42f439185ea10e4278436f940227aa0fac2a9054e2952067c1f5019d0d5e20890c68657105454d427f84fe2aca16bc2d706dd07760ee841b14590c5e5e38bab179616ac5d9430b975e01645d243038f721cdc0a242c185822b1a16cc5d70f390ab6487841b055909ae5b7826b16f90b261728d0885870e7466142c18836103c4b242ad882628e2147caab00862fc2142cf69185109fe13f841b081e249213fc92908262a9213dc3ef131509ae2048b9284d3290451b84091475099e61682e517fd099646388b9009a203a131d1890d9508fe17a84f0847b1764554422585ca1aba107c2ab19dd06f646284131005064e8b487a8831b130c28141898b160dcc1aa4185916e102c20a8bb882f71354883414b98fa30fa09dc13b201505263ef8275105904ee0668fa2821f30fc0de8bb481ef30e461e40ed849e1f3a074c3930655039e2ae8c4081a306840d840c78986007202acc8d0906317a00ec5d91ec500566d189a11386264c29a89bc800f00040038085002a111c0188ac5003a20dc6c580830072059c347818d00aa155c185918d097e01f4342845911f222e447688a708ca416c201401d80aa001c00a84470072059c041830b231a1a3c0c68031010a007417c8d0680ab005400384471a22020c18582bb0072059c8c68d8b006220dc1bf868f031a12fc11e820505562b1404280c30bca187400082f91026341c1948d37021e156431583ad08be11ec3a8800108fa015200ac67b0029016e647848318c5005600080070616454413f8109229e016c082801501ce03b46b280e908b6021403e8179203a091c11580d10a22031c38680f6820b11a40ea40f7818e0ef2076c00101d903a60738007061604240bc801504fe35948a8901d010a00042f4804d1145016e07380070616453c6b28247010a00e4061848f020a312c09d828f01ee03a4026805a827700041858d6501ce0414625848f002a001c0768575093d03b66b28225229e021401c80c30c0a067c1358ce3009a03b4666410581ce001c185914f021205e400a827f1aca454480e8247010a08ac00e8001020a034610b828f01ee013406841058bd21ce45918d2907fa0cd413d8531107e1d143e888f5062e028a073c007010a0c2c80e8d650e72453c03e810902f208948a8827f002a00e42f28607086a463425983af00020b0c16082ab033e19d434484d70baa0e5408284bd01ce04ec22d88f9196223ca09dccd5082a237c20188da820b23840738415108623f447c88ed0a221b12073c8b10dba3b7445a40c78e721b3c38c86d30e2a33ec0638351179a325420e8c96818f3b748888da111ea0b9461b40a3951a3b946448415186d005633d801480332ff420a8be4802b001c04280390bca0c2c13f901d22a2453c6b28739002a12f43298217051e3fbc1f48cd101ee0aac23c8373020a000423d8675003222e4421882711da2ba44534019818e459436e82a3082a222a00ac007061635940428039002a00640008675009b081c45c88e50812231a00cc0070616453c084822501ee03b400c81a3033e0b3c3168816803309ac7ee85c31ab50056003830b0c0e10d405b801f1ab6173c40b88930801001e00a800713920c2c0518015000e085c1c8859f0ab22f0431a865519a21d5c02684bd0b02179421c8bbf00020fcc1fa801d0d320b7c47c88d90d9a229a003c3ed002a344418580a3002a345c33d8019031a062423684050002001c22c855701ab0bc41c58356800f04ec00340198616028c0a580151a2e062432a830b1aca08f40c681790456006416482cf055610146ad85cf096e035447e88ed203623ca06ac2df08da05e4073847b03f60ffc18f80bb029203543fa87fd207a1ffa06ac00101a9052600089e3222223aa073c05522a645940a487d080332efc000846d048e05e432a8205034606a43cf82bf176e12e424a84250032004407387fd10061ffc82888048297005418584390145) (q (ReplayFast.packedGroup 6 0x138c3b8878b19fe0b7c21284df128624dc3cd893c825f19542eb812e8937183432a85d7096e12cc24d8273120625344ac82a70591126e42f89371bde1dc42714249802220dc00381490caa006c0898a31049208dc24d849f09ab09cc13b82a71205127e1558ec110bd126e24d827304ee19444ac449b92aa061a124c67f1462127c2598059093500460a4801b0492004426a84ed8072034226fc27504ee104c56a44d5800e19fc1fa8407097218e426a83f50bae1b5436587d10e8a222426b8273123a14644ac44d798923b944a144d5800e11b623684bf81421cf225cc5d704ea039413b80df13ce29447c48ad08023092421c84b90186059c01c8ed7084a330400844b9800e0fd4320449b926e09cc4a643f587c209d413b86568493052400d80070936126433f83f304910ec6304872904e61b62124c4b7096618342eb86d50d961f443a283f509723aec2618d7f05920ec4124894c8973315c4a143f587ea251a25bc27504ee106456944b38dd6253a24dc499000e006c24d449f84ea09dc4f38a2b15a22b743938ad2893717a423e4499800e294a23ec67f0c820f841f5827504ee20945684149996e000410b81cb00ca0522182c3050ec102ae2f980aa88f30e9c45e44618be61672218c5210a4d1036206856a830317640c040e38bc6038a027c2d3009d108e4668786880b050c2ef43e98be617e21b4c11706d10ef61de881c81eb175c3d883110b56197c07a432b86562c0a188c9eb1d5e2b920edc77103b50b8e153829f142d0a16153829f120908de2f1823684df0aac8094079961609bc49f40238ee2217c67f8d1900460b7c262878b0bae0b8c142828306222ccc4fd83e910c2217c3c5875b11a22ca403c87a087d3119c55686d1128e0d5c58f43918ab23d4a1b7cdef065621d4585432b966616ac58942858f160a14188c55d0e0d0a1633386d484df10644124259947e291443a8a42846f18742a4879484031f844a383a5127d07f658082e5161d07de4be8a2106ae2fb20f7c6530fd9076e17284de83af297c25189f483a71e4436a41d18caa10c47db41c786562ad2067c14d019d07162ac853a82df17b42f588c081472fbc2078bfa8037001c00d80a322c2360c17a86351aba1e9a074c161059d028e1b7801b01462fac0ce800700020e4411f840701d1028e12d80a30036001c0b781c5057e071a0e2c529033a028c00d8007000218243c981cb02fa03a20b7c19d00360e6c00380a302de08147f780010c12175c2ba80e9039e1c5c0be85610b1a4234818879903a21b520b7c26f0f4d03a62eb8ce9040234e2051c01b033a075c00380011a2205840518039031e019450e85e9040a081c20281868147455400dc1d7000e182400d80a3057603a4268916105ea13b42158a8103de075c07480a30576001c26884ed08562a04203816f03c903a60eb80a30576001c00080e905ea08fc75181d281d3075c05182bb0036001c00085d701d208140ed8529042211f40e281cf0e2e1e6467a41db81d2075c05182bb000e00040b7821103a7101c23e40e98036067400380010a5215d407480650152073c0ed871681d3075c051800700021a3424d40a381460fa405182f503ae001c00085d719d21ec47518bbd0389028e00d819d03ae18240e98407014603a40f7c883058d028e0e9801b033a001c00080a30152073c29487170aea076e2b090311ebe037c11b8a288147006c0ce81d3080e075c00380010bae14a401c8065143a08145de842b038a1f440ed8c1707f21a8405184990509076e053842283a7074c0eb80070002076c108849e83b709641a681ef08c103a68a5803901d23d820e9c1d7000e000401c8a1d093d071621586d4803711e4203823f08f2075c0fe85290002006c2688605062213b415f81670396220c54b401b83ae07f415d819d08f214a4003800109b2006c10281c5042210ac0ed857503a507160fe801b03ae11e4203816f857e00e407f825f0361006e3468007033a0dfc05485290aea000426c81cb02de3d7c0ef8f3f1e663d140fb801b038907f623c8407047e075c0fe8083110602ec81f41fd8a3a084423c8001000e1474041819d00a208141f9857509b2074c0edc2d901ee106416c83f90a19074e054838303b63cfc7998f5f03a6006c0fe81c59b7e071223cc4b3042211e2259c1d7000e000424fc5e9177a10ac0c3449b857611f6215864088f31a3400381d70a3a0aec2158a8084b306d41a68258880b011c46680dd0bd2217c15284048403413c10044618152421c8168ef51eb2074c0b7442b93d2274415386f287130e241fd40b7874e10ac30380b70801080602382011199116e2eb85e919dd100e0b0918c805f2f6c017840b12ed034e069885e83af096c20181d7033a011c00744039a22075a069cad101a62b62100c201053e0a9453f88d5150a284c53d420190be08042018a1311dd116616f9160880b2a7455c8a85053e3672201ca5505422b92100c20114b9034e2f4861101a621d21ffca5b055227c21e2c66113dd0efe4f68eaf15cd0dd6153829f13fd050615382a5139d01a60fb8069028245da0ebc1d706df154c74d41d78a520dbc003800103ae0dd43c383c518ce09cc0c38b6d141e02441df43c596262ccc6738ae086eb075c1b78007078a0ffc1ba83eb054e0a9420a89da86eb0ffc20383c506de) (ReplayFast.packedGroup 6 0x1c3c383bd06f637b41be847b090604f463789f681a7085c03282151502001c11283f480f305fc8974059a2021a0200cc0010032001c00d81090f22006c02c80190022071c06980790c1200e40038bdf066a101c2eb86250d9e09cc359866b01fa463400f814f2346048420a80f517f104866198a23229103d620a8111147d016600c8079000e006c32089910f2100660008019042205f200cc059000e004400c83eb082a0ef200cc01100f203d402c80d304e605f410285d70d9e1c640908019025e0b645a8856117c606c60cf816a8243175c367866b0e3204840d986ad153e06c451a41b3903a2a640d8c17f09f905f60328078825f22ec20a8b57151e007c0bf88f517f504862eb841505ca0b246b5840b1af213045528a71110a2ada02cc0f50022034c03c80c3000e01641088641054e20740e4801b0bd233a43db87af0cd643940978a2510220c041b18120825f1ee439b87b70cd61ec40ed8a35102a0e9202cc641054e0a943c383eb00b2274a07ac00101a6004403c80f51322001c01c84070656006c2eb83ed00ca08143508373065903d60038011065633a432087b10f6e1ebc12487710cd643940e482110602217c1b7884906c5034e53e80798022006c000807901a603d4153889081eb06cc32040d381ea01e4008860901a60a9c0ee8277122e241c02c890881a7182400880f500f2034c00085d704ee19043678717058e0ac4335801f039e1584164827a81eb0004008860901ea19040698ff300f209dc14240f5842e32dc0e5817c80f300040038011003603d403c8b2d17be2cec4a08aff13ea05441818ce880f3001c00880d3000201e4017c007000217a45de802e81eb001c00880010036175c07a8bdf19d21ec410a81d681eb034c7f980070022000407a8ce900f317a4514868b083601e207ac5d70f6203d41df40d381a607ec0088007003619fc139827714621b0c25980591299034e0fd8007003604bc0fd8007002206c41fa8211078e28c400d867f0bd218443d887b706021dc4335885f01a60dbc55141fb800207ec26a81fb002209cc361864083f7000400381fb042a0fd20fdc007036300441e38640805f175c30887b1077e40e41884011805e00440b38655216600e422380ff01064a3c0b5c039036100be01781098422079a00ac01508b619042b088ac81af175c1ed8729078a33a43d88741077e089c188402f802204240b5827707c200bc17c80d7003619542eb8279133624444de86d30d9e439433581fb137240cc447896b112e269a0fdd1491dca0dcc23d81fa84f30044084816b04ee0f8401782f901ae00042eb86410da61b2c20390e50e2644b43a2827911fe24941a290331112247c44b8926868b08dc49684c31dca0f646c3427982fe35e400e82df0b66412c1a2423793861464498416b802204240b58bbd085505ae00d80110212000417c80d7046e00bc12385d707e6251c48d8279126e240437c8043107e467432087d1080e126c279819f1d7a05ac75c449b89ae250c38582df1a110fce008810900020be42eb86db0c821ac420980e501be2be44f7902314b100be17c80d700360044000810907e609dc1f0802f0dda1902017c0110212000406b801b05f20fcc13b810907c200042eb8641005e2a5c519817f09fa12740f2c20503c90fce39483db09361e1a124c24907d50f6e394864085f3006c0088001021211b405482f90f2228bc1ed82771166077a1edcb0d1282106432042f98022042423680d707b61e1c1f583f307c2016417c43db8022042423680d707b609dc00f80010bae1276365874509721274490897f1f9a260a25cc99312463f344c7449d85ca0b246bc892c87b700042eb86410db61b2c358874507b624dc49c82c91ad6250c24cc4c111090f6e20c80e501be295c57b902313d90be613b81f4846f250458d84130c81035e06b8010844b3fcc2154149842e0792008c001002104be6118a308023052400d8007044a00440b3843d070a0fec1b9847b00723b5c21282df05f204bc11b867885f320dc00381b8825f20dc09782f9046f175c2f4823685f309cc8648a76825f20dc00385d70bd204bc11bd19b0d420aac1028098825f27ec5818ccf14c50046003801b0cfe04bc26a812f002208945a680070292195415a83f5022608dc155885f098a13c4760855d0f16137c2998bbf13c104f652c82a913dd04be00d80070cfe089432a8149056a04bc09e82370bae09cc13b850d12b504f6139827715de24740bf8eb8825f052411282b5000e0be411b885f027a0b7c2128c05025d0be60088225000e175c2f48641097224dc49a89011236010c5a680bd12763a4c12883db23350ad60038a30844b126400381490caa006c518867f05f208941fa81130556135442f84c50bd213c42ae8ec109ea1dc43c584b709c2127449b422585f2001c00d867f056a09cc13b895b129a089425942b585f2001c0a482b51461143636a84f18bd2138a23ec2110f8d0be6003801b0cfe02a423e827304ee2534259890305ca024417c8f4c88fb006c81480070cfe17a423e84b7127224dc480891b05ca010c17c8ee285c70b8c576449f82fe010c75c449b87d61e44124c05903e900460a4801b000e004441b82490cfe28c4814849b177e127c13982771206256c4a6895912a60a9c2ad853e893f126c306865510be))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c38c87310e6a075c6bc817f05be23d406e41c5802608dc01481550a8e001c67487af21ca11f432081e5077a07142e88fb4846f0cdc0aa4225806224d2109c1550c8200c41fa40dd9aa622a204bc007012e12dc21581550bb2189437b8031085624d44a7894b123a240c10e817f012208ea04bcce90f6210ac769401382aa015c01482830bd20554003825904f6004c0ee827310be0124607806d07da155441987d521021e0a036c55d0bb23b741fc8d0300da33ea024c00710be17a4674818721de1ec43db87af02f21e2c33590e50426465406e842f06c6012404b4213800e28c44c8842283bb001c0338c5914c2077411b82a70d26281a0eec5e9028209245358d9d14e1019e00385e902aa17646748279030e1edc2aa81dd1066217c1538a0c802709ec0aa802904b2001c32a8067042609cc42f822505921afc0b3801307610b260188a30844b21ec1e0421382aa00a4033827b04b2001c23482c9080e089410942c9800e190416481dc80cf11a430f8555042218c403342c999d205041d689e684f705540eac469066e075213cc0070bd233a40c387b10282279c2518a5084b311a42a682170c62146a11bc1550aaa17a42ec86410d9e31644198236849317a48ca8237971e36745b54225891612d2109c031076107ee557885e83e312f40aa41c5838a184a0f2c3ff054e0ffc15289d881cb0dd407241dd982a2b8208cc9fb16522c4c08c8b3283af273c5388a6b14de046620a86ab19ba0464340415589b205520e9c5e9030e3b4c6128407083604244a8860312b105560038154836713f436d82050d6220bc1674155836605541398868823f047c68c41b390960556000815482fb00e41c98eee82ab05540088179036605f4153827304ee3b748979111003a256c16f84c3173a354c2f08c9d081e2e3a0bec01102f205540d9885f1dba0aa40be85e902f234643b887990ede439438a81b9196e218c43a8a8d0aba10bc35b90b510aa053478681f1202105f600881791a321dc42f4865509c605f441b82131461071e59785ab161d03b60768eba836711f40bec191002105ae0b3843d18f5057665b819082ab202c139880c829330ac585412f85ca0eea096c5590f8104862078ad482131f443cc848d229103f602180f586663bb2072cacf0546279a02cc2731295008e3cc86ac803f24bc640401984e6221a008c0010046001c00d80190022007c57f82a71441004600d8011000e008c02c8791083626444a082a71221016651f82a71659007e0118007003600643c882110392004467487b70f5e19ac8728059003e2cec42c83630602217a00fc2a72052096200cc01b0046227c008801b0046006407a821101ca1904032801e81eb00642f480110036008c00385d701ca074c0c38799003e01940b58205033e19e435683b2803f001c025801f0cfd039600c801b0046001c10b814900ca19fa00cc10900b2004400d80230032001c2eb81d30f321f4407288eb06f6452447340e5800e17a40c380e5080e320c6428b2d1d763b9413982ab08f62e2c2bb8bbf1149039618d841b137226f41bd914880b332dc10b801b0046001c53e81cb14be09dc49540238046183c02c40cf977e02da02cc109000e06e407280590022008c00c827304ee033c20780f501fa04840b5819f16a62efc2488c6e8243103c13985d70da6028c872817f15262a2c5488a691b8a0c1a051c5d70d96007489685b3098608ec5ad815d014503f602c85d7124225344bb86cb02fe007c3a288f512fd03d606780e500b209cc2eb86d50f3203d407e806502d608140cf86ad141e127c53b40fd81ea01642eb86cb0e8a44b436d87370046033c20780e5080e006401c80fd107a1b543cc8697108103f60bf8d79003a23d416f85b30e1608ec03e853902023174622814f05f903d600880cf01ca0164011827704e6182407a80fd123a007c13f40fd82fe127c00e82ad0932240a07ac5d70d961d1436a8799046e0dec43a83ef2292156449689c102fe00742608540819f004444e8011103a039402c827704e6175c365874501ea03f455d8a71019e06c455b40cf8bae1b543cc86db0d621b4c872856122921e5c2188ebb1dca0b641a380cf025903f60bf80fd09f903d613b85d7136a24bc494817f1cee13f40f289b081cb016401180070372001c2eb80e50836103c07a8b03126e2be403282050d420b641b9856122b62c0207ac0e50022175c36a879901ea001c2eb86d50f32019410286ad10c503f6102806481eb106c003891b128e31448ca837b07de217c8a4855902f6250a072c0070022175c36d86b115fa207452e8b330086465442f80e5127e019410282d90ab2158469b8b2e81cb039406f812c80b332dc02c821704ee034c03287de80b3016400382170046106c06980651235034e10b81ca80b3001c008821703962972011c0011502004401182a7103a016415382a5021233a43dc87370f5e43943db866b0bd2001c3c3880713a612141d281450d5a0fbc0aa8509215d01660088a8100460a9c40e8ce90f721cdc3db801901a601641fb854f042e40a47bf8a3c81a72a0401182a7054a001c1128f8c804733a43d790e50f6e19ac540800701a6008c0fa8849160607241b1902910bd008e0698ce90f721cdc3db866b0f622a0400c8007002203d40e49029004503d667487b90e6e) (ReplayFast.packedGroup 6 0x1e400e88f500420ed404084c709920cbc3f7865b05d6067c364804303323af2059c17f167e2cac03c40a38062004204cc17f00f3176408e405f854a01e2017ced910bd0056003802f0caa005465b80010422044c3c982ab19c215542a4801102f20264054805f070617a435b891480bf091c7a28f3f03be017c373867323661a9479b81a504be37c4781873b0d79026601782110f2633842aa801102f2152432a811305760aac00a8cb7000211b405980a2805f084404c802f002a02dc0f586350f4d02de0cf8605196e11d40d780710af631bc35c8d34805f08440f382110dfe005465b81c90002136401785e303d618a42a4834d055602dc30383a7084e2efc200825d021902de0bc8bbf0166046204cc01519a607aa017c02f07aa026200ac837042206dc65b80b7002a025e7468069014d005610886ff196e084405b801502c2025c80940b79ac22efc07280b6816717a40de86b71186104c40040b18ca602ca051c01102f244bc3338ec113f10266003809919d21ec4051832b01ae19bc05881fc81471dc40514099800e183404c80dd039e1c5c13b8561098603fc3fc898b05ca076c274877d0f321f442818f0d1dca3aec0ff829081ff073c2b085d909b20dec0848cfb0ee208cc6934069807210d4201404990ae1054427402f800e18241638ce90f721cdc3d790e50f6e19ac3d887410ee203fc195804900d200bc58040ff8c120b1c051c2770c8208cc11a88f50282263a04bc2ab000e000404b8c1106563c7c0e38b00812f0aec1558001014617a430887af21ca1ec404b87710bb2061c03682330616343c5e240a3857600e40008247080e061407f829f02da06ac0bc80a281af2c4c0588b0e805f313c0584015800e000426c802f106e195408982ab0576035c13b8285002900be00881790002182409082c7005e44ba090c01102f2000412380a3005f2ef40038001024200bc73f82350281028e003912f1822028c00e911109860b946138c251825048632f83fd081e198208cc7730f9902de10887c7177a051c00880b702320b7c2f48179000e000409084e70e321dc43db86110cbe0424333411988820462090c0b7088200440bc800119760466187832481cb15540764067898a144a00fc00700330004009811911ee046400980e5003e0524090847502aa28c400c841b00ce106c0cb415583de0af474b41498232084437f41418bd233a40c3866d0f6208cc2d887ca823304646888012823304640728013024205047f781ef05790506009811901ca048423a801f1462006420d814900cf314403381410da215841bd82df03c10526139891d054a074a00cca310242007c009811719d21edc3dc866b0e6e00640a0837b040237b41be827508f6120c56e8c6f15a9006613b827300321f941d24141926e09d45684121803e048413b80190b5612ca090c01f0b4e09d425985ab126d0476365909f0039046600981190242344408e4121a122356208ec11d0a8e187408c85e3002611dc09087a51bf9048608c8173002504760908a310232004c23b8609008e07ec262811d080e03cc0af82c104fe314403e8776824304648698012816333a43db866b0e421ec43b885e9098623d46bf91491e3e15842818501032a34c4058411d99d221ec2ae87b10f6e18b433581888233004c23b87a701cb0ce400940dd9452106420d8b0a8133182434582b0812f176426c806d062d01a681c8ded0d5a0fbc0a2884d06e201a2036c29f0da9019e6288b4d1285012658c8b0b044e2bf2009c001000e01240aa806d080e004c032ce6322b9004e08c806704e6217c0098065009205542ec80f3085212f404b855d232a1dd414988310fa901b608c806704e6217c0098065009217a40aa8ce90c8243bc70184210f621ee40bc82df0eb61cdc036909114622ccc4fd8b290382047458f406d8cce0854215406782320194024815501ba0a0c8488067013203cc0728121081e2de40368a048243019408c8a07171e01b6153806c81cb048456c40678092055406e90910232019a06ec065002604640aa804908e617a42ec80e50d961b6c36981870e8a1cd420380dd02822e145068b8f16963f2c0798b788283176476e822f17c104660aa80490a8e03b6239870481bb2b6461280f315a902665c8840f01e62dea04bcb2913f635045794065809203540aa40498026055400380dd009212dc04b84bd03ba09cc42f8a29181e157403283ed0aaa1a8c4c887d502f22a3485a80ed03ae10a204bc007009212dc06e85e902aa11bc32a84bd012e09cc42f82c9232a02642aa84e307160d5204cc0311235025e0aa80dd009212f432a8007096e17a41128097106e28c448184b312b60a9c3c7409782aa001c02484b701ba12f4112809702820a0c0188a3100da256a024c0dd000e004c67487b10f721d043ad8737013207c40ee827310be01245438118813333a43db80dd000e055404c82130aaa20dc518883303f502660aa846f19d21ec4003854d042e0e3c7d9855922d60d54155885f01322aba06ec00702aa08dc0e284b7097a03741398a29181e019423e83ec80cb09cc0038065029210546128b0680cb176436a87d104e6001c0f2820500ca05e407691110dc62ec20f2c00705b21a842b081d786e6456c5d840dd846e071423e86c31506001c53080130bb2050436a86cf0db6)) (q (ReplayFast.packedGroup 6 0x1fa00ac015019e025a00ac0151aca2ef412d8165001a00042bf9199132a346c026804f02de061a027c05511c900566b28bbd002a216c44688e711da0a7c02780151aca23b446d88e70bd600040678d9d1161013e00a88db000222fc2078d1f0f5e43940928569189e1564474917f11d5000e0278139033e18146a58f6109a200342bd82170a96194c00186c0809f001c09c800d000235942bf804f2332016c68880a3014210dc2168f5f1e7e3d5c7ac851101ee14bc0cd405b8272016c05280a100c311d41c6405b82723594006857f2332096c5de81650002158c68d805b016636dc0a386d50da61ec438a8061016e33a2030c89511f2210c20e88fc80b700040b484371e4e077c7af87471e29013e18781391aca0034000857f2332013c09c800d04b615fc8cc80610ba635945de805a80c30c3c09c8d65001a00042bf80612332013e05280a100162efc688814702da123c02784fe80c304e46b2825b177a00342bf919900c2171402dc06f06d634440c18d1b01ae016a037c0bb0002124c231816d1f423d7465580c91001018609c800d0afe466418780bb1aca00041238d3500c20dac68884371ebe3d3c78a8f031eae144407b807302863b3c05a406181760004249804f009a11347ac90c5219e3e7403790d8809f00040058bbf05ea0e4c0b683271dee437c86890d7211242fc0d380610676013a09cc007002a1ff442d8277027105b63b98c4a823b187c23486148037062c0ab801a81f70dec090407f9a22294a02dc61b1aca346c08e8afb01f62ef402d8c6513962d1464f8c4117b232841cb8dbb043a208a02dc69f0152346c367816d0e4a077c02d807f02e63f245558043147505ce0b9893280b7016c61d40fb9aca11fc0ce82df02f22ef468d86db0e62189437b869f01f63c5c03f4173930a02a434f83cd123105b65828be7130a3f245f841098bae04220aac6110f6e19ac0c9414b80023092084c6410daa042202dc10f0295015628886d50d9e1f443928afb174e049402a805b18ca2aac20e8bba8293456452741418016006a091c4d319450486241811f89421f1477241138aea176c2ee80f7160e2c2c2418dc681bf00042ae88750b1a229c10286fe81b3363484d40d3954202444f240ab854a0262033c3970be6120c033407f8232044a036c17f054a03ba034c24d09ed019e03380d9019a0a544674067872e129452487690192462a02ec233023d00ce467914506ad00b624185f31ede292c8cd401d887e453200ac01509b2001c03480011aca20144328bbd112a007468888270142021c016821103ce1f1c0bc806711f100b601988430322048c7958f09005a0a3415f8f2e803b001c00a8d6510ca01a45de8895053e201400088e500da23e4262805d0422079c0bc801c80bb1314432800109b200cc4218513015601f4045882700ba22e2036c47d000e2194402800109b200cc421819100da034c47e406d853e1f6c00085d901de2cfc0368079003a00843b380df00fe036426384c9028a0baa08fc51f11ea158480d87cf0ede1dc40ff90e50f323b942c5858d090e404208ecd8d021a0aec1cd909b13f9044e4a489fd081a2c8207dcb1509762ed2074cf851ced028e688846c8103176456f4069800e00540348bbd02ca20dc10881eb0c5a03a408c828119721804093808080d30004003801509b22ef403484551a2220dc0b38865112a209c01981910246087403e80a7177e144c11d83fb11b216c4377847b020e3ec2034cac5177a005444a811311e6001c43285d90146063c0348e8d029e209c03e80a7177e03ec46c411389b2032e003803906da032c0d840a3918e17dc26185d9043a044c46c8bbf1172013405141138bee0b0a055c17f023d02066b28039000e005408681130422020414f8235023a2f245dd8653158102060898b3501022c8457a80ab04de1c8a08ec233053e08b45ec8bd317760e5c0c041198e462bd41538a1e82272c5414f8bb4821b043453282a115e90436152829f151103fe28f80c782fe031a072c65d024903762b08cfa81470e5c118880e81032cd45788b1480bf18bc16540238886453200ac0dd002a001c0518bbd02ca000432080230fc610644274023802a028c003805f00022ef40b280dd004634443208277010103760118007014634445de85d9177e11b406bc0d704ee202c4238853112e214206bc7f50fee1fac44b87dc804700540518007177a059400080230c8202de130834301b902ce23b8136804700540518007177a059426c81910002008c05080110c82101c0af402388ea008c09b405f8f8620aa011c0a3000e2ef45df801502ca13640c880010bb2124402f83a70c82101c3da8d3d1f8a03cc18a82df036a342436a8205042e228446e802311e1017e00380a30c122ef45df801502ca000405d877300be101c62880b304fd017e0518007002a00043e68d9f055615647f78dcb207e1504017827700be1f7a051c0b709b2005400381911a22028a05bc00701ca035c10380b700d2081a06bc01501ad039600a8007177a059426c8191000217645df8d61002211cc07980d7080e039442880b310690396207888b1192225c40e40d7977a001c0b28a80816f029c74640818bb21b3c38c8081000205fc59f8079003a23d41da84c1110a263a040c5d90d9e1c640008609048e2a5c519817f167e) (q (ReplayFast.packedGroup 6 0x73625d8003169d066e0018b88809b013453c4199898a08f20aad0e51949036606c8441087e201206cc44101b2055400182b482ab194c213844101f62fac89b82f503320c8c0cd40d9887210fc220815501b106f63f182a5123e011c1f041558882101c2f481bd000218443d790e5039a073c0aa8ca5189e260479889c082ab0bd42138441080e25dc4cf84730aa23cc40aa899c839f1dec0e6c073080e17a400086110f5e43940de8427088225f44cd9115194a313c2ac89bb03da26e20dec439084e110420380010379071e0038cec837b0dec82f847b0416311a0d9c5db174d06c60b28ae281fb0004421882711f2229c07e88d8835f26148ba8918809b01345cd406988ee155403440b9800602e20c9c0c30271063e2ae885e8273005413a8007199101b600a819700da03641388275000e2cd206cc003136e24bc003893e80db1a7421f801500da09c40cb808f0bfe26642f382811362262c1cb81930272094c128818f01b226ca0c7c21b0bba132c2b485b70d221f4c390864907be141206cc01500da09c40cb898b032604e412880030d3a023c2ff8999080e179c2e182811362193c125897b01b226d410b818e8327000c04785ff017d04e600a806d04e2065c04785ff1332262c34e84070bce170c14089b1032626d42b0813912f6058c1258d230aea3e8a09cc13901b1064e0cb801500da09c4001869d05022d7425e8321064611444bd406d80060a04327869d00da05b610b8b5d06463344626406d832e001c00a893f05022cbc04785ff0d3a101c2e2843f00d905163278197023b05a4662406d9666158458c80ad0312176c1cb870108f610a41c3881d0b2e1cfc3a190e50a623aec08e8a5c802b065c00181b1002a05140368b92828b000c13b814480db065c001801500da05b453882a5028905b604785c300060a045c6864f196e2e443438b8b0cc608cc0a2c00715b10476155876480db065c0018015011e17fc5b9869d036201b456c8fc9087e0622036c003011e17fc5b9869d080e171c120843f00fa203c0c44015800e06c4089808f0bfe0a04001801515ba2ddc0e389c716d100560d88015022605b42ec869d080e023c2ff800303262b540d786db0e6210fc5b0808b00da114c6798a6d05ca2dc408e8144835f000c43782a500ba29b465b8b7a832706c400a811302da176434e84070c9e000c0c9806715a621ac01682a500ba29ac65b8b6c8327271c089416d8d3a023c2ff800316ea05b456d81c7087e2d9a0b6c003011e17fc5ba869d0b8e193c120843f00fa2b045b34113802a06f407dc007007903be1088ba903d5038620884831acd00f6001801f0cfd005600381b10006005401e837301c20a04047864f0d3a0c1489e85c30bce101c18e8d7509d603bc31a814f02a20b3c1658135040a0aac50781930ae50386001884501c206c201ec1b1007a06cc070c2770379033632985a2807b193c2d1869d080e023c2e1913d060a0a0400a81b1000600f407780e1019a044c00180fb028a0dec5bd81c715c105160018ad1038e2d4a089c0bd1c0103be00180ef01f6019c56a82a50d0e29b207dcb5116da2da407d8b6081df000c07785db0bba2b4a077c6d51ede1d9c5a9814516f500f634e8407011e179c2e1913d060a193c140819700060c8423f84eb09de154c0d4834d17520aac0b4804714ce124c089802d19de2de42ae8b7a802b00f423981cd0aa206c40cb800305e6055c27581790b86023c0d78015010e1614077827700022b4c52882a9188503be001816d15c6363407741cd88ee002c3d341c7882e120c2f98dbb027e1d040668ca8827f34bc6dd406b8be6120c1cb84090bb63dbc4078dad0db62e9c8cd813f00d61ccc1b2820302160f920e2c31f20c506c600187e6832f065c0d887571009065e00380030362065c0d887e282db05b458a41c18d3e268a0dec003110106de0bc84588367000c42241b1800606c40038bcf0eae000c44081b1800e09d4138875710c906be0d7827104ea001c4fe41af8006284413b800713cd021e044808715a5051e0a38b9b039a2cf20d5c55d0ad9067e04785c309f5066e0018b5c83331b040d48912832b0bfc26685008327283c2b08a0a8313001c585818900062d941388ac513150626616800316ca09cc0c4418f96ba0c8c6684189800e2c2a031cb45053e2f62012c02522e2018a034c35b06e601a200cc0030031061632785ba830717d415790ac8303177436540af8bea02ba0b9c043036505be2f9855d221505b6001827116dd0596508809116dd051e001867e8287120c3d6812482731d5c15582af011e423c4b440d98ac2001c49f85db1d7633bc3e882a50e8224a47bb8687135d035e0a884a881a7000c19c40cf889e123a065cc071dca302a064c0d314c902ee06c8d8d13f902de1f282511a1d02d62b085f521ca1c4c75d824f031902ce1ce8489008902be10f82af1d11028e1fe8268802b00543618b6f082e2e4a04bca07008629c203fc4af14f101ce001801e80df0a742e88bf280b7177415386ce80ab0e5c2f884830812049407287010fa21f4c3eb87410e9a1cdc46783e3094a008405782ff0d35013e2048483072e049438087d10fae1d0439b871b06ed01360bf800715c50056361895e8007001c001804d002a00347b08039245a0db2026c0cb002b005444c80150712) (ReplayFast.packedGroup 6 0x120c2b385610be616d411083e705a200ac3aa40758742088c03d40279de2046c7ef4009804e0d6490a800900ea070c14b40b987aa124a02ac3d5092e124c011833f06f6125c241858100a902062c084830be60f5424b8ba7092601561c98db880771604295855d174e124c2bd8dc68047008c01d8055019a0a8c08380810fa2329464b8c7f0bb2225a01dc0b9092e0412011c28101ee00ec151810711e602e4854802281ef00ec02a80cd0546120c2f980f7185e043c64940f78b020a8c24185f30bb23b4c5d384610ece03dc1ab806a804700ec151810711e60154066848302061d9c3e883570c76329401181231925015601d80cd0172120c02a812703aa040c3b387d106ae18ec011812313723de45ca41278172151c0f941238546176444b806b1839008e09185d9112e26a40118b8282472e5401189b8820700ec06682a30eb63b4c7e58c7080ab02e401d82a3020e23cc06684830be6015404087d10c76040c2ec88970335040e0018b9a81030a8c083875b1da63f2c63b405583da015c2ac8739174d00ee06680b90546041c2b08c4f01021f443eb87030e821d6c39b8fcb06ae0154081803b186a2efc63b403b8076306c4d38d010b8a049a01dc057049626342e1803a8207313c3e887410e060a8c04085610fae1cdc02a875b1f961e2c06684f30172041c2c0848307aa125c2ba8103083a343456f8dc7195e123c234830f1b4e0bfc1b3872f0e3e0ba46cd82f1186a185454d4103986231cc8548c96819b02e42c082a31e62040c22b8575019a158424183d5092e048c56f40cd8b023cc422b85750546120c1ea8497019a04943e886d50247124c6e340cd8b023cc422b8575060a0a8c2ae80f70bb6359423080cc821f15740d9410381723cc417984d90546041c2c088f30ac2313c3e887d70e061d0439b8055020611fc2ba41039e620a8c08388f3189e1f5c39b83570fa21d6c7e587030ac20bcc14184830be60f5424b800302060abc25583a30276048c751810e8277123c372412381b20bda081cb8912be3d1c5b740cd82462e7205cc0cd01720a8c08b848307aa04ec081863a8277120c09d841102a23bfc6b28b5882772b146b2894c82071f443eb8ed30e6e2b140fb40cd8172052c18281031a1e1f5c39b83570199040e18282af1aca2d4205cc2a3020e04ec08188f302962f9c05c8593130a30240aac15101c1052e151848302b61d9c3e883570c7601aa09dc2a3020e30042ec8ed308c2225c3b38bf706ae01ac5df8be6820f078461240b982060a8c7a3813b020e3f2c296875d0aba1ecc05c88f30b26302209dc14b17ed040e1518561189e02043e887d30fae1c0c3a0875b0f661cdc7e580b906ae01540818bf7130a30047a38be6820715841518081189e1f4438187410fae1cdc02a8357019a036434e40558546120c204839700aa0ee441c84a4819b2b144ba40b98be6103c0f0861080ef215c208827506f602e42d487bb072e0e742c08b27161e23cc2338143005e0d8403b89f6817310445a040599076007c421403f829e030c05c813a8043016401f85fd12da00844b880c712d603344b785690996040a063c0c700b200fc2fe896d004225c426185a10207016401f8601129605540b785ff03b6259400387e3043617742f381250fa21e8c1cb80d912c5031e081815500b200fc2fe896d004225c400387e30a96153c2a1896b123e06f4063403f807e0a0402c403f80b225b4010878512e100860b7815503b60164010848308662592010c5610be205bc203815503b6040c02c87e91dca1f443e987d50fae1d043a6874f0cd61cdc1f780d90866258c4b285db119e12941cb8d71032a3f440108701099e1e8c281817104ae00fa0b7c69d00b105563ab8058820701640818155060a25aa0aac10300b205544b8851f12da036430c415580b2040c06c87be8207001c3f181c512de067c4b8896304020e5c0fd896b0bb601640aa81db0c9a040c16f816f080e44cc2e085fd0c0207bc4b6894b0d96132c31b416f80b219341cb8d71197e1cfc0f790e50c3e05bc4b3410380b219340fd896b020607bc31485c8820707144b7896304020e5c2ed80590d96182c081896d0c02132c31b894a82ab07140cf897112c608040fd896b072e102424b85db02aa0b7c65f825b0379055624b896f1d4606f40aa86d2833f08044b181fb12d601440ed8409038a25bc02c819f12c207f44b684830ad23434072834102850806100805883f7016410981fb12e1084e0e2896f098a258c2ed80590c96001c3c487e3129617344b283971a2a1cc43df84bd080e3ddc4b041fd8eda01620e2c1fd12d6258c02c80070fc607144b8864b0a861e244a5821b0bea08544b287570426076a10acb4900b1084e2ed839708120f443a087a309b635c20e2c1fd12d6147c0e2805883fb001c3f1805903fa080689e8964819b033402c41fd92c60e5c02c8c0d123e0a9423f82df1f2a32fa02cc973000e01643f141ef854a0a140f7891e80b3000c02c41fb8a3e0716140896c814302841e940cd8f1211fc1e18217038a03320f8c2af1d3907be2388536832b17dc0ca4113822601b20f2c4070d3a064a0f0c40f0691077e212847883bb177482941db800e2bac0ee8bc9158a076a0eec003168e001c1d741db92d2000c1388b4683af0a3c51d41d38aba050a0e7c0030dad)))) (q (q (ReplayFast.packedGroup 6 0x3084558912a817b2e0c89f8c1c816315642f9805501ae3b7c1d182fb1f7602f2056c05501ae26944cb89ad12f20dec0a181d30ab20e8c4d5409b80aa1d5c0038055158a026c00f87e28137015456280030256015434e843f158a04e408f809b003e311a04dc5f500aa1a74203809b03122694056813e8137015434e84070c9e026c69f8137018e0a7c0584137811234fc1cb85f5043600cc258897905ca04dc82680e50c8e0aac1528559098a249c7a989aa82730154562802f134d04de68787ab22f9015646c800300a902e62ac8561017104be5c080d7170d04ae00f89528067000c01941278ac21aea091c091047605e4285412182ce025c22380391431025e0b58385084a0dcc2de409585ca1394097403380aa00cc46c405599ae001c42940338d3a10fc2228ac50866025c04a800700aa101c04785e70066047e00f899680670e5c1dc873f0e9200cc24187bd07ca094400a4033903a00cc4d24097800e047c4f840338066025a08fc69d158a10fc22284330fc62c2442b8033162d006600c8752804b147c01240e781ce30fa044c089000618c208dcbd90aba2f5a089c25118f1022600185bf053a07e2019c0890065043e2b085f10d9633bc7698cfb174e1d3c3cc814d031a16340ff901082171f8c1538908820b043402380ba820700bc40240fd979a05fc57a40f79806061a07ac01f010d038600380d9803e036206bc2170c9643fc2a5864b0b4a0c7416e40cd800e033400f8ac513390336066800716390336479800304e62dda05ecc1f0aba308205cc05311e502d6232848b03a102c62ec84608077007c01d40a59496450a04dc01f1311015602a8208812f09c45bf405586d20154138890c812b26241388b62810f044c0e38804810306245ee837b184101de00f880480d3293c2ae8a4c80cf0a940c0405d81b2057a02cc2a7020d00fe115801e80771a7422587e2805f001c00fc0030326007c015c64b0eda05b43df401f83261a74015825b011e17142e185ff02c600bc21f801f04e2064c34e84070502016424b803b163a2c1c52c8af90bb60dec08f847b0852017406b803e80bb1d9c251803f870e27ba01dc059092e007c13881930d3a101c140803b06f6048424180768077016400f8271010d00be02c801f04e2064c04785ff163e1a74203803a8057007c138802b03261a742038059005e2c7c01dc43f00ce2c4a017d13d032500ae00f827103261a74140802b166e00bc2198b1a805f158402c801f04e2064c027843f161900ae00f827103260a0434e80c3012a00bc89e843f028a00ac58e803b005900ae02c85d9003e09c40c9869d080e0a04327806700560fac56f402f812a02040c982810d3a44f421f80590aea007c138885f005e1b1401f80e114b201a402e409580b2007c13881930d3a101c140864f0a3e173421f8b1d00ce2c3a040c01f04e2064c41080590d3a0a0424b8003018644f4047843f017a171402e80ad0101021e0338af68103124c7d083870851017658e8af9160e158440c4059803e09c40c9875710ad007e0618014801f000c00780811699003e0078007010233e425f400f80b202c40018081010e001c30b8095003e3444479842705be0844261801f0392003c0bc823d10ca239447e87db00b9025604382f50102001c30b8003028d021e67c86d0810302046378bbf106e1242040c0030072084483140598006344a007c1ad036a1a740d0800f034a452c0d38cb700020162007c00f034e02040438197012a1cac5d4835c810f065c040800f010e02563b5813702d1021e18f8081034e1cac5d4835a8103068400781a7000e06940f38081010e18d409b40879b0600f46c1869d026e1cac0a7808703ca2012043cf39039e01b409c87e313962614152917a810306940d38007001e06840f3869d0022020404381c1032606ba043c67d03e603f2040c1a71752065c0b4400f834e0694040829d03ce003a040c1a7000e069434e85d3014a34f417a800103ce01660e5805880f72aac00f8aa680eb0ea424a40558c66021c501808b13cd012e8208233005b02d46d8402b93ee00b2013c4a50556053c25640238046009c0154041840a0dfa011c207000e00ac0018041081e008a020c003000e21441398870807704f415282a713ad008e42b8273004500ae000802b00e6065c003804b18a200ec20382f5054e0a7c15682c108ea398c1e5403b98a209cc001834309be30944a8402b8c12065c163402780063272012c52511e5008e0118ac51725008e00f8b8b01363d1c000814116fe002c3bd818b16ae2e3c04b80f4803b29cc00f8a7880130a8c24185f307aa125c0838023067e0dec01d80810ac215942b3805504fa225c8cd8eaf0da61b6c230914308121044159874b0e5a054c05c80090516046c202807b012a0e541cf833d08c6083493388ab11ae007443940098906008c1bd849707aa17cc151833f007602042b2856700aa09f48cd84612286104415986db0e5a054c2b086b101723abc3a58409080e225c0048095069e04ac16f82d105a601f408583e7067a0e5410683cf08c622ac93340098906008c1bd849707aa17cc151833f007602042b2856700aa09f48cd84612286104415986d3233e054c2b080b9004e3abc3a586cb0082010c12a8025001201d4015807b07ae385c18c8fd480f70f9c16b86648057) (q (ReplayFast.packedGroup 6 0x57623d820b02b900460088d0a80cb0044032405d802201720b8c01111d9020600880808173004405c411b8022046a07ec01101f905be008826a820b0044082416d802231820b5c0110361018e0088062809b004402641698022075a064c01101910596008816480ff004403f4167802223ca065c01101950436008810c81bf004406f40bb802202ea08cc0110231057e008826682bb0044625415b80221a7a0aac0110a21054e008835082a3004484c414d8022229a0a5c01110c905260088880828f004441341458022238a0a1c01111c9050600888b8827f004447e413d802223ea09dc011183104e60088c64826f00445be412f80222eea095c01118a904a60088b20824300445f3411f80222d7a08bc011152904560088b04821300445f841078022302a081c01117fd04060088a2681f7004452040f78022293a079c01113c903c60088af481db004457140e780222dba06cc0111541035e0088acc81ab004455e40c78022210a05ec011192102d60088b92816300445d640ad80222a22053c01117b102860088b4e813f00445da409d8022225204dc01114f102660088ba2812f004450f408b80222aaa044c01114c9020e00889fc80f7004451d407780222842039c011146d01a60088c40806b00442fa85dd19de0aac01a40558bba1aa416f812280a3004447c403581060c22011c011000e085c00d821100a200d4476802301ce0a9468880690122000404c4035842e001c00d821100a20a9401a405180222b342ae8aca806b004410b80e7006a14442ac8f610046001c00d85dd0d96065c3a18c9d09a202d459c8027034611646d940358022085c0038035003501262ee86cb0e8644b422981b71e39008e00880070422041410b801b01ce14442ac8023006b01f4048808b00d2332c40240238022099410883b7220e1744143401d802223b42ee86cb0e8644b40038453101e3c74001803d05be05fc6a9807a8037063c43140178022040a009c3a9004d0046003801f003a09cc3f18023002220dc42b40118046006c0448023002e0074139801110c6045c0398aff06f6004c58d840f07d2041c0e988d305560b8c1c8885e8027022408b80230006007c00e82730fc600e421a8013001e2862011c089022e005c00e82730022218c00f87e3000601cc2eb802315fe297c3c886d50f32012442b86a9020e00d416f8b1b1aa62cda024c1170241008e00e82730112045c00f87e30006008c42b844702ce00e464e86e91431008e0288011003a09cc42e80230112005c4318117001a000442f8a8103560dec0fa4023892e007c00e82730fc6012417a8d5300450146044801d04e6004408b88630a4606e408440358a46158408483ef03e9005e00e82730022218c00f87e300e60cfc01888570072014479882f308ae2174000857510be156c8608e75002e00d433886df05da0bbc169841502290146028801d04e6007c3f1803110ae002c00888630bde022408b80730bae01dc52f8791082a128c6ce900f013a2c92028c01d04e601cc00d885a802312f400f801d04e61f8c04481170006004465b805110ae2e5c837913705be00040dc835f109d0046044811702ba004200ec09b01f603c404480730006026c56d82a70bd200741d9805500162d9c0008d9c80ab000c04d80fb0072022408b8073003a015421a801302020044053800f0321007600180730136182407d8089022e175c0188167106e32745ac8507003a025c053409b8006182407a809b013e002c17a82db07261ba464e409f800621b404d80030112045c000800d10fa211443f80a70af61574770409b8006182407a801b0112045c5cb805120de44dc16f8001037221dc1af886c8113000c044880d0c12034c07a40898136022204ec47b0902120c01385b91635026e1398003003e0ce43f1408984e6202a03cc45d004d01de0038b0c8027001c0b0801310f209cc42d406597462e843888b5e80bb1ce479c808502050166115803c80af02245cf404f811215e2019c0890b95002e4e3800701b200cc00582f108e60282019c0d5001600cc02b802700060bc423980f308821ad404e83cb00fa0e5407685510aaa151c215804f08563ce436d86d30c4a1b2c39a919f0dee0164032805d00ee08ec10d81cc80ef01340bf84dd0c6e2aaa02ec0790132017402685fb1555019642b89fd15ea3f2c590405d8d961d14369807901320134565821b17c1016664b8b3d148e2f340bb8ac2809f01cc011800101ed002e094800b003e0172005c00b013e0bc46de803d807a01da019c47305e200cc02781d906b9013e588803381aa03cc07685510aaa00cc0398023000219040038790806703b42a685470aaa154402b80f3004e000c6258059100a013c2ec809b0066101c032409b800e02ea019c6cb0daa1d343b387d1006602048ac8a110c7a28ea040d0ed191d016602b80f31896000c36380ed0aaa154435a809d1e7202ec88d4055973228245c58b7500b22b6a027cc99192e321c62d8155148d00ce0a48c90804f015489e80550066026c1828d65030a1a745628407088a02b40138b71000e09c458b402780aa1a7420380ad01ae009c036804f0102050a013c05501ae15640138c6d0aba0e8c63540278be6015434e8407090602c4399874d0fae1da401386448163120c02a80d709b202c405e8561025e) (ReplayFast.packedGroup 6 0x1940148179033a01440ab85dd002216041158045021a1b4c8cf86d50f32058401c81b5040a008c2c78153015e087440f82ab00be04d2057c1db06f602c2014c5dd0456011408686250dee00a411580f48053000c050904b199500460018029027e03cc0038cb7022e00bc0438171015e02ec09681791a3600d47f98d8b1fde031c36382ab043612f40a6817500223fb409d4117800e04fc65b80af017604b468d919902f63fcc08b80c682f7000c01440af815e04fa096c007029503ce0bd813e80c701dc07981bb012d012e4318063054e0a9402580f682270144096816680af17d4089805719dd05ae2ee8cef0ab2158469b8166828f05e40e4841d03560132065c0510a8a032a089c5f519de15642ae81ed00a103c6230806a81a7039c0c1818880630244018409f8226343a04ac003013100460c480110129019e00681cd21cd011e05880f1012e177435482df00ce44b4001801f0142021c0238171024606b404f404785be0b9404f8441031901160228027008d01be013814680b705340a3806f01a619ac02d411184220dfc0cb4035806a01144ab4035806a000c037822b01760014063811102d605c40a6817d01b205fc1388001010e0b7c6a98b9682fb08ac05d817502f205ee53e801682eb0b94000409585ca08ec7c186f50e620252000c001222105ae063822b017617748cc81178ab23fbc15583dc822312f401a40c7845602ec03b80e7018e12f408f40c78136177436d86b12202044201ac035027d013e0278050806b000c063811700de0524028855d0069052611580bb032605220afc19d02f2190a08bc06f045602ec08b8051000a08ac0b585dd0bea067c2ac856102f6059a08bc06f000a08ac0b580bb0aba17742fa819e806b01bc2ee822b01761b543e88121022e00d40b34121843216bc0ca403580de177411580bb0d9644b40ee8731000a08ec0bc817f02e200d409085ad08b20eea090c06f045602ec2ee8ba708f600748b0840705be36cc0c28fc4806b05fc0b88179045602ec2ee807301ce360c8b080350aa20b7c0c486a90241045e03785dd045602ec365912d0daa1f442798117047605e401784ed010d045e2f882190329013e027816681d715640bd407183320142030c089199e020a019c11f1f160452007c1c700ed00160018427000a003c17a8fb904da174437e81de801f109c0078c6f006634cc27c81bd036500ce003800f18de0e9c2138175000a0c340018b550cd203ac0df8329079201c2007c617000e05dc002c61700661ba401683a7084e000c019817518de003c00281c1053500ce2138003074e00cc598800b02f900ce2138617000e00cc030823f02f2052c30b800f0176045c03e800302931774378823b04360522019c0070c2e003c0ac8f3902e2059c08b807d0016000c3658033225a03a400c88631f160262074c16702e2056479c86cf0cd6009434b80e882b3019405d41178c2e003c21383a70ac614e4173817105be001c05d811702ce130c11e87970031045e21384f9036634cc0de8c6e81ff02e40f8404580ca151402240ed8386040a072c0970122027a059c0b310ad034e000813f07de050a065cd8302cd01a601780688167069c431406f8cf6052a034cd61010d019600380d30079015e2b08166809f15a42f8819e8097009c0634045804e188402b82b9066100ce05e80d501fe215a013c8f7004e01bc65b80510066012c05e8045177a0262022c1070666120412d8171098a17642fa80450b6a08643d082990e6a0aac3eb8e7c8067012c019813e8097012c2aa804f058a07aa025c25b02e2066c028855d0096040c1998bd115ae0564095878d001e1d143a1815f031236ac6d9817900fa08e4121814a8097014412d8171098a1764388804b0212003c09083990902160414d829d055608641148cc70bea0192025c7110b020e742f980cb20021f42022c1070666011405983990272003c0344027836e01c40134041820e040c09081090aba0392013c1b7004d00ce329803280630e5c1dd402d805a00c40cb402d8002065c41b800702ce05c403a80e9005a035c00c88f51a220dfc3bc80f7040a0712016c003000e059c025804102e200b4076404b832e20dc0038d11017501060cb883702e2130c0018d110096013404d8077038e01041f840e9822e041c0c08115054a000c074821b023d070615581970382001c06980bb08f6000c0e541cd866601420e5c14b0292177465a4049993a065a00ec0490039071e04d8043023d056e09b808b043e04ba00dc01b011101d60038abf00ea01f43ab867702b506e60dc81d08383112434e40758876070403e843b002e34cc03a8eb2838b1b840f141c3999e0352057c00722aa03d200dc01b015d07061fd8016837b113c248402788be009a0dcc48b004d06de23580268367119c01341b188ca009a0c2c3ab004d02ce2f980b281cb10240724063830a018a0d7c5d904c506b65df8026833f083c14d40af80a203c4057819e8357286c0b341a786f604520d2c211060205e412d817102ce1fec40d419f800603b20cdc5490b0233c20cacbd50f05064e0bc817f033a05c2065c1070906049465280cb0ab21f04028418f814208ea0c6c70b004d062e07382af013d028610e821b0141061e05880a11c2a04ba0c2ccb70219060608a817f022d05de0018b970079))) (q (ReplayFast.packedGroup 6 0x3e2009c1710022003c01480010b8a007402280bb0006002400280170d9644b41c9803105be009c00981090302012401984410c5e04ca009c01d0176002400287d9002605a2013c0ed01f5004e0248be90c5a02e2006c011001e00a400e804510c6215c0448083022a1aa400682df007d004601480010b8600240078023003a177402e88630166004c08a40018012002c00e80271e7205c400780450176000c0048017008618b400880010096215c08180fb02fe03b40b9844100720b7c0604001803a00241b980b305b605fc16f80008097003c00e80271e720114021862d002202ec0048005009204e4084807b10ce00fa024c6d50fa2343c24180a48023007402280bb0daa1f44004800502a6022c06a80112286292c6874043803a003c79c80bb0daa1f44004800500860b7c024808b01aa035c6528be901720142024c01d02e202ec007802300923ce40b8817f030202cc030404983e601c2023c0b917d1010e007803f872600c600e800905b600f2013c02300123cec011800914ea0114013800f0a8a0144016c55d00b5009e011800914ea1344007801d008a02ec00280030d8e04e405e813d10c6035c04c80f7020e120c2ee8ba70ab2145420f919b05562e9c2ac802302f2068c020834d00a60142009c59310ae0024002812900a2074c5e8840700260b82007c0090016008c10b800f005e0db401c8086801f002465b8027005a007479c8159004600c410b83c300a2003c002815d0d8e05c401f8857028a040c07d817f0083010c36d8ba723360a2427e872d056e14bc062834a807f194c7698ba723361d9c2ac82ab0b3e0b341b984a6801f002400280b5026e013403b811f001e2fa436782890ab21c7406d4035801200140848103023e1184058403180d20022016c009226e008a013c009004644dc00e8009196e056404485dd01aa00140458be90ab2002465b8005011617cc00e80890bba00448cd82ab0ae1008e01182d50059008e00e8023004e00b465b810502ce014479c8009000a17c42b4815d174d00b600b8027004600b402281550052016a016c009000a2654011802702aa002400281670be2007479c8d61035a04640a88ba68053002c0044027801200960028389032d008e00480050ef6008c0cb85990059008e01180090ef600740bb402382ce00243bd81710986007479c800b004a008c01480030da6439401380bd10c602640928d0f043609142ac82ab0366004c7a9875f01ad00a6004800b0ef605c400e8f39004a008c01380bd014e118404a4027803a0024012877b02ce17c479c8561174e0024002815c804b00243bd81710016059c00e80050096052c14f8025015e05b41a94025803a00243bd8159034a012a011c16700120014084812b02720dec01280dc803b0024042801680230354241808a801304b400e8009002202b4115802302320844024817903cd004600882a700de009a008c029028600c402885dd0daa1e6401380df002100c623e8027803a00a401185dd045602ec06a80350d2a009a00ec03f02fe05c40bc82a50052008c2ee80110daa1f440ce8051003a00c465280fa806300740e48047006a00fc0bc817f02e2077439882a50bba1b543e88057033a00c416f9161009d00760e48047006a00fc0bc817f02e2008c00882a50bba1b543e88057033a014431286f700521604095807b0122013c00e903322c2360c163812105be154402a804080af00a42ee8011031204ec56f8ca5019500fe02381c9006a0a9401485dd002200fc0c4813b0daa1f4456f8ca5024a059c02885591a6d00fe01181c9008e00d402b807b072e00a405180fb054a17740ee86d5007e1ccc3e885f3090602dc0354057808e072401a82a50052177404881dd0a621cc489680031e3a08ec10d816e808f0a9402380498012008c07285dd0d9644b4001818e808f002401481db0022008c04b82a50bba08ac07e86cf0e3a01240588067008d0126004822b0efe03f2014c111000600240148057015900a60a0822b004602ec2ee86cb0e8644b402c80750012065c0248035005202846d9823b05be048c07e40598046002404b8057806a0122004c0170012000c1418d5680130a7c2ee800900061b543e88011016a17d4157878302d60142014c1b10371002600b800900b2177414f86d50fa2125c10e828300ae0364001818b01a6039c67581850c76014423d80290c6a01e202bc0030022008c02c8057053e0a0c2ee806300ee01442fa82af02d5015e02c85dd053e004431286f70d9e1c9410e80910476000c02b80510aba1aec04d804d028e015408f40578022087400180910012016401185dd053e1b543e88283045616040a4807f0136057c02b81f101d603a2004c0590186008c2ee829f0c4a1bdc36d87310da6467c10e8283004e0024078807b012208ec001817f02b605c40af805080b3030c2ee829f0046004436a87d100b20024078807b00061b1c09b82af024e07c43c18112801300440398009027501661088d3b0046177414f80110c4a1bdc36a87d102e226440bc84bb035e000c0b2843502ce07c4564863a804f008c11580d90192233c04540238046009c04e85dd00460a7c12d86250dee0844115805902f212ec03e803d02c21cac4a240598046096c108805902c22ea40f440239a22008a014c01101fe039a011c22b01ea) (q (ReplayFast.packedGroup 5 0x3c2ee8015019a242c3f980910016266c28f80ab021d002e000800f00222b1489e80051216024404785c3000e002c054825b02c624941e68976802b00040088ac500260014003800b0c9e00540498ac0802b000c00785dd15bd00460008003158a44f400580090026001400785dd000e0624017810b131e2b7c4c34003800200445628003001e002c8c38001005e2b1489e800300120014007869d080e26844ae89b5122e3b441cb873f0e924394241809e80270a040004005802600140b0806c8027000489e8281002a004c002814f0d3a101c04785c50b8e005c5ea87c8802f11ec24081b700f100562f885f30199004e000800502c2053c008800f0bba1a742038007011e0a042ff801f00da0054010829f1ede003c010829f019a177436a82710fa200842c889a0800b000489e875701de193c09a81b7019e2f0c04785e70b862b147e380bf05020b2c16782ab0022003c34e8007026201f40d0801f00da0054002801701a2064427583130afa004a00bc5dd03522d0c11990ac8027001c005801f00da00146b48d24802300043c4802a801f0004003803a801b193c08e400b938e0002002c489000900263ab8000800b12044cc400180120094000800f004600740048005001600342c98f390032043400880a703b604bc05780130c5a0122008c01d0012008c00685931e72001400881510006000400c810d0daa1f4400b839d0b0e18ec0348076802f00240028016803311f400640178c7604da009c009000a076c023812e801b002400580110002000c0078023003a0014028801302963d240b884c5001a0a7c08d8186801b17740288009000a054436586d5006a00343e8833319ee0202009c051001200140a8810d0036177431286d3006a1c243ac833321c2056a008c1ad00110006004800b000100360048005027202641ce85b68003000423e8051001e04fc022802c80030044022800f0052007405d800d0daa1f4402880010b86171c2e28009000a000c363801302e2065409c80bd027a035c04c80f7020e006424180408027002417a80e12241003600880290002171c2e280450046002400680130b26005c007815302e205fc1b9801d0176000c0118009000a189436a86f7007a1f440618441004e04240838101023e00cc687812506f20e0401c807d011a080c15b824f0b06409c07180371c6d009e36a87d1001200141bd8139027a026407b8be91a1e13f415b80c4802f003c0a9817102fe0dcc00e8009017a040c07d84fd007a0b6c2c482df167d004e01180090b2600440078029003a011405d8009000a004c09c80bd01ae03dc0838dad007a333c203803905be) (ReplayFast.packedGroup 1 0x1c00f800100122b14002800707c2000c036400980022b1400480050019000e000800300222b1489e8013000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38108 : (runProg 6 (evenMask 217) (s38108,get4 s38108 0) p38108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h63 h64 h69 h84 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38108 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u69 Z4036 69),(R Z7476 u101 101),(R u1 Z5 1)⟩,⟨(R u7 Z1148 7),Z4955,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2238,Z5741,Z2238,Z2238⟩,⟨(R u121 Z3048 121),Z6759,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z446,(R u69 Z4364 69),(R (R (R Z7676 u85 85) u101 101) u116 116),Z446⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5229,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R u63 Z2404 63),Z5835,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3376,(R (R Z6895 u70 70) u101 101),Z3376,Z3376⟩⟩,⟨⟨(R Z598 u92 92),Z4735,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1782,Z5368,Z1782,Z1782⟩,⟨Z2634,Z6208,Z2634,Z2634⟩,⟨Z3589,Z7049,Z3589,Z3589⟩⟩,⟨⟨Z884,Z4855,Z884,Z884⟩,⟨Z2050,Z5482,Z2050,Z2050⟩,⟨Z2878,(R Z6528 u116 116),Z2878,Z2878⟩,⟨Z3789,(R Z7229 u85 85),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u69 Z4104 69),(R Z7520 u116 116),(R u1 Z44 1)⟩,⟨(R u57 Z1253 57),Z5006,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2266 u36 36),Z5765,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6789,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R u69 Z4536 69),Z7724,(R (R Z487 u66 66) u73 73)⟩,⟨(R u62 Z1509 62),Z5275,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5869,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3428,(R (R Z6928 u70 70) u77 77),Z3428,Z3428⟩⟩,⟨⟨Z660,Z4773,Z660,Z660⟩,⟨(R u100 Z1859 100),Z5388,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2668,(R Z6276 u77 77),Z2668,Z2668⟩,⟨Z3642,Z7077,Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z4873,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u57 Z2099 57),Z5504,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2928,Z6640,Z2928,Z2928⟩,⟨Z3833,(R Z7290 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z265,(R u69 Z4244 69),Z7602,Z265⟩,⟨(R (R Z1337 u92 92) u94 94),Z5040,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2283 100),Z5786,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6822 u85 85),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R u69 Z4604 69),(R Z7817 u116 116),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R u96 Z1641 96),Z5300,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2507,Z6004,Z2507,Z2507⟩,⟨Z3489,(R (R Z6974 u70 70) u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z714 7),Z4793,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,Z5412,Z1925,Z1925⟩,⟨(R (R Z2771 u85 85) u101 101),Z6360,(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨Z3708,(R Z7117 u85 85),Z3708,Z3708⟩⟩,⟨⟨(R Z1044 u5 5),Z4894,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2166,Z5562,Z2166,Z2166⟩,⟨(R u121 Z2954 121),Z6700,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3874,(R (R Z7342 u77 77) u85 85),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4301,(R (R Z7637 u85 85) u101 101),(R u7 Z338 7)⟩,⟨Z1386,Z5203,Z1386,Z1386⟩,⟨(R (R Z2346 u77 77) u101 101),Z5811,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3322,Z6868,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z563 28),(R u69 Z4664 69),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1717,Z5324,Z1717,Z1717⟩,⟨(R Z2581 u54 54),(R Z6068 u70 70),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3534,(R Z7011 u70 70),Z3534,Z3534⟩⟩,⟨⟨(R u96 Z796 96),Z4815,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u7 Z1984 7),Z5464,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2830 63),(R (R Z6469 u85 85) u101 101),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3739,(R Z7173 u77 77),Z3739,Z3739⟩⟩,⟨⟨(R Z1101 u54 54),Z4933,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2209,Z5711,Z2209,Z2209⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6729 u70 70) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z3985,(R Z7392 u77 77),Z3985,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4056 69),(R Z7486 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4960,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2243,Z5748,Z2243,Z2243⟩,⟨Z3071,Z6763,Z3071,Z3071⟩⟩,⟨⟨Z453,(R u69 Z4392 69),(R (R Z7685 u85 85) u116 116),Z453⟩,⟨Z1455,Z5233,Z1455,Z1455⟩,⟨(R u63 Z2413 63),Z5843,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3385,(R (R Z6901 u70 70) u77 77),Z3385,Z3385⟩⟩,⟨⟨Z611,Z4741,Z611,Z611⟩,⟨(R Z1790 u36 36),Z5374,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2652,Z6224,Z2652,Z2652⟩,⟨Z3596,(R Z7054 u77 77),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z901 84),Z4860,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z2055 u36 36),Z5486,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2897,(R Z6580 u101 101),Z2897,Z2897⟩,⟨Z3801,(R (R Z7236 u85 85) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4189,(R Z7552 u101 101),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1274 121),Z5012,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2271,Z5770,Z2271,Z2271⟩,⟨(R u126 Z3197 126),Z6803,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z492 u66 66),(R u69 Z4556 69),(R Z7770 u101 101),(R Z492 u66 66)⟩,⟨(R u62 Z1520 62),Z5280,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5918,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3445,(R (R Z6934 u70 70) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R Z676 u46 46),Z4777,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5394,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R Z6288 u77 77) u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3649,Z7081,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z1008 84),Z4878,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2115 121),Z5537,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2936 57),Z6652,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3840,(R Z7298 u77 77),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4269,(R Z7612 u101 101),(R u7 Z303 7)⟩,⟨(R u28 Z1342 28),Z5047,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2287,Z5793,Z2287,Z2287⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6828 u85 85),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u28 Z549 28),(R u69 Z4624 69),Z7831,(R u28 Z549 28)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5307,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u57 Z2516 57),Z6016,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3500,(R (R Z6979 u70 70) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),Z4797,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5426,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6408,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3716,Z7141,Z3716,Z3716⟩⟩,⟨⟨Z1076,Z4899,Z1076,Z1076⟩,⟨Z2180,Z5570,Z2180,Z2180⟩,⟨(R u121 Z2958 121),Z6708,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3878,(R Z7367 u77 77),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R u69 Z4328 69),(R Z7642 u85 85),(R u7 Z342 7)⟩,⟨(R Z1390 u92 92),Z5211,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2382 126),Z5818,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3328,(R (R Z6872 u101 101) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z573,(R u69 Z4680 69),Z573,Z573⟩,⟨(R Z1733 u36 36),Z5331,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2605,(R (R Z6080 u70 70) u101 101),Z2605,Z2605⟩,⟨Z3548,(R (R Z7023 u70 70) u101 101),Z3548,Z3548⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z4819,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u7 Z1992 7),Z5468,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2836 63),(R Z6484 u85 85),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3760,(R Z7177 u77 77),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1124 u85 85) u94 94),Z4938,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z2217,Z5717,Z2217,Z2217⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6736 u85 85),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨Z3993,(R Z7396 u77 77),Z3993,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4077,(R (R Z7506 u85 85) u101 101),(R u1 Z36 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z4964,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2249,Z5755,Z2249,Z2249⟩,⟨(R Z3092 u64 64),(R Z6772 u77 77),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z459,(R u69 Z4408 69),(R Z7699 u101 101),Z459⟩,⟨(R Z1469 u61 61),Z5263,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z5850,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3405,(R Z6912 u70 70),Z3405,Z3405⟩⟩,⟨⟨(R Z621 u5 5),Z4745,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u100 Z1845 100),Z5378,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2659,(R Z6244 u77 77),Z2659,Z2659⟩,⟨Z3610,(R Z7063 u77 77),Z3610,Z3610⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z4864,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R u100 Z2073 100),Z5491,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6596 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z3808,Z7264,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u69 Z4212 69),(R Z7566 u116 116),(R Z163 u36 36)⟩,⟨(R u28 Z1291 28),Z5016,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2275,Z5775,Z2275,Z2275⟩,⟨(R u126 Z3204 126),(R Z6812 u101 101),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z515,(R u69 Z4568 69),(R Z7784 u101 101),Z515⟩,⟨(R u63 Z1568 63),Z5289,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2493,(R Z5956 u70 70),Z2493,Z2493⟩,⟨Z3456,(R Z6943 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z4781,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z1876,Z5399,Z1876,Z1876⟩,⟨Z2738,Z6308,Z2738,Z2738⟩,⟨Z3670,(R Z7089 u101 101),Z3670,Z3670⟩⟩,⟨⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4884,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2138,Z5544,Z2138,Z2138⟩,⟨(R u57 Z2945 57),(R Z6664 u101 101),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3859,(R (R Z7314 u77 77) u101 101),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 Z311 7),(R u69 Z4280 69),(R Z7620 u101 101),(R u7 Z311 7)⟩,⟨(R u28 Z1347 28),Z5193,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z5798,Z2310,Z2310⟩,⟨(R u126 Z3304 126),Z6855,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u28 Z554 28),(R u69 Z4636 69),(R (R Z7840 u101 101) u116 116),(R u28 Z554 28)⟩,⟨(R u1 Z1663 1),Z5316,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),(R Z6036 u70 70),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,(R (R Z6986 u70 70) u101 101),Z3506,Z3506⟩⟩,⟨⟨Z771,Z4804,Z771,Z771⟩,⟨Z1961,Z5454,Z1961,Z1961⟩,⟨(R u126 Z2815 126),Z6432,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3725,(R Z7158 u101 101),Z3725,Z3725⟩⟩,⟨⟨Z1081,Z4923,Z1081,Z1081⟩,⟨Z2187,Z5578,Z2187,Z2187⟩,⟨(R u121 Z2962 121),(R Z6717 u70 70),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3882,(R (R Z7377 u77 77) u101 101),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),(R u69 Z4336 69),(R Z7660 u85 85),(R u1 Z392 1)⟩,⟨(R u28 Z1397 28),Z5215,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2390 126),Z5823,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,(R Z6881 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z579,(R u69 Z4700 69),Z579,Z579⟩,⟨(R u100 Z1749 100),Z5336,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2612 u116 116),(R Z6108 u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3566,(R Z7028 u70 70),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z825 1),Z4823,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1997 7),Z5473,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,Z6500,Z2848,Z2848⟩,⟨Z3776,(R Z7190 u85 85),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z1132 7),Z4944,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,Z5723,Z2224,Z2224⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6746 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R u69 Z4012 69),(R Z7433 u85 85),(R u69 Z4012 69),(R u69 Z4012 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u69 Z4088 69),(R Z7511 u85 85),(R u1 Z40 1)⟩,⟨Z1235,Z4974,Z1235,Z1235⟩,⟨Z2258,Z5759,Z2258,Z2258⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6777 u77 77) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z478,(R u69 Z4520 69),(R Z7718 u101 101),Z478⟩,⟨(R (R Z1495 u85 85) u94 94),Z5270,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2459,Z5860,Z2459,Z2459⟩,⟨Z3422,(R (R (R Z6920 u70 70) u77 77) u85 85),Z3422,Z3422⟩⟩,⟨⟨Z653,Z4749,Z653,Z653⟩,⟨(R u100 Z1851 100),Z5383,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2663 u116 116),(R Z6257 u77 77),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3627,Z7068,Z3627,Z3627⟩⟩,⟨⟨(R Z941 u20 20),Z4869,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 Z2089 57),Z5496,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2924,(R Z6624 u116 116),Z2924,Z2924⟩,⟨Z3827,(R Z7279 u101 101),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R u69 Z4228 69),(R Z7574 u85 85),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1305,Z5022,Z1305,Z1305⟩,⟨(R u100 Z2279 100),Z5780,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u63 Z3228 63),Z6817,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R u69 Z4584 69),Z7795,(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R Z1574 u32 32),Z5294,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2503,Z5980,Z2503,Z2503⟩,⟨Z3471,(R (R Z6957 u70 70) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z704 u70 70) u94 94),Z4789,(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨(R Z1893 u5 5),Z5404,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6336,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3690,(R (R Z7112 u85 85) u101 101),Z3690,Z3690⟩⟩,⟨⟨Z1027,Z4889,Z1027,Z1027⟩,⟨(R Z2159 u46 46),Z5552,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2950 121),Z6677,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3863,(R Z7329 u77 77),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4289,(R Z7630 u116 116),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1358,Z5199,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z5804,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,(R Z6863 u101 101),Z3318,Z3318⟩⟩,⟨⟨(R u28 Z558 28),(R u69 Z4644 69),(R Z7849 u116 116),(R u28 Z558 28)⟩,⟨(R u1 Z1677 1),Z5320,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2560,(R Z6052 u70 70),Z2560,Z2560⟩,⟨Z3522,(R (R Z7003 u70 70) u101 101),Z3522,Z3522⟩⟩,⟨⟨Z780,Z4808,Z780,Z780⟩,⟨(R (R Z1973 u70 70) u101 101),Z5458,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2825,Z6448,Z2825,Z2825⟩,⟨Z3733,(R Z7168 u116 116),Z3733,Z3733⟩⟩,⟨⟨Z1088,Z4929,Z1088,Z1088⟩,⟨Z2194,Z5584,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6724 u70 70),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R u69 Z3914 69),(R (R Z7384 u77 77) u101 101),(R u69 Z3914 69),(R u69 Z3914 69)⟩⟩⟩,⟨⟨⟨(R u1 Z405 1),(R u69 Z4348 69),(R Z7672 u85 85),(R u1 Z405 1)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5220,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2396,Z5828,Z2396,Z2396⟩,⟨Z3359,(R (R Z6885 u70 70) u77 77),Z3359,Z3359⟩⟩,⟨⟨(R Z593 u92 92),(R u69 Z4716 69),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5364,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2622,Z6184,Z2622,Z2622⟩,⟨Z3581,(R Z7037 u77 77),Z3581,Z3581⟩⟩,⟨⟨Z864,Z4851,Z864,Z864⟩,⟨Z2038,Z5477,Z2038,Z2038⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z6512 u101 101),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3783,Z7212,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z1141 7),Z4948,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2230,Z5732,Z2230,Z2230⟩,⟨(R u57 Z3033 57),Z6753,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4021,(R Z7466 u116 116),Z4021,Z4021⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4040 69),(R (R Z7477 u101 101) u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z1149 7),Z4956,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2239,Z5743,Z2239,Z2239⟩,⟨(R u121 Z3058 121),Z6760,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z447,(R u69 Z4380 69),(R (R Z7677 u85 85) u101 101),Z447⟩,⟨Z1447,Z5230,Z1447,Z1447⟩,⟨(R u63 Z2407 63),Z5838,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3378,(R Z6896 u70 70),Z3378,Z3378⟩⟩,⟨⟨Z602,Z4736,Z602,Z602⟩,⟨(R Z1787 u36 36),Z5370,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2635,(R Z6212 u101 101),Z2635,Z2635⟩,⟨Z3591,(R Z7051 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z885 u20 20),Z4856,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z2052 u36 36),Z5483,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2884,Z6532,Z2884,Z2884⟩,⟨Z3793,(R (R Z7232 u85 85) u101 101),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u69 Z4108 69),(R Z7533 u101 101),(R u1 Z45 1)⟩,⟨(R u57 Z1254 57),Z5008,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2268 u36 36),Z5766,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u62 Z3190 62),(R Z6791 u116 116),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u69 Z4540 69),Z7727,(R (R Z488 u66 66) u73 73)⟩,⟨(R u62 Z1510 62),Z5277,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2476 u46 46),(R Z5890 u77 77),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3430,(R (R Z6929 u70 70) u77 77),Z3430,Z3430⟩⟩,⟨⟨Z663,Z4774,Z663,Z663⟩,⟨(R u100 Z1862 100),Z5390,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2671,(R Z6280 u77 77),Z2671,Z2671⟩,⟨Z3644,Z7078,Z3644,Z3644⟩⟩,⟨⟨(R u84 Z997 84),Z4874,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2100 57),Z5506,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2929 u116 116),Z6644,(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨Z3835,(R Z7292 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z267,(R u69 Z4248 69),Z7604,Z267⟩,⟨(R Z1339 u94 94),Z5043,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2284,Z5790,Z2284,Z2284⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6823 u85 85) u101 101),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z546,(R u69 Z4608 69),(R Z7822 u101 101),Z546⟩,⟨(R u96 Z1642 96),Z5301,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 Z2509 57),(R Z6005 u101 101),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3491,(R (R (R Z6976 u70 70) u85 85) u101 101),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),Z4794,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,Z5413,Z1928,Z1928⟩,⟨(R u126 Z2800 126),Z6392,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3710,(R Z7122 u101 101),Z3710,Z3710⟩⟩,⟨⟨(R Z1046 u5 5),Z4895,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2171,Z5563,Z2171,Z2171⟩,⟨(R u121 Z2955 121),(R Z6701 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3875,(R (R Z7347 u77 77) u101 101),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R u69 Z4304 69),(R Z7639 u85 85),(R u7 Z339 7)⟩,⟨Z1387,Z5205,Z1387,Z1387⟩,⟨(R (R Z2347 u77 77) u101 101),Z5812,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3323,(R Z6869 u101 101),Z3323,Z3323⟩⟩,⟨⟨Z564,Z4665,Z564,Z564⟩,⟨Z1718,Z5325,Z1718,Z1718⟩,⟨(R Z2582 u54 54),(R Z6076 u70 70),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3545,(R (R Z7014 u70 70) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z797,Z4816,Z797,Z797⟩,⟨(R u7 Z1986 7),Z5465,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2831,(R (R Z6472 u85 85) u101 101),Z2831,Z2831⟩,⟨Z3756,(R Z7174 u77 77),Z3756,Z3756⟩⟩,⟨⟨(R Z1102 u54 54),Z4934,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2210,Z5712,Z2210,Z2210⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6731,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R u69 Z3988 69),(R (R Z7393 u77 77) u116 116),(R u69 Z3988 69),(R u69 Z3988 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u69 Z4060 69),(R Z7488 u116 116),(R u1 Z16 1)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4961,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2245,Z5750,Z2245,Z2245⟩,⟨(R u28 Z3080 28),(R Z6766 u77 77),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z456,(R u69 Z4396 69),(R Z7686 u85 85),Z456⟩,⟨Z1459,Z5259,Z1459,Z1459⟩,⟨Z2428,Z5844,Z2428,Z2428⟩,⟨Z3386,(R (R Z6905 u70 70) u85 85),Z3386,Z3386⟩⟩,⟨⟨Z615,Z4742,Z615,Z615⟩,⟨Z1791,Z5375,Z1791,Z1791⟩,⟨Z2655,Z6232,Z2655,Z2655⟩,⟨Z3606,(R (R Z7056 u77 77) u85 85),Z3606,Z3606⟩⟩,⟨⟨(R u84 Z903 84),Z4861,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z2067 100),Z5488,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6584,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z3803,(R Z7242 u101 101),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u69 Z4192 69),(R Z7553 u101 101),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1288,Z5013,Z1288,Z1288⟩,⟨Z2272,Z5771,Z2272,Z2272⟩,⟨(R u126 Z3198 126),(R Z6806 u85 85),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z493,Z4557,(R Z7776 u101 101),Z493⟩,⟨Z1553,Z5283,Z1553,Z1553⟩,⟨Z2485,Z5926,Z2485,Z2485⟩,⟨Z3446,(R Z6937 u70 70),Z3446,Z3446⟩⟩,⟨⟨(R Z677 u46 46),Z4778,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5395,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2719,(R Z6292 u77 77),Z2719,Z2719⟩,⟨Z3651,(R Z7083 u85 85),Z3651,Z3651⟩⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z4879,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u121 Z2121 121),Z5539,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),(R Z6656 u101 101),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3841,(R (R Z7301 u77 77) u101 101),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R u69 Z4272 69),Z7615,(R u7 Z304 7)⟩,⟨(R u28 Z1343 28),Z5051,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u100 Z2288 100),Z5794,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3301 126),(R Z6833 u101 101),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z551,(R u69 Z4628 69),(R Z7834 u101 101),Z551⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5308,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u57 Z2518 57),Z6020,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R (R (R Z6980 u70 70) u85 85) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),Z4799,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5427,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z6416,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3718,(R Z7143 u116 116),Z3718,Z3718⟩⟩,⟨⟨Z1077,Z4901,Z1077,Z1077⟩,⟨Z2183,Z5574,Z2183,Z2183⟩,⟨(R u121 Z2959 121),(R Z6712 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3879,(R Z7369 u77 77),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4329,(R Z7652 u85 85),(R u7 Z343 7)⟩,⟨(R Z1391 u92 92),Z5212,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2384 126),Z5819,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3335,Z6878,Z3335,Z3335⟩⟩,⟨⟨Z574,(R u69 Z4684 69),Z574,Z574⟩,⟨(R Z1734 u36 36),Z5333,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2607 u116 116),(R Z6084 u70 70),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3550,(R (R Z7024 u70 70) u101 101),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),Z4820,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z5469,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2838,(R (R Z6488 u85 85) u116 116),Z2838,Z2838⟩,⟨Z3762,(R (R Z7182 u77 77) u101 101),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z4941,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨Z2219,Z5718,Z2219,Z2219⟩,⟨(R u57 Z3020 57),Z6741,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R u69 Z3996 69),(R Z7405 u101 101),(R u69 Z3996 69),(R u69 Z3996 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u69 Z4080 69),(R Z7508 u85 85),(R u1 Z37 1)⟩,⟨(R u84 Z1221 84),Z4969,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2252,Z5756,Z2252,Z2252⟩,⟨(R Z3118 u116 116),(R (R Z6773 u77 77) u101 101),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z460,(R u69 Z4412 69),(R Z7706 u101 101),Z460⟩,⟨(R Z1470 u61 61),Z5265,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5853,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3412,(R (R Z6915 u70 70) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z623 u5 5),Z4746,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u100 Z1846 100),Z5379,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2660 u116 116),(R (R Z6245 u77 77) u85 85),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3611,(R Z7064 u77 77),Z3611,Z3611⟩⟩,⟨⟨Z917,Z4865,Z917,Z917⟩,⟨(R (R Z2080 u72 72) u103 103),Z5492,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2908,Z6600,Z2908,Z2908⟩,⟨Z3821,(R Z7266 u101 101),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R u69 Z4216 69),(R Z7569 u85 85),(R (R Z164 u20 20) u36 36)⟩,⟨(R u28 Z1299 28),Z5017,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 Z2276 100),Z5776,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3205 126),Z6814,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z518,(R u69 Z4572 69),(R (R Z7785 u101 101) u116 116),Z518⟩,⟨(R u63 Z1569 63),Z5290,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2495,Z5964,Z2495,Z2495⟩,⟨Z3458,(R (R Z6953 u70 70) u101 101),Z3458,Z3458⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z4782,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1879,Z5400,Z1879,Z1879⟩,⟨(R (R Z2740 u54 54) u61 61),Z6316,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3675,(R Z7093 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4885,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2145,Z5548,Z2145,Z2145⟩,⟨(R u57 Z2946 57),(R (R Z6668 u101 101) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3860,(R (R Z7320 u77 77) u85 85),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R u69 Z4284 69),(R (R Z7621 u101 101) u116 116),(R u7 Z314 7)⟩,⟨(R u28 Z1349 28),Z5194,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2313,Z5799,Z2313,Z2313⟩,⟨(R u126 (R u96 Z3305 96) 126),Z6856,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z555,Z4637,(R Z7841 u101 101),Z555⟩,⟨(R u1 Z1666 1),Z5317,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),(R (R Z6040 u70 70) u77 77),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3517,(R Z6988 u70 70),Z3517,Z3517⟩⟩,⟨⟨Z773,Z4805,Z773,Z773⟩,⟨Z1962,Z5455,Z1962,Z1962⟩,⟨(R u126 Z2816 126),Z6436,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3727,(R Z7159 u101 101),Z3727,Z3727⟩⟩,⟨⟨Z1082,Z4926,Z1082,Z1082⟩,⟨Z2188,Z5579,Z2188,Z2188⟩,⟨(R u121 Z2963 121),(R Z6718 u70 70),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3883,(R Z7379 u77 77),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4337,(R (R Z7661 u85 85) u101 101),(R u1 Z398 1)⟩,⟨(R u28 Z1398 28),Z5216,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2391 126),Z5824,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z6882,Z3353,Z3353⟩⟩,⟨⟨Z581,(R u69 Z4704 69),Z581,Z581⟩,⟨(R u100 Z1750 100),Z5337,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,Z6133,Z2613,Z2613⟩,⟨Z3568,(R Z7031 u70 70),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z827 1),Z4824,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2030,Z5474,Z2030,Z2030⟩,⟨Z2852,Z6504,Z2852,Z2852⟩,⟨Z3778,(R Z7196 u101 101),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z1135 7),Z4945,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2225,Z5728,Z2225,Z2225⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6748 u77 77),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨Z4013,(R Z7438 u101 101),Z4013,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u69 Z4092 69),(R Z7516 u101 101),(R u1 Z41 1)⟩,⟨(R u57 Z1239 57),Z4975,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,Z5762,Z2261,Z2261⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6781 u85 85),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z479,(R u69 Z4524 69),(R Z7719 u101 101),Z479⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z5271,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨Z2461,Z5863,Z2461,Z2461⟩,⟨Z3424,(R (R Z6923 u70 70) u77 77),Z3424,Z3424⟩⟩,⟨⟨Z654,Z4768,Z654,Z654⟩,⟨(R u100 Z1853 100),Z5384,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2664 u116 116),(R Z6260 u77 77),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3632,(R Z7070 u85 85),Z3632,Z3632⟩⟩,⟨⟨(R Z942 u20 20),Z4870,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2091 57),Z5497,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2925 u116 116),Z6625,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨Z3828,Z7287,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z261,(R u69 Z4232 69),(R Z7577 u85 85),Z261⟩,⟨Z1313,Z5027,Z1313,Z1313⟩,⟨Z2280,Z5781,Z2280,Z2280⟩,⟨(R u63 Z3229 63),(R Z6818 u85 85),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R u69 Z4592 69),(R Z7805 u101 101),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R u96 Z1580 96),Z5295,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2504,(R Z5984 u85 85),Z2504,Z2504⟩,⟨Z3472,(R (R Z6965 u70 70) u101 101),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),Z4790,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1894 u5 5),Z5405,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R Z2766 u101 101),Z6340,(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨Z3691,(R Z7114 u85 85),Z3691,Z3691⟩⟩,⟨⟨Z1028,Z4890,Z1028,Z1028⟩,⟨(R Z2161 u46 46),Z5557,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2951 121),Z6680,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3866,(R (R Z7334 u77 77) u85 85),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u69 Z4292 69),Z7631,(R u7 Z335 7)⟩,⟨Z1378,Z5200,Z1378,Z1378⟩,⟨Z2322,Z5805,Z2322,Z2322⟩,⟨Z3319,Z6865,Z3319,Z3319⟩⟩,⟨⟨(R u28 Z560 28),(R u69 Z4652 69),Z7850,(R u28 Z560 28)⟩,⟨(R u1 Z1678 1),Z5321,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2563,(R (R Z6056 u70 70) u85 85),Z2563,Z2563⟩,⟨Z3524,(R Z7004 u70 70),Z3524,Z3524⟩⟩,⟨⟨(R Z782 u32 32),Z4809,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5459,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2826,(R Z6452 u85 85),Z2826,Z2826⟩,⟨Z3735,Z7169,Z3735,Z3735⟩⟩,⟨⟨Z1090,Z4930,Z1090,Z1090⟩,⟨Z2196,Z5708,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6725 u70 70) u101 101),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R u69 Z3966 69),(R (R Z7385 u77 77) u101 101),(R u69 Z3966 69),(R u69 Z3966 69)⟩⟩⟩,⟨⟨⟨Z410,(R u69 Z4352 69),(R (R Z7673 u85 85) u101 101),Z410⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z5224,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨Z2401,Z5829,Z2401,Z2401⟩,⟨Z3372,(R Z6887 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R Z595 u92 92),Z4721,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1765,Z5365,Z1765,Z1765⟩,⟨Z2623,(R Z6188 u85 85),Z2623,Z2623⟩,⟨Z3583,Z7038,Z3583,Z3583⟩⟩,⟨⟨Z873,Z4852,Z873,Z873⟩,⟨Z2044,Z5478,Z2044,Z2044⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z6516,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨Z3784,(R Z7221 u101 101),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z1143 7),Z4949,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2233,Z5733,Z2233,Z2233⟩,⟨(R u57 Z3034 57),Z6756,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R u69 Z4024 69),(R Z7468 u101 101),(R u69 Z4024 69),(R u69 Z4024 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4044 69),(R Z7481 u116 116),(R u1 Z7 1)⟩,⟨Z1182,Z4957,Z1182,Z1182⟩,⟨Z2241,Z5744,Z2241,Z2241⟩,⟨(R u121 Z3059 121),Z6761,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z450,(R u69 Z4384 69),(R Z7682 u85 85),Z450⟩,⟨Z1450,Z5231,Z1450,Z1450⟩,⟨(R u63 Z2409 63),Z5840,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3382,(R (R Z6899 u70 70) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z603,Z4737,Z603,Z603⟩,⟨(R Z1788 u36 36),Z5371,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2639,Z6216,Z2639,Z2639⟩,⟨Z3593,Z7052,Z3593,Z3593⟩⟩,⟨⟨(R Z887 u20 20),Z4857,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2053 u36 36),Z5484,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2885,Z6576,Z2885,Z2885⟩,⟨Z3795,(R Z7233 u85 85),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u69 Z4112 69),Z7536,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),Z5009,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2269,Z5768,Z2269,Z2269⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z6794 u85 85),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u69 Z4544 69),(R Z7728 u116 116),(R (R Z490 u66 66) u73 73)⟩,⟨(R u62 Z1518 62),Z5278,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5906 u85 85),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3441,(R (R (R Z6930 u70 70) u77 77) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z666,Z4775,Z666,Z666⟩,⟨(R (R u100 Z1865 100) u116 116),Z5391,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2677,(R Z6281 u77 77),Z2677,Z2677⟩,⟨Z3645,Z7079,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z999 84),Z4876,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2102 57),Z5533,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2930 u116 116),(R Z6648 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨Z3837,(R Z7293 u77 77),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u69 Z4256 69),(R Z7606 u101 101),(R Z268 u5 5)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5044,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2285 100),Z5791,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6825 u85 85),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,(R u69 Z4612 69),(R Z7828 u116 116),Z547⟩,⟨(R u96 Z1652 96),Z5303,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u57 Z2512 57),(R Z6008 u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3495,(R (R Z6977 u70 70) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z719 7),Z4795,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,Z5415,Z1931,Z1931⟩,⟨(R u126 Z2803 126),Z6400,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3713,(R Z7126 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R Z1047 u5 5),Z4896,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2175,Z5567,Z2175,Z2175⟩,⟨(R u121 Z2956 121),(R Z6704 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3876,(R (R Z7364 u77 77) u101 101),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R u69 Z4308 69),(R Z7640 u85 85),(R u7 Z340 7)⟩,⟨(R Z1388 u92 92),Z5206,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2377 126),Z5814,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3325,(R Z6870 u101 101),Z3325,Z3325⟩⟩,⟨⟨(R u28 Z565 28),(R u69 Z4668 69),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1729,Z5329,Z1729,Z1729⟩,⟨(R Z2585 u54 54),(R (R Z6077 u70 70) u101 101),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3546,(R (R Z7016 u70 70) u101 101),Z3546,Z3546⟩⟩,⟨⟨(R u96 Z800 96),Z4817,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u7 Z1987 7),Z5466,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2833 63),(R Z6476 u85 85),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3758,(R Z7175 u77 77),Z3758,Z3758⟩⟩,⟨⟨Z1115,Z4935,Z1115,Z1115⟩,⟨Z2212,Z5714,Z2212,Z2212⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6732 u77 77),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z3989,(R Z7394 u77 77),Z3989,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4064 69),(R Z7495 u101 101),(R u1 Z17 1)⟩,⟨(R Z1205 u20 20),Z4962,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2246,Z5753,Z2246,Z2246⟩,⟨(R u28 Z3081 28),(R (R Z6767 u77 77) u85 85),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z457,(R u69 Z4400 69),(R (R Z7687 u85 85) u116 116),Z457⟩,⟨Z1461,Z5260,Z1461,Z1461⟩,⟨(R (R Z2449 u79 79) u103 103),Z5845,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3388,(R Z6909 u70 70),Z3388,Z3388⟩⟩,⟨⟨Z618,Z4743,Z618,Z618⟩,⟨(R u100 Z1799 100),Z5376,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2656,(R Z6236 u77 77),Z2656,Z2656⟩,⟨Z3608,(R Z7059 u77 77),Z3608,Z3608⟩⟩,⟨⟨(R u84 Z905 84),Z4862,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z2068 100),Z5489,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6588,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z3805,(R Z7259 u101 101),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z141,(R u69 Z4196 69),(R Z7562 u116 116),Z141⟩,⟨(R u28 Z1289 28),Z5014,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u100 Z2273 100),Z5772,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3201 126),Z6809,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z503,(R u69 Z4560 69),(R Z7782 u101 101),Z503⟩,⟨Z1565,Z5285,Z1565,Z1565⟩,⟨Z2487,Z5942,Z2487,Z2487⟩,⟨Z3447,(R (R Z6940 u70 70) u101 101),Z3447,Z3447⟩⟩,⟨⟨(R Z678 u46 46),Z4779,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5397,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2731,Z6300,Z2731,Z2731⟩,⟨Z3663,Z7084,Z3663,Z3663⟩⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z4880,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5540,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u57 Z2940 57),(R Z6660 u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3854,(R Z7303 u77 77),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4273,(R Z7618 u101 101),(R u7 Z305 7)⟩,⟨(R u28 Z1344 28),Z5052,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2291,Z5796,Z2291,Z2291⟩,⟨(R u126 Z3302 126),(R Z6850 u101 101),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u28 Z552 28),(R u69 Z4632 69),(R Z7837 u101 101),(R u28 Z552 28)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5310,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u57 Z2521 57),(R Z6024 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3503,(R (R Z6981 u70 70) u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),Z4802,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5428,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6424,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3719,(R Z7150 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z1078,Z4921,Z1078,Z1078⟩,⟨Z2185,Z5575,Z2185,Z2185⟩,⟨(R u121 Z2960 121),(R Z6714 u70 70),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3880,(R (R Z7371 u77 77) u101 101),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u69 Z4332 69),(R (R Z7654 u85 85) u101 101),(R u7 Z344 7)⟩,⟨(R Z1392 u92 92),Z5213,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2386 126),Z5820,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,(R Z6879 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z576,(R u69 Z4688 69),Z576,Z576⟩,⟨(R Z1735 u36 36),Z5334,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2608 u116 116),(R Z6092 u70 70),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3551,(R (R (R Z7025 u70 70) u101 101) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z817 1),Z4821,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z5470,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2839 63),(R Z6489 u85 85),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3763,(R Z7184 u77 77),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),Z4942,(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨Z2220,Z5719,Z2220,Z2220⟩,⟨(R u57 Z3021 57),(R Z6742 u101 101),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R u69 Z4008 69),(R Z7417 u101 101),(R u69 Z4008 69),(R u69 Z4008 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4081,(R Z7509 u85 85),(R u1 Z38 1)⟩,⟨(R u96 Z1223 96),Z4972,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2254,Z5757,Z2254,Z2254⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6775 u77 77),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z461,(R u69 Z4416 69),Z7707,Z461⟩,⟨(R Z1471 u61 61),Z5266,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z5855,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3413,(R (R Z6918 u70 70) u77 77),Z3413,Z3413⟩⟩,⟨⟨(R Z625 u5 5),Z4747,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u100 Z1848 100),Z5380,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2661 u116 116),(R (R Z6248 u77 77) u85 85),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3613,(R (R Z7066 u77 77) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z938 u20 20),Z4866,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,Z5494,Z2083,Z2083⟩,⟨Z2914,Z6612,Z2914,Z2914⟩,⟨Z3823,Z7267,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R u69 Z4220 69),(R Z7570 u85 85),(R (R Z165 u20 20) u36 36)⟩,⟨(R u28 Z1300 28),Z5018,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2277 100),Z5777,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3207 126),Z6815,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z519,(R u69 Z4576 69),Z7791,Z519⟩,⟨(R u63 Z1571 63),Z5292,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2501,(R Z5968 u77 77),Z2501,Z2501⟩,⟨Z3469,(R Z6955 u70 70),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z4784,(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨Z1885,Z5401,Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),Z6324,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3677,(R Z7101 u101 101),Z3677,Z3677⟩⟩,⟨⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4886,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2151,Z5549,Z2151,Z2151⟩,⟨(R u57 Z2947 57),(R Z6672 u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3861,(R (R Z7326 u77 77) u101 101),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4285,(R Z7622 u101 101),(R u7 Z315 7)⟩,⟨(R u28 Z1350 28),Z5197,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5800,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z6857 u101 101),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u28 Z556 28),(R u69 Z4640 69),(R Z7844 u116 116),(R u28 Z556 28)⟩,⟨(R u1 Z1672 1),Z5318,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z6044 u70 70),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,(R (R Z6990 u70 70) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z776,Z4806,Z776,Z776⟩,⟨(R Z1971 u101 101),Z5456,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u126 Z2818 126),Z6440,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3729,(R Z7160 u101 101),Z3729,Z3729⟩⟩,⟨⟨Z1084,Z4927,Z1084,Z1084⟩,⟨Z2189,Z5581,Z2189,Z2189⟩,⟨(R u121 Z2964 121),(R (R Z6719 u70 70) u85 85),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3884,(R Z7380 u77 77),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z401 1),(R u69 Z4340 69),(R Z7662 u85 85),(R u1 Z401 1)⟩,⟨(R u28 Z1404 28),Z5218,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2393 126),Z5825,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,(R Z6883 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z583,Z4709,Z583,Z583⟩,⟨(R u100 Z1752 100),Z5338,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2619,(R Z6172 u77 77),Z2619,Z2619⟩,⟨Z3569,(R (R Z7032 u70 70) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z828 1),Z4849,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2032,Z5475,Z2032,Z2032⟩,⟨(R (R Z2872 u103 103) u127 127),Z6508,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z3780,(R Z7200 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z1137 7),Z4946,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2226,Z5729,Z2226,Z2226⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6751,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R u69 Z4016 69),(R Z7455 u101 101),(R u69 Z4016 69),(R u69 Z4016 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u69 Z4096 69),Z7518,(R u1 Z42 1)⟩,⟨(R u57 Z1242 57),Z4976,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2263 u36 36),Z5763,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6786,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z482,(R u69 Z4528 69),(R Z7720 u101 101),Z482⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5273,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2463,Z5864,Z2463,Z2463⟩,⟨Z3425,(R (R Z6924 u70 70) u77 77),Z3425,Z3425⟩⟩,⟨⟨Z655,Z4769,Z655,Z655⟩,⟨(R u100 Z1855 100),Z5385,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2665,(R Z6268 u77 77),Z2665,Z2665⟩,⟨Z3633,Z7073,Z3633,Z3633⟩⟩,⟨⟨Z943,Z4871,Z943,Z943⟩,⟨(R u57 Z2095 57),Z5499,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2926 u116 116),(R Z6632 u101 101),(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨Z3829,(R Z7288 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z263,(R u69 Z4236 69),(R Z7582 u101 101),Z263⟩,⟨Z1322,Z5032,Z1322,Z1322⟩,⟨Z2281,Z5783,Z2281,Z2281⟩,⟨(R u63 Z3230 63),(R Z6820 u85 85),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R u69 Z4596 69),Z7809,(R (R Z543 u67 67) u73 73)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5296,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2505,Z5988,Z2505,Z2505⟩,⟨Z3473,(R (R Z6969 u70 70) u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z710 7),Z4791,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1897 u5 5),Z5406,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R Z2769 u85 85) u101 101),Z6348,(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨Z3696,(R Z7115 u85 85),Z3696,Z3696⟩⟩,⟨⟨Z1032,Z4891,Z1032,Z1032⟩,⟨(R Z2162 u46 46),Z5559,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2952 121),Z6688,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3868,(R (R (R Z7337 u77 77) u85 85) u101 101),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R u69 Z4296 69),(R Z7634 u85 85),(R u7 Z336 7)⟩,⟨Z1379,Z5201,Z1379,Z1379⟩,⟨(R Z2342 u101 101),Z5808,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3320,Z6866,Z3320,Z3320⟩⟩,⟨⟨Z561,(R u69 Z4656 69),(R Z7851 u116 116),Z561⟩,⟨Z1680,Z5322,Z1680,Z1680⟩,⟨Z2564,(R Z6060 u70 70),Z2564,Z2564⟩,⟨Z3527,(R Z7005 u70 70),Z3527,Z3527⟩⟩,⟨⟨(R Z783 u32 32),Z4810,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5461,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u63 Z2827 63),(R Z6460 u85 85),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3737,(R Z7170 u116 116),Z3737,Z3737⟩⟩,⟨⟨(R Z1098 u54 54),Z4931,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2198,Z5709,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6727 u70 70),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R u69 Z3976 69),(R (R (R Z7386 u77 77) u101 101) u116 116),(R u69 Z3976 69),(R u69 Z3976 69)⟩⟩⟩,⟨⟨⟨Z440,(R u69 Z4356 69),(R (R Z7674 u85 85) u101 101),Z440⟩,⟨(R (R u28 Z1417 28) u32 32),Z5225,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2402,Z5832,Z2402,Z2402⟩,⟨Z3373,(R (R Z6889 u70 70) u85 85),Z3373,Z3373⟩⟩,⟨⟨(R Z596 u92 92),(R u69 Z4724 69),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1777,Z5366,Z1777,Z1777⟩,⟨Z2631,Z6192,Z2631,Z2631⟩,⟨Z3585,(R Z7041 u85 85),Z3585,Z3585⟩⟩,⟨⟨Z881,Z4853,Z881,Z881⟩,⟨Z2045,Z5479,Z2045,Z2045⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6520,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z3786,Z7226,Z3786,Z3786⟩⟩,⟨⟨(R u7 Z1145 7),Z4950,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2236,Z5735,Z2236,Z2236⟩,⟨(R u121 Z3046 121),Z6757,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R u69 Z4028 69),(R Z7474 u101 101),(R u69 Z4028 69),(R u69 Z4028 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4053,(R Z7484 u116 116),(R u1 Z10 1)⟩,⟨Z1198,Z4959,Z1198,Z1198⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨(R u121 Z3060 121),(R Z6762 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z452,(R u69 Z4388 69),(R (R Z7683 u85 85) u116 116),Z452⟩,⟨Z1452,Z5232,Z1452,Z1452⟩,⟨(R u63 Z2411 63),Z5841,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3384,(R Z6900 u70 70),Z3384,Z3384⟩⟩,⟨⟨Z609,Z4740,Z609,Z609⟩,⟨(R Z1789 u36 36),Z5373,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2651,Z6220,Z2651,Z2651⟩,⟨Z3594,(R Z7053 u77 77),Z3594,Z3594⟩⟩,⟨⟨(R Z888 u20 20),Z4859,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2054,Z5485,Z2054,Z2054⟩,⟨Z2888,(R Z6577 u101 101),Z2888,Z2888⟩,⟨Z3797,(R Z7234 u85 85),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u69 Z4116 69),Z7541,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1268 121),Z5010,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2270 100),Z5769,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3195 126),Z6795,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R u69 Z4548 69),(R Z7730 u116 116),(R (R Z491 u66 66) u73 73)⟩,⟨(R u62 Z1519 62),Z5279,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5910,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3443,(R Z6932 u70 70),Z3443,Z3443⟩⟩,⟨⟨(R Z675 u46 46),Z4776,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5392,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6284 u77 77),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3647,(R Z7080 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z1002 84),Z4877,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2112 121),Z5535,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2933 57),Z6649,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3839,(R (R Z7295 u77 77) u85 85),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u69 Z4260 69),Z7607,(R Z269 u5 5)⟩,⟨Z1341,Z5045,Z1341,Z1341⟩,⟨(R u100 Z2286 100),Z5792,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6826 u85 85),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z548,(R u69 Z4616 69),(R Z7830 u116 116),Z548⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5304,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u57 Z2515 57),Z6012,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3498,(R (R Z6978 u70 70) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),Z4796,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,Z5424,Z1937,Z1937⟩,⟨(R u126 Z2806 126),(R Z6404 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3715,(R Z7139 u101 101),Z3715,Z3715⟩⟩,⟨⟨(R Z1049 u5 5),Z4898,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2177,Z5569,Z2177,Z2177⟩,⟨(R u121 Z2957 121),Z6705,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3877,(R Z7366 u77 77),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R u69 Z4316 69),(R (R Z7641 u85 85) u116 116),(R u7 Z341 7)⟩,⟨(R Z1389 u92 92),Z5208,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2380 126),Z5817,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3326,(R Z6871 u101 101),Z3326,Z3326⟩⟩,⟨⟨(R u28 Z566 28),(R u69 Z4676 69),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1732,Z5330,Z1732,Z1732⟩,⟨(R Z2586 u54 54),(R (R Z6078 u70 70) u101 101),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3547,(R (R Z7022 u70 70) u101 101),Z3547,Z3547⟩⟩,⟨⟨(R u96 Z803 96),Z4818,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u7 Z1990 7),Z5467,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2834 63),(R Z6480 u85 85),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3759,(R (R Z7176 u77 77) u85 85),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z4937,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z2215,Z5715,Z2215,Z2215⟩,⟨Z3018,Z6735,Z3018,Z3018⟩,⟨(R u69 Z3992 69),(R (R Z7395 u77 77) u116 116),(R u69 Z3992 69),(R u69 Z3992 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u69 Z4068 69),Z7498,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4963,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2248,Z5754,Z2248,Z2248⟩,⟨(R u28 Z3091 28),(R Z6770 u77 77),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z458,(R u69 Z4404 69),Z7697,Z458⟩,⟨Z1464,Z5261,Z1464,Z1464⟩,⟨(R (R Z2450 u79 79) u127 127),Z5848,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3390,(R (R Z6911 u70 70) u101 101),Z3390,Z3390⟩⟩,⟨⟨(R Z620 u5 5),Z4744,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5377,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2658,(R Z6240 u77 77),Z2658,Z2658⟩,⟨Z3609,(R (R Z7062 u77 77) u101 101),Z3609,Z3609⟩⟩,⟨⟨Z908,Z4863,Z908,Z908⟩,⟨Z2070,Z5490,Z2070,Z2070⟩,⟨(R (R Z2902 u54 54) u64 64),Z6592,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z3806,Z7262,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u69 Z4200 69),Z7565,(R Z162 u20 20)⟩,⟨(R u28 Z1290 28),Z5015,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2274,Z5774,Z2274,Z2274⟩,⟨(R u126 Z3202 126),Z6811,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z514,(R u69 Z4564 69),(R Z7783 u101 101),Z514⟩,⟨(R u63 Z1566 63),Z5288,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2489,Z5950,Z2489,Z2489⟩,⟨Z3454,(R Z6942 u70 70),Z3454,Z3454⟩⟩,⟨⟨Z691,Z4780,Z691,Z691⟩,⟨Z1873,Z5398,Z1873,Z1873⟩,⟨Z2735,(R Z6304 u85 85),Z2735,Z2735⟩,⟨Z3665,Z7086,Z3665,Z3665⟩⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z4883,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2136,Z5542,Z2136,Z2136⟩,⟨(R u57 Z2941 57),(R Z6661 u101 101),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3858,(R Z7304 u77 77),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R u69 Z4276 69),(R Z7619 u101 101),(R u7 Z306 7)⟩,⟨(R u28 Z1346 28),Z5054,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2295,Z5797,Z2295,Z2295⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6852,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z553,Z4633,(R (R Z7838 u101 101) u116 116),Z553⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5313,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u57 Z2522 57),Z6028,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,(R Z6983 u70 70),Z3505,Z3505⟩⟩,⟨⟨Z758,Z4803,Z758,Z758⟩,⟨(R (R Z1950 u46 46) u54 54),Z5429,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R Z6428 u101 101),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3722,(R Z7156 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z1079,Z4922,Z1079,Z1079⟩,⟨Z2186,Z5577,Z2186,Z2186⟩,⟨(R u121 Z2961 121),(R (R Z6715 u70 70) u77 77),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3881,(R (R Z7375 u77 77) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4333,(R Z7659 u85 85),(R u1 Z389 1)⟩,⟨Z1393,Z5214,Z1393,Z1393⟩,⟨(R u126 Z2388 126),Z5821,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,Z6880,Z3351,Z3351⟩⟩,⟨⟨Z577,(R u69 Z4696 69),Z577,Z577⟩,⟨(R Z1738 u36 36),Z5335,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2610 u116 116),(R Z6100 u70 70),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3563,(R (R Z7026 u70 70) u101 101),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),Z4822,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),Z5471,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2840 63),(R Z6492 u85 85),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3775,(R Z7185 u77 77),Z3775,Z3775⟩⟩,⟨⟨(R (R Z1128 u70 70) u94 94),Z4943,(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2222,Z5720,Z2222,Z2222⟩,⟨(R u57 Z3022 57),Z6744,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4009,(R (R Z7428 u85 85) u101 101),Z4009,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u69 Z4084 69),(R (R Z7510 u85 85) u116 116),(R u1 Z39 1)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z4973,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2255,Z5758,Z2255,Z2255⟩,⟨(R Z3120 u92 92),(R Z6776 u77 77),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z462,(R u69 Z4516 69),(R Z7712 u101 101),Z462⟩,⟨(R Z1472 u61 61),Z5268,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2454,Z5858,Z2454,Z2454⟩,⟨Z3415,(R (R Z6919 u70 70) u77 77),Z3415,Z3415⟩⟩,⟨⟨Z652,Z4748,Z652,Z652⟩,⟨(R u100 Z1849 100),Z5382,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2662 u116 116),(R Z6252 u77 77),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3620,(R Z7067 u77 77),Z3620,Z3620⟩⟩,⟨⟨(R Z940 u20 20),Z4868,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2086 57),Z5495,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2920,Z6616,Z2920,Z2920⟩,⟨Z3826,(R Z7278 u101 101),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R u69 Z4224 69),(R (R Z7572 u85 85) u101 101),(R (R Z166 u20 20) u36 36)⟩,⟨(R u28 Z1302 28),Z5019,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2278,Z5779,Z2278,Z2278⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6816 u116 116),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z529,(R u69 Z4580 69),(R Z7792 u116 116),Z529⟩,⟨(R u63 Z1572 63),Z5293,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2502,Z5972,Z2502,Z2502⟩,⟨Z3470,(R Z6956 u70 70),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z4788,(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z1888,Z5403,Z1888,Z1888⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6328 u101 101),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3689,(R Z7105 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z1025,Z4887,Z1025,Z1025⟩,⟨(R Z2157 u46 46),Z5551,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6676,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3862,(R Z7328 u77 77),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u69 Z4288 69),(R Z7628 u116 116),(R u7 Z316 7)⟩,⟨Z1355,Z5198,Z1355,Z1355⟩,⟨(R (R Z2318 u46 46) u61 61),Z5803,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3317,(R Z6861 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z557,Z4641,(R Z7846 u116 116),Z557⟩,⟨(R u1 Z1675 1),Z5319,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z6048 u70 70),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3521,(R Z7001 u70 70),Z3521,Z3521⟩⟩,⟨⟨(R Z779 u32 32),Z4807,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5457,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2821,(R Z6444 u116 116),Z2821,Z2821⟩,⟨Z3732,(R (R Z7161 u101 101) u116 116),Z3732,Z3732⟩⟩,⟨⟨Z1087,Z4928,Z1087,Z1087⟩,⟨Z2191,Z5582,Z2191,Z2191⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6720 u70 70),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3885,(R (R Z7383 u77 77) u101 101),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z404 1),(R u69 Z4344 69),(R (R Z7667 u85 85) u101 101),(R u1 Z404 1)⟩,⟨(R u28 Z1410 28),Z5219,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2394 126),Z5826,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3357,(R Z6884 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z585,(R u69 Z4712 69),Z585,Z585⟩,⟨Z1755,Z5363,Z1755,Z1755⟩,⟨Z2620,Z6176,Z2620,Z2620⟩,⟨Z3570,(R (R Z7034 u70 70) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z830 1),Z4850,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2033,Z5476,Z2033,Z2033⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z6509 u101 101),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨Z3782,(R Z7209 u101 101),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z1139 7),Z4947,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2228,Z5730,Z2228,Z2228⟩,⟨(R u57 Z3032 57),(R Z6752 u85 85),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R u69 Z4020 69),Z7457,(R u69 Z4020 69),(R u69 Z4020 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u69 Z4100 69),Z7519,(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),Z4977,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u36 36),Z5764,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6787 u101 101),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z485,(R u69 Z4532 69),(R (R Z7721 u101 101) u116 116),Z485⟩,⟨(R u62 Z1507 62),Z5274,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2472,Z5866,Z2472,Z2472⟩,⟨Z3427,(R (R (R Z6926 u70 70) u77 77) u101 101),Z3427,Z3427⟩⟩,⟨⟨Z657,Z4770,Z657,Z657⟩,⟨(R u100 Z1857 100),Z5387,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2667,(R (R Z6272 u77 77) u101 101),Z2667,Z2667⟩,⟨Z3635,(R Z7076 u101 101),Z3635,Z3635⟩⟩,⟨⟨(R u84 Z952 84),Z4872,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2097 57),Z5503,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2927 u116 116),Z6636,(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨Z3830,Z7289,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z264,(R u69 Z4240 69),(R Z7599 u101 101),Z264⟩,⟨(R (R Z1336 u92 92) u94 94),Z5036,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2282 100),Z5784,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u63 Z3231 63),(R Z6821 u85 85),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R u69 Z4600 69),(R Z7815 u116 116),(R (R Z544 u67 67) u79 79)⟩,⟨(R u96 Z1640 96),Z5299,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2506,Z5996,Z2506,Z2506⟩,⟨Z3475,(R (R Z6973 u70 70) u85 85),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z713 7),Z4792,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,Z5409,Z1924,Z1924⟩,⟨(R (R Z2770 u85 85) u101 101),(R Z6356 u85 85),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨Z3707,(R (R Z7116 u85 85) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z1038,Z4892,Z1038,Z1038⟩,⟨Z2164,Z5561,Z2164,Z2164⟩,⟨(R u121 Z2953 121),Z6692,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3873,(R (R Z7340 u77 77) u85 85),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R u69 Z4300 69),(R Z7635 u85 85),(R u7 Z337 7)⟩,⟨Z1384,Z5202,Z1384,Z1384⟩,⟨(R (R Z2345 u77 77) u101 101),Z5809,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3321,(R Z6867 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u28 Z562 28),(R u69 Z4660 69),(R Z7852 u116 116),(R u28 Z562 28)⟩,⟨Z1712,Z5323,Z1712,Z1712⟩,⟨Z2576,(R Z6065 u70 70),Z2576,Z2576⟩,⟨Z3531,(R (R Z7010 u70 70) u101 101),Z3531,Z3531⟩⟩,⟨⟨(R Z784 u32 32),Z4811,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u7 Z1981 7),Z5462,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2829,(R Z6468 u85 85),Z2829,Z2829⟩,⟨Z3738,(R Z7172 u116 116),Z3738,Z3738⟩⟩,⟨⟨(R Z1100 u54 54),Z4932,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2207,Z5710,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6728 u70 70),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R u69 Z3984 69),(R Z7389 u77 77),(R u69 Z3984 69),(R u69 Z3984 69)⟩⟩⟩,⟨⟨⟨Z443,(R u69 Z4360 69),(R (R Z7675 u85 85) u101 101),Z443⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5228,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2403,Z5833,Z2403,Z2403⟩,⟨Z3375,(R Z6892 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R Z597 u92 92),Z4734,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1779,Z5367,Z1779,Z1779⟩,⟨Z2632,Z6200,Z2632,Z2632⟩,⟨Z3586,(R Z7047 u101 101),Z3586,Z3586⟩⟩,⟨⟨Z882,Z4854,Z882,Z882⟩,⟨Z2046,Z5481,Z2046,Z2046⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z6524,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨Z3787,(R Z7227 u85 85),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z1146 7),Z4952,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2237,Z5736,Z2237,Z2237⟩,⟨(R u121 Z3047 121),(R Z6758 u101 101),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R u69 Z4032 69),(R Z7475 u101 101),(R u69 Z4032 69),(R u69 Z4032 69)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38108 ok38108)
