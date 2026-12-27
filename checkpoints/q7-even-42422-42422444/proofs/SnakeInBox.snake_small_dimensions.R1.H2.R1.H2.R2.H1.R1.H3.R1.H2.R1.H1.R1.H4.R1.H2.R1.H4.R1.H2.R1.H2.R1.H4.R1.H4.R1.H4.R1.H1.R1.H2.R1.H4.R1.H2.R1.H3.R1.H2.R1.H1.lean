import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s38873 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195179) (lf 7453367392674450538516) (lf 90117)) (node (lf 12013838499) (lf 8043744270026546003992) (lf 12013838499) (lf 12013838499)) (node (lf 13356277897) (lf 8486466144289054965814) (lf 13356277897) (lf 13356277897)) (node (lf 61029942616135) (lf 1130500273425743892) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 3408225) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267570048622602) (lf 7896161312436369653788) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 8265105227498765598796) (lf 1712209) (lf 1712209)) (node (lf 827469) (lf 1130531060557086752) (lf 827469) (lf 827469))) (node (node (lf 117108525670533) (lf 1116978477548142603) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 9150503889449974857772) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 8855446079352376918102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 1130525564072607792) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590957989897477251082) (lf 9371648634557661675544) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17114325179) (lf 7896161325630509187124) (lf 17114325179) (lf 17114325179)) (node (lf 53332690001951) (lf 1144046255204073578) (lf 53332690001951) (lf 53332690001951)) (node (lf 3187075) (lf 5534689829625983565832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3359035) (lf 8191264178321450680342) (lf 1335443)) (node (lf 15369281699) (lf 8855446045267516456984) (lf 15369281699) (lf 15369281699)) (node (lf 15638143113) (lf 8486529194683838267446) (lf 15638143113) (lf 15638143113)) (node (lf 9076870068535266394310) (lf 1130494776001740822) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385031) (lf 3162479) (lf 385031) (lf 385031)) (node (lf 3288703013) (lf 8486511165991677591580) (lf 3288703013) (lf 3288703013)) (node (lf 16175079633) (lf 9150611993433217990732) (lf 16175079633) (lf 16175079633)) (node (lf 17114718439) (lf 1130522264732368932) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615582834835) (lf 100062672109579) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 8265123224305089069100) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 9372062999808240975958) (lf 14564384981) (lf 14564384981)) (node (lf 16577781943) (lf 1130517868833275972) (lf 16577781943) (lf 16577781943))) (node (node (lf 10477894764999764770828) (lf 7896017195049270280216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 9371909858729212428340) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 1103475376321282056) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260681) (lf 6051198665889813790732) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 8191210143922015158310) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 9372026936926361485336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980291) (lf 7896161328929044070458) (lf 13758980291) (lf 13758980291)) (node (lf 136904835916005) (lf 1130494776270176282) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 6715425585324827770924) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369429) (lf 9371909876321398472788) (lf 48933972369429) (lf 48933972369429)) (node (lf 132506789224625) (lf 1103503965637296166) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 48929945346057) (lf 1008926169741606923) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120623129) (lf 1035922479409578028) (lf 8120623129) (lf 8120623129)) (node (lf 15101272217) (lf 1117012562409242714) (lf 15101272217) (lf 15101272217)) (node (lf 2105595) (lf 1103512763877933126) (lf 2105595) (lf 2105595))) (node (node (lf 990878240020267148) (lf 819738702179123224) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295802051) (lf 9150611980239078457396) (lf 14295802051) (lf 14295802051)) (node (lf 9445746397716005126304) (lf 1103509461182251016) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211543) (lf 7969669056758351577100) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815433) (lf 8264952078723155656732) (lf 15637815433) (lf 15637815433)) (node (lf 990906280989769924) (lf 1026922976736215098) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1974505) (lf 1103472079396962336) (lf 1974505) (lf 1974505))) (node (node (lf 46732801187861) (lf 837753097467133959) (lf 46732801187861) (lf 46732801187861)) (node (lf 1974449) (lf 819749697295401004) (lf 1974449) (lf 1974449)) (node (lf 1761367) (lf 9371981933915436531796) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1103509463463952426) (lf 2023635) (lf 2023635))) (node (node (lf 119307817394325) (lf 1117019159478976523) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911211163) (lf 9150404814656219037748) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 8855473108646722584676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106334) (lf 1103503968992739416) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53328528777233) (lf 8043699234030272217112) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630279) (lf 7822338321638029361206) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1130500272888872972) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 8560262104693537964044) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286727) (lf 3178801) (lf 7969885233938512265236) (lf 286727)) (node (lf 12013887651) (lf 963853890255241240) (lf 12013887651) (lf 12013887651)) (node (lf 15638143175) (lf 9371909859828724056118) (lf 15638143175) (lf 15638143175)) (node (lf 61029808136231) (lf 1103496267847827476) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 94568470126724) (lf 3539297) (lf 94568470126724) (lf 94568470126724)) (node (lf 102266125508770) (lf 8855392004271011168284) (lf 102266125508770) (lf 102266125508770)) (node (lf 1513262256791060496) (lf 9150548943038434689100) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 62129856929895) (lf 1130496975964553252) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822122132367603810436) (lf 918833285130780683) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557072917) (lf 8412670155297269645356) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 1026938369899003990) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 1130534360165761072) (lf 8523800631) (lf 8523800631))) (node (node (lf 120409073885339) (lf 7527046284777389129752) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819243169) (lf 8486457135990288580660) (lf 12819243169) (lf 12819243169)) (node (lf 12913153249393756520478) (lf 1130480481410842632) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3252619) (lf 7969660047360073564168) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3244351) (lf 7969759136447480545306) (lf 1089541)) (node (lf 11611185285) (lf 1026904285038542872) (lf 11611185285) (lf 11611185285)) (node (lf 1044953874094915720) (lf 9371972910223507357750) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076870068535266164902) (lf 1130507970141470742) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 3342703) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 9371954881531346681884) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 9150621000632472748108) (lf 6107619411) (lf 6107619411)) (node (lf 7584211025) (lf 1130534359360454692) (lf 7584211025) (lf 7584211025))) (node (node (lf 100065759912082) (lf 102261695397895) (lf 100065759912082) (lf 100065759912082)) (node (lf 105015642742935) (lf 8855419034664868462636) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 8855446081551400173658) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121032793) (lf 1103509465208782916) (lf 8121032793) (lf 8121032793))) (node (node (lf 1279039888305586188) (lf 8486313005409049673752) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161600707) (lf 8855419039062914973748) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 1130507969201946632) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 7010429357724455305228) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 7969930285327948841008) (lf 11074117765)) (node (lf 15503515811) (lf 6862963500321660567580) (lf 15503515811) (lf 15503515811)) (node (lf 119860459299010) (lf 963872581952913466) (lf 119860459299010) (lf 119860459299010)) (node (lf 16175145191) (lf 1130507970409906202) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 8043591158634331406380) (lf 1450033) (lf 1450033)) (node (lf 1531272257522515988) (lf 8412724220483030745172) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1153054011731607728) (lf 1103512761730449446) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1677893641) (lf 1144034160575987719) (lf 1677893641) (lf 1677893641)) (node (lf 171531867439128) (lf 1144008871808679980) (lf 171531867439128) (lf 171531867439128)) (node (lf 1794139) (lf 9372063002007264231514) (lf 1794139) (lf 1794139)) (node (lf 2007261) (lf 1130525565817438282) (lf 2007261) (lf 2007261))) (node (node (lf 4228128799) (lf 7527109335172172431384) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 9150620987438333214772) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 1103463281961631756) (lf 6913040483) (lf 6913040483)) (node (lf 3326231) (lf 8560027917512914272268) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122437) (lf 3408215) (lf 1122437) (lf 1122437)) (node (lf 127554490237064) (lf 8855247889082935050268) (lf 127554490237064) (lf 127554490237064)) (node (lf 990906280989720716) (lf 8855473085556978401338) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449960491) (lf 1103475377931894816) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516071190675) (lf 963853888912556043) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187603) (lf 8264979109117012951084) (lf 3557187603) (lf 3557187603)) (node (lf 52232641470535) (lf 9150666041026793046100) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056371) (lf 1130507971886301232) (lf 2056371) (lf 2056371))) (node (node (lf 972861642219094152) (lf 1117024657037197323) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126002723126591642) (lf 8264979113515059462196) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853149) (lf 1117018059967381604) (lf 14832853149) (lf 14832853149)) (node (lf 9408965512754617893054) (lf 1103512765085892696) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805813401) (lf 918817893981454360) (lf 10805813401) (lf 10805813401)) (node (lf 1468229559387742214) (lf 918834386655871030) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 57731139018789) (lf 1103496267310956556) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293473) (lf 8559964871516177481748) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548875) (lf 3326257) (lf 8191075027137100775446) (lf 548875)) (node (lf 55528894275619) (lf 8265123213309972791320) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638077637) (lf 981884781439172662) (lf 15638077637) (lf 15638077637)) (node (lf 108203214782563297027211302) (lf 1130531059751780372) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918828892453707908) (lf 3424615) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12483649698) (lf 8412679153700431380508) (lf 12483649698) (lf 12483649698)) (node (lf 1712333) (lf 9150566957436944203852) (lf 1712333) (lf 1712333)) (node (lf 69826438324271) (lf 1130507971080994852) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957885309060) (lf 1035926877187244043) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134152566751380) (lf 8043744281021662281772) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769431) (lf 8855473100950141190230) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 1103492972131467326) (lf 17114800375) (lf 17114800375))) (node (node (lf 119859250954395) (lf 8412490000317058220056) (lf 119859250954395) (lf 119859250954395)) (node (lf 17181425840) (lf 9371900851529957670964) (lf 17181425840) (lf 17181425840)) (node (lf 123710025195735) (lf 1130485978969063432) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326211) (lf 8191075019440519381000) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 8191264183819008819232) (lf 4630585349)) (node (lf 15369281669) (lf 1035911484293300248) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 1116992771199942710) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755045) (lf 1103500666028621846) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 3424627) (lf 3288473609) (lf 3288473609)) (node (lf 96768634470540) (lf 9371972895929856196636) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916739) (lf 9150666036628746534988) (lf 14295916739) (lf 14295916739)) (node (lf 62129856716849) (lf 1130507971215212582) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117659959222418) (lf 1080976068271767559) (lf 117659959222418) (lf 117659959222418)) (node (lf 855784546461073558) (lf 8855446056262632734764) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136903762043033) (lf 1026940568922259546) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302812360920) (lf 1130514570432561222) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86322065875085) (lf 9371756720948718764056) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 8486511179185817124916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457250336) (lf 1103492968507588616) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 8191327257303536304202) (lf 13221798021)) (node (lf 11208532105) (lf 8264916049926136627228) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 8486484160886587736122) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 1103492969715548186) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 1369155862660497452) (lf 810742498040643628) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 117112149942421) (lf 8486529211176512684116) (lf 117112149942421) (lf 117112149942421)) (node (lf 1666396739890462770) (lf 1130507971483648042) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5972893705) (lf 1035953265466703883) (lf 5972893705) (lf 5972893705)) (node (lf 34638576050203) (lf 7822239241346715402292) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 9150612004428334268512) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884563640414) (lf 1130534361910591562) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596059) (lf 8264979098121896673304) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 1144013269855191092) (lf 15369674949) (lf 15369674949)) (node (lf 6913024067) (lf 1103469879031496716) (lf 6913024067) (lf 6913024067)) (node (lf 3244315) (lf 8560054939110678544396) (lf 3244315) (lf 3244315)))) (node (node (node (lf 352267) (lf 3391835) (lf 352267) (lf 352267)) (node (lf 32438747504683) (lf 7896026204447548293148) (lf 32438747504683) (lf 32438747504683)) (node (lf 1958097) (lf 9372026955618059157562) (lf 1958097) (lf 1958097)) (node (lf 13355938164155175485482) (lf 1103489671583268896) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 117110136283283) (lf 1035911484024225803) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 7822338316140471222316) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 8486484176279750525014) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056518695862450) (lf 1130512369932877872) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437673631771) (lf 6715317487938654404632) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705567) (lf 7896125296833490157620) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 9372063007504822370404) (lf 14832804045) (lf 14832804045)) (node (lf 2105599) (lf 1103512765488545886) (lf 2105599) (lf 2105599))) (node (node (lf 123156108116120) (lf 7896161310237346398232) (lf 123156108116120) (lf 123156108116120)) (node (lf 15503777987) (lf 8043735279319965663286) (lf 15503777987) (lf 15503777987)) (node (lf 128108474179749) (lf 1130534357749841932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 7969732111551181389844) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 8191210135125922136086) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 9371927857734559154200) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15637979273) (lf 8412724203990356328502) (lf 15637979273) (lf 15637979273)) (node (lf 127008828350631) (lf 1130491477466808342) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 3309929) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 9150548916650155622428) (lf 3288703019) (lf 3288703019)) (node (lf 1974481) (lf 9150593979034708475980) (lf 1974481) (lf 1974481)) (node (lf 13503584176538450182190) (lf 1130514568150859812) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 84023517438318590189256710) (lf 1144013269854748683) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309031) (lf 963864885371519020) (lf 4228309031) (lf 4228309031)) (node (lf 53332287332377) (lf 1117010363385987158) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783975) (lf 1130525565012131902) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236565) (lf 9371720692151699734552) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 8486466143189543338036) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 1103472077786349576) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 8560262102494514708488) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 8560081973902582349860) (lf 2483200005)) (node (lf 56628540137507) (lf 1080947480969691160) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175256454401242972170) (lf 9372062982216054931510) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1621361843598311524) (lf 1130534358420930582) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 5436219409) (lf 3375481) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 1080949679992946716) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 8486466160781729382484) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 1130514568285077542) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 1008923970718318603) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220062870) (lf 1026915280154820652) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 1035947768177016922) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410180968664) (lf 1130522267014070342) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 121506840682637) (lf 7896026202248525037592) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021381) (lf 9371954894725486215220) (lf 55531042021381) (lf 55531042021381)) (node (lf 141302345375905) (lf 1103500665089097736) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3342673) (lf 8781695132953935151192) (lf 319495)) (node (lf 15637733513) (lf 6715425576528734748700) (lf 15637733513) (lf 15637733513)) (node (lf 12248998395249496195084) (lf 9371927876426256826426) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712016101) (lf 1130525562596212762) (lf 16712016101) (lf 16712016101))) (node (node (lf 1220629) (lf 702645106632753163) (lf 1220629) (lf 1220629)) (node (lf 1369155862660481040) (lf 7527091331768779194412) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9003002018649834406036) (lf 9371972926716181774420) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007251) (lf 1130517867088445482) (lf 2007251) (lf 2007251))) (node (node (lf 119307280507029) (lf 126450951569415) (lf 119307280507029) (lf 119307280507029)) (node (lf 1414162721943142426) (lf 8412535051706494795828) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029675210) (lf 1117015860944126048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884494345342271550) (lf 1103509466014089296) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1318945) (lf 8855274908481676066840) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 8264979114614571089974) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 1130494775330652172) (lf 15369789603) (lf 15369789603)) (node (lf 3391773) (lf 7969876222341210996748) (lf 3391773) (lf 3391773)))) (node (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 9150404801462079504412) (lf 58827831894059) (lf 58827831894059)) (node (lf 1827015) (lf 8412670172889455689804) (lf 1827015) (lf 1827015)) (node (lf 876589) (lf 1130517866417356832) (lf 876589) (lf 876589))) (node (node (lf 99516071190661) (lf 774704900767711239) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550856883) (lf 8412634126500250615852) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 9371927891819419615318) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 1130517867491098672) (lf 2007221) (lf 2007221))) (node (node (lf 50031738740763) (lf 8412417942723020161048) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732696719070832476190) (lf 918833287144243252) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1826911) (lf 9150666050922397696102) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 5460866824533992112136) (lf 17248952545) (lf 17248952545))) (node (node (lf 2886000675) (lf 8486457120597125791768) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 9150539923744552026166) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099004218327990436) (lf 1130493676355878932) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260711) (lf 8560036929110215540756) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 7674728321559367811092) (lf 155653)) (node (lf 15235063971) (lf 8265105198911463276568) (lf 15235063971) (lf 15235063971)) (node (lf 14564335815) (lf 963870382929657910) (lf 14564335815) (lf 14564335815)) (node (lf 61029942616103) (lf 1130507970007253012) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 3440993) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 8043735265026314502172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 8412679180088710447180) (lf 62128917192781) (lf 62128917192781)) (node (lf 827437) (lf 1130534359092019232) (lf 827437) (lf 827437))) (node (node (lf 117110136348821) (lf 981879282806915079) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 9371864818334892130348) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 9150593984532266614870) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 1103509463866605616) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957988797898440714) (lf 6641602569237720039448) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 17114325175) (lf 8043735278220454035508) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701855) (lf 1144050653250650218) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195139) (lf 5903624711100845686792) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3391803) (lf 8560289131788860375062) (lf 1597587)) (node (lf 125905692565667) (lf 9150593950447406153752) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874766020804) (lf 1026920777712959542) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076870068535266394278) (lf 1130496975025029142) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385055) (lf 3244399) (lf 385055) (lf 385055)) (node (lf 11068262641749675245580) (lf 1008892085552283676) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 9371972922318135263308) (lf 1728595) (lf 1728595)) (node (lf 139654084813030) (lf 1103503965503078436) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 118207768879251) (lf 1080963973643681803) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642841255) (lf 8412697176895033917484) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043093) (lf 8412724223781565628506) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577650871) (lf 1103500669115629636) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279039888305635348) (lf 8043591147639215128600) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624713411) (lf 8265123228703135580212) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130496974085505032) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 6124985642184786214924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 8560262118987189125158) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 9372062965723380514840) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698520779) (lf 8043744288718243676218) (lf 14698520779) (lf 14698520779)) (node (lf 15638257893) (lf 1130496975293464602) (lf 15638257893) (lf 15638257893))) (node (node (lf 5570224147) (lf 3506553) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 7527082324569524437036) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 8486484175180238897236) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731804368) (lf 1130525563401519142) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5972893719) (lf 1035947767908483083) (lf 5972893719) (lf 5972893719)) (node (lf 8120606745) (lf 8855473077860397006892) (lf 8120606745) (lf 8120606745)) (node (lf 136904298930329) (lf 1144034160576118874) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056413) (lf 1130534361642156102) (lf 2056413) (lf 2056413))) (node (node (lf 990879889489035404) (lf 8855256894083166552088) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543875) (lf 9371972909123995729972) (lf 15369543875) (lf 15369543875)) (node (lf 9445746397715736690848) (lf 1130531058946473992) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3227927) (lf 6272586616372495335436) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1188959098322862084) (lf 3490133) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96768164659336) (lf 8412526031313100505116) (lf 96768164659336) (lf 96768164659336)) (node (lf 936861435992506508) (lf 8855464078357723643962) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040041) (lf 1130493677161185312) (lf 2040041) (lf 2040041))) (node (node (lf 46732801122309) (lf 837753097467133963) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 8855256905078282829868) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1080980466318524500) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 1130531061228175402) (lf 2023603) (lf 2023603))) (node (node (lf 119307817394313) (lf 1144040757645852683) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004372998078634) (lf 9371765743541136310324) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305051) (lf 9150621013826612281444) (lf 15101305051) (lf 15101305051)) (node (lf 9445881521099734106302) (lf 1130525566756962392) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625473221738958618640) (lf 8265060162915189489688) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 56630687883331) (lf 8043699250522946633782) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047258211) (lf 1130507969470382092) (lf 7047258211) (lf 7047258211)) (node (lf 3178785) (lf 5903633724897170210836) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3211569) (lf 7674755343157132083220) (lf 548871)) (node (lf 15235113123) (lf 8855401009271242670104) (lf 15235113123) (lf 15235113123)) (node (lf 14564253833) (lf 8265123229802647207990) (lf 14564253833) (lf 14564253833)) (node (lf 108203214782563847118798918) (lf 1130517865612050452) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112160656171140) (lf 3375461) (lf 112160656171140) (lf 112160656171140)) (node (lf 11544125602) (lf 9150539909450900865052) (lf 11544125602) (lf 11544125602)) (node (lf 1513271052884082704) (lf 9371909871923351961676) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 69826572574827) (lf 1103478676735262756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822230220957885309074) (lf 963869282075574283) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1387137825643986964) (lf 954857686116761644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 8855464093750886432854) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 1130511271360757822) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868947) (lf 7822194189957278826520) (lf 120409073868947) (lf 120409073868947)) (node (lf 17248542897) (lf 954862084163272756) (lf 17248542897) (lf 17248542897)) (node (lf 12913288357932669026334) (lf 1103463281693196296) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3260675) (lf 5903633718300100444168) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3277119) (lf 7969876230037792391194) (lf 872488965)) (node (lf 15369347237) (lf 8855464059666025971736) (lf 15369347237) (lf 15369347237)) (node (lf 1044953874766020744) (lf 9150620988537844842550) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9076870067985174806694) (lf 1130512368188047382) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3482023) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 8486529180390187106332) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 1080976068272013388) (lf 5839151123) (lf 5839151123)) (node (lf 7584210993) (lf 1130496976098770982) (lf 7584210993) (lf 7584210993))) (node (node (lf 117657945956498) (lf 102261695397899) (lf 117657945956498) (lf 117657945956498)) (node (lf 135802505322663) (lf 9150566939844758159404) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 9150593986731289870426) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693419988264484952) (lf 1130531062973005892) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 88521223397525) (lf 810731502924365848) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 9150566944242804670516) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 1103489669972656136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 7231790286609372577804) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 8560262124484747264048) (lf 13221601413)) (node (lf 15503646887) (lf 7527046286976412385308) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 9371909862027747311674) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 1130511268944838682) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688749) (lf 8264952087519248678956) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531270608053633044) (lf 8486511196778003169364) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153054011328954544) (lf 1130534359494672422) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 5972893717) (lf 1035951066443415563) (lf 5972893717) (lf 5972893717)) (node (lf 171531867422744) (lf 9150666019036560490540) (lf 171531867422744) (lf 171531867422744)) (node (lf 52232909840411) (lf 8486529217773582450784) (lf 52232909840411) (lf 52232909840411)) (node (lf 140754267570396) (lf 1103509465611436106) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 6375612447) (lf 7822257240352062128152) (lf 6375612447) (lf 6375612447)) (node (lf 14295867589) (lf 9371981916323250487348) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 1130484879725854732) (lf 7181475939) (lf 7181475939)) (node (lf 3522841) (lf 7969741114352389636108) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1253513) (lf 3424599) (lf 1253513) (lf 1253513)) (node (lf 127555161342088) (lf 9150395794262824747036) (lf 127555161342088) (lf 127555161342088)) (node (lf 1712331) (lf 9371981919621785370682) (lf 1712331) (lf 1712331)) (node (lf 7181262891) (lf 1130496975696117792) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108257235091) (lf 981868287690473483) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 8412553061706957799468) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907527) (lf 9372026969911710318676) (lf 65427317907527) (lf 65427317907527)) (node (lf 1859795) (lf 1103489672657010736) (lf 1859795) (lf 1859795))) (node (node (lf 972865490711134344) (lf 1144050653250650123) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564735) (lf 8412553066105004310580) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1144039658134257764) (lf 15101305045) (lf 15101305045)) (node (lf 17249067257) (lf 1130534362850115672) (lf 17249067257) (lf 17249067257))) (node (node (lf 123705863938201) (lf 8855355973274968883224) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736550504384708614) (lf 8855355989767643299894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1130517865075179532) (lf 6778560549) (lf 6778560549)) (node (lf 3326241) (lf 7969687075554907602964) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 7453232285785140805654) (lf 286739)) (node (lf 55528894341157) (lf 8412697165899917639704) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027366537) (lf 8855419040162426601526) (lf 14027366537) (lf 14027366537)) (node (lf 131407277777063) (lf 1130534358286712852) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 139275) (lf 3457383) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 8486466129995403804700) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 8412724216084984234060) (lf 15101206733) (lf 15101206733)) (node (lf 13503521126143666995246) (lf 1103489671851704356) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1237015) (lf 1080962874132037639) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 8265105209906579554348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348761) (lf 9150621006130030886998) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130791) (lf 1130514569895690302) (lf 16712130791) (lf 16712130791))) (node (node (lf 981886983818403986) (lf 774702705905336344) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17181425824) (lf 8043744285419708792884) (lf 17181425824) (lf 17181425824)) (node (lf 15101321435) (lf 1103466580228128776) (lf 15101321435) (lf 15101321435)) (node (lf 3350935) (lf 7453367386077380771848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 8560262115688654241824) (lf 1409392645)) (node (lf 125906229436549) (lf 8855473066865280729112) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829040083011) (lf 1144014369366818870) (lf 58829040083011) (lf 58829040083011)) (node (lf 66528037642343) (lf 1130525562327777302) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957257) (lf 3473779) (lf 5435957257) (lf 5435957257)) (node (lf 96768634421388) (lf 1035913683316555804) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916691) (lf 9372026965513663807564) (lf 14295916691) (lf 14295916691)) (node (lf 7584161873) (lf 1130511269750145062) (lf 7584161873) (lf 7584161873))) (node (node (lf 1253401) (lf 1117004865827602443) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161190) (lf 9150593961442522431532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272277) (lf 8855464095949909688410) (lf 15101272277) (lf 15101272277)) (node (lf 1153058410315284712) (lf 1103496271203270726) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572230805) (lf 6863008534118911098904) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 1008905279691817012) (lf 1613893) (lf 1613893)) (node (lf 1585320401054597152) (lf 1130514566271811592) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244303) (lf 7969660049559096819724) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 8560262142076933308496) (lf 7231862348606289805445)) (node (lf 15637733541) (lf 8412490002516081475612) (lf 15637733541) (lf 15637733541)) (node (lf 42336231399437) (lf 981886980462428218) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145189) (lf 1130514567479771162) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 8855247897879028072492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510599237781) (lf 1026937270387376212) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023669) (lf 1130511270018580522) (lf 2023669) (lf 2023669))) (node (node (lf 84628054144109948558278664) (lf 1080989262411497479) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1414164371814629418) (lf 7896026217641687826484) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 9371972933313251541088) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563640382) (lf 1103500669920936016) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112407) (lf 8412553050711841521688) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 9150666023434607001652) (lf 14295801989) (lf 14295801989)) (node (lf 6913024035) (lf 1130491476795719692) (lf 6913024035) (lf 6913024035)) (node (lf 3277083) (lf 7674638245168773726220) (lf 3277083) (lf 3277083)))) (node (node (node (lf 614411) (lf 3440987) (lf 614411) (lf 614411)) (node (lf 58827026571307) (lf 8264961085922410414108) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663175) (lf 7896161338824648720460) (lf 1663175) (lf 1663175)) (node (lf 925803) (lf 1103490771094913056) (lf 925803) (lf 925803))) (node (node (lf 86321931657349) (lf 1080947480969019399) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550840499) (lf 7896125292435443646508) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 981902373625217110) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2040053) (lf 1103492971191943216) (lf 2040053) (lf 2040053))) (node (node (lf 50029725442067) (lf 7822122132363240767512) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216672815) (lf 8043699249423435006004) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832803997) (lf 1080990361923174502) (lf 14832803997) (lf 14832803997)) (node (lf 17249018097) (lf 1130534363252768862) (lf 17249018097) (lf 17249018097))) (node (node (lf 1335331) (lf 8043735262827291246616) (lf 1335331) (lf 1335331)) (node (lf 1761479) (lf 8265096208204882935862) (lf 1761479) (lf 1761479)) (node (lf 1099005867797004484) (lf 1130485979774369812) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162407) (lf 8560027921910960783380) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 7453367393773962166294) (lf 1204357)) (node (lf 10773348927598900822020) (lf 8412724187497681911832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638143185) (lf 1008906379203444790) (lf 15638143185) (lf 15638143185)) (node (lf 135805726941351) (lf 1103472078725873686) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253963) (lf 3342697) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 8486484144393913319452) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206733) (lf 8486529206778466173004) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735783) (lf 1103496268921569316) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546404981246148614) (lf 1008906378532012043) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228309015) (lf 8855401020266358947884) (lf 4228309015) (lf 4228309015)) (node (lf 66526426865689) (lf 1144031961552863318) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783959) (lf 1130531062570352702) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236557) (lf 6715425574329711493144) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 963869283418030132) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 1130493675550572552) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 5534689831825006821388) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 8560262117887677497380) (lf 4630683653)) (node (lf 56628540203047) (lf 1116976278525526040) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328511995280900106) (lf 8486421110491804434490) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1621361844068098150) (lf 1130491477735243802) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 1144000075715657756) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 963886875604074580) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 1130517866820010022) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143619768329) (lf 1035945568885194763) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 8855464070661142249516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 8855473103149164445786) (lf 14564368537) (lf 14564368537)) (node (lf 2089211) (lf 1130525565549002822) (lf 2089211) (lf 2089211))) (node (node (lf 720662262378037388) (lf 8043600154838469885976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 8486529193584326639668) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445746397716005191888) (lf 1130522262853320712) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178773) (lf 7231799293808627335180) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 7527082315773431414812) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082829) (lf 9150593969139103825978) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908965) (lf 1103509462390210586) (lf 1908965) (lf 1908965))) (node (node (lf 29139004497941) (lf 810731499300257799) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450157) (lf 8043600165833586163756) (lf 1450157) (lf 1450157)) (node (lf 9002984002601856041108) (lf 1035944469642133588) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007219) (lf 1103500667370799146) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929289) (lf 126450951569419) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834533905444192282) (lf 8486322028001467220020) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956933029675162) (lf 9150666047623862812768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358756543) (lf 1130531063778312272) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53328528793629) (lf 9150422813661565763608) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907840311429) (lf 837769593363054646) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 1103475376589717516) (lf 15504007363) (lf 15504007363)) (node (lf 3440925) (lf 8560172032700990390284) (lf 3440925) (lf 3440925)))) (node (node (node (lf 81000833945388945089052676) (lf 3277151) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 7896044218846057807900) (lf 58827831861283) (lf 58827831861283)) (node (lf 1958087) (lf 954875278302806092) (lf 1958087) (lf 1958087)) (node (lf 925797) (lf 1103500666699710496) (lf 925797) (lf 925797))) (node (node (lf 117108257235077) (lf 774704900767711243) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388643) (lf 8486421102795223040044) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 8412724221582542372950) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 1103500667773452336) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707987) (lf 8486204919017992585240) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732696719070564040734) (lf 8855355988668131672116) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690034775) (lf 9372026979807314968678) (lf 53332690034775) (lf 53332690034775)) (node (lf 2105585) (lf 7231754255613330292744) (lf 2105585) (lf 2105585))) (node (node (lf 3422871587) (lf 8855392002071987912728) (lf 3422871587) (lf 3422871587)) (node (lf 14027382981) (lf 8043744286519220420662) (lf 14027382981) (lf 14027382981)) (node (lf 1099005867796758692) (lf 1130494775867523092) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3309863) (lf 8560054943508725055508) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 8560172037099036901396) (lf 286725)) (node (lf 11476983971) (lf 8412679151501408124952) (lf 11476983971) (lf 11476983971)) (node (lf 15638077639) (lf 8855401025763917086774) (lf 15638077639) (lf 15638077639)) (node (lf 57731273252903) (lf 1130512368053829652) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 3490145) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 8412670146501176623132) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750395921) (lf 963882477557563468) (lf 53331750395921) (lf 53331750395921)) (node (lf 630829) (lf 1130494776941264932) (lf 630829) (lf 630829))) (node (node (lf 117110136283269) (lf 1035922479140667403) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187621) (lf 7896161321232462676012) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061472918) (lf 9371954913417183887446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 1130531061630828592) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590957989897410068490) (lf 6715389545532692463640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866551) (lf 8265096207105371308084) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451415) (lf 9372063014101892137072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3219847) (lf 6124985639985762959368) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 3506491) (lf 8781695096670051434518) (lf 1597603)) (node (lf 125906229436579) (lf 9371954879332323426328) (lf 125906229436579) (lf 125906229436579)) (node (lf 972891882010476680) (lf 8855464076158700388406) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 8781695141208057757862) (lf 1103478675795738646) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9961448981879765155846) (lf 3285391) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 97318390292645) (lf 8855446047466539712540) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 1035940071595622476) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1130525563267301412) (lf 1974385) (lf 1974385))) (node (node (lf 118209782161559) (lf 1116992771199516683) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 8486484153190006341676) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441764505) (lf 8486511200076538052698) (lf 119311441764505) (lf 119311441764505)) (node (lf 2039929) (lf 1130522266879852612) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305635340) (lf 8264952076524132401176) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161584323) (lf 8412697181293080428596) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1103478674856214536) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 6272559594774731063308) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 8560081977201117233194) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 6641602571436743295004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 8265105217603160948794) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638257893) (lf 1103478676064174106) (lf 15638257893) (lf 15638257893))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 7822230229749414133804) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 981901274113589332) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731804336) (lf 1103509463195516966) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 18143619751945) (lf 119853881704455) (lf 18143619751945) (lf 18143619751945)) (node (lf 171527438237720) (lf 1080958476085968940) (lf 171527438237720) (lf 171527438237720)) (node (lf 16711884953) (lf 9150666044325327929434) (lf 16711884953) (lf 16711884953)) (node (lf 2105589) (lf 1103496271471706186) (lf 2105589) (lf 2105589))) (node (node (lf 2214846491) (lf 9150404799263056248856) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 1035926877456089140) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746396616225063072) (lf 1103512759717183496) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3277079) (lf 7969687071156861091852) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188963496369373188) (lf 3539285) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127555161342116) (lf 8486313007608072929308) (lf 127555161342116) (lf 127555161342116)) (node (lf 990906280989769868) (lf 9150611983537613340730) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449960547) (lf 1103473178908606496) (lf 7449960547) (lf 7449960547))) (node (node (lf 83417800140907063963435012) (lf 918817891967762443) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 9150404810258172526636) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1117009263874359380) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 1130534359763107882) (lf 2056419) (lf 2056419))) (node (node (lf 720660063086346376) (lf 131948912394247) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126004372998078618) (lf 7896044232040197341236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853205) (lf 9371981942711529554020) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 1103509466550960216) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756950164884652048) (lf 8412634115505134338072) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1468220762288046086) (lf 8265060179407863906358) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 6778806341) (lf 1130512367516958732) (lf 6778806341) (lf 6778806341)) (node (lf 3244321) (lf 6124994653782087483412) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 8560262109091584475156) (lf 155659)) (node (lf 8338730055520019054755) (lf 9150548914451132366872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15637995657) (lf 8412697182392592056374) (lf 15637995657) (lf 15637995657)) (node (lf 108203214782563847118798886) (lf 1130525562193559572) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112161729912964) (lf 3391845) (lf 112161729912964) (lf 112161729912964)) (node (lf 12483657899) (lf 9371900838335818137628) (lf 12483657899) (lf 12483657899)) (node (lf 12396716473473078755344) (lf 8265123241897275113548) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 69826572574823) (lf 1130500274499485732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230218758660702340) (lf 1026919677798285323) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 8855392013067104190508) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 9150611998930776129622) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 1103490773108179006) (lf 7986798647) (lf 7986798647))) (node (node (lf 102265051635858) (lf 7895981166252251250712) (lf 102265051635858) (lf 102265051635858)) (node (lf 17248542881) (lf 8855392017465150701620) (lf 17248542881) (lf 17248542881)) (node (lf 12913288357932668993566) (lf 1130484879457419272) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3285391) (lf 7969669054559328321544) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3309887) (lf 8560262112390119358490) (lf 1409359877)) (node (lf 12148056197) (lf 9150611964845915668504) (lf 12148056197) (lf 12148056197)) (node (lf 1044953874766004360) (lf 9371981917422762115126) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1908841) (lf 1130514567211335702) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 3359091) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 8855464061865049227292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430150867) (lf 1117004865827848268) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 1103478676869480486) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870386017198226) (lf 1116994970222805003) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802505322647) (lf 8412724198492798189612) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885015) (lf 9371954915616207143002) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 1130534361507938372) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88521223397517) (lf 8855247886883911794712) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 9371927873127721943092) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315920) (lf 1103490769484300296) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326221) (lf 7305577262904345001996) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 8781623053369664536624) (lf 11074183301)) (node (lf 126456052375714) (lf 7822194192156302082076) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388921925) (lf 8265123232001670463546) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712016103) (lf 1103490770692259866) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 8412526040109193527340) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522401300) (lf 8855446078252865290324) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 811091) (lf 1103478677137915946) (lf 811091) (lf 811091))) (node (node (lf 2214797321) (lf 1117015860944044043) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 9372026947921477763116) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 1026943867457142880) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2089087) (lf 1130531063375659082) (lf 2089087) (lf 2089087))) (node (node (lf 2080595991) (lf 7896044216647034552344) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 1080962874132480052) (lf 15369609413) (lf 15369609413)) (node (lf 6778806307) (lf 1130485979237498892) (lf 6778806307) (lf 6778806307)) (node (lf 3162395) (lf 7453250294686092181516) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106507) (lf 3490135) (lf 106507) (lf 106507)) (node (lf 127555161325704) (lf 9371756723147742019612) (lf 127555161325704) (lf 127555161325704)) (node (lf 1712327) (lf 1080966172667363386) (lf 1712327) (lf 1712327)) (node (lf 61030076604459) (lf 1130500274231050272) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516339626131) (lf 1008889885857349643) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 837764095804915756) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 8265123247394833252438) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 1130511270421233712) (lf 1859763) (lf 1859763))) (node (node (lf 972865490711117960) (lf 6346382606463792283672) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823216705591) (lf 837768493851426868) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305037) (lf 9150666049822886068324) (lf 15101305037) (lf 15101305037)) (node (lf 17249067249) (lf 1103509466953613406) (lf 17249067249) (lf 17249067249))) (node (node (lf 15100813469) (lf 9150503878454858579992) (lf 15100813469) (lf 15100813469)) (node (lf 1630403) (lf 9150503894947532996662) (lf 1630403) (lf 1630403)) (node (lf 13134550210374361710628) (lf 1130525561656688652) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178789) (lf 7969714097152671875092) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 8191102048734865047574) (lf 548883)) (node (lf 55528894275589) (lf 981868288764755992) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638143173) (lf 9150566945342316298294) (lf 15638143173) (lf 15638143173)) (node (lf 128108608413863) (lf 1130488178931875862) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 139271) (lf 3178857) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 963856089278496796) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948557) (lf 1008918473831350348) (lf 16174948557) (lf 16174948557)) (node (lf 13503584177088541573166) (lf 1103490771363348516) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 47832447000599) (lf 1080962874132037643) (lf 47832447000599) (lf 47832447000599)) (node (lf 134152566636692) (lf 8412679162496524402732) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526426882073) (lf 9371981935014948159574) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 1130517868430622782) (lf 16712130775) (lf 16712130775))) (node (node (lf 119859250946194) (lf 8855211858086892765208) (lf 119859250946194) (lf 119859250946194)) (node (lf 140750240481440) (lf 8265105214304626065460) (lf 140750240481440) (lf 140750240481440)) (node (lf 15101321431) (lf 1130488177992351752) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 7674728314962298044424) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 8560289137286418513952) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 9150620972045170425880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 9150666024534118629430) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 1103509462121775126) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288604689) (lf 3506547) (lf 3288604689) (lf 3288604689)) (node (lf 3288719403) (lf 8855473069064303984668) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 7584161841) (lf 1103490771497566246) (lf 7584161841) (lf 7584161841))) (node (node (lf 18143619768341) (lf 1035944469373550603) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974220161174) (lf 9371954890327439704108) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136904298930389) (lf 9150612001129799385178) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058410315284696) (lf 1130517868967493702) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88521223348365) (lf 7527091320773662916632) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021443) (lf 8855446060660679245876) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025179297) (lf 1103496267042521096) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 73735) (lf 3244369) (lf 8781623070961850581072) (lf 73735)) (node (lf 11879637129) (lf 774704904928591900) (lf 11879637129) (lf 11879637129)) (node (lf 5436448837) (lf 8855419042361449857082) (lf 5436448837) (lf 5436448837)) (node (lf 16175145189) (lf 1130517866014703642) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 9150395803058917769260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307415701) (lf 8855464092651374805076) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056437) (lf 1130512369530224682) (lf 2056437) (lf 2056437))) (node (node (lf 88520954929301) (lf 1080989262411497483) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629402) (lf 8043600170231632674868) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 121510733373595) (lf 8855473106447699329120) (lf 121510733373595) (lf 121510733373595)) (node (lf 1720444884563509310) (lf 1130522267685158992) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596055) (lf 8486340027006813945880) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 9372026952319524274228) (lf 15369543813) (lf 15369543813)) (node (lf 15504023779) (lf 1103472078054785036) (lf 15504023779) (lf 15504023779)) (node (lf 3326235) (lf 8560081960708442816524) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 32438613270563) (lf 8412535038512355262492) (lf 32438613270563) (lf 32438613270563)) (node (lf 1827019) (lf 8043735291414593568844) (lf 1827019) (lf 1827019)) (node (lf 876645) (lf 1130512368859136032) (lf 876645) (lf 876645))) (node (node (lf 99516339658901) (lf 1080947480969019403) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 8043699245025388494892) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 8855419057754612645974) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 1130514568956166192) (lf 2007269) (lf 2007269))) (node (node (lf 50031738724379) (lf 7895909108658213191704) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672799) (lf 8265060178308352278580) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832738461) (lf 1117019159479009382) (lf 14832738461) (lf 14832738461)) (node (lf 17249018081) (lf 1103512766159634536) (lf 17249018081) (lf 17249018081))) (node (node (lf 2617548835) (lf 8265096191712208519192) (lf 2617548835) (lf 2617548835)) (node (lf 1892551) (lf 8412670160794827784246) (lf 1892551) (lf 1892551)) (node (lf 1099005867797004452) (lf 1130488178797658132) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211559) (lf 7969741118750436147220) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 7674728322658879438870) (lf 1335429)) (node (lf 11611185315) (lf 8486511163792654336024) (lf 11611185315) (lf 11611185315)) (node (lf 14564335753) (lf 8855446061760190873654) (lf 14564335753) (lf 14564335753)) (node (lf 131407143297191) (lf 1130493676490096662) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385035) (lf 3391851) (lf 385035) (lf 385035)) (node (lf 3020251173) (lf 981870487788011548) (lf 3020251173) (lf 3020251173)) (node (lf 16174948557) (lf 1026932872340865100) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 1130517866685792292) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517546408279848181766) (lf 1026920777309929483) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691307031) (lf 9150548925446248644652) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769369) (lf 9150666042126304673878) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783927) (lf 1130534361105285182) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944730714125) (lf 7527082313574408159256) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 8855401024664405458996) (lf 5033730115) (lf 5033730115)) (node (lf 17114587355) (lf 1103473177297993736) (lf 17114587355) (lf 17114587355)) (node (lf 3211529) (lf 5682263784414951669772) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 8781695104366632828964) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 1143997876692402200) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328519691929477130) (lf 918836585679126586) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1621361844068098148) (lf 1103472078994309146) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 9150666010240467468316) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 8855401042256591503444) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 1103500667102363686) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214797335) (lf 1117010363385823243) (lf 2214797335) (lf 2214797335)) (node (lf 3691421721) (lf 9150611975841031946284) (lf 3691421721) (lf 3691421721)) (node (lf 136903762026649) (lf 9371981937213971415130) (lf 136903762026649) (lf 136903762026649)) (node (lf 2056411) (lf 1103509465343000646) (lf 2056411) (lf 2056411))) (node (node (lf 990879889489084564) (lf 8264961083723387158552) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940561512599404548) (lf 1026919678201331764) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8302034753247350751392) (lf 1103503963624030216) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195157) (lf 7453160222693544607756) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 15637815461) (lf 7896017197248293535772) (lf 15637815461) (lf 15637815461)) (node (lf 112713566560397) (lf 9371954898024021098554) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081641) (lf 1130531060154433562) (lf 16712081641) (lf 16712081641))) (node (node (lf 46731190542357) (lf 810731499300257803) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686381) (lf 8264961094718503436332) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 8855473099850629562452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056439) (lf 1130522265135022122) (lf 2056439) (lf 2056439))) (node (node (lf 119307817394327) (lf 1080990361923141639) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911276715) (lf 819754095341912116) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029609626) (lf 9372063005305799114848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204310257855) (lf 1103512764549021776) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 53328528793625) (lf 9371783742546483036184) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377182341) (lf 8855274924974350483510) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1130496974353940492) (lf 15504007331) (lf 15504007331)) (node (lf 3473693) (lf 7969903243938975268876) (lf 3473693) (lf 3473693)))) (node (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 8412634117704157593628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958111) (lf 8855392030659290234956) (lf 1958111) (lf 1958111)) (node (lf 925773) (lf 1130525562998865952) (lf 925773) (lf 925773))) (node (node (lf 117110136316053) (lf 810733698323546123) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 918828889097732140) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 8486511197877514797142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 1130522265537675312) (lf 8523817079) (lf 8523817079))) (node (node (lf 85231410240267290920763402) (lf 8855139800492854706200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251522628260181950494) (lf 9150503893848021368884) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 9372063008604333998182) (lf 69825498701915) (lf 69825498701915)) (node (lf 2105569) (lf 7453115184498247565320) (lf 2105569) (lf 2105569))) (node (node (lf 11208532131) (lf 9150539907251877609496) (lf 11208532131) (lf 11208532131)) (node (lf 14564253893) (lf 8265105215404137693238) (lf 14564253893) (lf 14564253893)) (node (lf 1892455) (lf 1130496974890811412) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 8560081965106489327636) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 7674737328758622568468) (lf 548869)) (node (lf 12013854883) (lf 8486466127796380549144) (lf 12013854883) (lf 12013854883)) (node (lf 14027382921) (lf 9150548930943806783542) (lf 14027382921) (lf 14027382921)) (node (lf 61029808365639) (lf 1130514567077117972) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112711552966797) (lf 3514795) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266125508770) (lf 8486457122796149047324) (lf 102266125508770) (lf 102266125508770)) (node (lf 62128917192721) (lf 8855401037858544992332) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 1103475378200330276) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 819754091852234763) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187605) (lf 8265096202707324796972) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 8486529212276024311894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 1103512762401538096) (lf 8523800663) (lf 8523800663))) (node (node (lf 102814874558611) (lf 6862963498122637312024) (lf 102814874558611) (lf 102814874558611)) (node (lf 139650796044470) (lf 8412670159695316156468) (lf 139650796044470) (lf 139650796044470)) (node (lf 69825364451359) (lf 1103458883646619656) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227907) (lf 7305577260705321746440) (lf 3227907) (lf 3227907)))) (node (node (node (lf 106663500726404) (lf 3522875) (lf 7969714100451206758426) (lf 106663500726404)) (node (lf 12148121765) (lf 8486529178191163850776) (lf 12148121765) (lf 12148121765)) (node (lf 1044949476048404616) (lf 9150611981338590085174) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076843046387410583718) (lf 1130500273559961622) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 3309935) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 9150593952646429409308) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 8855473095452583051340) (lf 6107603027) (lf 6107603027)) (node (lf 7584211049) (lf 1103509463061299236) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782145171) (lf 1035930175722176523) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 981879283881033772) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 1008926170412744794) (lf 15101272279) (lf 15101272279)) (node (lf 8121147497) (lf 1130525565414785092) (lf 8121147497) (lf 8121147497))) (node (node (lf 1279038238836817932) (lf 8412526029114077249560) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235326147) (lf 981883681927544884) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 1130500272620437512) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178765) (lf 6493920523659648335884) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 8560262121186212380714) (lf 10000375941)) (node (lf 12282290339) (lf 6715389547731715719196) (lf 12282290339) (lf 12282290339)) (node (lf 14698504387) (lf 8412679170193105797178) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803303) (lf 1130500273828397082) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 7896017206044386557996) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522516036) (lf 8855419056655101018196) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1085498367650955440) (lf 1130531060959739942) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214797333) (lf 1117012562409111563) (lf 2214797333) (lf 2214797333)) (node (lf 171531867439156) (lf 1116987273641803820) (lf 171531867439156) (lf 171531867439156)) (node (lf 9150593986187843240088) (lf 9372026973210245202010) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2105565) (lf 1130517869235929162) (lf 2105565) (lf 2105565))) (node (node (lf 2214846487) (lf 9371765728147973521432) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 8855473082258443518004) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1130534357481406472) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 7969714092754625363980) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188963496839159814) (lf 3359063) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1044931881714614408) (lf 810733701947621404) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 990904631520952460) (lf 1035930175990972474) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960523) (lf 1130494776672829472) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321931657363) (lf 954846689523597323) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 8043618180232095678508) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1144030862041235540) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 1103486374122078256) (lf 2056403) (lf 2056403))) (node (node (lf 972865490711134356) (lf 136347495776267) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126004372998013082) (lf 8043618184630142189620) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853197) (lf 1080989262411546724) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099197104318) (lf 1130531064315183192) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10625756950164884619280) (lf 8486421091800106762264) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1468229558381068294) (lf 8412634131997808754742) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7047258181) (lf 1130514566540247052) (lf 7047258181) (lf 7047258181)) (node (lf 3277089) (lf 7969669061156398088212) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 8781695095570539806740) (lf 286731)) (node (lf 1351717) (lf 9371909843336049639448) (lf 1351717) (lf 1351717)) (node (lf 14564335813) (lf 8486484158687564480566) (lf 14564335813) (lf 14564335813)) (node (lf 108203214782563847118569510) (lf 1103509461987557396) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 112161730035853) (lf 3457381) (lf 112161730035853) (lf 112161730035853)) (node (lf 102266125508770) (lf 8265105201110486532124) (lf 102266125508770) (lf 102266125508770)) (node (lf 1513271053890756624) (lf 981896876067078220) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 69826438324327) (lf 1103486373316771876) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7822230220957683957892) (lf 1035926877187244039) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566751396) (lf 9150539918246993887276) (lf 134152566751396) (lf 134152566751396)) (node (lf 48934106603545) (lf 9371972927815693402198) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 1130512370872401982) (lf 7986667575) (lf 7986667575))) (node (node (lf 119857237680274) (lf 8264916047727113371672) (lf 119857237680274) (lf 119857237680274)) (node (lf 12752126112) (lf 9150539922645040398388) (lf 12752126112) (lf 12752126112)) (node (lf 12913288357382577635358) (lf 1103464381204840456) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3318163) (lf 8191029983444245594120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 7969903254934091546656) (lf 2483101701)) (node (lf 15369412773) (lf 9371972893730832941080) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 1080963973644107830) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 1130517865746268182) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731785) (lf 3391859) (lf 2214731785) (lf 2214731785)) (node (lf 96768634470564) (lf 9150611967044938924060) (lf 96768634470564) (lf 96768634470564)) (node (lf 14698586323) (lf 1144026463994724428) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913457) (lf 1130500274633703462) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117659959230615) (lf 1035940071326973963) (lf 117659959230615) (lf 117659959230615)) (node (lf 135801968320663) (lf 1008900881645305900) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 8486529214475047567450) (lf 14564384921) (lf 14564384921)) (node (lf 141303956185305) (lf 1103492972668338246) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506840682651) (lf 9150395792063801491480) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235375299) (lf 8412724202890844700724) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315872) (lf 1130512367248523272) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 7969903274725300846660) (lf 13221666949)) (node (lf 11879637157) (lf 7895981168451274506268) (lf 11879637157) (lf 11879637157)) (node (lf 5436448843) (lf 8412697184591615311930) (lf 5436448843) (lf 5436448843)) (node (lf 1908967) (lf 1130512368456482842) (lf 1908967) (lf 1908967))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 1369121227842879504) (lf 8486313016404165951532) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307530389) (lf 9150593983432754987092) (lf 119311307530389) (lf 119311307530389)) (node (lf 679987) (lf 1130500274902138922) (lf 679987) (lf 679987))) (node (node (lf 5972959257) (lf 1144037459110920203) (lf 5972959257) (lf 5972959257)) (node (lf 34638576115755) (lf 7527091336166825705524) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558297154224275482) (lf 8855464099248444571744) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 69826438225983) (lf 1103512764146368586) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 8043618169236979400728) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 1116991671688314932) (lf 13758931077) (lf 13758931077)) (node (lf 7181492323) (lf 1130488178260787212) (lf 7181492323) (lf 7181492323)) (node (lf 3195163) (lf 7969759128750899150860) (lf 3195163) (lf 3195163)))) (node (node (node (lf 221195) (lf 3359067) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 7822239228152575868956) (lf 1400875) (lf 1400875)) (node (lf 1827025) (lf 1144016568390074426) (lf 1827025) (lf 1827025)) (node (lf 58830516477995) (lf 1130507970812559392) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 117108525670547) (lf 1026904284635267083) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 8855274919476792344620) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 8412697199984778100822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1728691) (lf 1103490772168654896) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 6641530511643681980440) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 8855274923874838855732) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101304989) (lf 9372026978707803340900) (lf 15101304989) (lf 15101304989)) (node (lf 17249067233) (lf 1130531064717836382) (lf 17249067233) (lf 17249067233))) (node (node (lf 15100813465) (lf 9371864807339775852568) (lf 15100813465) (lf 15100813465)) (node (lf 14430036163) (lf 7896161326730020814902) (lf 14430036163) (lf 14430036163)) (node (lf 125909316706469) (lf 1103509461450686476) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195173) (lf 6125057704176870785044) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3506485) (lf 7453340372176197894166) (lf 548899)) (node (lf 10773132750418740527108) (lf 8855419023669752184856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564237449) (lf 9371927874227233570870) (lf 14564237449) (lf 14564237449)) (node (lf 131407143526567) (lf 1103469879702585366) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 3228009) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 8855401011470265925660) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843409) (lf 8855446073854818779212) (lf 1843409) (lf 1843409)) (node (lf 13503584177088541540398) (lf 1130512369127571492) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 84022336846697872777953286) (lf 1116991671687872523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 8486466138791496826924) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 1080981565830152278) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 1130522266477199422) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 9150359763266782461976) (lf 1286173) (lf 1286173)) (node (lf 17181311136) (lf 8412679166894570913844) (lf 17181311136) (lf 17181311136)) (node (lf 140202833862871) (lf 1103469878763061256) (lf 140202833862871) (lf 140202833862871)) (node (lf 3514795) (lf 7674755336560062316552) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 8560054952304818077732) (lf 4630618117)) (node (lf 1368103) (lf 9371981900930087698456) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 9372026953419035902006) (lf 58829979607107) (lf 58829979607107)) (node (lf 1621357445551800420) (lf 1130531059885998102) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (node (lf 3288719399) (lf 9371981903129110954012) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 8412679184486756958292) (lf 14430134467) (lf 14430134467)) (node (lf 7583965233) (lf 1130512369261789222) (lf 7583965233) (lf 7583965233))) (node (node (lf 13745439023113) (lf 1117009263874179083) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986125593821334) (lf 8486529189186280128556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709622493337) (lf 9371972930014716657754) (lf 123709622493337) (lf 123709622493337)) (node (lf 1121531563521933528) (lf 1103500669249847366) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 121506840682645) (lf 7822239225953552613400) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 9150593965840568942644) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 1130517864806744072) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293455) (lf 8559955859918876213260) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3293521) (lf 8560289168072744091736) (lf 188423)) (node (lf 15637815463) (lf 8855211860285916020764) (lf 15637815463) (lf 15637815463)) (node (lf 44535388872717) (lf 9150566947541339553850) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016101) (lf 1130522264061280282) (lf 16712016101) (lf 16712016101))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369155862660497424) (lf 9371756731943835041836) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9003002018649834406084) (lf 9150611997831264501844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007267) (lf 1130514568553513002) (lf 2007267) (lf 2007267))) (node (node (lf 84122774184073) (lf 1117018059967332363) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814563866) (lf 8264961099116549947444) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 120410684874907) (lf 1080987063388291168) (lf 120410684874907) (lf 120410684874907)) (node (lf 1720444884026638398) (lf 1130525566220091472) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375858207) (lf 837753100688637976) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 8043618185729653817398) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 1130493675819008012) (lf 15369789635) (lf 15369789635)) (node (lf 3375389) (lf 7969849200743446724620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42334217805837) (lf 3490139) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 819740901202378780) (lf 58827831877675) (lf 58827831877675)) (node (lf 1958091) (lf 8265096220299510841420) (lf 1958091) (lf 1958091)) (node (lf 876621) (lf 1130514567882424352) (lf 876621) (lf 876621))) (node (node (lf 117108525703317) (lf 1116976278524854283) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 8265060173910305767468) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 9150566962934502342742) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007253) (lf 1103496269726875696) (lf 2007253) (lf 2007253))) (node (node (lf 50029859659795) (lf 8043483061248158040088) (lf 50029859659795) (lf 50029859659795)) (node (lf 11732412989545260630046) (lf 8412634130898297126964) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8265136760400524181660) (lf 1144040757645885542) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2105593) (lf 1130534363923857512) (lf 2105593) (lf 2105593))) (node (node (lf 2885984291) (lf 8412670144302153367576) (lf 2885984291) (lf 2885984291)) (node (lf 15503909063) (lf 8855392018564662329398) (lf 15503909063) (lf 15503909063)) (node (lf 9003056068993060733092) (lf 1130491477332590612) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 8191102047635353419796) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 7674755344256643710998) (lf 1597573)) (node (lf 12148056227) (lf 1008889886529028120) (lf 12148056227) (lf 12148056227)) (node (lf 15638077577) (lf 9150593966940080570422) (lf 15638077577) (lf 15638077577)) (node (lf 135805189808295) (lf 1103473178237517846) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253959) (lf 3457387) (lf 253959) (lf 253959)) (node (lf 26941055082509) (lf 8412724189696705167388) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 8855464088253328293964) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 1103500666968145956) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546408279781031942) (lf 1035927976698888203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 9371909854331165917228) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 9372026971011221946454) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781975) (lf 1130512371275055172) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888187405) (lf 7822230218754297856024) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 9150548929844295155764) (lf 5033746499) (lf 5033746499)) (node (lf 17114587351) (lf 1130494775062216712) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 5903624713299868942348) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 7453340380972290916390) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 9150666008041444212760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328519691862294538) (lf 9371864826031473524794) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132506789404901) (lf 1130493676758532122) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 9372026939125384740892) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 9150548947436481200212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419314385) (lf 1130522264866586662) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910025) (lf 1144031961552699403) (lf 1677910025) (lf 1677910025)) (node (lf 8120623157) (lf 9371972904725949218860) (lf 8120623157) (lf 8120623157)) (node (lf 16711950553) (lf 1080983764853407834) (lf 16711950553) (lf 16711950553)) (node (lf 2056379) (lf 1130531063107223622) (lf 2056379) (lf 2056379))) (node (node (lf 990879889489084556) (lf 8412535036313332006936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931139) (lf 8855464075059188760628) (lf 13758931139) (lf 13758931139)) (node (lf 9445746397716005191840) (lf 1130525561388253192) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162391) (lf 7674521151578461880332) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9739988966106397196292) (lf 3424597) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 8043591149838238384156) (lf 15637717129) (lf 15637717129)) (node (lf 114912724033677) (lf 8486529196882861523002) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712081641) (lf 1130534358689366042) (lf 16712081641) (lf 16712081641))) (node (node (lf 46732801155093) (lf 819738698689216523) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 8412535047308448284716) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834291348) (lf 9150621005030519259220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023651) (lf 1130525563669954602) (lf 2023651) (lf 2023651))) (node (node (lf 119307280507017) (lf 1080990361923141643) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911276699) (lf 8855256909476329340980) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 1035953265735155812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140203773386943) (lf 1130534362313244752) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53328528777241) (lf 7822338305145354944536) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172895966150788) (lf 9150422830154240180278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1035953273856082082) (lf 1103478675124649996) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490077) (lf 8560199054298754662412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 81000834017453136398098442) (lf 3375457) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 8855355975473992138780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978771065159878) (lf 9150539935839179931724) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 925741) (lf 1103509462792863776) (lf 925741) (lf 925741))) (node (node (lf 99516339626117) (lf 1035913683047514123) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 8855355984270085161004) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 1008923971389489238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 1103503966308384816) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590831888008332066826) (lf 9150287705672744402968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325111) (lf 9371864822732938641460) (lf 12819325111) (lf 12819325111)) (node (lf 69825498701911) (lf 1117024657037197418) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 7674476113383164837896) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 9371900836136794882072) (lf 11476967587) (lf 11476967587)) (node (lf 15637995717) (lf 8412679167994082541622) (lf 15637995717) (lf 15637995717)) (node (lf 57731273482311) (lf 1103478675661520916) (lf 57731273482311) (lf 57731273482311)) (node (lf 3162411) (lf 7305793440084505690132) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p38873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43867a184731ea141a63a086dd0daa1cca307c60f0e821b7436a87330cae183e32d860e96471bf43a98a53a0d21caa307c60f0e821b9436a85f316464384529840f0d8543867bb86d50dca17cc36e863321c20ff43104a538e7a2d1459483cd0786294c57f50e18e7a2d0459283cd0786294c57d4b238dca1b542f9873d16451d5e37286dd0ead183e30790e0a1f31cd472f50e1a1c2195c3298b4721ef19cc5a550e18e821cf437286dd0daa17cc3988b23879a0f0c5a38b2b1602294e22484351ea11d6e3a186e70daa1d6a3ccc22f212d1d6e1e884d68e6b1cfc39e81948c1f3dac394865b1eed139e39d836b167e43cc39a8b3d0dfa1d4c465879911721d6c7b5860f0f2a1ca4273460fa1e61cd459e873b167e0dac37e875311961e6445c875b1ed61d0c37386d50c1e2644394851b02a23ddc5848dc70832135a3cac6e90dba0cda307d0f30e6a2cf439d8b3f06d61bf43a988cb0f3222e43ad8f6b0e7e2bac39e8b230e861b9c36a812502422c540ca850d1cbe2c240ba84d901ee294a273cf7721e61cd459e873b167e0dac37e875311961e6445c875b11a21e5444882370652139c1f086150c1e2cda273ce391ed61b9c36e85031e86139c58a475b8e762cfc37e86e50dba1424395862d21c21d5e12586228e6b1d6c39e8b230e762cfc1b590f71ee61d5c46588d10f321e5442d886b0e6a142429485430a6a16d458a899116123a0c38384a909e204d426447358e821b7436a8734a1ef1cf4591873b167e1d0436e86d50b0a2c5429487348eb71cf4591873b167e2cb42be875b1ee543ce39f873b070d438639d8b3f06d62cdc3828b390d1e1d4c465879911721cac31686331676433e3a090cb85c24326362875f88e21b2a3aec6f7079615c426b475b965a432c86783870ee21d743af8b0921c2432459e85170eb51d7e86590cf070e167c37b90cb219e0e1c3ae8771165a2c54879875b0ebe2cf2879c5090a2243ca870cb09165a2c5428590e0a1e71cd459e50e18eb62cf4433c7110de6198c84f475f8e221ddc37985390e691d6e8658aeb219e2b7c1b58b2d070e1d6c3af90e10f32208443390f306822642879c2eb21e6294c1aa81750b3a2c8a879c06b0e0615e40f4859f0b3a2c5459184a909e2044c0b280f521ad1e5e3cb88c2a1c32b7c381857921c143c60ec8396a19f432c1b58b2d0af2433c59e8383167e1bf487488cb11a21e643ca885b10fe21ac87990f1162a168423a90f7161243e42d750f78e7a1bdc87b84af0aca26442af853b09b203ac07b818ca1f3076425284f10992044c09e80d9132201ac0b250f1a1e615e487c8b090b5e07648788991028e1324253859b164543c6092852f21e2059c25180d9099143e68798579095a43dc4c8852521e143de37b8343159a0bc4188810314a643d60ef85aea1e31c8c87850f38a12144428b851d162a2c244c88723095a43c609290ef88f2140a876c125066d43ae0ba81a2a1d31bf43aa481591922052873c0f521cb1be487350e190fe22e42d6872b090218b435986c31675433e871850921ca2c541b5857907062cfc383875511961e6442d85450a72264458490e1219d439e1788310a1cb14b487150e181be43841788acca1c71c5c86250e18de6036406f83111599437e8448026a1bb1c243aa50db81ea1bcc1798310a1b3197436150d590ba232444050d18dee12b4292857301ee1362865c36b165a15e41c0837f167e2b7c384875511961e6442d90cb167a435486850d7867e2b3286ac3411322166c59190d50a2e2c2437b833f159a0bcc07e8310a1ab0cfc56686f905e60c4406c80fd1612434e25384c8a1a32cb41a08991162a144419f8acd0df20bcc18880d901fa2c24867c4a50991432e1b58381167e15e41bf8adf0e121d54468879510d62cb43bb90c7162a432c2a2853913222c24866c4a52159432e331907aa1931bcc2968734a18f1c5429690c58eee430e3798734916322c436850c18fb6217e45f885e90df21bc46687d6a17f1cec38887628c8f1bcc32387130e6542f642d90bb919a21ba85cc86f119a22e285bc6f30cba1cc285ac1ed0b8942ce3688873117e22c2858c85b215f233443343678e7e0d941b382ff0515177e01080230bbd42b63878513022a13c2855c6e50dae41ca854c57107ae1182853c72b214b16b4851c8bd117e220a850c6f50be5427e3b58732840308040ff8368a13b0da484dc1ff051542661c0836489f313ec27c80d6a12f1be4187509582aa03140834c9b993632a684a862f0c6a32a284accb10c62329a64dcca1193e18cc64d50938fe6231440443698e7e0da2848c73b0ee21d2a847c83d211b22943e2508b85e60c3a844c20104061bc2843c7110e2a1682842c47d0d8512fe06584be8e731ddc39c50838e261cda2d8c57d0b6141de2379076a10305540628108a0ff15b4234507d8a7e1ce283dc6f30e7141e637987110e6916e639d873f18dd1416462885089ff141437084fe8b6f16e42db874aa0ef36cc2a58dbe87f70fec27f42258466089401350758dce1b64839c5750e952236464888ca0e315b43a5506f84960cda836c4350aa541ae30e905ca0d322e4833c8cd1195419606a818ea0c7418c666850d1a01418e28885171979418625884b3004d417e82f8679045e2f3282fc22b045e2b4a82ec2050499416e2bd84a90a99) (ReplayFast.packedGroup 6 0x8439a8e5f00de44ac05a80b901623a0c7af8dc708de10741c3833708da085427e812aa2570adc02c910495cf0a4c167421580b204cc0ad8e39042a0c740e68ae68867073408b4347868e44ac74191371cbe43cc18b800b05563c242198dc7016201541548ee5056a01c414991350f021fcc8829115039a3b2c1948e38a26f06b487c5135816244ce40482ce8eaf00b40a4805e88671cfc39d8387068e002c1558f0904a23b2c1548ee503f2016415a807105261d0436e86d5062e08f43f987f50ff608ac12f87810f0a1e3c7bb87330d8a1d5c4048801107e09fc02c834700160aac78482a91dca0ad414982cf01723d7c235846d09223d447a18c9b086618141f35131862e44be1679093047944b646287f2a25707641a3800b055644a63a083969ed7231c3e7434780160b6c108c73f05620acc0f5c1ff0521002e88c8ee5068e0e2478482b504220a5c6f882951d5201240388089011a06d470981ad1cbe07ac0cb800a83d73c243a187410e7a1b9436e814b02923dac6e38421083a105c7bb86c51ebe118420582510d7202e422d8f430c423b2c3028d3a8017084488c8ee5068e0e2478482971be20a547548049011206d470982b500e202fc0f5800b1c72015c0e69123224f045c3e191118f122a563d980a4801707ac10891191dca0d1c1c48f09052e37c414a8ea900920224046844b056a01c43a1800b08b63d442a58f7308de3d7c2308a9509c2444427d8f42a2230e7c02d83e5106e1e043cd885109161ae40338f770832371a54ac73d0e7607b42d0445b889611cc22e845b1e863cb47af839b030611d47b94289918a20da0c1c05b03a202943d787b30f021e24428883b091215ec1f2400b9e120a5c6f881b51c2602fc15a807100163d442398f4300b611d47b981d102fe02943e788c70f61002e78482971be206d470980bf08960ad4038873d001644447b9828910921e343e9818304ee07a450a428980e244a421c400b82fe1f3c3e987850f1a1ec442480a5001610e20f5c34707123c2410882891ea202e47af846f1ee607ac2a58e390e821cf478482cd017202c47af8dc7083e056c3628a1685130d1c1c48f0908d60a220f5c579012e02541a3821122323b94038873b0dce1b7408982152246045c3e087850f9e05f40bf82770a963d442398f430a0e13b454a8a091a3607ac2be8cfea2471cfc39d90fd862e0e1a1a3d1191dca43cc87e83291d960af40fc8059062e3a0c8878071068e029489187b6a22f078c883c0a522121f8a1a3ce83015202bc05b8346a1fb43cc18b8e83221e1d0437486dd1c72015c09e8337072e085408b87bf0f021f8c87e81e3015e09546e350fd832e43e487e8e5ea1f31cfc39e8190964b03140944ae7822e08f4481c7c5114a1fe2307c0b109cf045c02f827b8f7e23143cd42118e7a0844273911b1cbe4464772873f15ce2c9c13c827b1206445c038873b070e0c5c1948ecb047a1fd43fb87850f121f3c42287b3014a43e41c48e83015202bc05b90fd1be2371c7af817f007e11ac00a808d1ea2112c21c44e78422183c27387410e7e1cf439d86e90dba0e1c19b824b164a441c1cb82e104ae2ca43178f76a20f38e488c8ee50e7a1cfc1088ae7164e09e4481911700e21b9c36e83891e12441c7af846f1ee611b47a1850709da2c4288fc8cd1159084688c8ee50422183c273873b222719d45a442118422444c7b98071222e1cfc39d8387062e0ca4765805903f20af411e87f30fee1e043c488090f66447c78490f9059d447e88b83891d0611bc05280b71ebd444e0388211222e1cfc39d8387062e0ca4765805903f20af411e87f70f121ecc05290f907123a0c05b8f5f2236397c235854b1ea143e67849107015602c41a3cf5f1be2371c01f849101190a2605c8f5e842b02ec06090f88423447c7b98e39222e183c273873f0e761ba436e836b070e0c5c19b824b048e0a2477291271cbe030410a8211225211d47a842118f821e143c187bf0f021e9c060807100ae0844014801903ee3aa4026804904a2384c6f88dc7014e067403c421580ae1cf439d811f022e138409e81430b42444c741421180ae1efc3e087810f0a206c3c1912b046a0d1c10a8ea904220062895c6e90606425c1a28251027e371a10ac235068e08547545129873e11e47a14347868a0d1c56781430c622c8a893c0570e7e1cf437486d5032a006c05d80c71c260c4409c8235022e3aa43df83090f02206c1a2511f9c72015c88b860f0e7e1cf439d86e90daa161488f854b1cbe065488c801b004202ec0638ee51c260e1c18b811f06221efc11a87811d521fb40fb83090072085a892c7c703f2448e11e91218f1e1fea88fc5850af2183c27386e70dba3d4423985070cea2c6244ec8c9113944763fd80a50f1e1eda88dc73f0e7a443288cc73f0519445e8878e830712445c784510f8e7e1cf40e281c7221d445e39f873b070e0c5c051809b012e1d0439e82c9059e0e5c404880b0f021e143f987a9051a44447728f7308de11d47af8f51013e3b2c1948e39039a397c0c881ab035a384c6f88451006601f204fc0a3013e44560fc823ca22716d47b551118e7e1cf40ea81d1221f38e472f910d819a0652885c809221323143d75107817244161679103901244063c087af014943fe12e8396a1fb065c0cc819b1c2637c487dc0470111)) (q (ReplayFast.packedGroup 6 0x3bc477a8609162f0e7c1f3480b83f2446c72391670fea1e1458b880aa2cf0b1402c823f0c06107c78251659d5e456c76781f92236391c04982c500b2369c0598ef908de09ac7808b170f0a1fd411f8609080a3bc258bc845162d458e09f8116a2c300248afc73f0e761ba436e8337070d45761cf84ed07d5452e0048eaf00161e548ad8ecf03f2452c16280590e7e1cf439d86e90dca1b741c38317066e08f488d87f71c8e1e243d980a503a23c0423c84750c563bc477a86090cda319c0bc8d38a2b73abc16280590e7e1cec14682a9070e0a4418b81f304c6099411e87fb0f1e1064206883f1dda3bc41cd860907cd452e39f806f00e2391c7678735228f0084148513d80b21cfc11e911503e60a447674db7a26e39b23cac73f0e760e1c004800b0f2a3be4757821122323b3c0fc82c500b20c5c11e87f50f0a211437486dd1b6e0cda894cef508e63bc26dbd11b1c8e084488c8ecf1bc201b42378f01162f11ac2368ef51de219b41cf854b087d202e2378f008f2b3abc10891191d9e07e41628059062e08f43fb87890f66378403680ad014a1e5488d8e4703a23c0403687f50f0a211423a84791dea3bc433684510c1f0e7c21d400980161d0c3a0873f0e76183c108912900120e1c194824b072e202c6f08e272296075487c81ab1e0207a4700846f02723be423a8ef508ca19b422889e890171d041cb8097058201c458b8297059e202440587810f0a1ffc3d48db708de36bc87c81ab08d6065c03c8005006609fc3368e069b6f1d043648db70d621abc7178f5b039a094c72a8e9d21f2065c8a34db78e762d0c8ad8b44962f1d041cb873b1b9a07340ea8dcf1bda43e40d5846f03d2372c3648deb02721ac45198a410d1e28e2004c00b22520b04038860f0422446439f873b070e0c5c194824b162e00246e68db7052a375c12891531b1136de6e68057058201c437386dd1b6e37ac2378ded08d611b46f38de50a0e19b42768b18962f0b0403887410e7637847138057162e11bc3648ef9015a029489e87b11b4e1e14128825910023a34782829b03ee1ab413f8b4322b71a3c5a64b179c4e0b04038913d162e369a89ec0570056029c09f913a962f3c0471387410dce1b9436e86d504a2096474686c50bea3c1414d913d0bd23bb42008ef10a0e13b43008b16801301c414b80ab001145262398f3aa253183c108911900163b3c6ee9129015601b415d873f0e760e1c18b83291c4600248a9829f1b46094474451298c1e084488c8ddd1d9e002c3a187410e7e1cec1c383292252388c8a481d521f206ac76f81e91bfa11bc09c86c91db211d435884651dae11444f551598f86045a8abc0bb01821cd472151558182449a8a9c057016204fc05291518f5e1ecc3c087890f361f0c8a7c05f0006045a6dbc0b91b6d453616a80a4a28f02ac01a8079059e45163d49141918e202a5eec73f17ba2b8c13b8c2ea1f722dc3e14dc78f861f0645b87b28f1b423408b460f8c1e0d1c00587410e7e1cec1c38397065244dc3e082930f1936de05286b105ab1edc16a880f8f1e203a3c6c7410e7e1cf43c68097014645248a582cf10121e044508daf08de11e423a86c91b6e07347178e2d0d6219b463681791a7d36de72a8e531c9e1ac4336869304a6180472e4daf95ae39640ea8e1495af07340e88e328f1b0c5c3a0873d15ae391c7678e2701821e34239846d08f23bd43648ef91e0219b42a58d3f0d5a094c782478d80ae3bc412882531b4e3c1409f8601022e1efc3e287810f1a1e6c41e80651b1b001c1f34ad7959e002456b846d04a2206a56bc0b10e821cf41288253049636546d7881b0d8a370c23590770d5e180469d400985760b3c88288090012015c02d87811c4638ac3ff847304fe19b47164acf80de01c4721481b817202c46db47c183fa012437486e70dca1b540468df90622035c11a802704a60f1c2f9460f868e002c3a0873f0e761ba436a82af1b8e0e1c18b8329061e0e5c89b8df90c1e1f0456783090dd21b9c06b8e011be637d415d81cd10352b3e39d8ad715a2092c3478ace903701bc02b80c1220a02e4058881b0dce1b946c68e0b007e11ac236808d004e117c1d847c19c7e451c3e0460f855e1d041cb8df9229a451430786c9092a023487d8e1d1c7e03048a050fb852a390c71190fb1bf945368a39149052a452e72381cd1c4d452672181cd1c45451e70e81cd1c7d183e1578741072e37e437486d5061e45143078e3f0f8301bc3e051459c8e3a347138e0121f7030440d4df9836a43ea40dc057061204e41a28117227e206a307c2951c86388c02b80c11bf202240148047007e37f43078da29bf31cec0da81e91bfa0c2409c89ab135a1a2c4d847c1855e1ba43738e8d1c3a38fc7448057018245040468089089606d406b8df9004e04e41cc8441022e3a643e0866d0f0a450e422843aa283015c0148047007e37e46cd860f8272183a89fc8c50f7d44f639d8b39167e1a2c59d513b80be0294884d1090f3544e6276811e8fa722943e94dc78e7e1cec1238386868f1cfc887400b8e7e002c1a382151b8e44d6157910f840a0a426e3c2db001508561a38ea91d9607d402c800b05261cfc39d8215012e028c8878e8307123c248988386842b002c10a82db1e1108561a38ea91d9607d400582930e7e1cec37486e70dba0b2415b82af0522) (q (ReplayFast.packedGroup 6 0x222a8b9c7410e7a1cec2a58d430d1a34fc8b6c6610d891e1688d8acf012a002c27c82bb00121cf439d8eab1c8601643048ed508e611e48b68ed71dbe07442a580a50f5e1e0440482d70d1a1a246a142cd8092022204ad11b001613e415d8009012a11cc16689451d56390c76b807322da016423c8edf03a2441423c8edf0a96074403980590f0a02948b6c0b901623b642038da28f0b0a4c03980590f621ecc3c287890f9e21143fb823f0026005c0bf8439032e112c03b808f1bb9251639f828d052241dc10e8693881a0992166c09508f2446c00584f90576002416685870cda1fd472086931d851fd6038805903f2202c13f87f5118e2002349c00b001213e404a82cd0b0e19b4137807105761cf437286dd03a2152c4a28d39164e188c157825f220a11b440d458780e211e4239911b1ca63ae47a481d122e644aa166c07108f211cc88d82bb05260a5414b86930d621abc16685871ca63ae47a481d1228701644acd11d10151f063e087f68b0f1cf433689590b0e01648bb89448b0f19b44ac807122da161c3c487f710163aec2028ec6914707b41cb45878e7a1ecc45180a50d3207442c181cb0b0e38fc6938e3b009207b4044495980e237b47528ec31eae012402c808d1016112c22f87f51e4e1e141ce91428d2711e488d82bb22ea19b434988a30f121fdc4ac8ec312cb016440549598e821cf44b286c50c9625648bc8d3892cb1cf44b28d3f22f3202c8bbc54b1c8145d6038847908e6446c15d8e531d723d2402c880b03a21fdc3c487b3014a45ce05c917188da3d1a8b6c0711bb2373c6f6916d101545be3d788c50f4d459e025808ca0ef1cfc146916704213cae01f80888f2b1cfc39d8c6b0d16319a16ac73f0e7a34ec63481751569025600491650dba1b94315911b001613e415d87410e7e1cf404a821122322b3c16a8ddd1d563b540558e6d1b4601ac79586c91db21ac43ca4f2b8e861d0437386dd0daa107c209841d0d8a3b8c3988edd09ae1abc66e8a330a3635e2736c02b0be6018c11f879b002e1e0441b83e685ab446c04a821122322b3c00486dd0dca18ac00584f905aa39b47959076a2d71a2c5a14f2b80d63caa736c0b1015636242378e6c85ab0b5405c80ab1bd5025600486dd0dca18ac88d84f9001602548b38acf22d641dc40d82d4a0ef11ac15d873d22de02c46ca8db320ee19b469c516fa2ca1cfc39e878f1d6e393c798880b0cda1fdc6338d390f1205e454a478fa2de202c3fd85f30f1e36cc41f8b16a2df1cfc39e8e411d7219b41cf8c671a720f9c0bc8793908202943c987b88be71fcc3fd87810f1e1e6c41f85f2a2d700248b391650dba1b94315911b001613e415d8eab1b4602c48b5911b1c862b3c39f873b070e0c5c23782431dbe45b63fb81d1222145ae3a086c91d41459e39f828d0552098a750c81b05761cfc39e8acf1c863b5476c8da30d6234ec63481791b1b02943d787b30f021e243cd883b0be7363403140958012459436e86e50c56446c00584f905761d0439f873d00d6025479585f30d923a844af87959a761e546344f25814a0f9c3d98f21916e20ea3cad11b0e7e1cec1c3831705ae20243c087af0fe6029412187949ddb0aa41464ea1a2ca0aec39f86e70dba1ac43578ed91eb61084790829109fa008409545f380d613e4004800b0e821cfc20f8413083a1b142f986af1dc63bb414645f38dba1d0436a87310e861b9c26b86e50be61cfc5198d6119ba35e428d8edd1ece3c9414685e905523a82795d1650dba1b9431582bb0e861d0437386d505aa107c209841d0d8a135c3988f2b0d5e28cc8b38cdd1af2202428d87811d7e1fcc4054f2ba2ca3cfc7958ec70736202c1f391698ff621f441f42d580e2459436e86e50c560aec3a086c91e720b5440587f30fee1e043c488090f66459c3588e551eae074405251678e7e35cc634827705a50b5603882bb0e7e3aec7208ec30d6207446b98c69014a09dc16a516580b2016c75b4f3980e20aec39f873d22ca1ac46b98d3b18d209dc16988090f021ebc3f980a510161e560bc8e40812b002436e86e50c56002c27c82bb012a02e479c8794a2cb3aec79a880b0ff61e3c41f83e7073e456e23a8f469e7311bc790c73f0e763aec79a8387062e11d41218f470ff60e7c3c7883f07cd1e5605c809505761cfc7368f210f2a3ce476c8ebb229708fc7b1c1f305213ce6035803f0dd21b9c37286dd0daa107c209841d0be613f4097812b062e0084062824304ca0c4475582a904693c8639f8edf1eae0a3420f8eed85520992736c0b9012a0aec7368ec31eae202c20e841f0fe63d8c7b787810e521abc44a863a9cdb02e404a82bb0e821b9c36e86d50f2a202c75d8eb7083e107476387331d7e13f439484e31a25202e0fc823e8f2b02e404a87f30ff61e043c78895107e1e5479a841d083e3ce479f87290d5e18ea3cac3e707d20e6c27187950826107479247959e42105c7aa44f98012002c7578059058a1e548a5809322c2446c8ad8e471d9e07e48b2880b1df202dc736815b09f23c048b3823f0ff61e3c41f91691de20f9c1f4839b09c63bb420b8efca2d33abc8b3873d0dca1b74239840d1dea188c336854b1a71459e30186091e0a103477844f9a2360b1402c86e922ce20fc3c787fb227a08fc18b8609025204bc77880c509f1459e02c847908ea) (ReplayFast.packedGroup 6 0x2f44188830f232639240ee83451b290776149874104b6391c14b8dcf032737e41cb415784de0a4c3de8193233a36540ab81dd1b9e0a6c14b8e3f04b6391a0abc29302ae0e2472382971b9e1eec79541578e861b543748157037a0c44795919114cd055e36a86e90dba1cec3a0873f070e0e5c12a825b066e0c3c0ab89aa8f771b543748df9062207a44d541dd807e02342258f2b00e21b5439e86e90e761cfc3dd8e15070e0ca42488e411caa016488a87fb10fa1edc42b81dd1c760e246fc81ed012a0c445d9847d174e15f472c41dd816e02940ee84888f7704e46fa8df9027a38ea0c9c2931c9236a488d8e29103e378c7958193035a380c7378135223638a479581ad1cde071c0c98e0300ae045c3df87c5118a22943dd87f92342445401c8eb104a23a4240fc29b052e3a4412d8ee88f7b1cf439f881f1c92446c71491a31cde065489b80c71bc6380c05381370f79468e88d8e29015e04ec3ded19f00aa017c3cd879d118a231c3f987bd222a3ac48d08de305360a5c748824f1dd1468639e873f0326380c07281970321064e39e873f0325467e39e873f005600b46f18e030327031c0d88192903f09bc8ce834580aa467c1c48e3b015e05341a2881f103a21f445287a30ff2017c88a802f1c82093c71f519f8526391c14b82951b9e38fc02486d50dd21d041cb8df9011237d418881e9029226aa8cec7430daa1cf4374873f2326446c0c884f90622467403a81c3071207a47008e27027226aa8ced11b23261b5437486dd0e761cfc8cb82e1070e0c4419b824b179a1a8c5e2919b8d1a002a8cbc741232e378227cd11b0dd21b7439d87410e7e0b2404a8387066e092c1cb86a3226e433c12984f8a33304ec09b8df7226e372a8cbd137072d232e46688cb21d145963de88c70f39455e721866d1ca5206e24184351e8d1aee39d873f070e446416882c9012a1ba436e8317066e11ec88d8acf1d12459435d80ab0172455c23b847108fa206c75d8deb1caa3d5c7a38f35222a00fc046839f0a961fec225887d109610e28abc4711db13a2615a82b71d551aee8b2911b159e1b9436e82cf101a22dc3fb91571d12445472086bb0c9e189a35dc6bb231d3a268b28eab1daa090c11e860503ea3b8c12f8e88a2af0b3c40688b70fee1e7c8b28acf22ae445411e8da3232b00140315157a2ca390423e910503a23b0a35dc1d108fa3b0a168c2c9012a1cec39f8387062e092c19486a30d4a433c35d847b08fa094c12c881b05a20b6440688b70f0e1f0c89c82b5232944e602b8edf1daa455c0ea9138a32b015c23e847b08ee01c48c78daf03aa1cd479d8dbf1d4a3d2405d81f7005e36461cf801885a3206c71182b505a238ac4068e1d1b22016c45b802f0f3e018a8c9c0c70e6946468c891931b9606646e75193833e066c6fa51919bee38ec0ce8dd2a31f1cec35186a52299463673b81c71c591e263c48e15038a38628c4ce6b038a071c721911b1c451e363c69188a317045c06080bd1be9462602c91618f6a02923ffc8c50ffd13e68b084f91bb9461e76b84731da9461639f828d052644aa8c1c059222a090c3048ed4a30302948bfc7c1222945f645b87f6a2f3388c6fe8da322ef04dc08b5161853e0a5c74451418fca44ce45b879e84eb016413a51238cda3ae283bc057014a371c08f4f3f919a2082759c33721e525160fc878184fe1ffc3c091328f13071c0e68e3a8f0b20048a082d28b0f04e44e044f9852a375a04ac09522c109d6016805e812b13e4004800b0e861d0439f86e90dce1b7436a809504ea0a341489077128a0074010821d04ca425c1cb815b083e106421086610256135c27e810d08ea118414c87850c123a1475d8eb30b0e37ea3c2ce971e6a3c7c70285878d6211341848b7a85333ae43048f3084eb025488d800b09f20aec0048741159e1e1414c91730b0e3ae423991650f1209d4344868f1e7e367a6d9c8c70f51367e39f873d0e76351c638827702f2453213ac00909f21e2400584731d6e18047638db304e91e2605c878884eb002c004873d08e6459427c82bb0e8209d416988090f02367c69f8f3f88d61b2213ac73d08e645943a0873f08d61b2469f8c6d04ea45da6d9c6b10f1311ac75d45878016002488d8095053245cc3c28acf09f20aec02c86031e7e11cc23c85871e9a3d2414a81d11d32097c6d980b1014a1ecc3c487f72246445279fc00b0c1207e427c82bb1e623cfc8bc827f0ffe1e0440482d10d6245ee2358f34a2f3002c30486890d1e11ac27c87410e7e1cf439d86c91e6a351c63880b902f244aa79fc00b0c12180c79f84f905761d0439f873b052a3a5c12f846b0d923cd440d86b122f21a3c13b8c70a2f307e402c873d1a7e45de8bb878110120b5a8bac317222945ce7208e530c1211cc72742998f0a446c04a84f90012002c3a187410e7a1cec33682991c82180c3048e5d1c9e11e472c9173080a1b2469f8d810b0a15f468b8d5709ee16ea8b9c6b1080a395214cc00b0f0a19b488d8acf012a13e415d800922ea45cc761847922ca3adc300839f1d8e0a64355917905a620243c088431b3e10fa8bcc0b908de3aea6cfc7af0ffe09fc14081f702f23a14052825f0162367a8bac00b0f0a446c56784f9053245d28bbc7af0ffe02940bc8282a2eb07e433682bb04fe1ffc3c088090d560b4288fc6d1223e)))) (q (q (ReplayFast.packedGroup 6 0xf0c11251418e7e0a941475109a282078a867c0551cce376405781e30056433c3f350f38dca1b740ee4e5780aa029c72b50cf80c222943d04e5780f2018470ed1330f5537d606081169be712a42bd854e9b3715ec6a94d9580e209f2630c69d0dca1b743a0862108da1b0a619d11b232605925edc8cf104723244114aed80aa02bc0e381e3022e251687d87e48e6b1cf439f81910e861cd406381c300ea446c8cc8df3028a3862495c4e10b423962494c8590f5b20bc3d648d785560b3245ec3891c8d21c60ec839290bb38cc3a78e3890af141c0ae84fc9097442403047978f2e218a410d0a30b5d201e46787f5919221c23dec8bf11791eee3db80a48c1f392488d8e288b730e24108458786d60e4a177ce15232637ca168c86d110e235214ec8c910b9055e14e81571b510a8e02c873f222a08f47b18e4282af0a740ab82a31c8e0b4472082b700b2025439d873f070e0c5c23b84711ca6395403980b9128a0b3c721880d052222dc0f987f704790b461a382d085471cf437486dd0e821cfc88d90f323261cd40c88021066e0e5c148913703d20b4415889931c4e04e4700429d82ae1ba436e873b053a0a8c177911b21e60cdc16d82e104962d14351919b16810bbe0ab829d0e761cfc1c3815705460a7436a86dd0e820b6c1709119168a390c177825704961ccc72e8b410c662d1a177c73b1c820af43fa85fd0d1a1a8c10a42a38e760b6c5a4429d85b60a8c724829d0daa1ba437286dd0e762d241b68ae105c22d14199824f04ae092c72e85f5168218bc59c42a3a2360a7439e86e90dba1cec3a0873f066a0b6c1c98b4915c20db40ca81911c52031c0f48e030272264a14ec73f05b62bb20eec62308f6189a0abc6e90dba1cec39f81570b720774151829d223643cc19b82e1049631b463386a323350a7615182932232077439f8157125624a439d8e43053a390415e81f905060e1c4018317116e1fdc88a429d8daa1ba4372873f049e095c71f830f0bea0a745b642a383ba055c1518e490e7e0a4c36a86e9051a390c17787bd1c7e0c3c14d8b6d10ae373a177c2930e7e0a3472186e90dba2f6c619824f06650a8e39f86e90dba446c19a8bdb0e7a1b543a08393032a064406381e90622275c19e8b6c853b084c63041dd82ae07746d442718d4a1a8a0eec293223207747218e47052a0a5c71f8dcf0092025439f80890e820e5c0f4858713ad077614991190e7e1cf43a0911b232613e40c88e271c020e5c09c81e913ad055e14986e90dba1cec0ab8821119a201c40981dd22320a7488d90f309f20cdc1258271012a465c76786a30536433c1298e8c84e31cf439f8191032e43cc125873b0526446427c919322361d0c36a86e50712093c12b825505c2070c2fa86a300ea002c177919d04e2084c6af868d1acd09c61738e1d05460c2c7318d9b00ae071c0388271027202bc88b42ef8e760bba2c3c08d0e8637e46fa847708e205240a584611b2a105c72b42ef8cfe360214ec2932232390c14e82ee868b1c1c2bf875485df0a4c0ee91191c8609c42c3815710422334409873b0e7e38fc17783870652390402c91150ff621f43d1884b0c1e0e2412d8e3b1b2a0534057834500be0b9c016830a8c1f0a4c88c8acf1c86025472382971b9e0124046844b08ee11ec729860f1c9d0bbe37486dd0e761cfc1c383370496094c12790cf0d4602520eec2ef1c921cd417785871c92446c71480570526207c76882710f763ac488a87fb10fa1f1c0ee8157104e20c446b80bb018e380c09c81170236075438387548f77446c37486dd0e820cd41c886d50dd21b9412782571d220c3c2fa8b5d0426308a2c3c2ef062e161c88d90f30f7638a240fc73f23211eee18b90f305261d0439f831d07260e44758824f226e0a347488de305363b422c3c31705de1cec39f83871c910bbe149873f05de161c3dd82930e7e446c40f9191851e008439a481f8636388a2c3c2ef06d60a4c39e86e90dba1d0439f881f22360cd41c9819503220a3406381e91c46161c6fe415782ae0dac177835905d60b9c40f911b0daa1cf437486dd0e7e0cd45ae831117bb031c0ca481f85261cfc3ddc28d1c850bbe1b5827105de1eec40f837117b9462e018806297bb30cc14986d50dd21b743a08bdd1b52096c127825d1b2a0ccc72087331cba015488a8c3107261fec1a1872910fa270472b87c702ba05848c58e149b531d041c84bdd8e820e4436a86e90dba1d04127825d06661ccc72e8b5d18620b841178bdd0c6a308a619c2930daa1ba437286dd0e8238fc14a829b1c8e373c1878c330666092c12b87331cba17d442b8bbd178a18c45e7485785261d0442b4c338e822d7442bc393061237e46fa481f86d61cec619881f1c7e0a5472386d50dd21b9436e873b06660c3c12b8bd10bea084c6b5481f86d61ba436e87410ff30ccc12783908f770bbc1b687bb0f7b0dac3a08391049e0c6472047bb8daa1ba4372873b1c7e425c5e882131ad617d432c833f1b050bbe1b586e90e760bbc1b687bb212e2f4439e873b0e821cfc1c9819103d20cf451e47bb8e7a1cec36a86e90dba1d0439f83910726097439981950322360c06381e9062228f41a18bd085df0dac88d82930dd21b743a0833507220b8433f8bdc83bb1ba436e873b066a30ca0abc6d50dd21cec1aa835705de0bac173827102ae) (ReplayFast.packedGroup 6 0x48560bb854b1ea2074403792150162029c77a919b1bcd48ce315829918d548be1948389240e478473b4c5d8b52317290ac0550e7e0d1c1488eb903fe0b1490a522d8a963d1c05981771ea2074403780550e761cfc23f83e1245a3b5c16080a50f661ed445b88a50f861fdc415922f240a0e1c18b92311d720ca48e09206a463015488a522f8a96472e7a882c103a2472a916c1770a963d440e8806f00aa1cec39f834705223ae401081f303fe0b1474c80a5005e1ebc3d988c5116e1e6c3fb805f047a04cc18b8129070e481c1908f1282ef11dc0bb522ba266200a0bbc47102ed424e0588d8c9b230b5c8499114962f015458b417d80aa0f9a0bbc17d1e923d5c05980550e761cfc23d8f3b073e48b478c8387062e05dc76f8d9101462b5c0e283291cfa3b0c1c48f01244344543f985f31e4f23142fe88091d4b48ac3514d918e7e1cec1c3817d1e920e7c0598d9100de015475283e70bfa1a8c3528f27056a0b847804f27814a1ebc3d888c5118e21444008f269d4b0c5c059806f00aa20ec41e88b7114a1ecc3e280a5056a0af47808ec307120ca473e91e1240d05de39d873f070e0c5c7ab80b300de01541a382911d8607cc0ff8ea5005e018c3cd88c50efe00640bb9220a45b05f423d8f3b073e02cc6c8806f00aa1cec0e7921d1dbe0afc05287af0f621ecc46288c7116e2144400883b07ce17f435186a51e4f122c2258435089a11441408f271bda488e1499166a43b015439f834705223b0c0ff82c3239e3a928f9c0b1014e37828e1c0a50f5e2314622c851091505f62388d9102fa470c2a581d100de1d0c36e873b0e821cfc373847b08ee3cc478992231e8e0e1c283920723e602cc18b80c109da15f483b8c45056a170490cc3891de9470e2a581d1243905f6238847723860afc916854b03a236440378055240e3d1c06080b3014a1ebc3d888c5118e1e6c42887cf100205f47a380b32436486413e522d88e236448e182bf08ee01bc2a58f470166074402a80a50f6622dc41d87b1118e20043e787af118a21443cd847b1e62486c13e921902fa02ec00a800307ca018490fc4e1026604aa90dc055232948660cb874305264864044808f0096118290ccf470e861cec39f84651bce01dc61f857d0911470e0e892189b2305e40ba817b243e486c719806f0e761cfc6c88f19070e0c5c5768e7d23860e241a38f0124523b7a915c6a505ad486e23b921b0a96487c0bd817502f201bc39d873f240e3c4c1c3831715da39dc8af8389068e3bd476b9229856a454a90fc17b02f21cec39f921f1b223c641c383291d8611c4913c73b0e7e0e1c18b80551eae02cc910c06f244e488476f522780de1cfc146918505b63c026c8c06f0e7e0d4476f834708ee0a447618f4903e607fc1618ea5005e3644912c4711ead364602a80b3014a1ec4463847b0f06364479d521f88e205e42a5921b243e01bc23b922380aa1cec39f8f131e8e02cc1c3831706523ae4910c2bd2301487e238921d88ee44ae037873f1dae3d1c1a3828d01663ae4149912b05b63bd290dc35102f211c490cc54b00de11dc90bc0550e7e3b5c7a3834701660a4475c81ff0586485674c91cf814a00bc8e752139ee613b471c52118dce1b741f085070e7a1cec7688e231dbe3b94276874f19f1483e2358f56a3cb1cec39f91e4a41b11ac7af51dd9e323c542a591dca4173b7c76c854b08d63b5a3dcc7b9014948261a8843b8cda47a421d52079c66152c7165201a29e4802902cf0f1e3211cc2a58f12a407461c2a58edea4033b441608f1c90bb2b3c39e873b0e7e480462c818501822172900d1a106a2388c76f874f09da163a8ffce6b033237f28fec13700c147ee2258488a3f304dc08c51f7805e018a8c5c055231547d602a802900c547ce37385790dba0f84283873d0e761cfc62c8c4b0a9647c62768e2ca3df055c8ab8e5ea3db19b421f514f857e453a8c5c0a50f5e23143cd8055231547ae2d4850488770a04342843aa3d30afc1a88015002e061421b8282a3cf1d3c1bc51e589da1d3c6254d8d80aa36328f1c4ed20ed456609d80c1116e4562576c13b15d9478609d8df4a3bf1e7c45b880d05ad47762358f12a3b7015403351d9a35e0ae4768510b814a442c16b51d785ba0a328ead1d5058a0b1c75851d59d960b0c78e51d3829a46da8a4d1491e91474605291cf8f5e23143cd8062a39b1cf439d8ed11dae1d3c2a58d3ca38b19b48e251cb8e9e0d441bc51c98cda314a8e3d11d047d471613f8685087922be46488af0da1470e8af8f18a38304fc6fa51bf83f20d44149827ca37b214424451b780aa46da8ddd133101946e627085a30b4146de017805ea36b3b948a08ea8a367015403051b18e861b743a086e700e201cc7358ed7230e11cc23584ed0a0e170476c85a9127146be15f82b51dd146b62d484ed188946ae3368f48a35301540188060a29f0b1c77247c78b52123a273c0550f8e21f43fd823d0026001427347c780aa1e8c3e3914ea34f1f041214e819d021af4741437b8e9e0dea8d2c0a506f61ed4746c8a51055398e73591411cc5201643e880483d71cfc74681eb1d9d46868d08e5ea28307fc8a051a389ea04aa8d0c3511dc946764178840a3371cfc153828ca2cb1ec40524505814a123c28287ae81cb00b402a80af033201848b280e4a32f3b3c1a88ee8a323)) (q (ReplayFast.packedGroup 6 0x1a5639d873f18de02c478080b31eae3dcc761869518ba1a343018c6d0d823dba62ec6e50dba1cfc63386ab880a188a34acec31ee61b9436e873f1e7610c6315860918cd0de60bb81e51ee63d24037816f00aa1cec39f83791e320df476f82c108623b0c004838707120c5c1948e7d029a36bc8aa9206886305dc0f28f7306fa3b7c160809500de015439d873f07120e1c73e8317038a46021bec06f00aa1cec39f834722323b0c148838705260b140f98317047a1fec3f9887d118a1edc40480a5059e071478083891cf90de60bb81e51ee601bc02a81cf058e02943d888c70f9e20044228379068e482476f437982ee07947b9806f039e015416380a50f62231c4008ec306f23b7c336835103f20a0a1bcc1e502ee3dcc03781cf00aa0b1c05283791e021aac163910a86f31ec446387830f5e23143d381e500de015439f919b051a0a446f6829303e600ac16ad23900f210c40b9c173003107960bb8c6105aa0df41bc81e5015e02cc8ee8ab70011079616a817718c20df41bc8f1d058207440378055014a1ebc3d987b7118a22dc43e88511076229c0f280091dd248148ee845b88b61ac4624869483cb05dc03781d105aa31841be83791e3a0b0402a80a50f6622dc3e1883b0f5e231442887e30e761cfc23581e518ba3c541c38ab7062e0ca4635c14d1bea38ba62ec46b08e61d0c39d87410e7e480c6378c5d1893015439e8ab30d1231aa559c0550e7a2aca0f2c46b00de07441608055014a1ebc46287e302ea079478a8c49156d079602a80a50f5e23143f1847303ca015405287af118a21443d988b710761cf43548c6b891e122c2bd844b07ca0e64224437983a201bc1a8847306f202c4059920d08d61d3c77c8c6b016611ac2398f3501623be46bbc60104ae3d6a635c6e50dba1cec39f923686f30afc02a80a50f6a229441591e706f12ace0be83e9073215ec8fd844886f30afc2358055014a1ed4452882b0f6622dc41d87af118a21442398f431ebe116c1bc437d98c20df455980af016202cc8ee923d156f11ac1c48e7895670b540bb837d1e3a0b04630847303a201bc02a80a50f5e1ecc46288b710a21fdc55b8c6b1aee2acc03781d11e3a0b0402a80a50f6622dc3fb8d9f0c12202a6cfc74109021b2478e82c100de015439d8eaf0d62367c6c04d778fee20ec22d8ab388d62aca635c0951e1d2ade0bb806f03a20b541be8f1d0582015405287b3116e1fdc41d87af118a21443f186dd18c211cc372862b0e861cec3a0873f08d635dc9018ab718d631bc344921918bb3c3c1c48e750b82317290cc6090f8e3ac41c48e66956f01bc0e882c100aa02943d788c50fc605d455b8c4aa40711cc2be845b1e1e0e2473a9111829a079a6bbcab31e692ade3d788c50fc62adc0f2cf0f03ca0e242d48e7498973ac41c48e67189305340f14ab78f6e21f445382c10c1235da559c2c100aa1cec39f8ebb1e2a07e43048387062e09120f2cf0f0712079473a437d82ee1b7463084730dca18ac16a81d100de1cec39f8351057e0df43a78c6b08d62acc059923e95671d3c02a921886fb0df4059920c86fb3b2c15f8055014a1ebc3d987b5118a22dc4528851107620ac2398f4306fa483422dc0550e7a16142be83e509120e64225844885ab3184239817703a201bc36e873b0e7e1b9c22d8f1d05aa0d1c9018ed1070e002455d831706520e2471185071cd603042768aed20ee05d4624869118950b56888817708b63c74630873f15760a3416a82bb058a0b6c75742d58e7a1cfc14880250892112c235828d05261b7423986e50c56074403780550e8202943d788c50f4e214491c923308ba466c04386c9156e15f455982d5091a48fe75d86091e692ace345868d0f2a05d45594f1d80163c72888c45b18c211cc0bb81d100de01547728eab1da20b1455d91110fee0b1439d873f070e0c5c8c1523d88d63be255bc7430e761d0439f84690d92021c55b817518de31ac3448c70956f1cec55b445b98c205dc55d845b068e480c235922ca4770d1c8a78378a45b0d1c76c806f03a201548a780a50f6e21f445387af118a2144772874f0e761d046bb86011dc6095c3648ecf0d623604905c677091535de9168698957702c405380b3241611ac77c919b1bd5116e0bb836b23aa1b7439e8c6108e61b9431581d100de015439d87410e7e02943d788c50f4e116c3a78d77051a0a441498025089211ac2258abb02ea31bc635868918e21b248cd9233247300ac03e4abb88960a4c02a80a50f5e23143d386dd0dca18ac39d874100fe48cc8cd80870d922ade55f8abb0d122ada919cdd91bca48be3048d8c9aef1d3c0bb806f03a20dac8ea8055014a1edc43e88a70dba318423986e50c561cec9018eab0c1235dc916c6730d2d116e037873d0e7e3b941468291052600940ff84491d52112c22d802f00fa37c290cc0a50f6a2294415837886fb0c641be5215815e02c490c8e7698c305dc2a58f51242a3b5c160922d03a201bc02a86e50dba1cec39f846d245e029405780b11cee3bd41c48f1306a21d3c637923318c231c4344923798d648d612b862098c311b4798873b0e7e1b046308f4d0c0231aa917c1770a963d4490a8ed70582074402a873b0e7e1ecc45b87c30fee472c7898387062e48c475c922f0011472e3da88a51056472a919cf510dca1b7439d873f2465) (q (ReplayFast.packedGroup 6 0xa6479c478f8f6622dc41d87af118a214402a873d0e760e7c58b83e50c12138475785a10d6247720bdc28102ee11f478e86c1058211d4037816f00aa1cec39f878f02f63c4c1c3838906520c5c3c48e2d027e45520bdc17b0f1e0a040bb847d1e3a1b0423c846f0e761d0439f866d18de1eac633868d18da095c36147ab8dca1b74327862082f71e3c0bb847505021cec39f817502f61eac789838707120c5c1948e7715da38b23d5c06f050205dc23e8f1d0d820b0402a8179014a1ecc45b883b0f5e2314428873d0e760e7c1f284e10b42168c354848e8f1f0a040bb847d1e3a1b04160847508f201bc0b7805500ba1b9436e862b0f5630fc14c878e987f05dc23e86dd08f21b9431582811e3a1cec39f866d18de319c34686090c0231b43308ec68f570a040bb847d1e3a1b04160847500de015439d873f02f205d405287af0f66231445b87e310761fdc62581f90c122c5c12290fd1e251b060bb847d05021eac360834700123b42360c17708fa11bc3a087ab0d920a0478e847902de1b9436e862b18760b540bc87950c121b0475747958e7e1e5463442d585aa30f615d82c51d5d30ee02a805d1d9e3aac3048ea08f5705dc23a828100aa1cec39f87ab068e3b5c768839f070e0e2418b83291cd64624711813f01822bb408b8197033647fc3df87c51bba011c46288a50116214441e844b23691eae140817708fa3c7423a847908de01bc02a86e50dba18ac8f38c3d18761eac8cd8ed11d560e241628eed23121e4a3d5c2811bc61eac1c481c51ba530ee3a1807508a2119461d4c3d8e7e3b5c14c828d0f2a0b7c6344c3b8e761cfc61e8c3f0d1e30ea8f3c28102ee11f478e806f00aa05e40ba91e708621eac8cd8ed11d560e241628e6b029a445a3d5c28102ee11f478e84751bba1eac6ec51e7850205dc23e8f1d08ea3b5c75c87ab858a05ca218c02b073e114403d87ab0f5222dc463883b10a646d2140c177050202cc2188f4d88de11e479a443182ee11d42184e9788de3be26bbc46f12b337ac8cd8ed888773b948cd8df088630a0405980a7016205dc02a846f08fa46e47a38ef91bd60e7c8cd8ed906a219b4218843b118e20e46bb83e688771f3c4008845087510c61f086e50dba1cfc2188eba850305dc23a828084fb19e413e42819d2e0afc0e7817700de015405287b1118e1f3c40088450502256421d84791e6125661408177050711e423e8f4285033a5c15f806f039e015405287b1118e1f3c4008845050210ec4ac87af118a21443cd835102ee11bc7a3921b05063d3477a86b124153d3603781cf00aa02943d988b710761ebc462879b1ea205f430082571e993d4602a800700c5256614083e11d2e0afc03781cf00aa02943d888c7108a20043e7843b1d720a644ac443b86a20afc0e7806f08750a060bb82811ea147762d1848e85033a5c15f806f039e015405287b3116e20ec3d888c710021f3c3d788c510a21e6c1a8817723d246e48da844b086a11448fa8281052611f40468df09ea311f47a851b988de11f47af51b580aa1cf439d83e52372122274bc17708ea3a5a754ce1d00f93a5e75482c7039e05dc0378055014a1ebc3d988c5116e214441d8e97068e3b5c8a58e99868e015439e873b073e11bc74c8ed91d9e1ac424791b907c93a661a38b170c02095c7714e979d520b1c0e78177230205cc74b8177039e01bc16380551d320292573cae7051d3a6639f828d052611e43d788c510120b1c1678ef09d2f0b1c0e782d580de015405282d50f5e23143cd80550e7e0a440ff91f71d090b5602a873f0c120a440f991c682e701bc02a80a502ee1cfc8a0919b051a0a4414981f302e611e479887b1118e1e0c3d788c50f4e01bc02a8e971bca00bc16a417380de015405287b1118e1e0c3d788c50f4e3a640178abb1d7237641cf81729577015455d4e998f62231c3c187af118a1e9c03780551d32375c1cf802b02e705cc03c5181858e01bc0e78055014a1ecc45b883b1dae3aac776914b88f23b52776c609162d3aa60bb847d1dca0d1c1b591d5039e01bc02a80a50f5e23143cd8d9f80aa1cfc031802b005e37c47768ea898e31ecc45b87f70f5e23143cd8ee5068e3b2c1b591d500aa1cfc8da81f5236e0a4411e813300420c5c19081291c7120ae15c82c31d5d0df602a873f1d6e452c76a437988e2485a0f2c32120ed05de0bb81e506f211cc79d837d10561a5478c8c5d038a39f41c4809498bb3dcc160806f00aa1cec39f80a50f6622dc3e18c5d1d8600241c38389062e0ca4630ce7d23c238ca62ec2c100de01540fc8abb8c12471a34ac82b00de073c1a88694905702cc90746959ee60b042398f3b0d2a3c046c6920f0d831cec3a0873f09021ac43648c710d1e31b234ac4731ee63cec1608055014a1ebc462879b0f6622dc41d87f70d2a1ed4452882b0f62231c400885108d63d5c360817d0c02095c7b746c185821cf41cc801708920a0c225923b0d16122a34acf7305823cec02a8ec303f2182412283e707d20c5c190800709c238cc0308133025d0df60bb81e51ee60de42398f3b00de3b7c1a38ec3058a1824360837d1e32073c34a46c195760de234ac4731b1a3cea1bcc17703ca3dcc37286dd0e7e3d241bc80af0162029c0598e7d1e0237b47ab83891e32466c76f866d06a21a542368f3b04ae18847b7860118cd) (ReplayFast.packedGroup 6 0xe7c3048f2480f30a0403c81730e7a1b9436e873b0e7e11bc23c847d08ea46e47a68ebb1e8e18ac3048d391a7a19b4345918123ae34ea03cc1cf050205cc03780550e7a1cec39f918323aa02943d788c50f4e1e6c3f68ec71d4211b47ab8f5f0e9e31641a88ed912b24504148828d00563a7400e802103e60a4c8db821700f204cc18180db032e041c7054ec7839e01bc02a80a50f6a229443d81730e7a1b9436e873b07c218ac7b18ec31d763b2c3a7858f1a7a138c3008ebf08363b1a7b1c1cf00de015405287b3116e1fdc0b9873d0e761cfc8df860918a234f41a8836d0e9e3b7c7b18244a37f073c0378055014a05cc39e873f1ee63d7c638846b239646d61a8866b18a5460e0e7828100de015423b847108f63d1c75d8f35073e0b0c05287b3116e20ec1f3885d8e7617f430286a30d7a3d6a140c85d1d620a040b9806f08f211f423a8f0f1e3a3c4c304839f162e3bb441c8e21918e211242ec1cf050205cc037805508f211f423a91d5014a1ebc3d887b3118a231c45b8851108a20ec7108eb71d723b2c1cf885d2369388603781cf00aa02943d888c7108a20043d788c50f361b7423e86e508f218ac23a817323063cc47108f510871460e03781cf00aa02943d988b710761ec446387cf0f5e23143cd81730e7a1cfc8c18351030a314405d80150006030430483e500c2487c71c518380de073c02a80a5245e31c28aac35121fb061400180629bcb015405287af118a1e6c0318005238d0a06140817300de01546f28f191e1e0744239847b1e26475478e80a50f5e1ec446288c70f4e20044228eed000e005c87e91c51da143f639f919b051a378c149845100f93bb68f684391da211448cd8de29bcb0a040b9806f00aa073c6f291d5014a3bb47504f1f8f62231c40087cf039e01bc8708c7123d243f2776c73d08e61ec44638845090205cc39d87411dda43f478f874f1a860fd469e86891a8e19843614f1f839e05cc0378f1ea1fb1ec446388450f9e073c0b9806f21c231c421c83510896113422881811e5a37c40cb8f398096022a78fd21d1e9247b476f458f8e9e163a776c7af118a1e6c7a84ea182e61cf437286dd0e761cfc79d8f430c561d3c62c8d431a7a0d443448ed523ae351a6f2c1cf00de1cfc23b847b1e623adc16180a50f5e1ec446288c70f4e1f3c40088451c4210e400391e91daa466c1468de5052601f2710c2c300de112c22684511e3e37948cd804b1daa46fc046485da3da1144420ceab233637623d6c74f1a790a061f0817300de015439e86e50dba1cec1408f191d6207443d68f1d23aa18ac30480a51a7a34e43d787b30d16231445b88511076123c2bf83e88f5b05cc03780550e7611dc789839f0f5a2c5c2fe86050d461af478d47ad907220ec46388b7108a1ecc21c80a508a20af41bccde323363b42140c3e1090201bc02a81cf0502475423f80a50f5e1ec43d988c5118e22dc3cd87cf10760de4270884110ba1eb4099815500c2001c016817d1c2618246fd485d82e631b2420c06f039e015405287b5114a21ec3d888c70f9e05cc0b7873f10ba484c90e829109da07cc55d8e2086f31ecc45b883b0f62231c3e787af118a21443cd81cf02e601bc02a873d07ca0fa41cc8007002a1124030818502fe112c0998351032e122463885a303be18240f88e668503073c03780550e7e0a041bc84e11082029415f82c31d863aac27684e30522388475f80211c6f0574095484186f21384140847707c2120402e873b0f621ecc46388b70f9e20ec0bb817d0bfa1a8c35e8c6f0f5a057421547ad8dd21b74199812e86f311dc0e7806f00aa1cfc64680a5057e0b0c1bc8eab073e466c14683e51bb20a4c42084510f5a48e2646c0550f621ecc46388b70f9e20ec0bb83e4850311dc0e7848102e601bc02a87430e7a1d042e08281014a0afc16183791d863aac733919b0b5211946ec845119190a0623b817300aa1ba436e873b0f621ecc46388b70f9e20ec0bb83e502fa13842fe86a30d7a0a04637cc6f0c0a3b0c2768e2098df3dbc2768e3698db1ba436e828185020ccc0984281839e01bc39f802101760314148818502fe0d448ff4177839e05cc0378015073e06141a8837882e705dc1408173015e02c405987ab1d2e0e24633c46f1cf1312e0528dc702311f0605287af0f66231445b879b1076018400383e48f5711bc78a46c182de1cec39f81c50f1239bc0bdc329070d05e623783891e2905ce140817708f211f40bc8f0f012a1cec39f828102ee11e40bc8f0f070e0c5c23e8f1d00de01541c48e75038a05340b9834706523b543608e2a82e705dc23c817905023c3c1c48e75038a1cfc39d8387062e11f478e847500de015475b82c502e602943e0918282f30a040bb847d08de05e478a80950e761cfc140817708de05e478a8387062e11f478e806f00aa0e2473c81c5029a05ec1a383291db238bc360c2c122a905ee0bc817708de0a0478a83891cf2071423e8f1d08ea01bc02a8ebb058a18240b991c703f23b620bcc28102ee11f478e847508de01bc02a87410e7e1b04160817b0d921eac0048f131dd219b43588c6d02f202943d788c510a230fe227848a8f5705dc23e846f0e8205ec36482811e3a1b04160847508f201bc0b780550dca1b7439d873f0c561eac336878f014a05e43ca8c6f0d1a31b23d5c0551dea))))) (q (q (q (ReplayFast.packedGroup 6 0xca418b836b07121b041a380551cd61efc7114c5d98ba3b7a140c3e102e601bc02a86dd0dce15e41408507058202943d787b3118a22dc3f1883b19da13b43e3c7c71c3133b639e873b1bf510f60b880790e761cfc1c38329062e0dac1c486c100aa11f421e8e7d1c661efe09d8df50f7e23143cd8066887b1b9c0b880790e761cfc1c383290dba0f8423e850709020e243a087430b820dac360834702e601bc02a873d050210f40528c4d04f2350c693857f19e5313639e873b0e7e3164626857f188510f623b817100f21cec39f838706520dac1c486c100aa1ecc45b87c3087a39dc716813b018213b408c443d8f6622dc41d87b1118e21143d788c50f3605c403c873b0e7e0e1c194817300de01541cf8b1707ca10e42fe84ed0896114435191f51bb23732140c6e70dba0f8428384810e821d0c2e0873d1cd6388c2d484ed19d905c60b88281039e210c23c8f0e850305c403c8347050248040b9806f00aa02943d888c7108a3a647688f0f1e3a11cc789866d089e10f274cc079068e0a04900806f00aa02940b8848102e61cf439d87410e7e3c7c54e8d2d06a2314c62c866d0d161a3c62a8c510d86185479d84751e6134b68a58ede953b0d1c39e873b0e7e1d3c62c8d4306a2199c8c34171850201e41a3817300de015439e873f1a5a073c36088431da23c7423a8f13073e19b47768c53108e05c445b8431153a1e7c6f181b50eae380a696c079068e0a04900817300de01540528d2d0f62231c4228e991e323c7423a8f13073e3bb274cc079068e0a04900806f00aa02943d888c70f9e1ebc462879b1a5a05cc8aa8e29868e3b7c23a87b3116e20ec3d788c510a20d1c6388e991dad34b6140807900de34b478e8d8d0c02095c78d4dfb99e60fa43478cf89a5b01bc02a80a50f62231c3e787af118a1e6c24083e10af211fc0b9873d0e761cfc696835118b2462c0c081850e9e3cb40cb80bb000602fc1d180611c261124099804f07960422696c481245a01e2140c079068e05cc39e873f08fa11dc23d88430502319e7878ed5236a3cc2421c1cf03a23c62140c47d00f20d1c03780551bf60294633806f00aa37ec052847708fa01e41a381730e760a046968f63057e3c4c1cf90810d461a9486788c5106e1f3442183e5087e138427684e304f238a478b818502ba02ec09550cf80aa1e6c428806700c6123c09981490056168c7018de3036a07c2840c39f02e601bc02a85fd162e20dc41c88c5118e1e6c3e7884500c610fc001827903093d8e03c834700de01546fd80a508ee120439d8ed1242e3d8c17086a2850312043a1874103b216a42e082809ec70d1c02a85fd162e20dc462879b00ce018c0a6813f02a20524014802b006234b47118edd1bfa377476981b509aa42026fdc47708fa01e41a3817300de015439d87af0f6205dc46288c70bfa1e6c42887cf0d4647d4352848b091e37ec78c91551dbd37ee225873b08ee05dc2fe86a31bf63afc78984511bb2378a75fc1730e7a1cec39f8c8d06a215fc62c4dfb88961cec23b81770bfa1a8c240806f1da2485c2288ddd1bb30b740464d2d9cde0afc7354c679e320afc76f42818e7a1cec39f8c4d1a5a349c13c836f1da105de3d988b710761ec446387cf162e05f40bb8f1280f301e41c48dd9050207146338dfa8503376403c8281001601bc75f8f631d7611b475b4f638e761cfc1c38317219d3c9602a8f629d7f376403c828100161cfc7928ebb08d63ae41cf911105823afc7554f25850201e4792800a9bb301e41c48dd9220e07146fd84791ce9441e6ec848100f20a04005873b071205cc03780550e861cf43a0912b1d6e399c23c814d0b823b0c2d48d2d1a4e079c3489106a2571cfc39d8387062e01bc867c055058a02943d787b3118a22dc3cd87f71cc63d8e0a6805f000a08f2731c73b0e7e0e1c18b838900aa08f488a81f51cc5376603c828100161cec39f8387062e0e2402a8dd90146071473386090be6090a6ecc6dd05021b941f0862b00f2002c1c481731e4a399c0a68f6308ea3ae41cf911105823aac8cd8dd90336433a888c0790712399c0a68281001605cc0378055014a445c3d8819b118e3764422919b23da3aaa7b1ce6709021d0c39e873b0e82170476185a91a5a349c3478d249e4b1cec03c873f070e0c5c0378055058a182474042818e7601e439f8387062e0e24037805508fa11c423d8dfb05023aec79a885d1d020af476c8ebf85b60a32740d1a701490a0603c838908fa37ec23887410e86170423d873f02e61cf41408f3b1cea16a46268d2705b60a3459082771da937ee0e881c51cf90a06238807907121d043a1847d0b821b74374873f0e760e1c19b817300aa1cf41408ec31cce16a40a68a1103ce04943f28ced116e138c3cf8ebf00c205640168dfa850311c423e80790502489a6ebc2bd22290a06238807908ee01bc14082bd1d0244ac1cf8dd7162d3a0639d873f0bfa181435186bd05be0a347714dd7871205cc037883710722314463879b0fc6211421c84510fda45048cd8dd723a6374a3f6ce6b0f8f16a488842818e761cfc1c3831700aa02943d787b3118a22dc428883b0fee0a040be801704890a0634383890e7617f430286a31d021a943e34079850201e43f68ec78f563c623f6c1d1050201e478a8eb100de0154235846d08e23c4c78791d51e3a) (ReplayFast.packedGroup 6 0x73c4218f1d1da211d435882159e2619b469f417782e6004c03c834702e2002424087410d9205e4900806f00aa1cf405287af0f621ecc46288c7116e1e6c3e7883b02ee07ac1a88f1d0d6219a469f41eb82e601bc02a90fc82f31cf439d873f232e3c246298c590d1631520bbc4810e821b2439e873b1da23b3c77286b11a8e34fc3a7868f1dbe2c5c23a8ed682e301e439d873f08fa05c4421817b15ad05c623b847d00f20d1c1f0801302e6015439e86dd0e761cfc3738177070e0c5c194850702f205c415a818119e609e46214171802601bc02a80a50f6622dc41d87c319da06040b891531c6505c60b891f083033c042768e2682f30f8476f8ed71c460e7c89c84ed0f9246741f2417788ee11f4240801302e601bc02a873b0e8205e48d780a50f5e1ec40bb88c5118e17f43cd88510f9e1a8c8fa86a50d96123c245844b03d63d2478c845106a237b40c08197011507ae2d28ebf1e2e3c4c22684151e1505e623b847d00f20d1c240801302e601bc02a873b0e823b4476f8ecf1dae0ae41cf80a50f6205dc64688c70bfa138c42286a31dba10e4365844d082a3b4a03cc3e10902004c0b986e50dba1d0403c86c90c5608540f581cf1e3a0a6435881791dd10a6639e873b1a8e34fc3478d3a82f3015475781790c1217ca0f5c01300f202540098079042a07ac137806f00aa02941f086dd0dca18ac24087410d921b0416a8ec31d623b2c23a83510f1e0a643ca46c184de004c10a817305aa3ac43e38eca85ab01bc02a80a50f62231c3e787af118a1e6c0b9816f1bca018c30480031e3a46840c242719dd21f1c7844215a3aa30f410a41eb802605bc240807903d601bc02a80a50f5e23143cd82d51b3d07ae1f086dd0dca18ac3a086c918763b9203cc01300aa1cec39f847d00f2028c0e888431d863c041c3831702b2488476f41598e7e0a4414681f3052644ba03cc47d002601bc02a873b0e7e01e41c3831702b23b0c78082b7014a45fc36041598026056413781eb1d120af475741eb82b21cec39f8079070e0c5c23b801300de015405287b3116e1fdc0bc817124623ae20b8c06f00aa02943d988b710761ec446388450f5e231442881730e760e7c58b843f07ca17f427086a3231e1a9413b848f0b4631320acc73f0e7601e423b801300de01540b88291051a00840f981ff05261b040ac82b71d723a1401780630f361e7c46288b7106e203458b82d90bfa09c20acc01300de015477a81eb073e00bc031879b118a20dc3bf83e50032138427684e3017e389c77e8e0102b204aa360c73f02e20a341498055014a1ecc45b87f7220a05e639d873f070e0c5c89e8eae82e3015439d8ecf1d560adc0528de51e4e1eba03cc47d00de1cec03c8ec31e320b0c6f285fd0c0a1a8c3308f6e80f311dc009806f00aa1cfc0b88079052207fc0bc8eb11dd23a4415b91ce82f31204009817300de01544159217014a0e7c3d888c7108a10fc33b843882e311dc009806f00aa1cec8d780a50f5e05dc46285fd10a21a8c352848f09163afc2258f131dd21144226914d1bc6488c785407988ee004c0b9806f00aa1cec7678ed11d560ae40528de50f5e1ec464685fd118a231c27084ed0d461e6c40487cf1c461a9403182d318da00ac01682931bba37e46fe401380f205c400981cf0d820e240bc8842802705c403c83470e761cfc0098c5d07120e1c18b832900de015434887bf058202943d988b70f86318423687ec98c301546358e7898bb004c0b88079068e05cc4a2cf4d087a1a443df88010f8e1a52400cf1508da3c3a3e3c73d0e761cfc1a8874f18b11efe21e8f5f08da3d0a348ced908da3b5221ec47108f63cd2009c01300f21cec39f838706520c5c1c48171068e05cc0378055087a002c3e3869118ba11bc23a8ed91e8e0b043df469187c21b7437385790a0e1a423e3c01300f21cec39f8387065205c41a3817300de01547178e2308d60b0471687bf814a373471087b08d2301bc39e873b018213b46798cf90d2241da21ec3e100de1d0c39e86dd0e821b9c23e847104fa17042838ed91c5e313406084ed19e609e483b401382e201e41a3806f00aa004c13e9201014a3b1c3d888c7108a05c413e8079068e05cc0378e29087a11bc23a91b91b9a3d1a13ec47d2449004e0b88079068e05cc03780550f7e480405287b1118e21140098ed11e2a3c742358dcd1e25004e0378055014a1ec446388010f9e05cc39e873f0f8e0d446298185002609f23e3c17100f20d1c0b9873d0e7631c476c874f08d6350c3338ed68f7f1cf439f847708e23d1c78a91b51db11a5639e873f1e763b7c7b9847306a247247a4443d82e601bc7b98edf0d2a37347a44281877e109a0b8c079068e01bc02a873b0e7e05c41b58389070e1b0418b8329050210f400587bf1a5a0b0405287b3116e1f0c3e384790fdb38ac8f08e748f8f015463047bf80de01543df82c1014a1ebc3d988c5116e1f8c3e191c10f8d1efe02a87ed1cd6388c8ac87e4887b015423e847b1e7638ac73a813f0b5237d44a281e6850305c403c873b0e7e0e1c194831706d60e24360834702e601bc02a873d087a002c1408c5d08ea1efc16080a50f5e1ec43d988c5118e22dc3f1884510761f0c67684e10b42168c6e68e771c5a04ec0f34dcd873e47b2676c3e5002a0e7c08f8e2c8f7f01e439d873f070e)) (q (ReplayFast.packedGroup 6 0x20ec63783e4886f004c23e817308e20a6439d8e41058605642fe86050d461af472e417988e20a640bc80130c1e392439e873f032a031c7018137233e055c02a847708fa11ec7898f19086e3c3a0bcc47102f20a6600980af014e02cc73c8deb226e39520bcc01308fa05cc23d847705320afc038847100aa1cf439f80a50f5e1ecc46288b70f361f0c34a81791caa09f488d81951c5e02ec06386ab89da47e470546958026015439e873f1c9e446c0ca8e2b018e381421ec02d23f905e600980550e7a1cfc0bc8e531e92446c0ca8e2d0176031c27691f91c0d10ee009847d02e611dc39e873f02f2394c7a48eb906f3446c0ca8e2d01760c848f1429988e20de414c83470026390c88d8e230e7a1cfc0ca80c71bfa04dc016815700aa11dc23e847b04e23b7c16a8437886e0186276806107ca0c3e144879a842b004c39e873f1c920854768429986f2004c23b847d08f60a6416a827102e60b0c1874379814e02cc4ac430f80e6004c02a80a50f6622dc41d81791caa09f442e911b22ba38ba16ac0130e7a1cfc72782151da90a66009873d0e7e390410a8eaa84e3004c39e873f1ca63b5c10ad147032905e60098157086a05c20b9c1d303ae38cc88d8e5882e301cc02a873b02b202942fe87af0d4623143528c4482b301540398793162d004e00980b1016605640b88ef908e202520b8c159002602cc05380af012e02640b9806f00aa1cec39f8389156e0e1c73c8e771ba60c5c8cd8e6b08da11c473a800b1b9a211c45b87c30fee398c7338329238238620acc013016602c40b9817902e2056474b82711e0105660b88173002602c405380b302f20c3c39e86e50dba056423582151e3a3c4c23688010cda095c78d86210c0234e210ac173002602c405380b302f20c3c23581710e7a1cfc1a88c5308de08543e391aa842b05cc00980b1014e02cc0bc830f02b21cfc39e846d0daa1b9436e8741049e095c2fa8f770c421ccc6278c510c62315a0acc17102e6004c05880a7016605e418781591e3a11ac789866d08da3ac478e873d0dca1b743158f0f0c1234e20acc01302e605c41a880b302f202c4053830f0e761cfc39e8c5918a61ba437286dd08da18ac628868f02b23b2a0b8c173002602c405380b302f20c3c39e873b05323a5c7748f091d9e3c041a3874f1d5e05c477882151a7a180c16a4215802602c414c817901663a5c0b980a7061e3b3c1a38171042a3bc214cc173002602c405380b302f20c3c37286dd087635dc1bc8299068e3b7c235846d128a095c77186210c02473214cc013014e21040598d7702f210ec0b980130162029c0598179061e1b9436e846d0c563a84304873d0e7634e469e868b09320a62187c73d0e7e3be478a8f5f12b20d443e38c531eae19b48ad42d5880a3c120bcc471002602cc05380b1015e05cc36a873d0dd21b743a0873f1df23c5473c895906a205e412782571d3a0c3c3998f5b16ce315c18483430e52382c4e781611ea905e678a873d0dd21b7439f8ebb02b30ccc18c8bd6802b01546c84013802605e400a809480f301540ac401582f2005403c873b0e7e0e1c16a82b50d2a11c418b806f1d760ca4717843d04fa03040e691e28d2b005416a82b50e7605e439f8387062e01e40378055222a1fec43e87b7014a074413e42d582f2005403c84710e761cfc1c3831700aa3b641a3911905223aec14981f3056e44ba147d1231d95085637286dd0d5507ae1478293229905e60098da8802b004c00a81790129005603c80131df200542368ef0802b004c77481cf02f201e40b981eb068e00520f5cef908de05c20bcc079002611c477c4015802a3b3a03cc01305aa025403c41778d620b5a03cc1790902004c3a082d50d9201e40b98177068e480410a81cf03d5085639e8f1d1e1e3b443588473042907ae0378055014a1ec446387cf0f5e23143cd83470902004c3a082d50d9201e40b9816f0d8211e434a8a9d03d51b0639e873f1e863b54358835118a905de0bc848100261d0416a86c900f205cc0bb847910861cf40b9807905aa120400987410d9205e40bb847323aa01bc02a873f0d823c7478986b11a7e45343368293051a3b42360c17300f20b5424080130e821b240bb84790e7e1b04146829300de1e3e02a91048d8301bc02a80a50f62231c3e787af118a1e6c24080130e820b54364807902e605bc34a837d03d746840f5437d8e7a1cec358874f1a8d05de37286dd1e8618ac0bb41798902004c3a082d50d9201e40b98ee91de23c240bc8013068e3abc16381cf02e601bc02a873d0e761cfc23c82911e0207cc3a791c71a861a246a342d580f2004c037816f0e761cfc1be8387062e0b543608347065211f423d8daf1c5648a476a46c180260b5439d873f070e0c5c037805508fa11ec75b8f3b056e07448c280a522fe3b521bec07902e61cf439f837d068e11dc23d8c6686fb01e4360806f00aa1cec23e847b10863adc78782c3014a1ebc3d988c5116e20243fb837d0bfa3a921beceb700aa202c1be46c180260b5623d8ef082ef1ac414c417187c21b74372862b0e7a1cec7748eaf1e123c043a786091a7900560378055002646bc05287b3116e20ec3d888c70f9e1ebc462879b04de05cc8cb81850176005400180c107ca018490f8e2680f3120400981730e7a1d0403c834702e20024364817902ee) (q (ReplayFast.packedGroup 6 0x1b74372862b00261cec3a08e5f1c8e394c72086090d2a05cc23786c91caa1e5435883711af51a5630480730026391c058805506323a02147ce2b051e381221dceb91c5a381c147c321026e139a0b8c0af016236dc8f9415980c2004c02a873d0e7e11c423e847b053205cc0ac911b032a008406382910d2205c47988e2b1c0a01cc147417180c21cfc39e8159032a00841488691018e446c009847d02e611c40b886bd0bfa10ea348d1af23b23b3a21dc7b11db23be4038909283cb0a6402a8dfd087a388a0b8c73f0e7a01840ac819500420a4406380bb2236004c23e817308e20a6402a882b0f9e01c405287af118a1e6c21d81711d7238b40f28e0688770a6475d8e2f1c16079609b827482e30e7c030882b002611f40b984710532015439f873d02b206540108291223602ec06387cf00e202943d988b710761b74373847b0a0e43e40ab87410f6210ec0b883e50bfa11440c0918f072a09dc89b81ed189a37b20acc01308fa05cc238829908f601547238e531caa393c15c807302e20564225844d08a217f47258dcf00960234149918e80c3004c0ab80550e7a1cfc03081e51c92183c78e8195233e031c70181370d2201c4160866d1e2611ac23a82991e32075489d469183ca085223fc0551c723b9476581d3064244943f642d58e7a1cfc0ca80c70176446c009815700aa01cc3368eab1bfa388c09b8321022e1f1445287b5014a02bc0538e6b226e377213ec01323dd0796009815703ca09f41a382d50f7e1a44336847f22e23cc216ac061068e0b5488d873d0e7e065401086bd0dca1b741f09234886f388c5768e6a85ab004c0ab8e551cbe11ac8ab427d80260794141817300c2055c39e873f23aa09f43df82d52236065401080bb018e0a44348866d086e11fe239917a886f200414c846d1e610b5672a846d1c9d0a0e00981570e7a1cfc23791b908ea39547a381950cda00841488ed884fb1b7403086e507c218ac0f280130e761b9c13e846b1ebe395475d8f570c12446c3a78e2f0a0e13b468a427d802605cc03091d502ae1cf437486dd0e7e09f488d81950676008405d80c70522200405780a705061e4c3368e77226e379a141c6dd0dca0f843158edf0d2a10da13ec01302ae1cfc72f8e411ca6455c039919b0522373c0f980a71575079603080130e7a1b9436e873f04fa0a0c0b981e5068e453c3e3911b032a008435e82d508e648d216ac48107ea11fa0f2c01304fa0a0c0b9806123aa0792141c01302ae0a0c23c847505aa19b479841e58166015439e873f0f8e446c0ca80210176031c1488801085e11cc8c38eb71c56079470248018026055c02a87cf00e202943d988b70f861fb43368eb91c5a1e3470347ed80aa38e4709878d1d951f3e02a805d04e23aac7118073064202946e391788f8f02cc009815700aa1cfc7278e5f08e6455c729914123360a340398e3f1b9e0a4c052802f08a245bc03e47b1816601540ac82710f5b38b470387a780e20a3e0168137227509f636e806104fa446c0bc873d0e7e065401086e507c248d435e41798e7e1cf40ca80210522031c05d911b0026055c0bc8475051e1e7e0e98e391c5a1b563368e22851f453c059801302ae015436a869500e202943d988b70f860a3c02a86091c72384c3c6c32122ed1b56059805502b23ae41388e2d03ca381a0bcd11b0dd21b7419d83e10dca18ac39f873d032a0084148914f018e02ec01190f9032e02cc240801302ae0154373817308fe141c224844b0daa05e49088071014a1ebc46287a710a2122c24485a30b52313413b807f0f1a1a243c9ce83226e37c23c6c73d0e7634f42bf8cf08dab004c0b9914f00aa3b7c7618e331c1a07960388321026e1e320bcd14f0166004c0ab805502f21a5403880a50f5e1ecc46288b710a220ec2448c490af638e40f28eca8d2b3b943048eaa82f30f8436e86e50c56453c0598055086e01c40bc44378e763b947558e230e9e0c84616427d8026055c72f827d068e19a4721427d8026397c16383e10166055c39e86e50dba1cec3158e410c120de48ab84751cb209f43d64379802601548cd8e6d1b9d09f60098e5f1c8218241f086dd0dca18ac16380b30902015439d817308fe39643a7896302f302943d787b3118a22dc428883b15650186238829902f2004c3078e490e7a1cfc0ca80c71c0604dc8cf805508ee11f423d8f131e323c3c1cf806082f305e4238829900261cf436e873b0e7e1b9c23b847d08f605cc34a83791caa09f47a3911b032a01cc7178507017613b467c8c4306de10da34ac01308fa05cc23d84710532015416a8071057e02943d788c50f361a521bcc01308fa05cc23d847702f211c414c873d0dba1cec39f86e706f209c47298f4900e20afc88d81951c5a141c05d84ed19f2310c21bc36d20ed0de61bc8347002611f40b984710532015439e873f086e446c0ca80210176031c35e85fd162e056441e82bf114a3b7c7118dfd0f8a1b0627691f88d7b1ba436e8335049910de1bc8347002611f40b9847105321cec72182bf02e20564225844d08a217f47258dcf0d46012c6ec4379802611f40b9847708e20a6439e873f086e3ae41388e531e920b0c0388378886f004c23e81730e7a1cfc21b911b032a008414886bd057e0b0c75546bd873e01cc238829900aa1cec0ac80a50bfa1ecc35188b70d7a) (ReplayFast.packedGroup 6 0x397a0bcc05522a105c603080af016605e455b817083d7047409b815980c211dc04a413780c2004c02a86e90dba1cec39f8389070e0c5c19b911b1c8238ec0a680670f3623143f982a3058a11dc72f411d80c2004c0ab873d0e761cfc0ac8347070e0c5c194811d053248540bc90f9032a05c40cb80bb071211c421b866d0015047603081590e761cfc1c38329068e1d0408e81eb21f2464c0cb8215072e44dc1088271026e09ce27c86ba826f027400981571c023b3c6f0802d026e09cc72b42719c4e0ad471142158e7a1cfc0f58195017643e40cb806123261cec1c383170026055c02e87430e820e2439a8c33086e070c160827904e6002c4e7898708e211f404382df0b8227244ec881b13a107ae030801302ae09f472182b504f2391c1c4847103cb395471d8e150e861b743a0873f0dce11f423d8e590a0e17048d68e4e823b056439f80550e7a04740ca80bb03ca0294038807304e10796030873b0e7e0e1c18b80550f5e1ecc46288b70f361f0c8b180610e761cfc1c38329002601543ab82ee83031cf439f8195017643e40cb806123261cec1c38329062e0d1c02a83890e6a10dc0389117014a37dc01682d4823b01840ac873b0e7e0e1c1948317068e004c13e8acf1c2a04fc08e91531c8d047639d80610e7e0e1c18b801300aa1cf41c484711c76395405287af0f66231445b87e30f86079c08e85a30b5224aa0acc0610dd21b740ac817922363aca0bcc0b1015e018400988bd1c75056603086e90dba1cec39f8159070e05e488d833682f3018404e80131ca6390415b82bd058a391c7218e5f071245048cd911908e238ec71f8dcf052639540a6802f236e1144754415982b205ce88d915f00c105660ac80131c8e39040098e5300e6018402a873b0e7e02948c287b31c8622dc3fb9175070d0566030801300aa1ba436e873b0e7e0e241c38317066e446c7298e411c7601cc05287af0f66231445b879b0fee3c92030c01300aa1cf439f806102b23924774860f223606540b88021004602ec06381731e2611cc2248f0f08ee11ac23a844b042a0a449008f1d1e3201c40ea828f014905ce00981590c1e392439e873f032a031c701813700c205c48cf815700e605cc75883471da21a443368f1d02f2075423e8f1882f3015489d417380e6004c0ac860f1c921cf439f8195018e380c09b90f9032e01840b8919f04ea1e7446387a902e607540e38f191cde1eac89b8de308a201ea0b9c06102b23ba4009860f1c921cf439f8195018e380c09b817104ea1e6c46287af056e01cc02a80a482b30184009815902f20d1c348847702e61cf4239842f0026015436e873b0e821cfc373818121c244a472791870162446c0ca80710046112423584750896029479a86c92292141c3d786b106fa1d3c4628d1f10a215ec24641818e7a11cc02a86dd0e7e1b9c0f581e521f206540b880230176031c224846b08ea112c283818105060a3c052807100da388c76f8ddd226e46c2147c0550f5e1ecc46288b710a21f0c1478e2f0d563d5a147c6b109150a0e02a8ee51c721e9c7094181832e004c0ab873b1e02389c0c08e011d9e3c243a791e5005a04dc03882771cae2c7c0438de083cb004c02a81e483d7004c02a911b03cb391c56780b1014a1ebc3d987b7118a22dc43e88511076229c0098e5f1c8e02c43a0846b08ea39543648e5908b60df20bcc159002605e40b9c47502e505e6030882b0e7a0564239842f00261cfc0bc91291c9e3adc058911b032a031c147417980c2056423b84730dd21b7439d86e703ca446c19d817908d611d47178ebb1ebe3d5c28383210e9e13b460441e5905611dc217801300aa397c7238e4122e602c46f285f3001e08fa0acc01302ae05640f2834704fa446c3cf815903ca0d1c13e873d0e7e0654063806102e2446c8a7805503d60a0a16ac055109507ae0ac81e5068e09f439e873f032a031c03081712236453c02a8073014a004c0ab83470daa01543d788c50f3607ac336843d1bf907ae3d788c50f36015421e8e1283cb07940ac8061002647540f5911b05aa074c0b984791c550b56030815903ca47540f5873d0e7e06540638171223610ec0ac91d500c207940f582d5103e01cc39e873f032a031c05d81712236015405287b3116e1f0c21880730d7910c602a8e271c021e3475742d58e7a1cfc0ca80c70176446c16a847e83d7004c72f827d1c8e394c7278e4100e607ac23c817283d702c4009815700aa1cfc05287af0f66231445b879b10121fdc2188e1506423a0411e868903e607aa218c0b10e7e10c40108ae68863004c02a8371236e017c71f8029006207fc01383a11c950dc602a813302520c5c8ca823c83cb0564030801302ae0dc41a3827d223605c43cf827d0e7a1cfc0ca80c72236453c02a869503ca0a0e3d68ed683cb453c02a8073014a1ebc46287e30f36004c0ab911b0daa1cf439f8195018e43e40cb846f05060794218866d2332078c3c9469584fa1cf439f8195018e02ec88d801302ae015434a8073014a1ecc45b87c30daa1b04336921323f2384a360c0551bfa1b0476f46d58daa38e234ac0551dae38b47038f4900e204dc2768c4a86e30564030801323aa0dc434a817302f20a0a34ac06102b247541b8873d0e7e065406380bb0042446c0b886948d7b0a4c3c746958e7e0a44400437187c2)))) (q (q (ReplayFast.packedGroup 6 0x1e0c1a0905b067e23c44a18911212e0c443a5804d044e087c07480f50ace0244143818d1f8522de3be874a916b129c2a948b386c20e1a458c059107e3c848908a95001e08fa456c073220122ae2b3847e915318343b286bc914f02cc05380b11fa522961cf88a187ce227e18780629137015c276915d211e047a44cc2b906ed225e058806291271eec0bc8376912315bc0e1488f861e46ca443c03f011522160ac901690fb0334138487b8b3612d422d4877819a06322e1c5410b7b170c3a385bc90db034c179818c90d7072402f4863818e06ac0c6485d8e5218ea42cc18d0322035422d4785852a07dc3c243ab8ae61d2a1d4c3ab07521bc2427d19d07c9213634f84de90971b7c1a3484585e2425a421d073011921063bd839290771c6c3b7859709b920de0158457236620d670e807a90631e9439c848e905f029c01591b2905b15c43a5438b87161d2a3c9c1f704fe1e4c10c482b82120444064909690531484256875c904f16ac244421787360f92019c033042d207e0628130842f0a6c10b481d802e0f9a40dc31704850cb619683250de1206618e843290170b9c1a9480388ae01ea34ad08d0d291afe35f874a900313b408f47fb81da087c01347f7901e0b5a3f9d08904691fc625086ca8fdf12743654785856a1e1413f47ed8042033c18882348fcf0f3485590a08fc707140cc802d00bd1f860a491b28fbf48ac03143a7874e0e9437847d983a244023e7c76b20f11f363b7871b0b2e137a0dcc1b907191f2e3b9907a871b0e343a5421783ee0c2413f82170f271e4c40147c7a2421e8c03143398266476a198c3310dc60ce23e2d16907cd1f0e899806280cf0154033418380de060a3dfc059238d17ce02d85f28f6f0ae416b47b580e63732072c0bf01c91ece0368e568c8f1dec32340a5838e02923d8c06d24711ebe39f90988f5b1bcc83e406380aa018a032c05500c908f602c823c80fb01b403e427f80e209fa0bfc06f02fd0616037818487cf016c1f343e580b60f921f5c05b07d50fa602d83e884830164120424580b2091211fc059047d090e02c8242823f015c08f411980ae046208dc057023510e6039843880f701b403d407f80da01fa21fc073087d085637982148f5722fc45847a9917e22423d3c8bf10d51e7e46487d88d2322dc3484795916e225a3c9c8b70fe117ee46285fa8f232314450478f9062209a3c6c83110311e2e41887e08f1320c43e54787910e22123c1c88710ed1e06443886c8eff221c4314769910e1f7a3b3c8ab113d1d9645588928ec722ac42747619156223a355c8cd0d551d5e41788a88e8720bc44d4739905e216239bc87d114d1cd643e88988e67229443d4731914a2072373c8a50fcd183e463860e8dab231c41a46d1918e1fba360c8b50da11af645986d08d5722b436840198f22006234ac78b00311a463c380188c1f1e0c00c45fb8efe006202fc0af00aa017a2fcc351039e0afc1bb45f780b2375a219c0c100ae10ca2fac6f3213d15863b990b68abf1bcc841455d8de61ce22adc6f50be90c4e37c83128ab31cec3b444f98e761d9a273c73b0ec50d9639f836489bf1cec3b044dd8e761d9226dc6f30e61136637b84d889af1cf42ad448d8e7a157223fc73d0abd116e39e8558887b1bd42fd443b8dea17da21bc6f50bf110c637b84de86fb1bdc26d43798dee135a1b1c6f709b90c4637c8310862b1be418a43478de61cca19dc6f30e6d0bbe39f836285ab1cf42b042a38df2422a004c0091b7d0a660048dba851f00246d342838012368a13ec0091b1109e60048dc284eb0ad4038878080bf442402f427382aa2c92138c15b0251085629687150e6107ae05a82ce83cb1df41c840678162019a0c0d0fb105105e643e882c82e71d1c1c84171863a139a0acc3190636404a09bc57f16210476417884c822f23143e640a5817a04d408b409f80460f7a005c73b0015025e01283de80f30314281406187ee140a00ac5410b89004e25085c4801743cc35140098e761cfc03080a500260e1c18b83290012002c1c4878908ea027a005c1590013018400983470e8200540058397226e0844139801300c2002c004873f0e760e1c23e8329014a389c0ea8f008017005403080130e761cfc1c38329062e0d1c1c48171013e11f4005401580c2004c39d873f070e0ca41a380a51b5e11f413e401380c204dc08e80a5012e028c03080130e761cfc7208e47002a390c1c3831700f100560098e41002a11cc727842f014a025c051806100aa11dc00591730be6202a00ac173002905c6052801302ae4624336918c826f446c8af409f8e7a1cfc0ca80bb21f2065c88d80a5013e2bb40ea8e7c813f38640e58e32802b047405280970146018400980550e761cfc7208e47002a44641488293070e07cc89840158026394c05280970146018439d873f04fa390c1c38317002a027c35287fb0d4621f423d85fd107e2c5c727411d814a025c051806100261ba436e873b0e7e0e2409b8387066e446c7208e3b0396396423c8e4f08fa002c13e860906f10296030811d02e207ac052847700110296030811d02e207ac39d873f070e0ca418b83470e7a0e2405290f9032a06040cb80bb08ee10dc160800a814b0474030817103d611ac1c4873b0e7e0e1c1948317068e004c0ab8055159e390c70a813f02f20294160827903ca) (q (ReplayFast.packedGroup 6 0x257c3bc874a86af01bc038835706d6155e3be81ed0725068606c815912c61bf4037806d00e2155c0d089350a2e310c4a1889d185a2204441887f0f3e208c14e87bd20ce1324266872b0d9e0ecc31685e7034e0d64622895111fe249c2bc90a103121d54376836b06c930b606c8557034224d428b889d1886250c2d68579185a22ec3cf8823053a13243678c4580de01b403881a706b223fc49385b18ad216c2616c15912c6068449a85170aae16b42bf893b0af216cc0ec80d9113a310c4a186fd0e5618b462788f1188a13341d98c53189a254462a80f9185a2442626c3b30c5a18d41db895f125e12746264c5598aa03a406381230192244426b833f0e8e247c21e83970e46093c19b4c55804e17648504c538766314c22d8567125e0edc4a885d72141314e2228aec989f1cf40ef8341068623fc48f89110ad21c8c17886f901fe425c22d86f1075e1fea622c8650f16068449a851702b2258c2ab85ad0afe24ec2bc80d9113a01bc0368c2d122203d40d388fe985b0cfc48f88cd8e4604942978500913b310c4a1815912c6128c25a84c912760a742bf87dc8343155c0ac8963034212bc2568905128624ec3fa857d0a221f7644085ac8343155c06c806f00e601b40d08c5111fe077c47880fd1222069c3ee87d70f161d8c85d8889119a14242d38551113923360ac89630b5a0cfc2bc857f123e24ec39181250a4a14022d8c18909ad06862ab80d900de01b40d0815912c601cc03687dd0f161d8c44485b30b62142444ec9430aca1d741bc892f076611622abc89d126a155c2848511127612b43ae8aec90c70f448504557913a24d40ac89630dfa155c39588bb0f3e313c43141a18342218e62888fe8aaf227449a86f702b2258c0368071119a31144a1873d18a615e42bf85a91276155c2b284af09ae116c02784d50746031c0138c2d1f9e3f1c104820b040a218c3788fcb06c21c8c7eb891f04e60c847e04c2d809e06c422e808a8aaf01bc039806d185a14842ab4c53913a24d462888ff189e1f5c3c5906711122102628c10301ee24441a188f0989f0364037806d034d31160ac896300de01cc2be85510f061fd446a8881108321042d74557a09e3f6481583790362155c8324c2d80de134c2b285732056031c0c748cd8c5a227449a848100e601b41d988cd085a108c0208c2d06f21d742b9847301163f72616c5a302b2258c03984af095a250c2d0857d08e64142466c15912c6227449a8521127615fc29d88f1119a0d0c48890f5020623fa466c3b3113a24d40ac896300de01cc44087f5119a24141bc856512862b3e2be8550920b01bc03984a3095e2b3a466c87f20ce22043cf889d126a03640ac896300de01b429d852111e224ec1a1857f1222040c42081a111fd227624080d902b2258c37e807300e2145c6218943119a2204441829d113a1ef426484cd0e561b341d9862d08aa24bc2b3895b0ce219e433a868b0d0e24144a8895f087a1b1c1558468919b036428b8c43128605644b186fd00de01b446685a9185a23fc87a88f1188a132426684a51276313c39588bb0f3e069a627c3b3090218b4626c52f189301ac2164c4582b2258c37e885b0efe419c46188410e55310e0378073116a129c61ec87310be1322616c51701b205644b186fd00de01c4616892718861cac61e88ba988716a428b8c43119e2102621c06f00e230f6411829d09921b3c1ac4c2d8ad216a40ec851701b205644b186fd031206fc0238c2d0e562104467829d187a1332420c1d902b2258c37e87510eaa1ab41b5884112bd30f622a892f010e256c619c679120930b606c815912c61bf445d88b9053a419c26484cd0eaa128c1b5847f06ca032417f8027088a115449748cd8a2e03640ac896300de01b403885af0af215f42bf8943127612d461688bb0f3e208c14e81a7099223fc367856906b2233426b4c2d8a2e03640ac89630dfa024c008800100de01b43958c2d034e23fc2b484d7031206c44318dd11866254431a895f18771dec170839698671cf43a584810ef6257c241892f079a11a2616c7db10be133435984550bce122c1de88538daa214a604c22705452f5e113884496cf1dec3a541598ee20562592c10106c52c7e2ec85d7004d2c4628b84c9098e03641d981c308d2076424085b2919b0624493415982b2252c466856d15db24bc573c67712b52b5e369874a959f154c4a14ab781ee1362559c67d125d273e07081a6925719cc4ad48bd80de01cc2b1856b117905660378073139e056441287831566273c0ac88250f062adc47f806d0ed201bc0d281d91256241455dc2df072d2ade03780730ae615a445e4ab392be19f449785670ae222f64a188b5126905660ac88bd153b137423e84e6939f25644c3c8c712a1256637a9090928b3cfc3eb492b8cf2256a466c73b118e2544464c6f50e95231e33a895a917b01bc038836b06ae22f2462c2f305dd22fe1738358917b0e04493488585b60e421adc2a3043e0a2a0acc71b12761c444b085110e3a1b4c371806f06b605644a188718af637cc2aac7f5110221c42d74159923e1cec03988bd124e1ebc177874b0aaa062c82e8131110a056418e903e917b0bac3a5806f00da01c42b488ff06b220943b4887103490d6e38d893b0e22258438e891f0da61b8c39d806f00e601b4038836b0702249c175835b104a) (ReplayFast.packedGroup 6 0x12b439186f09c9f10a4236842c9c9714e43ae4e498ade17026eec71d07063772723c6fd0e55390e0df81bd008e0232711c5d51c45390639184fc8a9b15f42a64e3f810e0ac271dc3c307aa009a04fc01b013d38e63898e338eee0d1a717c06b04d938b642d8e2ba15e13c2714c1ef0725389e06e8de69c47190c8504e2185c21dec3654e1d8cba0d1a70cce191f7e11347dd4e1988a2114c80e4e15a0320c748204e138eee0e4a706c41906f1382e3bb8663068d31ae2968c6a9c0f14a463546958d2a0292702c1ef072d380e24d85c49c03419c3a94dfd8d821dfc2634dfb8aea11926fcc3b7098d37de29d84d89beb01ac327852f07ee10a26f8c6ed212d37b62b5851f185937ae28c90d29bcf129428784c89bc71c3c08a850f01ba13c485884c89bc31e344324ddd8ee213726ecc25b072d375e2be854e8f2f1e5c2644dd38f5623426e8c2db072d14c638a8531218906760ce8fc68413082410586f09b9f1fd46e6c8810b5d371e03882b50f75370e1cf860907d536fe30483e8818303046254dbb8586075c54a4db781f20c526d7cdaf20a216a48174daf8b4a16ac8184da9854e02326cfc7050ea536261528d7783fe0a1a13fc02304fe418408448cb919622e26a3c3ef004d350e228844d1f55223e44783e482833ecc0a08f9a900f201c2a7489f913e0fa23c2c66d0f0933c6015845100f5183e307879c9897015c6254ced80a2009a13fc5db0e421bc20fbc2b503ee0a5413f4ab38c020f9a4c3c0cd0261258e1b0828692c30dfc17c82ee92bf15d404381c292b715142ae495183de15ac646494b88de17124a1c4a50a161322488c4a5122124ee2bf8345126b16bc495c78711a924462858345099223fe42f88d091e315140b348c7844e425a45ec0f506211e7e07e83108a8715ac45b45358ad60de20d0c773068d0446063818c8217044400d810a82b306844b0879f0a861dd429a81591295150e3cf876900da231c47f806f034a07643c1853502b2252c45e80130b8a257c24d8ab28a6b1da403688c711fe01bc0d281a70342258429a8987129505663b4806f00da231c47f81a701b21e0c0ac896300e62444567893518a6250a29ac8c711fe06844b085350a8624d406e88f08f3f1e7c49a88d50342258449d89511256256a576c3cd2141256e0d0907b12c125460d089610cae19744ad4911918e23fc037806d034e03640708cf112221b8c188493b918e23fc0d0896100de01b428489511296150c29488f11276037425281a7218213224a8c8c711fe06844b0815912c601bc0368951034e069406e81d90eee23c42988d9e92a3231c47f81a112c225444c3c1df1aed25463c588890a1206844b081591a86258a3cfc8c711fe06844b0815912c601bc03689510a1214d4291853d129624ec478857f03be43d40d2879f110125464c3857115d9231e463894b0ade06844b087751b1233b2463cd891a8e250c0d0896102b2258c0378073159e21cc42f8da9126a129c46389511b5e24ae3b9892a9b5f06844b08657042a136c49d86df0a1642841d984c69b5336242b98987930e06844b083d11b4f195c6d1c3791b231bac8504d899a8e250c0d0896102b2258c03780730a121ddc6c4894b0afa2b3c3c187f511aa22042d781d91b2224d42918d9f9276161c1a24d9182b2258c2be850900e601bc56787f5110216bc43987a7034225842538c431b2214b449d4d918a1206844b0815912c61c1c27881351aed36260d089611a8e250c3bb815912c601bc03981ed0a5214d449d89350e0e161445a878311aa161c3aa4d778a8a23c26a3c1a112c21bcc39e856919e5350e2d7852d0afe24ea69cc4af0eb934b6257837899e71ddc3a54c718de631c2678c1a1218a2582676c1ed191b171423785be98e31dcc3a54c6f8dbe156a636c6ed086d31ae38a90c298a7159425784d895cf07bc3be85c4834306844c3495b92a219ec4af41a18342314c4a5492b9256257a497c4af06c5241632990a088b30bcc18841a180e6116445d87f500de06844828935116a250c39e86f515ce24bc2b3895b0e9619cc3bd895e98c31a1c3a84c5d8456156a482c15912c601bc0398905159e250c2b283d106c5249e3918506923f1a1c42048618e460cd2420c77b0ec70b84362445998a6252c0ac89630dfa196c48f85090e563174478852f0a7624ec49a857f094a249c039806d07660f34263892f10c2216c14e876320ce22044208458923f314c48f4c51895a0df248fc94b034205644b1806f00da317462888f111fe01ac0b6816903b23164488833f123e0694092878b127622242bf85110b5d314662e88f103d23142629cc6118a5319e1e8843098bb068462e4c61834215046304c538342314c630c8f118bb0d0c4888c59845e0c5262ad0850b75004e3bc801298a707bc628c1a1186701ac0b64c2d895a1362493c95b087a08ac619489d8ef2209617087ee86b314cc1bc435787ae10da0d0c0d900de01cc03681a1129622744a18359034e23fc628892706ae20943c188b51859314639f856f0efa07b43a586f70dea24d44a88c430d0219ec284892f12be127c2e24c4f8e46049419a43598fae3cfc0378071113a250c03990bb0aa61b3c1ac89270e7e22d449a86f70342252c45e88b6989b1df4622c6f90e9530b66288934913b06844a585630e7a231c4a886f51256))) (q (ReplayFast.packedGroup 6 0x3e068c18f731f0206240df81c103d204328c6c6791611462e0c48e5d0db2135a64ed1851939462617c837f06c9461e3908f56993b3274341868115f9327659c86851939461633a86790cee2be28c1c02105154606568868516f145fe024808aa2f718c472a51798496189a8bbc22b055d45d633b8675194145ce1369171910e0aca8b7c2df22c545a62ea863f0ab5458e23584770d91457e25e818b09ad45761bf8390a2b71dcc32e907aa2b335442858d0c875f0ebc1d18904875b0eb406a8026a2af1cec38d86f0a2ab22ec3fa905aa2a703bc0135151a1162c8a8a7cbcd179e2f448798bc4a29714ec1bc4b6393620d045b15149868628ba8a3c46b08d1428e2d790a30e5533be2bf8ceea28315c41ec8b24a27b0cfc612513b8ae20f2c3ae83630a76041a89cc7f50fb944de46a90b8a26339545e5512f832a0702895c4b7004d1f0609287c0a2530f342498ec6a24b1cfc5b3c6f516cd2c4625385750a9a21cc3fa885f11022c42891c77109bd447e32d820aa2371c7c27e5117a23e17b288ac67317a5082e148820b03fe156a888c4b9004d44263198e54a20f0f3486151058dd61b7c27e50fd879a388a87cc1e1238543ce346863316454386066818ea167173c85950cf8d9e1322862d05b217a250a61ec54d094e145c61e44f98ee20e0427c509f86d605bc1b246418c82175484f50c3845610f276cc6411db142fe16d822b056542e6382868d0ea142de2bd863899b7336c67150b18cae4282855c7150a5a13f284fc7130c41336e3468cdaa1332ae40708ce2a1271a2c3478cdc9303038406f8980a1171a2c3478bc68a9b129c2a65089894e153428b90b91c8d420e25c86f0a103129c45a90bd098d41f60628336924f12e40938926a0f302e48e150518cc21b2a827c5170999207e40f816a99e71bcc6794ce18d123382338c5cf0d1e19c2820c57f0b5d19963328750a07f07fc21b503181c2250a817c77f1186391a7f1c6751fc540ae24d85c0a04f2af40708ce8a03b1754321855aa0331a346cf50178ce62ed2809cd4d0cf6355a7f3c33f18313f0e2888fc29fc719cc6b64fdd83b20e3a7ecc2db05653f5e327862489f311dc27c4fd38e2213727e7c0c7021d3f2e28889f09f8f2f6c3a94fc59afe19ec6b44fc38d1a15fc5294fc18a2e142c5cf4fbf8f7a391a7ddc5170a3226ba73cce79177a19cc5df4e798cf619d45e64bdd8ade2f72421c73f10851fee11687fa8fdb03143f6486b829a21aa466c4b5119905de05c81769b7701646dd489f8166227a44dc1d511351f8601687e09ca7074473c4de38dee394a401c0ad100520de2528de28fe31de43f847e3815a20da0a2c1450fc53e5e05a87b68b1f075c2c74f8b80b64572072c14501c93e262b583589ec715a47b14f198aca3c62763c5751d8d2aee3bd8aba814b015c05247ad8eea1eb2447c771111d381e3ba8e069cb31db472c4f838ed642fa7c0cf7301193dfe02482349eef05740f84f73803a0a2a7b7c6090be53d8e0c4848c9ebf062426b86ef06d122fe0378071117d3d6e24185ac9c9307b47244f1983123c627abc2f906653d5606f8de69e9b14841bc488f870639f23e0c52f09fd00063e080010022223a7a4c8a104813d1e3cd828907cd3d0e1798364903f04bc40f816c8be722842f94e6f83f239ba79dc04d021d317e31a863318bd357e31a86331abd3cd679a8f3b0cfa19ec64e4f3b9e6a359c3408caa9e6b19cc33b8675193d067e585867f19c506760cf819d204d3cc62b584d89e5b1c2c38087071af93c9e0a58f809e4b0da4152909c9e3f038448847b380561eca78ec5ab091d3c6e0fa82c304793c6625784d69e2f17740134a538dfa294c3a84a43938e26c419f8a429e2b1dec3644439873a113421c4f1386d20e1a787c20505153c2e0a680af23653c2601e85e907793c163128621065e1c7c0984f0183fa093277ec1e90ee20e4a282c6b90a093be602580889deb3e2409f8fe69de3143c2898515199d3a0e3048e829ddb15d40e14ee98ae20d8a6e3c4a7098d36566ca88051b8d3b9637a88b6833f067c0cc8fc49dc71db43a54edf83aa13b408c4edd8dd60d8a76cc5d521413b5e0fa823c8f63112c3d84965857a259276ac6b116453b4e7cb84531efd3a460c48e909da31aac45c4ecf8baa156a314c77b1cb9189631486df0c493b2e37e87509d8f021c23440c1839a0302761c3090bd9228600b8005114117d638885f49d7f036475dc1d902c93ae625284c69d6f46ec1694eb38cc61572758c13d1f013abe7c581391f053aae0a68149027e3f8a481c2451206047a754c8d50f0e16b2752c7171c653a862b4874a98db31b484b4e9d8baa189a31cc4a50c7242c4856463981be250a10dc1f5107220fc36891210e6a086c120833f0c7122660e4889882e304fc0b845f38be608fa74cc6eb0dde083274bc2911d230be41b24e898ad2070a742c1f51d070b1411f47c38f862152426c76d10993a060e491169cfb1c7427348439086022273cc54b030939de02b81d50f7539d60aa812a9cdf0af41224e6d8ace110c43d4e6b87ba013421b4e678a4e398e24b85ba90770e0c41d4bdd837e2f744484a859cc6399c4bc80df1509399e06d80e113ed398e4d38a6301ba2e1a72fc98500ee25c2437c86f0349397639f874a9cb31a6c72bc71909bd395637f872a9ca7) (q (ReplayFast.packedGroup 6 0x232112d211044a32aa1d6d017176508969088573044a196c850843d0dda42740d89146844b067c2b9843106c6142425186eb0dde12c425990fd06ae428484e91470c5a106c0b7808308c210bc1d6822503fe0bbc1b5914f222a44c48a888bb175a1fd42a95219930e0592908c5730ca6428437585d90bae0d8c0778101004d44c67239130a41f469c1b24b1d932e144c58e51f3a34e009c8f6c1872419469e17f8301004d464e17c83850e3a469a8afc77107020e4a8a3d14708cd43de118843aa1331dc4224436787020d9a26ec77107021372771c6f51dc53c662578f190312421e23a847e8c9b1a2c76543dd867e19321e4c5a10ae629541ee83c90b4212b42b990870a46136407780270dea1cfc17f85d90de13d3625685731e992d265a486770cf22c0a5a4cb490d0a32ba588cb110cf219cc5a64a43895a3d324dec57b2272416a397c3431485067e1e8819e8d7f3aa43a8419f833e26f435f8d590ae61bd439f874b0e5e040484c4d599ab219e487b46bf8ae61cfc63886bf2163464c5a386851959426684c90b09ee714e475949bd937a0cfc81f915e995732ac33c8f72a2bf457c8e0c6790ce62b8a8afd2110cfe2b828a9c57f0a223aa476551418ae603dc29d8430a26f1c8412585d50c8a188a892c33f182542ae5938685191d1afe2b986f50e7e42a423386bf214210f437586ed241e42727abc37f1ead42662b986eb0bb2175c8a983629b2342848e0843c8e5f10c41b1872f1b213e06339867916612956256852306f126f62b991248c7f0f4431f419f88ea0c0c0cf44498dea47f20cfc19f22c63c644de844914aa3dce339867715fd11264de819f22c63c643398b4b08922ae619f8ae294ab15cc37a873f07ae29543a590a10e5e11ac1bc843108d206c455c4f5f867e305a69fc57f0a22294a61ec2510c4926f633c819e8c9b0d0c4de444992c219348f9844894ab1bac8a0464d87ae40fa29ec2f9234d067e8b1819f167113e63268e38833f458c65583cd09f2458c655819f22c61cfc2b38a550a7a19fc6798b4694ab487433f903f2329153679584268a7b1cfc6798d7e833f458c57e853d08e610bc90c819f1622295461e867f164e2d1c2be854d1db21e0c89b8b40987b42646bf8d3f218a345c32b8d91215529560cf8c3d0cfe295407091ec987b426461e8d3e95fb13e429e8afd1c9715a47af84431f012bf68b18afd19561bd439f85750e961ddc6accd7f0cfe2d1a588cd810cfe2d2257ed1630a7a486457e8cab033e19fc5938b1116912bf66718d3f1b022c446554ab98dd61bbc444d09d086d14f627c853c908719642fa453da2c62ce41e891631956210c2578f730a7a392c6c1453d908612bc2b2836301b20de48b18f1909ae3dcc57e816f0a7a19fc7258b468a7b14246bf8ab91ab2148c29e878b1a2e28e4444914b8afe43d26accd7f157214f40d181df14712bf62578d591c962bf27b9d16316720f444218f190aca457c2b284af06c60cfc1a1914b020e27047b98960a43f0dfc1c94afd95fa355a90ec33f242330bc81fd03f12c1210e8b192111672210c1eb83a30891210e4218cab99562bf633e867f15f932ae65586851689210e27c88431a7e19fc59348438ae2210c1bc921d0cfe14e45a3521d8a7235fa90dc7a710e5210e2b884730dee10bc25186e10dd61bbc21b90a108d611dc81f846900920224830884303fa0804177862b02de06c41b5855308621e0c39788d51afe360c80c8d74a433355c33f8b2ea423458c9088b39a43219fc33d8b38a433359c3418b44a423458c9088449004a0a2c4b0833f17d219f4617521187ae48448a092178cb64282908c3d70dd61bbc2598437213a11ac0c79211044241828a0c57107ae0d8c37685d9241a031c2359141031d48561a1899299df15f467751a7a34e0bba909c5850afa340a908c57101060f6423451418ae2450401383a308d2483e0d88362a41b0a2c1b449bf868626fa905c6f70ae218a2904c58519f5481e19e8beca40b1e1c2d752038bb208842ad463f8baa18fc8505201809a0d8a84fd09f21d1068632e81a0a07f40fc14543af875e1122852d0a51c8d47fe1db9080a2ab455439550898682269a81fc5d9207d2c4637e84a7085e15348448c3d162221cc316830708ba1eac2e390a0a3431d448d085aca3fb1cfc83951fb8d1e1c143a851f98cf22cb2332c4a70dfa15342be8c3d0f060c1c46a86650d8147de1bf91878496461a740c0b71d0147d6035842aa3e7009414551f19ad61a0c5a451ef8d062b428f6cb27187a2cba8f4c0770351479e28b8c18a3cb19e459e51e381ba26c28f0c6d30dae18828eec4770d85458e3bd82e122c5476639a883ea3af0be44b0837f0e2e3c3c19951d58a8a3aca8e9c57f0ea1473e38b8332a39b0b9438686aa9097212c85051cb86fe47263bd82e10721471e33a8b0aa1b31dcc86c51c58caa1b2a8e0c6ed213946fe3908336a3771c5c1a351b98db218a28dac73f18e22d1a867d0cf061546ce19f8c229e2b0b8478a51b1893e17028d7c33f15bd46b63418bbc9c3b1c5c70e51ab8cea19e456651a79e1e3d5a86cc49d21b1468624086870d85467e32e85f4a33701240485199867e2fd28cbc6e31c653d7e2b48f5ea32b0cfc57051938cee19e458051698c7e45a4312824f0d8d463e286851719f5460e33c86771585) (ReplayFast.packedGroup 6 0x8cc5aa8c8b0cea0cfc6014c8b8a2e0d9c0c4816f07021dc44388b278d0619d45934b55a3260d9c0c4816f07022d545a983411dfa26825aac51707021dc4438922b16a931ee0cf8665193a1a0c33a857523692f8634191c696eb146c2868a02875b1c3c08a83ac8d831c3c17286c0969312a41d6c3ad0a9d2ce68fc8d4c95f71c1c2548585100e1d524adc02123d9020e0418eec926b27ec19e8bf6918b303419e8a1291130cf450c4869833e1cfc332876b1939210e32e895a8fbb24d43aa476b8aea31c22b0c7150a5a1582333c7731c39199659c86730cf219d459d41378afa04da31cc57d0afe28022d8c68f22d511262b48189210e16c2189c18906250fee3b58f8308fa3f4a1e4c3cb22810eb690d84f0870b323c836435b8d96096c2134347a1de140217fc4a51c5906be38784f0833f0bfc0d7819f0cce0fec2b48777031211d423f86e10cae0d1a17fc1af031218e20d7c1af05fe210c1fd42ff835e08ce1c0835b118906ce90d905a826b04d42d741af835e1c9464541af835e06cc1198c85176508ce22481b304660e145f081b304660e141798d411b0615f40cf8ce5195a35fc24188bd1476146444487dc846742ac32b819f035e0eb43b9821504662f445c58b9b05fe142c0b79237075d0eb632b819f035e0eb45bc8b8b179a120c3bb91d712b608544d58b9b0a320f221d6c657033e0bcc86d83ad19ce32bc6c08a3d090614643bb8215212e346c434909c875b0bcc32b819f075a199463d84830eee085484b855d19764274284886982de2952332c2f30cae129c84b83110aba427406c850902de42f426443ad8afa436c179865719c628e4253851911121ddc8eb8869042a30bc8568d16836706bc0d983ad190a2e8a1d6c4490366322c0cf81af0e7e195c6428b8316e62eb41d68ba918e2199417f43af9102233c57d43ad8d16120c3bb91d712b608545aa89a322621c2428c86be836711240d98c8b035e195c6428b75177210d43bb91d712b608545ab89a5172a0eb42d08585022a0ebc5a48dea836706cc224c4490eee322a0d9c1b319170e14642c2f30f312f863298232836706bc0cf86570eee256c10a81b323052d264c390208367475c3bb873f05e60d1c84b83110aba1bec84e80d9035614240b781b3072631c41b58b49191621cc42f90d3244d2d262be8755119e23443fa88890f4e2b3c21a8be084670bcc11991f305fe24142ad8187232110ee117843a95fb12dc37848f18afa129c1798517089e21cc4688dd721d205bc1b58f42889f217c2274889894e0a743fa84c71bae0ecc0b78888889f113c264463985e60c4e84e82a2846703fc1198312889f036418841af833e0c0c1fd8e4b0eee11240d781890ad2465c9069017003a00844ad810c835f0c0c1fd8e4b0bea23c40cf830307f61ddc2248e4b1d4a40fc37a8c85042a168457e868519562d248559139244a397458c8deb0afa06bc285863902de29544c9844f0a8a36ba647c87310be371a642c67711e12bee383857f234123c60cf830307f6392c81f85f50eee112475286f515f631ec5f48c8f195639746f581b3035e0854642898711e12bee3bb844915f632aa73ec57f21712bee3bb84491bd605bc71c8ea5169242ac89c92250cf2375c253870905ca42cc57d4be198e62f844ef8cc1895215ec8564c85990a42dc4f44c8b9be6322c73e8cc0a44f19cc675522387aa10ea81fc3fb0eee112464a4e4b8cae0fea6f5c7730ca2488c371834690670f3423043fb87f60e144198caa9b230cfc617483383120bfa3b1c33f17dd199e0c485691c9612321c2c3fb070a4602332c1af18750c0606f8dea85ff194c9118d9105fe0c0471d45fb8d3e1d8a1c2c3fb070a42c222ac3f708550e161fd90ab07f60e1491843bd8bf620cc1de4385992a11549138385195511569138517094e0be43328b49195615f4329922302de375c43987f510be220426384550b59199617c903f169232ac2be86650ca6199c9118ecb02de233c91bc7f51bad40fe17c8517094e32bc6558653244605bc6eb887310be131c1d9903ea46b196c2ad523383d230ea917c721245d48c60cf9138a45f0fdc313522b870248aa916c71b09b948ae1a08efd134548a61c08efca44f0cfc912d2250d0a19dc570522597d219e456c5139a2721a1433b8b0aa27331ec33c8af0911344e44445181a3064602836c4a70a9d39f6253906c870b0e143b6869f1cf942f685e8dd6a44744e484e855aa15742ac33b867915e9375e2538dd6992b325433b867915ed325664a8685165d4886118843ca3e717642eb91f2a4231764110843687f70fec89c921c87f748441fd921d8cb62bb2908c57501060f6c8a343fb830e2c7a139c27307f544e637685d924193d8e7b18575079a11bc84cc44308c13d8e2218f62a0af469c1774f198afe18e24dec37f02560cc20cfc3d1033d0f262bd89bd0b5a10d444187a7079129566f9857b2271067e52a85730e7e067c7718caa87932e6c4d58b5d079212a48564da78682269252ad099033d0f265d3857b1735067e2b98f19033e0bcc112c1030621067e1128573033e14246d3419f844a15cc0cf862d0a72368a0cfc19f0ae6089452a873f18e20eb48a783c90a72195c82b514fa2622eb42bd8ba0a26315fc2be8b92a22b44544d285151729445628e85111341405e90681c1003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a92469c6610baf1dec865455b98de2a9c37e874d21922a9455191f30cb6480c2ad843d0b8e1bb42ea85d70f322a843518a610c6640f419f830914e6403c0278027018a0cdc19a823706d618346cf876511a547ce36f923498df47cc54f865918de38ca8f9c67b154a1ddc170865f23e61b2a551c68b154547e61178844a3e7157420e826ca1930b843bd8655219147c627c86591d4a417413251ed83d20e3a1cac2df0ef60e528f2c051210535a66b48cad8d0232b28ebc46f08da13f28e8c05523a1471e05c82d309161ce44084f09889a3c228dac39f07c920060ea8800895702f425584f0a35f07d43e24ab78ae62ada6f9c1751be5256e2b9895a8187030c05e84c8a3570b9c1aa51a1894a13ba8ccc82306a5405618d8319202945ae29d916aa32f1bb436f8336a32b0b9c355460f8c1e018a8c9c6631d491e5e25287970e5546463bd82df0d89463604582b2a30b0a7475c51838a8a438a8b5c3d11a593a5e1048e9682ef0aec0bb45298e2a14a268fc0871a3d2d563278b54904b19844124ee38e763b8a724c77d1c9134b62b28d2c9ceb031473a427f804a09fa893c057224d25463be89509e370c6478d47b785721eec40787b68f8b18243e28e82a26316b44958754a1ef0fdc297842a8a5314a426d50ef895205d42a747cd88e21f32876d0a1240638ea875c2f706214376221845aa183129c06e84c9218243aa86dc06b024a14bc0b450bd85fa0bec2ea8b551c7643dc78b50b7a16e35fc33e8caca16f19cc33b8cb09197232c72350b38afa43727f3cf171fcd42ae0908336a13f1b8437180d69f1b48640dd4d2b8662093c2ad86ed0dbe0cd230dc61b0de122460f688908997129c2654cfb8e42189a67bc4af09660652599c5d90446156a58ec04f02192bf69098cf71a55200e0138187241d1aee3918afc851f3cb467d4283963a2cca13ec28f04fa446435d8297050500de01b88029deb3bd40a481391f1942260668128a1070e8c013506d8dde0c4281fc12b066d030627680c0a04311142305017866e404e06886f09fcf1c8c8414df19be2156a076c0ed004d3f4e17a82f7004d3c5e17d8f169f07048c0b24f43896a345278bc2fd004d33de2bf8cf69c9706b406681649c5b1c8c25c82fd0de138762b99061004e03bc26c4e03810e37ea6f5c0f5062935ae37783328c7318e450885851405286650c857b141d000602d80008193032406586f09a630bf41994d1f8aea119a68ac56908b533ee37f8d1499eb15bc45b4cd38a2a27ea657cce9147e143c68e4c8f8252140a5e3c6fd0e02347a59cc6310c6a2f1a478c8f10cc9258625384a519e923c6403819e90d330cc84b480783da30ea009c54100251d462938e0284272d2c1098bd288931c1c4de8750875b12a41d642338e0e161425488070ea1005624d8014844b286c28a8cfa833f08940cf823316710c4e7f38bae8467067c657819f10d208944b08d69046635ac66983131a6223c45de8343089228a2189c31303124622189c19f10d208944b08d69046635ac6698c23062634c44788c8e889307a461d866486272584112819f184621a46b484490dde0c4c647c33f177925860cf89610db6323a4b0c19f195e2582672cce517fd36be2888e1c937f36bc4df8b589b5f0cfc8444c11a3322e1a4b0c19f182225847878f570da6323e8c28575191d30460cf82251b5e304433c91af2355371e606833f174930461198c11033e08946d788bd1bd638b46e3834111e227da716c341145d38ae28e89f69c3b14745024df78a2232da6f5cbf5181a23c46144dc7981a0d045094daf833e089443491e49b030cf4516495b81ee37da112c22505f2256c33a8d810d0646526c0c2250cea0bcc8f7482183b220821b3c5db1e2d08961b38225033e256c33a90130ef60d0c19f8a1f183607a490f4b458bba0924313436792b6089433a8bb306ce22f460d8341143d2c9e2c28d809617145451249bd85a213c2112c95b044a144428e85170cea1a0c58c899321a22c2a367c6cf0a9d08961128b2712b619d44de857d1b5e1a0c6e390d103d22c2c2538d811c8e18d461d8b449b8f1a0c90a4daf8afa1a0c58c84a91b02391c31a8343168a48cc4c949bd833e32bc4de47eb8e721faa6d3c9ab21a22e2a112c2251b2b19d48f74d81917622e43fa9067213e153a68dc0b72385338e1a089ac904b1dec4124caf8dee15cc6474b27964e30460cf856908921b646474b058a22145c5824be19c5622e2112c22512b626f45f088f106260d9c45e8675142a0d046084c8f8c52199263dc521185930ce10f822d004d2d56390824b0bb60fc431349bd8466067c33a91f092b721a40cf8c7b191d1eae17287090f55231606c88718a5e30ca2aac72321d90d9e17988bd12b60d9a29ec6830cea2d1a1b3c96106fe3c3c29e8723137908ce0cf8b55195e0d9c1198baf067e464c60c4367995e2d540cf836702de062467182332326145c438871b09ba15e428b83810ee21554462487187021dc468d8c0d10e22ffa68dc3810ee223144388ce5867e2e5a462cba524522312671c19f16aa46346694caf96aa21a40cf8c8f967a19e46b445558aaa41b25aacb550e36167c26e4c8b8eda1a6c72c846f0d85300e15a8d9496ab464c5aa8c7b18060cfc33a8c1a9807464c5aa823318f60e045ab8efd1b4d2d568c98be118f6) (ReplayFast.packedGroup 6 0x145c37a8597141619ec5024b658a2e14242cf89731405165e37a8597143619ec51049f18dea1bcc5168a0d16ca14244f84c55945a2d9633d8a3e879f142437a86f30df23eec1e78bc1176e25cc554c67b17a50f3e37c86f31f76146c1e789a09503052c5548a8100661bd43a286f713ee19843f7868113bd2aa601986f7029627ec37b86f50cf627da540c14b00660b8437a86f712de27da43dc1ed0b7d08060a580330dee1be437a8a850a121bcc100899f1f76269433d8973135908060198cdf040221ec07086f70df21bd454285090cf627ec4f8c66124b525ce3308c5492df19ec4fd487b8dee1be437a8a850a121bcc4b9897f12de1314260876312f61bfc43bc5c906120c1c88b47638c9e27c21e7d26f1349080637b86f912ea2a6428d8a8101b62e02019c50901b201ac930816902da07bc788803304021d8c93383cf151d1d8e327825704a64174157926504990f3e37b86f91532145c3b18b80840300cc06c850900d605b40f7816924c2337c3a286f70df2436c1948a8f15320e4428b8257049e2e041848ea68067142403580d924c205b478881ef1c561b4c36c803308ea13f4797403380d600cc131874507220364284926102d21d2436986d9040221ec23f89871eae21da100c06b0a123c4471580d924c205a40b681ef079e109402886d30db2438479790db09fa048c2cf83870402009c1df8b648ab7156c5544b658dea3cd21e7c5090dee475c5b28a8f1532145c3398cba80670364284806b02da49847888f4f03de1bd436986db0dee0b6c1c4825d066600cc8eb8e4c8067142406c816924ca04cc37a86f7084a00cc1e783bf004e048c726ca8f1532145c5828683196d00ce37a86d30dee1b6404f8f39026213f423e859b08ea063c1458e4d1b4237146d88d871b320b040194e4d805a0194726879aa4cb1d2437a86d30dee1b6400e8021004a022409884fd23ae11d493284249e9f1bd437b86f9085210ac134826b05b612448f94f119e220364284806b02da07bc9308e2b24ce3cbe37a86f716ca2a3c54c85170cf632da788c40507fe0364284806b02da07bc71587490dea0fcc5b2847308c249aa019c66d00653c36187806488bb11741ef445f88be3ce2728c0e116f939361448e4d236a0f947a28f4f1e22394400880b3058e073c8e84e4d80aa3ccc7978f411e1a393405982c7039e22b293cc6f50de61be45e080e1155d2a6637986f915312a4637a86f915222e5a935c67b0cfa320a931c1ef18752a665cf86f30dee32fc0708a98a4bf167c42651d78da61b648eb4e2b8a1201ac330925e99bf498c93585090c5a27c4715926f19be142492d526f8e921d14733c5951ccd38ae31685090dea38ac28d927918aa49bc5138633145549e628d851724ee18c450d4e2b8c5a142437a86f724d2315466586311c563322665cccb0a3a27e2545c6f30dee1be45c789fd01b62a2a93bc5170a36287266fc6f50de61bdc66f86f30df249c47dd8bb6a4eb2a2c06f8a6aa4df49a431a863124dd49ce28b851b1441337e66b8ce90c5e337a938c6f50de632e406f8a3f0c5e28b2937c51b146549b60948021049927c636b86d30db20fdc4f88620a4d71424316926324cf01ac93352698dea1bdc93486330c6a3342934c6f50dee33543188cdca4cf1b4c36c83f309fa11bc215526588ca0f7a931c50901b21bcc37b86f90e522e7c65f80df01c2283454c806b24c307a40b6525f8e8a1264361847b08552a460708a9098ab1d243a284a118a9497628d8a04a4b71b4c3a286d907e6126484284fca4b3037c51f4cb98de61be451a80df179131061f989f188fa13f24bac6f70df226844ba80e113e12a4e37b86f915262e640708cb896cb1bcc37b90631a392a3e37b86f9151e2e540708cb494f71bdc37c8b6514f603846204a198c72286451251038172440a1fdc38107f50eae37b83aaa02f03240134de38dee0cdc80b8de30255495e3b88383110949561c08390a4a715c41eb83789fcf3f9c013488f9bba11f4447525181621ae4915524f8dee1cf42b2874aa14f1c042bd90a6937b1c1c4de8754a49b129438383450afe142c4de524b8ae62a8a01fc03f011949266f6856b0a3e013c1bc435386da0bac1a952478ae60d8a921c319248549163a481bca4870b0c1214d6b8dc235aa920c605116148fe38f8b4507f2009a91ec24b04c93fb62b884309fd70954918419b9f663fac0cd8fec8f8b3eac7d18fad03ea0e6c3e2523b84120a1a91cc39f07cd3f761b58fdc9e6314cc798523793620e0c4cd5235867e26b2758c14703b23aac758523186520e3a2f7c5ef0ee9440e15d910302ed48ae15a82d6a45326944d0857f13610a9e46b82a70419489e066812a821b0104086521b85e2013418847438c063a143fe87430c6d086e302821b07cd22c645883e70022005c3df5219818a04b23e6c1ef0b2e1f342de5215824a05aa75bc0b11d6e018a909c57b0b5d47ce028809704691dd602882348a531dd42944df1845e37c287bcfd3004e03a418845db80d643da1fcc5db07f2189a817c4a50a1a40bc26450cb81fa14ec1be50878dd6374e84384d69b3f374c3aa4c718e7a15a46384c6f84961c8467d847b0c452a9e12583308ab7156c55388d315492a9e33d8a9f045619fc5284aa3a0c20de2550c64f04d9298632782688ab7156c54f88d30cf6)) (q (ReplayFast.packedGroup 6 0x2fc74f852712e50b2e1558683132d06b600081838e8a0e5a01bc0010e8a04e40a481471c2e365c01b83091bb2398201bc0331cf6365c06c86f50e8a1bcc37b86f9173e2f045c780dd14d649142108417211239fc7388f4f0bd20edc65c8e6116fa18bc12d87ef17a5000601986f30dee1be443b8001006e1b543a887e1017e0eec5c789af0272052406e8a6b03063d4c2108db483071bcc37c81ed176e121c241890f0de61be45be87490db2102421084151b4a363c6d68dab1d8e11a427a839b15aa06b46de82cb1b26135c0c18baa877700cc00080370ea21f8405f86f50de60eec7a984211b6a05244f8c67b14590eee00087e112de07b443b8033006e1b543a880bf0dea1bcc4878409084210541dd89f1145a297633a8a3a93e305246d2899b8d6211dc6e243bb80021d443f080bf0e921bcc2308973029236ac6d883bb1b5925ce511848313d9243e36986d91df61ac4487496f8de62a2c06f80e112fd1f863a880010de61bdc4b787e119d203840f48abc8fc31b54297803310ee1b547a98efb0d621f847b4496f8de61bd437c885795522f023f0c47d08f604623a8c87719751b5600086f50de6343433a8d188d6b19ec68e403780021bcc37b86f9006e32fc4f88b9e806f1d1443b86cb006e1ad429792668d6b1b5400088770dea1bcc37b86f9017e1ad477b8da5005a05244d78a2d13fa18bc938889f07ee3bba36ac00110ee00cc36a8f531dee14bc35a80be8dab01ac0008877006602fc35c86ad1e0e3bec00088770e92102c20b8eef08ee11847798eeb07771bcc37c803b07360f9441c86d5089a2df44f680df077502fe37986f70df22f4c92c8ce8806f000443b80331eca3c0c7ac852f0a4e1d4420584171e7a3ca41cd83e503e220e441f81971ed636cc40780371bde06b472d8177017e3dd423e8f6d03a211dc0bf854b1e951d463a286cb0dea1bcc6e0814918a9046e6cc811b1c351ade37b86f90d6e0d0c5388b508d6f1bdc37c8163933626dc070897082331b4c36c8856800321dc36986db0e8a1bdc3a881e90d6e14bc0ae80010c5a1b2c05e897320de2a4c9348631152102f637a86f9172e18d45ce40018ea21adc0b1815d026621dc0008f031eb238d46e080b9017a1f843cd87a3227e203c08c817703aa3dd423e8f6c800321dc65d875103de07a435b852f151e058c0ae81330e8a0e441b581d900661b4c36d86f7081210543278a931caa22ec46188230f0e25bc184897306fe0cdc53d8253101646ac7458e9b1d2a386c6cc82b5039a02e4000496f86d61d2436987450df22e7487985af0b662e842bc848309be337c5b846b78ea221dc0198f531df61adc05c86d30db201ac6dc87e10f46203c0bb890f98823da235bc75110ee1d141c880331df63d4c05c890f00663bec7a986f919761adc5ce490f8066036437b833f12e601ac1bf83831b7205a43f0817b0f361e8c75e912d101e0adc2fb823d059e3b6c0f98293050d1d4643b80330dea243c52e833f12de281465d875092df1bd437c896f16ca26fa52ec90f10ee00cc37c89a114ba266c4b7d26f12dd297618b8e4c921f00cc43b890f1df63d4c3a2839106d61bd437c813902920d0c1a08e311b7229745cb8b5319760e0c5ce8ba10c6a3b5252ec6d30e8a1b6452e84fd081a0fdc3658a991ec9297677d8f530e8a1be423e84fb1ed21b2479b86b102ee2d7c40683291e4236fc75e490f90ee00cc37986f70df2243c2a385b51c9225d41a18b8101ba2972487c6f50df2243c4df8b7f1c9a0cfc5b2ccbb16c9393637c86f5137e32ec715c67b13592dfe37c8343068219d45ae490f8a4e1d141c8836b070625bc0a483430a4e1be465d890f176a2f54489891516fe3d3c54c8e6296ff18b42108b23119636d47268da4921f149c3a486f50dee1be44878bc317222ee431a8e2b082a10846d58db51b4a0edc3588b7f19be3712715c7490df23c0c7ac8dc109061ac420b8b7f1eea337e23b8460921f149c37c90f319be3d3c4878bb099bf18b42108b231b6a1ac46d2490f99761be47a78a9902b2243c731496f8e8a0e4418b836b0dae1b4c37c896f246e32ec4d690f31352193c797496f8e8a0e441c1836b06120c1c4b78cbb1c563c4466f8f4f8dae1b4c797c3f722f13c4665d86f50dae1b4c5158a4111ea23cc51083f31cc618c48bc8a329cc73c0c7ac8b23119639362c191029c571bd4316864f19be28ac5208a330dfa391c2e488bb111a22bc26185ec99bf1bd433d8a2f21e6289a4b7c6f50dee27dc4b78cbb8e8a41425b2c67b138509ee6cc8e9b1c3602cc08dc7e1017a09ec08d4a998dea1be4540cb39177618cc5df4a7181ba29624f8c0df0de628340f48a9892e70cfc5f780e103d229c243bc2db05c21bd433247639b32108474f4597816602c477b43cf817a046a100c1f5048100ce1008a8100660f3c06f89f10a2e14243a487450b2e398c50145978a121b4c36c84c187e613f2100ca8119be00cc10083cf01be27c428b85090dea165c2608a03140a25cc3a8c67b1415130628b80df09821314284875110ee19ec3b1850924ee25cc51948778dea1d8c51347518dea21dc50d86f50ea225cc51548778dfa21da3a8c7490dea1d1433d867d03da1d444f245978b2e2a0401983cf01be27c428b85090dea289451789730cf629022cbc03315020f3c06f89f116ca) (q (ReplayFast.packedGroup 6 0x1adc4134ba1856e2e8235bc4191a8516061f386051f6d0d7602d8fa7017200bc031879b051244b42c08fa3056e07d41ae823d1f720c5c23e84771f6a3ebc45691b503aa07442708f9b130e3e722c0cfa7017200bc03187a50e721e6c14485810bfa262c7dc847d08ee3ed47d78073236a138427684e31f363ecc0ae926d244e0ca47ce8fa9039e1ada2c0c0b9162e3ebc23b8fb90d6216042474c47805e2292620c1311f352f6e23b8fae974309647d14981930210641cd8faa96ff09847d34b7188fa3ed427184211f65214e1cd8ab704363e9c05c86b908ee3ebc2fb88531e112d960598062843721747d984171f560e6c12d8fa1024600f410d8b0384aa3e8a55bc85d1f66105c7d5839b1f721e443568fa704b62a4242ecab7073e3ebc23b8ab7073e3ebc7dc860110ba0fa42718a6490bb1ab4300885c956f2adc7dc860115661ab442ec83f0e6a217255bcab707ca138c562c47d1f692ade7908855107e448423e8fb50b4a2a4c7d3825b1f4209547d18f1b15330e247d44a9381721ae42474a6d9f66105c7d5458182fa2c5c1f48a6d1f5e16045324a918c02048c55991d90c6d211e1cf87b5108e3c845594433827a10ca547c07122852a2e0398a8788d63eba53dc41f1f6e1abc304841d1f661ca431d8895051244b400b41778f7e20340bb47bf8c123c848be801787ce005c741435d81720b147b742878d5e180c15b81f3001e005c0fc8fa505160a44149836105a63e744068f2115663eb423c8fb503a20adc02c87bf229a07cc0fc82931f4a258c143835d241929c60398de494db0e7c7d7839b1f56001c00882bb0172016c3dc873914ca02e4358848f057616947d9841723a23de23c8c1770c020aec35880b9101a20244088f210f221ce455983e90d2e123c1cf857f1f5e299623a8fb493173e9c15d86b10172262c7db87f7149b20fc3d18f511565262e15d80b91ede3e8c35882531f4200bc8ef80629303096412f8fa3235e3e824bdc46d1f6125d605986b11062476a4b9c4d9156e0442364c76d0d3e213423786c892df425c872804d021125b64c889298d0a2792487c683118b1a04581486b8d0226223f7c7ef1b2e04fc70b47ef829a04f46c747e1877627fa3e1cf1710c11d8e39185008ea71d4c3b18a4d01be29123b1c0db01ba2b123a9c98b12da03844c147278aea118236acd432005114e36a900b08a63ec236ac457089a3eba35bc2b923a11ad605987c30bed183e7ba8f3d0c123b1222ec05107bd012e02586f50dee1172087c04f021d11761d1845c8bef113424540978dea1bdc00e80968bd317a430186051e8117a676486011d691706494848a890f405470a43cf92f62a1c06f8a64877726048f18a6c85573184362418d81a6063213dceab1d623aba0eec06b028d06b61e6843c833b129428684c883370154307418b833a066a0b4c2e10fe1052637186ed0c41051e125826a828b105c21e41239f4217a47d5411b8cc646ea071c2271bd502fe07581230a4a05a205ec57107ae3b741ab405f810e0b7c3bd821120e500e601c828520ad00e6013818b241d00de2ec822306ad000606c8001006e00e443886f50dee32dc61d867b197900e60008037007202f419f88c50dea30ec02f8bff0cf6301202fc1ad05b600dc000803901c2231402f8a4f0d062a4202fc74500020e4c1c1837f035a0b6c01b8c3b06d600cc01c8309017a038446280e30266036437a924502de02fc08d8e6100be3a6a08dc6f50dae0974637867b1a1e43cc68340bf9a161a0c58d405f8dea017c39386ad0c6a343c623875317b646aa02fc6f51d4e09846cc805f0396232c33d8d0e817b00dc00086f50de623146868c3b0d6900e601b806b000200dc06c86f50df205b42978b97187619ec5ce4037800200cc3a28037017e04e40a48147068639ec70b8d970306108412d8e7f1cc200e408d84f5210a02f208dc25b1cc2108473f87490e8a1bcc37b85c10a8e13dc20b8e731ce217a41cd821b04aa399205fc0010e8a0e5c37c80bf0dea269c0008c3b1c5502fe01b800100661b5c3698309017e046c3b18e9f1b323a9c12a82db028a18d4318827b0816189a0a2c25501b21d2437a86d30db61bdc37c8a05150a26fc0e1924506660cdc1bf8145007d046e06c87490dea1b4c36d86f70df2096c12e824f1b820b6c08d8a05150a26fc0e1924506660cdc1bf8049011a0516736910c82371b5c36986350c62077413d40bf823600dc19f8309000202fc12e82aa823700b402e8037067e0c2400080331cc23a7c74d8145015e3c2c71e811b0f42489c27a86e71d460b2e2d481cb03cd0aae01686d30db639fc75381451e16093c72d879b1d8a44fc89685f7079e3b8471a82a503fe42244b18332817f00dc19f80010dea1bdc37c862d017e2a144ba86b70c6a18c47a7827b987628ca05fc02d00ba00dc19f8309000203640cb9245017e093c730827b10d642241948e8e817f000406c87490386065c316802d00ba00dc19f80330dea1be413482ab1efe00840f981ff00ca1e6c89f912d079e02fc7328ebd1c3e017c8d181cb1d8102fe2fb823d1cd2028c02f4037800203643a486f50de61be401b89af145a0c244b781c3035a02fc1658e9a817f000401b86f90de626bc18481ad0de6283401980d90df21bcc4d7896f0e92070c37a8a2d0d06265c16e895f0556) (ReplayFast.packedGroup 6 0x39ba130c26104960dda0bcc7bb02f217e21bbc6191f5a09841948fa9024e0cbc0668f9d01a20ddc44a8fb108d611c42378faf05aa3ee47da85590a961d3c67c8d3d09c618047d9841b1f6d0dde30c8fad00b603347ce826106523ea40e7831700de02743dd8179039e027401085f906ee185c7d24637842e3de44c582571b1a18047db4619819a3e7413083291f52073c068832f062e01bc04e847b08e63ee47d7846d08f23ec47da82d50ab222542a5874f12924692130c0d1019e00846e58dc9049a09847d682c18c32187c37842619b92372c06880cf004209340508fb90bfa03347ce809d07c202d47bc863704c207447da847508de3ebc7d882c1131518de05d8021112a02c47d88fa708d611bc12b8faf1f6a3edc1cf854b07ce211c41c8fa51ed6186e7298617869a0a42130cdc91b96028405a8f790bfa01bc6c640b59f72016c1f0806f001e098412c8f9f1f4e3edc0e280b50f761606407869685833eb4126824f0bfa09847d08c471ef10afe31b8fb0822f11cc7d7409d813a02ec15f8fb9058e0b0415d8fa91f4a3e9c8878f0f06c20d341528f9d1f42095c12a8fb71ef21d0c0178fb10c6e2d947d6879b08f211cc08b8fb51ca63eba08fc617023d0afe04e80bb004211ec23e84771f5a3ed47d782bf049a0c5c2c08f9b09da200430bd08f23691606010809d057e09346e58dc9019a034419783291f523a5c5b842bf88f63eb423b8faf073e11f47da809d0176008c00d8dcb1b9217f41f388391ed60afc1a691a71ca6028406a8f9c857f1a842fe84771f5e11f47da847b1f5a027405d802105223e9415f8fa9070e05ec18b889b1f35028630b861a813b3e8c15e8fa500420a441628fb908ee3ebc23d8fad073e11f47da8d931f620af47d282b71f4e0b0c7d480a1013a02ec011801b069a469c1b08f9d0a96394c3e887d51e42047421c8fab1e4a3e840fa8691005e3de420c85809b270b1461fc4711f712e860a88fb296ff11dc7dc4a918b4a22540a891a90f4a1ce42398a908eaf072c8f545838c060b1411f87fd0e721d5c2c1482780ae01644138f9a8827095c2098fb696e30afc7d24b03805e2ade1278fa095232254240845309111f1644a8fa31f5a07d474187fd0e72003c7cf87c51e3a1ab420c8fb684c3098412a862494f73edc31b8fa094db29b412b8fa294db1824428498188ea3eba498c071052a453244ac0b3016e2252481c4051f5908261048290914f02d405888959f3e003c7bc469785761a5a43ec2531f412176399883c90a704fc7cd47f784b209547db8fa705761abc05a87f71ced1a5e35782d68b070b1423c846d08e61a5c7da8fb11f5e02cc5388583091d0fa63008f0d07d11d0e04c846d08e211ac7d68fb91f5e180412a8f79049e311c7d0463d8c0a3d2231bc02f16ca1e9439c87a30e6a02cc2098fb90d5a180424586810c6d104e0178b650f4a1ce405984771f5e1acc61f42cb81660b2a1aec48104b2095c1298f79114e3e84017847b1f5a2d943d086e706ba11f47cf8fb50597053416542b984ae3e9a10bc25504b23e9c3c88fb6824748e47d7401986363e6a007c123001e085c7d680191f6e09447d088531f6209547d38fab073621f210dc46f1f69085e007821704aa3e9a10bc019001e11ec091863d1f523edc7dc86af05720b247d5847908da11cc7da8fb10d8e3ebc231845303ae01cc4988d18801f085c7d9800f08163eb2007c2171f66105c7d5800f1f4600647db860507360f9c790885508e211dc7d88faf04363e9c05c86b90bed085e0078217050f11c47d84217801e00647db885d08f63eb2007c00f0247105c7d980191f6e104c2008fb110ba3eb2007c0191f6e3e8c7dc8603058a085c3a18fb30246096c7d387290c7622548969243047e003c1438fa88e8700647db841d08163ec455b8fac842f3eac00c8fb71f46180c35686af1f623e9c12d8fa11d0a1ff48ce84071f5a0e6c58141239f42048c3a14019881a3eb400c8fa916fe2e8412c8fa313023ee412f8fa108320c6476b8fab0ffa0e6c8ce8b7107c9006631e826104be3e8c7d081f500323e9c15b8ed70ffa46744c08fb916e2085c20c8faa8c7b094412a82591f423e9c7db863d1f5a240c2388fb110a7214c42e8a6c92073ee455b86010d5e3ec4237841d08d63ed47d98faf0e52138c8da91d90c7521f62388fb90d5e2a4231ec46d1f6211ec7dc86ad08f23ed41c48fa70172213c39485a5091e21543ca863d04a21004091484f88163eca349c6050c063eb423d8fb880333e8418b8fa300b20c747cd887d04e2056c1328f9d017604bc20c869300de13847d58fad007a0e6c4278018801f02e47d8847108da3ee453d8fac801b003400789029a331ac483c4ced9f36337e1948fa89977033c8094cb987fa3eca09dc133027604a47cd4c4189c213b46204c5583aa07440e58f9b1f3a3e7c43e835d1ef1249e23e892688670c5c19484331f350c3e1f3830f23b50e9e1d38cec96070f9c3028b0282bf071c0e28f9b1f3a057c27a92268d6f02dc02d807304c23e9c5d086b710aa2a540e581c7038a3ed47cd8f9d019a315478e8c619f66057c8d14c558d62214623e8fb8904f0ca47d146b797423c848da84e122fa1adc0e481c7038a3ea47cd8f9d130e0c5c1948fa31dae097c7d046b79742016c03980b72202214421080b71f66)))) (q (q (ReplayFast.packedGroup 6 0x5fc2108f7880af02847d1811d1f5a005c7cd8057013a18240608a951e4245f412240a1801a3ed442880a101a63de408e8fad1316093c12b8a7a81a7047410b8fac818300347da80b580e62602050c00d02f1006644a846f1f61003605a8f9d01aa034c08e8fad002e3e6c0108dcb1b9213b40068fa301820c5c12680a11f7200644538fa7049e095c12a8fa11f6e3de4017813f07d1006605a8f9d0af200640608317004200347d1824d1b92372c06a80d3014205c47d280711f7217f400b8f9b03aa04747d68057013a1ee431b919d1f623e2c543417191661dc472b40c1801a3e8c00c80171f36075408e8fad09da02d47ce809d0176030483b80711f4a0d8488740c1823a03047d64019801a3e8c08e8fad1f5200640b880c1912a229c7d88fa708e23ee406086010303095c7db41719f5204747d680bb002e3e6c00c88010f9246740068fa303aa13b405a8f9d01a60274010907700220fac2fe8185049a3ee419a88610e3a1d3c49f400d873a04747d681711f72182400b8f9b03aa13b404e80bb0182003483b417182e23e9c00b8f9b03aa04747d684ed013a02ec1bb818520ee0604190823d95323e7a0c2c07317b506061bb80171f36075408e8fad09da027405d818482e3005c7cd81d5023a3eb4276809d0176229c0b88f79001e3e7c0c08185827a312a0c0c02100e23e9414880b51f3a04747d680171f3602ec1a683611f520c844008181113105c645380171f3602740ea8170816b02d47dc8377016a3ee400b8f9b039a01bc08e8fad00ae027423b847d0f723ebc7da919d073e13b41f240b5823a3eb405a8fa30c12005c7cd8185063a03020c2c0171f3602d47d1831d023a3eb400b8f9b039a027403780570f7246743dd9121016a3e8c3048244818304747d680171f3602ec44a8fb108de11ac7da889b1f5d02d608e8fad002e3e6c05d8021016a030444a88a71f623e9c238846f049a11ac7dc8fb5062e095c7d78fb70c02226a060c0c11f7201bc00b8f9b039a027402b80b522c2423408e8fad0176008412683170c6e20040bcc21b1f61030603780171f36073404e8057016a4584846811d1f5a02ec010824d062e08f205ac16f04c2005c7cd81cd00de04747d68057013a03040c280b504a63de48808fa10f3604fc8db40c1850e03047d3816f04c2005c7cd81cd00de04747d68057013a18dc3dd8fb9101e184c7db86b905ad03060b78261002e3e6c0e6806f023a3eb404e80c11f62093c31b82551f423ee42098f78818305bc0bc826100de04747d680171f36027423784711f6a0614060841f071209ea130c11d002e229c1bb8fa704ae06120bcc2611f6e05e445382b882f33ea400c81791f4a0b041a6910e8583005c7cd806f039a027402b889282f3005c7cd806f039a027402b817884c33ea400b811d02de18b40c283771f3607340378fad00ae027405d9161211a006411ec8011589061684f81490c421bac06b411d847a047400c8fa8823b005c7cd80571b92372c13083511f460b047ce81cd013a01bc21f91651ed6187430f823d062e02ec21c834d023a061221fc89512f510e61c3847922450b0606980d505810e7600b831d1f350d4600b8f9b063a08f2130c23d062e005c7cd8021049a0c747d1423d802e3e6c02b809d017611e4239846d08f63ed47d78fb11f72075403988950f7241dc39c84e51f660ff42048fab1f6e1ab42fb41e187fe3eda0bfc17f00c5071644b817f800a08f200cc0170031047623c84731f6a152c7d7401784c23e8c0bf80171f4a01640668f9d00de02740e28fad08f211cc23d8fb51f5e3ee40e8854b115a19b43dc879b023a0d420e2c2611f4605fc00b8fa500b203347ce806f013a07147dc847d08ee3ed47d781d10a960e7c3dc811d0cd610fa0e2c1f9019a3e7404e8e830c121ff4547919d03a20f9c7da839f130105fe0bf8fa904c20334068889506ee3ec4237846b05aa07147bc80b1015e3e9c0e7c3891f3d07167ce88951f6211ac7d7846f1f6a152c2368fb9001e06ec0e2841f0c4907160078f9f1f4622547d8846d1f5a182454d81e1092e349200bc2611f4603347ce809d002e07440e28fb51f3e11f423c800f1f723eb47b78f78802f09847d18059019a3e74037809d22c21eec54a87d322423c840e78fb9073a11cc7d68609002d0e760668f9d00de02741308fa300b245843e981cf1f722a5479080bb00423ebc148834d1ca63ed423c8fad0c1248e21a8c43f073e0e747d68fab08020ff47bc8ba123b5073e05d802108fa11dc7da861b1f5d05fe0668f9d019e02ec010836b02fe073c3e9847d08ee3ed47d78e5306a215620e7c17f06ee03347ce81cf04c23e8c02c806f013a45821bbc895050d05fe0668f9d039e0dac1308fa3019e02ec0108fb906ee22547d8846d08de11ac7d68fb51f5e1d3c2a5843909c63ecc0bf88490f6a15662ac8fa482ff22547d8846f1f6a11ac7d7854b0fa61ccc0bf858b032e168c0f08f771f3d10e66e1885d0b1d0dde7dc80cd1f3a01bc04e81cf04c23e8c02c87b9023a17e47da83770c12180c7d68fb708e610147d783ff1f62152c21c8faa8bf309847d18059019a3e74037809d039e2a5479087bb224211e47d686090632091640e824486ef03347ce836b04c23e8c067809d004215647d2831906ed15661b2829086ef073c02c806f223a) (ReplayFast.packedGroup 6 0x16e7db805b07ea3eb202dc5fd001e3de400286b9114e1e447dc84771f5e2c5c41f880f24a20b647d282931e1d015e02b8fad000a0b240078f7913160d747dc4057800a229c0078f7904a611e47d08fb5005e11ec7dc86b1013a10247d94005800a3ec47d3806500ad00167d38057000a10147db4057800a015c7d68fb7001e3de412e82571f423e8c017805b1f723a143fe912d233a1e6c7858f9f16ca3ec4237846b1f6a3ebc7c58dc301a63e6a02dc00f1ef200bc006847108fa3ec47da8895113e310418b805a80af026402b8fac813325ec032c00501323eda02bc00500ae3e8c0328fb1001e3de47db825d1f4200bc5368b651f6a1e6c3d0912d0dce3c6c165823c813b16944188b64813311e47da83ff1f5610247d9800f15223de2032cfb708e23ee4304890280af0604002c00f1ef200140328fa3049e3e8402b8fad0c023ee423882be80af003c02b8f7880cb1a4c002405b840200bc3e3400580b63ee4002809d1f450016002805b1f72003c7bc800d07ea3eb40918fb108d611bc3a18faf1f6a0e7c559919d0f4a02641278fa1005e02d403280a1026604a204cc00f1ef20e7c559883d1d1a01cc18b81711b1a02640504123912a02d455b40a3a33a1e945b24005801e3de40518fa3049e3e8400280b51f5a015e23681411f6100160078f7901420014099926d0652015c7d440b5801e3de401788a51f5e11ac15f40a380b63ee404ec2c5001e3de404e85f31f5a11b423c84731f623ed47d786ad14e2160c0e881d703f23e747d48fa506c236240fa8fa0813b003c7bc800d01420274002883f0266448440d812880b7003c7bc84711f6211dc7d7847b1f5a2c5c8ce87a5107e4484790807308fa3ed444a805b1f46018c0078b031ef1016e0078f79001a36ec31e91db1f520c5c09d81ce801f003c44a8fb1080e3eb402d8fa704b63e8412a8fa3029e3edc00788951f6211c47dc86031d0a1ff48ce846b0245003e02d8fa704b63e8412a8fa303ea053c7db800f1f3e003405a80a31b260b1416182bd1f623ee47d48fa508f611dc23e86931f5a3ebc7da839f0b520f9c41e883f0e6644841208317188216342c4874d0a9622cc7ce40b5829e3edc02d8fa704aa3e8c0078f9f016a3ee423d847d1f5a3ed430281cb116102d60a78fb700b63e9c12a8fa300b2096c7d0800f1f3e180c742917d016a2a540e58fb508de057c23c8fb10f8a3eca05acfb71f46180c343807302b23ebc239862480b702d47d884071f5a02d47d8805b114e053c7db800f1f3e2a2c2388fb90d5e0aec0bf88092202072c10d40b5801e3e7c05a8fa302ee3e6c0e3813d038a06147d641c5829e3edc35c88a7001e3e7c0e281e70fca1fa487d880f24563e5c16c86971f4a3ea41498fb9040a41ac4b184331f3907160078f9f0b56213a0c2c00f1f3e05dc7cd813d038e229c0a78fb70f223ee40c285a9158906160f387eb152505de0078f9f016a3e8c0a78fb70d7200340bb806b02520ca47d481851f2d02d60a78fb70d720adc05a8f9b02ee05fc0c2c8110e722a4a0bfc8a705ad02d615b88a7029e3edc0078f9f038e02d49208fac816b02d408b800f1f3e071c0a78fb7114e0adc02c8504822f01cc08b40b5801e3e7c2d48fb5016a003c7cf81c7056e01640a78fb70d72229c885414f801e3e7c206841f1f5a3ec435b8faf029e3e7c0e58a64829f053c2068fac82ef003c7cf800d0b5216ac6308fb4829f10840078f9f0d6e3ebc44a8fb30b56053c12c81e71f461f943df8b7e81833eb47d182b700b6225400681771f7211dc23e8faf1f6a01cc1cf817f11621eec8808a950c0a44843cd8f211f6e0f9462084e3062e03047d9417f801a072c0ea8f9f1f36003c0698f79236a20fc8ce91210f4a0dc48ed417985923ee423b8faf08fa3ed41cf807303e6016c44a800d046e07f41028fa11f4a0ad414a817912621eec54a8c030d72201479081f707ca0f9c3378c4109d613a427688a91f360d3c66f417982e23152014cfa70d72229c23d84731f723ebc01481fd040a3e843c28fa4805311cc7d7807308f23ed423d8fb9114e0034126817100523de40078f9f0fee3fac7cd417183aa075c676402980aa01cc15d8d1923a2350c01483a1004d050623c8fb5112a093c7d0802f08f611cc7dc8faf04ae3edc35680630d6a1e947d58739091e169465c411d840e0c9c12640d5856e229c006913322fa476c0e2813302820c5c09440af9526078204cc32906f63ea2002c0af1f3e229c7d388951f620264238846d08de02747dc8fad1f6a20fc300912101a60fa4002802f047e3e841278fa281a7003427084e3025605747d940a1912a3ec410d88531f3622547d8846d1f5a027441e919d211a1e9476f800300c9015e02b8fa3112a3ec42388fb90c06490c3fe919d013b22547d884711f7211b47d6846b15660e7c7d74057914e3e9c44a8fb1013211c4237846d08d63ee47da8fad1f5e1d3c300839f156620fc39b86990cda3e9410282db051500663ff805700323e9202bc2b9040a01cc16488a700ae094c82e8329104e3e6c88081cd1f3a0acc4b14057851217f430a92391f59006633682b903ee21f200bc1cb115900360068fb5003204747d680171f3602847d1800d1f6a027402b81c71f3e003c23e8f791ede3ee202bc0171f3602847d1831d001a3ed402b88508183)) (q (ReplayFast.packedGroup 6 0xeec3f08a8d01b62e4206bc12701ad08060ba82008a9f08741148026828305044f980e1134514d625685348a970a74869450583b2068a27bc4f724ea037406d8b8e89ef27f44bf80e1135d13d633d8b7a89d7196462e44e9984a19d461744e389c628ac33a8a3889cb021408344e38cf619cc51442ad84ae443c15644c193ca19ec4f54499910e098a247cde1061512265df913d1ad911de89e8bbe88cf0cfc0ab40cf819e04c2104c6e30dd21bbc104443f89521614277443995fa3522219c0eb01f6009a0e5c7050395018638f8060819b0bf40664413845e31b2206c70723a510162f088f086a714ec1a942c38efa0b0a1fcc77b249d09f6108827c8407080c2f743eb8e3e0fe2147c725051d081e3b7820687d312b492443cf8a6e25421dec0c71c950e8600d87ec873b159c810428f8dfa0a3a00ac56d00290df63b685fa86ef013486f404f820e042c0278d2c865f0cbc1d4437189321a741fa916886bb0404077836686ab15b424d883286a315cc07b853b18cd0d3e32785da82af055c1b842df8b92174c1de42ab8e3613020e2c7711539055e1558bbd02ae194c0e288250036022c85f9180855719848f78185a32211c40c241578ef6055c5d982ab0af20b7c5cd835d0afe15ec5e88ba71cb237742b48bc516ba3b8c5de85c90e1a15a4638924f23162f3c5c58b6d094a0bac768917a85bf0aac2bc877b02ae2ecc1aa8bd10afa2e9c39e8f430ad20b7c8b78ad085bf23248d642ab85be2e6c1a782ab06a220945bc43518d0a2b421a7c157176615845e785170a3a369a155c2df17360d541a78bd102ae2ecc37e82ab06a20dac316839510421caa1aac71b24bd0b7e1ae91c906d60b7c5e7870105560e0c5ae835506820dda1aacad123021a0c2ba8ee317790aae0ab8bb317a2232c31682aa85bf0d740ab8bb306aa0b7c5e887070cba0d4216fc2df0e221b221aad1c902ae067c8cf836b06ba055c5d98bd1068a0d54752838686f716744264377935607a455d4371979a39e433f867d0cb62b448838b7886c30b6c1c7435d82ae2ecc2888513179e210c4d543558c5a2b445e888d10d061ef45de8e470ca22f3a1a9c0fb07a60df2155c2e10ef643c41554351a322061434384810d7d0aae2d7887f20ce0aaa1a7c561179d0d3633187ac86731df42b7894a864f196c0e2432187820de216bcbe10e550b2e2b790b48593196c86142c584560b0632d81ac82af0afc5e6867d16f219fc5688e79058244a40ab42c1857e2f3433e82c10ada2de2161c56f10f50b0615f8ee51cf109861308534857f19840b4415794ce1cfc39e815716da05d45d342bd8ef215b48d842b985b645da15ad05d05dd068e07081a2850f0a1c6bc868f1afd0a1e345868d1ae909ee6be8d850d12360a0e5c5cf0d1e18320e4c1cb0392232a13bc3cd120909ce2b8837884c316ec13985be84b3140c0628c8e849f0b9c1854245849a098a120c03f02c905461c18150847f0dfc17c8c4e847b03d443842378ee2495210dc6692331085e27a812e840f1c642cc86a109bd08163b18e41024e351a100d0e9119e208c3fa86cf06a907d67ca84511f2507ce70c901a83cf0074010810883c30f3c0f080dd01c226a20f0c9f901b62e220ebc77d1cb90756065912a80c314bc03041d199221a1459541cf8afa373c2a741cd95fa35720e3c06b154103361bf9189019a0cd20e2d0ed24062c7c71d9220830b1dec16f86ca83031754321922282ff1d1c2344179a43621120bbc3f702e3092c7eb415f87ee3a720a8c2f10ff221120a7c14f01ba037c534414f9512036c5c6414182822a0c06d8b828283037406f8a5e823f3bc408f851b0a3a32d209dd2771995003e0078fd51f920a547e8411f9de2047c6814123893641fa08fcef10a3232fa08bc117144627f42858a0c822f045c5ba89f4822f145c7e540d581aa404409f8f9081ab053409e8f8e81a729041a18bd481831ddc75291cf04ae0e4205ac4ad24a502be1e58fec81471b7c43140a189522c9a04ec27706a502662528df880cb1d1c044846680b71bb436f833280af08ac80e40299dea050c0a88f268033105c70e400f801e411414d9038801f0a7c14b9036801b3a240ca400583fa0e9a001c00f1ef2003400280191f5a00a47d8805708f211ec7da8fb9039607547cf8f9b00b6000c71b8fb30b4a25d2001c05700323eb423c8fb503aa000c7cd405b80ae00647d684791f6a07547cd800f1ef200340998151025613dc7d9400380523ec400c8fad00063e8c00288a7001e3de427b84fb1f663ed42d2847301aa3ebc42a8489015e350a02bc0191f5a00140018fa3056e003c7bc88a700aa015c08b8a9480af003c7bc800500063e8c0148fb12266015c7d580191f5a0ff406a405780622d92014c01908da3eb200cc0031f4600647d88029000a0adc0078f79114e17ca014c609187d00661f080050182000e0018fb108d63ebc01480191f5900a6001897a8033000c7d8821b00e6000c7d88005114e003c7bc80291f6e11c47dc82bb00324744017887c8033003c7bc800d02e2075c0ea8fa91f360064094879b067100a600288a7001e3de42388fb90b022932001c005114e0b240078f7900aa015c7db86b900b600a47d687911f7205e423e8477049a3ed47d7831702e201cc0018f9b06521edc7d4400389da047c8da80030145) (q (ReplayFast.packedGroup 6 0x25bc10f81d50403081409380cd0af2164419a8c63040234ca13fc04f04fe0e820bac04f074218cc22781750c6e289c34c856b148631ec1e085dd01e303c43ea46998c6620ec6b28a270a4e065c391834317760bc4422817921ca25bc10f81d50046049c06682050fa21f0c62f85791a5e08061b582008c03149c03581ef2429113e319804f074205d4555827f8a4e0b0a0bac04f0742149c1fb862d0fd205dc23e9104809f013c13f804f1a1618dc515851502ea35842278aad07421a64699860110b61aec66a8343177e21140bc90e501e2087c83087d507823e22300c5850e02419c8578ecb0c0210fa34cca2b0ac61cf41a18c4d177d18de2e183a087170ea42144175809e05d413fc88f1add05d60278d0b02ea113c556827f14561454390824b16aa0e2c3fe8bbe84ff28ac31b873d0e421be4178817921ca09fc12587fc8b0f03c40134175911e013c1d0877d03de487c6318d0b089e2ab46b781ef0efa15040ba8d330b0a161c10045dd86862eea027c633009e0e842e18a2706861fb22e1c62d03de150424b91f508f2170a027c88f0e420e84027824b16aa0ddc3fe87f282eb158c646404f889e0e843f591f704961c845aa87fd009e204440485dd174a05d45b545dda3ee0e2c28a8a1313a605d60ba86e4871747dc1c5836b0bba0d0c34c8a12871747dc3808aa702260d0c50989d30b0a05d45a4404f8e42092c5aa87fd0e021cf42b1804f02162a1440488110ef20dac24b838b134e2e1c35d885b0d4e38021c5c6b30715206e1a189f68d67145428689f6871747dc316834313a627dc173848f041e1acc91e8e0907151de639e824b0e422a9c199805b0db61de2408ca63068625e2404d14917851fae1bb83a08dcb1a9c11943778e42092c35a81ef0c5a2d543ff854100d61bac37286d704d20ddc0b6404f8ac61cf437b853318a6013c063908701911ad617e90aa889f223c35a83a10fd6342c6b7877d03da1fec515839305860dac299849719aa39241a18579177e43a4178844f11a11fae319877d03da0e5c16d87ea900b18dc51547fb8a820b0a35ac3a1092e0fd4724847d02e100368fb800d07d71c8487382f10c5a439435a884504961fec19b83eb0255200603580f70a7649823f9ca0506862e5a2eec34313a50036125872103d218b4035814704d20b6c3ff86eb0dca1bb436b85dd066e1fcc7bf812101e600323ffc62d18dd1ca6077836287430e843948d4f0c6647dc6a547298ffe0e843948bbf17ae1992394c72905f20d0c515837f111e313c8c38d6f0cd235843328d6705b647ec1c788d503b248123ffc3a10ce647dc6af43a187421fe6390824b16aa1fe43fec2f121ca41f43ea47f99cf218b41a184e300d61fe21d0c3a10fb319cc6af43a198c618b43ec872104962d543fc806b00d228ac78b8343066e2efc5eb884507421f523fcc1470fef0b6c33247d98e5218b46b087f70cca2f5c5df8d6f1a9e359c1a18a2b00d61f648fd88cf11aa20543c386650b5e0b6c0ec826b04da48c40b2820f01b2093a3fbd2570cc91fb65dd8bd70fd719fc59b47e9849648ba3f0c6b30d4e454a247c4a501c2123c26447d99ade15e42be8669119a34ca3eacc3310891f4e2a7923c84c312b42b582608a6b147c29a42619bda147c13047d18b2212d238ec2db06731df470242c383da0ce4161437b8e3a0dea3e4c86f0aa51f1e2b890908f8b15cc62984d9096644ba3dec77107122a720fac1f51da6113422b8f7c854b0bcc1779097046e0a9484d444f894a1434227448d90b212323ddcec708d6347a2f3c5e30bce37f23dcc5991c91054638e81508f6f1e1c7ad47b581221a723d2c0e910d11e7e1c18efc8f230f1413940ed81fe03b23c2c0c502551de665d812a83eb07d47bd476f8686055a3b6c77d1c511d8e3be88a285db0bb4457474f8a22429a3a1c70906da1f72177c2f305dd1ce62bb874a8e6f1594497473389da3fda388c415086d1b9e04382b28d9f040c83692468d9315ac2dd42df8ba20b7a35fc4af20c91a4e3cf86ef0d7e1a4a120c98704811a4e1a990f707821a4a35fc2f50f3d136e32b83d10a72136c3a38da28d7703740ce46b7960a2c4c2868b068d6b008c87287fb10891ab635686b92099186e8a7861b17451a7603b80028b53448c1c340178b52005a34cc17515f51a5e2b5843086c741841b1411f8d763f9a08bc11f022d05261f881488d27418486544bd897a1a4a030c061096e4442349c4bb004d07ce70c81f31f7a115c80f44d181963cea25fc4d1097d19be32c91ba8cdb418c6ad8d1d0a1633a2335d05d04c519a66a78d0b0afe35ba31ec6811ad918de1a18bbe8c4b1a045154621844e0c5230fc50d19a50d7e03787d8802f02dc00b91bc831b0d7c0c6461b977216145ca4619a412354a30bc6f710590bbe1c082ee8c07010480b44b5896a14022fdcb3d0cf62d2a2fcc14f12fa03844d645f78bee17e44e2850d137117e6287851b180d17de4db8bef0a2a2fe22f9d0550d5e4122143cd7d1b0a18bc6b841bb95ca2b5419e8996801b00340dd427b850e09ea2f7c4651df211822e9c6610fe116ae03584248b4b12cc08344e5896613922d1d2530dd60d5a2c7c53b015d152e2a588ba8b1b145c869458b8c96322a2c4c14114bd0b7611582dd087a471422f82b28b0719cc2c0c67716f5156633981568777) (ReplayFast.packedGroup 6 0x18cc00685dd1841164622f83710c6a003487e86732365117e1b8863308be164223bc4770c322fca23bc5170a222fba22fc169103a015c655437188ee117c0b4800d0c5a208c5af8831079a06b411882c506e2338a418c82302ae05a42c1482388ee208c87e85dd858a1772411c169001a0cfc5f58677185d201e29d8c4888ef05a473c800d02d2201c23b45dd82d2003422786331065117e41188310c5a06b40b490fd08be00342ee905f1067364433c8ab89063117c0b48caa905b03840ce48278a2e14345ca482382d2117c33246238c462b4a410cae30d0a2faa22fc8210592117c85f482189222072403c169001a201a2d4c46f08e216a240ec1691e6920465da8517171920261e882c882d705b4062816a900f19d46c847ff8a4231423fec3d108791fe61e584688fdb41841908107004e0f041b143218a76136429d832108651b961fb923e83b733bc0ed469fa0ba0aba30cc50d17f910b62038c3c87bf10ac21683f107bd099e89a826685d3007410e918c82d30ba40b4869f0dc904768c7811c86e301ac30c416982d2201c0b4819f001a1f0a0b4c62d02d20dc22a6c4730a991fae03587e886e30dc4006862d18761fa403581f08fd30b843e9c26d1e0209aa0c6c18d0223044418846cf82061b3c18883d307823f4a3e1c387239103b67e980ed06211de63bc8adf0cea2b823bcc6790d06308a3afc2a3070d0dc61b886f080b71d7c02d46f1904a3272372c62d1081057e38f815e866b0cd415746c598420cfc5dd46c38d860cfc67146c396be0d0c4e142418ae6434407b81e9038609040de46bf820a0c4235dc0e10005175e0f6819e81930324084444f8bae113a359c5911ae619dc653469987ae42822f1cf89087a12c42c0c4b30441077e1e8806b0a76393a006c00d23f2077c2f1855883bf00348fc800d03be178c0ab8699079a160234cc15705921802311c68516f5180633c8ad28bc7178c30086330b2218cc00682c50bad178e1a181df001a18b431185c30456178a311c62303be003434c86a7845632aa34cc1df0c5a38bc31bc2db1955188e035800d0c5a06b416283cd0462124430cc42708e61c9c04484628c0300343168721049644dc23d8e9c8bcf0b6c3b145e3947219dc0d689ea8bbb18cc2ebc6730cfe2d022e1ca390cf226522c8c6730cfa32922c3d273199a14744fd42218462088401344ef83de05b21aec49106ba109a227cd730cf22d0a1f5c5170a1a32021e2c47b0d850e862978346870b325428b913886ef19dc0ab435d88e6118a19ad17f05610cbe8ee846285d318b40c240b58a4a02d205fc0bf004d0b46359925d196d0a662ef8e2c84ff12942bf89bd12221f7406c81131d75080e1e08e1c84032f2c1a18a36811b006c046401383de004a006c00d03bf18b42eb41db8c32348a0e9ce750661073e50c83430c3501061e9842d008210c20d3d185119d05e622d87490de105d60ae8336823b37dc6644105820a161a078c0a909b20de41e28432815315c4258906108660f64218405b8e8e1b12027c04f1a0a1474507404f8a222c2a006c7f9009e18c431a800d015218b429783f30f8211bc8fa400d809e18d4318800d00b6170c054c0a90c6218d4078405b80b61c841258b550ffa39e202dc34309c60ddc006c04f0c6218d400680a9009e18c431a800d00b603c61a18a3280b7013c3188635001a3554688805b01532ce45eb80a880b7013c31a86310e4a03c455a806b02661444380805b24d2337429d8299023a05d463491890d7e1d743408ca882eb076428887010e4a013c31a863105ce223c6bd857f0b5e220434085e3115e326c251875c823b14ec035862d02da05ac07d80eb02ea18b4123811d004e0f04197842882eb09ac16d80a98d062d0a02dc159062e1294070805b128631a442d88652312419c857878b02de223c0d381a31af602a40ed857f1e3e10342f384f1058e0ba489340f18a221c04318863512ba05648738b39111e20046bd8cdd0afe129402d8c6906fe4624748816f1a760e1457d8b49039e08cc52a83b703a602dc16391c2801b013c31a81750e42092c5aa817916aa092c027863502ea1c84100800d16aa092c027863502ea03c4390862d0e02223c3fe84e303be0d0c5ea857f0fba1a0c1b58ad31a620b6c3e941798ffa05e2100ca0b0ffa0d0c5ce417596aa1c8412586b50c5a01ac134854f18661ffc10183f502e2034e238842680b70b9c2f3400d8e42013c31a824b16aa003406987fd00b625f41a18a6880b71c841258b550ffa47dc31a80f10c5a05e402d86f70ae605d400582011bc60cdc199835d244e0e340de42018ae61bbc78b83d3164905e65da83431441016e37e87210c6a18b40bc8b8d173a12942bf82010dda016c19b836b02264932100c6fd0e4233ec31183e10d0e13bc1688eca82f318d41a189d9141627ec17384a50bcd05d62b9824b0e4218b40b886230dd60d7426c83fd248d034e006804f0c6a034c4478abe81a7013c31a83eb111e034a078c0f11a02145451040f18a3a1444505400d84961c8402786350d6a00345528a97111e2afc3ff86eb0dda0d9c02d833706a60dac089924d1511013e1d0804f0e4605d4293827f155a20ec6b7860102f215ac2568a4318f60fa41e08f1701e2041c010820082f328ac556883b1ade149c3918343177e0bc4422817921ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc0768fd30a8e03d418880c90bbe193c072849107ea10aa072c09f07be11b4214409182d203a40e28149044e087c14582ef10ce0244367854707da16a41d383bf032502460b480e90292089c10f828b05de219c07a818f0a8e02441df849107da1092048c149045a008c0c7810902d204b407488670a8e089c10f828b05de03d40148117038a063418180910ebe1ef412e80e5031601844bf418f81d20524113821f05160bbc07a83670782063c18886ed0ebe09741f68619084d063e1e080e90ee21cec37c830d07521d2c26983a7085216dc87f416981d2052410f822d045e1be40b480271fa612e48ab844f0bbd05a60748023096e04a428340f584b61d7a074c0e906b21db493180150e3a212407a40e986b203a46428169181220741f882a308b2008c179909d031e082464e427d8cc21fa2104c44500c903a61ac820921ca03a44228bd705e2439c8fc806b0cca19841708c3b239209f4135816106560e2a104c20906b20ef421686648c6b325c28b8c7c80cb0efc03245db8bb618cc31a8d648c43366c69b43bd80d619841de87e888731a7c131435988720afc1ac8c59082718843324359836e104a082c56b020a0d9c1ac441388721be484b86ef0dd21b8c37682f5082633d40648069108d214e33c8a3a8fab0efc24883ed074d074e12e825303a60e3a1d3c42304be10921c5c21f0df21f541d3838a887310e441281938292089c1178c9c80cb0194248819308c521461fa8422909f1a0c5a6463d8c7a32c2418c747106121261178838907f28dc503891113f120e641c867f0cfa19ec57c483990722cec3428c9e90731a043418afe8f87286c3178a1c8d3720f44ca45fb8bf619fc3418d6c887305240dbc22f044e19920a4c6f9108a0a8c18a90970dd21b8c37682f51092180c0db82e10cc2099412687c30d3605220dbc315212e1ba442282a3107210e43b883970ebe06dc622482b877e11041d8443990720a8c41f882b226a09920e6cafd039a10e42bd8d20905720fc41c8315212e211442480690dde0a8c210841910563f640da8387071d20ae418882b0e8e0de241fc83f212d21363398d749093211c170866104d9211e84b884505ea20e413682630c9e0932421c67514592106238842a907f0a04332483d8cfe1a0c515483b88de109241cd09705021fda283c3f30b3e141a2dec5950b7909f63748311212e0134113808905c209f48e4405b8ef6016a3afc1f1072e0e3c3b883868dab2abc69a8c652182335a229c4530daa400207ac8450ebd01160f480f50089064e46b81928d7f3f4c35f45b78b6e07c2022c04507250b5622382d482cb28e433f8992808b0c44022816490670934135483183e20e5a0f3c1e720b2412c35890528fa343548a5452b8e4614ac09287d08bc7196c1e885e2817b02f41eb8571228e01241b180370111208e035849b1045209e0ea83a090471094239846086af02f41ab80eb01f62c7a40fd1e717e9044643681108ffb31dc2888c728fb3209c5c0851117091f3601b80a924a51e961eb9253242202a23ccc66118911b1e2488460835b194c0d646b3933e145c4d246ad878e0e72353cc7909063322325c10101de2c7a322cec72106380a2fcc05704560abc82e865b04c9053e2fc814f13f512fe32a843c850b41841428e98885b196c6f842818cb60a021f8c2f307e1107e20f842c85bb195416e443f8e0e10fa1d2c6530ff9057e321815e85971df416540a38cae028a192c3a5097d033e3bb8884808b0c940674019808a0062318ccf712e5187e88c923a8be714ac3e645918c9e42f2274c4e90cf61642096d21921d604b2227c209089e19146f8444f8de219921dec64b05c20ef43e14413820a3e221dec69b1cb211bc36340e5a05a403481980e51f310dc67e9863086cf1bbc25984b110d104161e983c1020a418479842f784560b6c13641e78d5a17ca07fc0ff03cd099e2a0836682d330240cf40e393f60674505406181c605a400680e30c6a01842c842259b5e089207cc68b0819018603080e30ce6119a030c2f704ce03e4006806084cf038c31a82670ce60d0451442f784ce1f64071426781c605a631681690c66099c87e86a71d9d099e35982c5089d038e0b4800d01c60dc427440e3882605a413383710cca038c19f8e7880c322f417b80f500d607a403080cf02c90dc6133841302d200340f4806b064e039c7c18f8d077a06f43a385750c6e0e5a133c1690c3e0dc4209806b0c5a099a318d0f7004221a2133c6651812089c16d82668c3f18b46f883708bb735bc3188d7a887715040f7806b103d104e00681690826176c2714413882605a4006843b246a270a21dc169001a0d041a18b5e882718b46f842818dda0bd417b8e3b087503fe62c8799082603fc14041e798b21e6420981e705ee38ea104c6f9044e0b6c60488c704120aba2edc34109d10fc63d2845886cf07bc40f40f986e203e42ea862d030210ec3cc828187863f4a030c62d0bb61c7c1fb8b45103a01841b384711e0903e61b881690c3e01ac3168f350cca231c31082f501f243dc1f882808c3f0dc40b4861e903b08b46db461f9e6a199446386210dde1bb417a82f701f2009c1f883bf0c3311ac1d845dd8a822b9a0c0c231030116463398c22802b1df40f7801488bf187c65e851b14150dc61b88559067e164422f83710c6a) (ReplayFast.packedGroup 6 0x71a2c6c49f0ada110c2f7419994d22ea45c68bb50a2e16342be8dd7033216ba2f9c01f0be60cfc340867517d117ce33a81568bbf19840c2455582d63cea2a5c2470aa910e6070854b1c8d071e0e384388bb719240c2419395020cfc0c94435886a3f7a2e1c34313c911de19f84768b6f0cfc4d942098cf608220c9c00d032516c65668343132112c616d9172893319f45f3444f8d0219ec31a42c9849612620bdc17b006a3cd20bdc17b047b0b843308e2e82f705ec11e80350a3905ee11e817b006a0d0c1648044847b00d400f844f003e05ec01a84b1059208f2258c17b003e0b24260444f86ce113a1f8c0e1205d05ee0bd80350e3a0fc441c449980d629821f8d26302f70afc25888450efa00d41f8925705b6221427a836b06fe05ec24c851d8686008a24cc36717862eec5cb8bbf134e1454879417b8efa221416d85270b2a0fcc27f817b09323f62280c08f0005136e26d823c87d31a1456641d58a6615ac391853507d230b41e08107004216540ea44f58c9e48f226dc343008913063418681158512f600f86c289630fc438e801f057e00d44df867b0d85113e5df867d16ed10b61a083430a2a2d4a1f8c2bf006a20e21efc3410686146c5a841518bc205421e1c4b10f21028e05184da84ff1c1c13f43a9816e1d5a0efc65b03bd05e639e8178855b094c1564141832e050200cc3c100310e1633087ea86cf1a0427a43478d0219ec65942c983e22aea133c2670a221474504428d93ca29f41868c82847b2b343428b768417458c8dc845a808b25b4022886a83cb044c14541278e46049c25c834682970a44157414583d20e5a0a1c6eb0c96491a01ac03507be196c21682c905722ccc22783c3097904ee26984971c92164c0464035847a00d41ef87250286142409d81e50a02045a09dc3df111e050c01a801f00c20514085813b0cb643242c386a3041640f4807814b06121aca105c0e50d1a1a241b34145806a050c32d806b05ee0e120a1c143003e018486486370cb60514136917109810796321806b075244da0a1d0c90cb601ac17b8caa806b08f480e90c90c6e0f7c0f2837f07e2007c1ef820b03ca0e0c19c810b21921a8c1bf80610bc20a3432d8265011e003c0bd87531fd2403c0018ffb1fe63ff40a182bb006a1e4c2d8899883cb079416d8cab0a0f0b8417a420b847a141c16d820a8a0f32ac170820a885b4324655420b87be141c2db842d055e0a4410585d90e2116de17a8caa828b196c0a2826c8a0f0f7c283842d07e30abc1f884370bb20a42283c01f00c20ce4260c65b04ca023c78784c08a03092c0af4429895e1594214442d8efa4572046c195011a10b2269c1ed0ade390a260c10b208e40ec7f0900d05361d4a25ecb33052112de25685250e4604941a3444f86fe447a21ec37f052110b60f68bdc885318c46e942019c8e3954100441383d248521f8cf3905650f7e1ef83ed85b617e21efc3df24490eae39d83aa87bf007c19f918087571dc41d543d587be20821e1c3d50786200a1dec3bd0c450f7e33f867d15b10ef633e867f1585032616d80c8875311ec420438b867e2da21b8c7250e5e2d8a1b3c51b14790d668e08ae10cfe30ba18ac6810d062b62186c51322950b5e63f8077161d05962e1867302c90a2e38082d685070a2c14142f58ca61fc2179c2090cfa324a178d1751ad10bbe65386811ac10a1e1438c9885ab456466b42a58d0219ec5f542a38546301c3858c2a85471c343878d1285170a2c28e851113190a2e4c7851516250a1e2858c888503194c1be421f843e2c0433e8b4a84fb09f44ca867d131109f6342867f13d5099e67f8515143d062e088818a84bb3f8c7e241b1897a11144558d15036211bc6fd42458e0e1c14683423d87a2196c21e422f9a1a335c4a18d50845b2d1c33a8b3c844f1cdc20a8c52843f1a1433f8cb083ab009c0ea80c50a0108266a78681192d081e3708e0c838b1c0437f8d06836f1a0c5714193984a18cc610418f8cf604443418517161906360c6867b0d062bba0c6caeb0cfe318a0c5cd4f0cfe2cb2084c1090d3505a6340868315ed05468ba8cac8293193c372412d88be32ba088c6830cf62cc2084c83d0cf62642082c67b0d06295a07fd023027a40d2072c0e52126336a076c6e10dbe0ec2074c73d1d410096012863c81cb33ac6708ce681230244340868315e10326443866a81232c243428c7880cb176c14340458d0624a2012c67d0cf63282011c4c10cfa189200fc0e90ee2054407480450046007c03585f304cd008e24b87b8803f03a407a81b7003e03a402280f5040e1cec37c8315212e1b8c37682f50502180c3fb8244803f03a402280f5004a008c00f8105021203fc209404581d21dc4048806b00ca07a411e804480cb024407482a5103a0dc434980e5044e022406483bf01da1b8c032831081db07142d4844108c5032634980e9054a1dc440e8371004a1cec37c8739097a044406440e581d21dc439d86f9212e1bbc37186ed038a06341f680c910561ce2064c59d05a902460748149043e089c117822d05160bbc04880e501da1c6406440e5812203a438d814910ce039436785470faa064a07ac66106f9039607480910e320524113821f05160bbc11780c981ea09f4332406588820192048c0e90292089c10f828b05de08b411788670e761be40b48091004e)) (q (ReplayFast.packedGroup 6 0x1400680090086042c3be88850362495c0c2843d0d460cd404a856d116e0214707404385b61df41cb8763110a06c437b856b0a8610f407982790b720abc02182510101013e16d807f00a6001400480f7247a051c021824b0526038c12585fd001a1c9418b804f022e151c7b38f652096410c15b824322fa203416781eb015640cc0dc8fe081ef48f40a381b1003315cc5aa80190c6101fe0048053247a051c021824b00fe038e1fb8177124e052203fc009000a061403f810b01c5021633d814e80ff014c004923d028e010c12581b10e4201fc040d061110e15c489d83cb06c60bf483e407f836203bc158405385b601fc04086e700a5020616d807f02f60acc04282af000a00240c2800d036209b4040810b0cf6161c0a78ff3201a17ac20b9004810315c483087ed07963ba40639189052101fe16d8081032e001400481850526003439285e124ae087411480530896021c71f859d0d4601fc21e88850e821d1414c84910c8901fe08b8547209641647f082bb015601fa06bc3cb228d020616d800500a6020408580f703e20e3c1cb837f0e8e08a4736819101fe153c78b84b901ad03fe22083bf0d8d03de002810b00120614071c00d0e4a045c2a3867b029e4032040c0531052014c0028229043a07c4002906124ae00240c2800d0ae217841e58ee90c4a1e140e785a101fe138a029c0050012061404040058e3a002416d81dd05b6002471781b5000a1c8c09290db033a13441d0400580120b6c71781b500d609ac006827900a6038c31b81e923da021c3a2895f06560c8c1ae80e70009038e92b828f0012061416d800d0bc203da029c009030a0b6c0da925700a6038c8f641b5804602a415341b1848e087413241ab8e42092c35a8b550a9e0b2203fc2cf228a01fa011c3c90045065623d8424825702148a340efa3ee0a42013c0270329013e1258721154e34c409540098cc2013c004872305b6067407786e71c7e08741298f5705210676035852f08250026330801f0bc2002433a81570686138a077c01f0101002602780090cc201ac16d92570ec647b40f4837f01c6021c31a86e712be020c321816b043a009e0d8802681c70dac03585e10cf61a041a3844f0412321c13f8c7c809f00243278661003e00342f080ef24ae038c027811f0cf6053c2c382011176205414e8e790cf6161c1a18a2113f6413c2f590ce823f1df4293856d093616542dd404f823e094c027411fa1b6049416d806b0e463f641318085048e209a071d2570012193c330801f001a0a3c08f867b029e117c39588bb053a038c1a18b9d033a2e3208fc64f24ae0a3c16d80ef0012198400f800d0bc2005407bc67b20c61cac45d88b91186419c3c3811f1cf20a7433d80f70b92052c2f583090999052e14e8815111a17b48678307098622ba08fcceb197a33342bf83451fba16ba07bcd11156a20b466e40ef8012198400f817b04a6014c027808081ab149c937859507e6081488286ef023d02062f0851d06cd014e92b801f001a19ec340834706ce31f453f83f1190d013e391801f21b61ad479d400980121674004805309ca198401182db009e14242048415084214840408263048e0b6c2b9836301aa0e3c1bf814a81ab06d40d5918905590206129821d24ae15cc00f800d0c6241841b181d30f0a465c1d8844706d6073c4658346809f002416d8573009e1c8c7a684ad18f610641ff83c101de140c2a78fd904c606d4918404f80120b6c01180530ae6020402782470042081c13140818012014c10e804e80a70204114806907a60404029402180420bec123903e809f080c925402380d6450429d895b07a60f0437586ef096638742a78247041a098c1428da901ed002600f80230ae20f2c0048d39095e106c2348085009e44ea004c023015215c41e592571052139416d801f0b42073c0048fd9055e021403c842104c6091c1b187ed018e462488740798eba16940574009815215c41e5925710521bdc00f800d043a08a412f836320c21fb400481d3018a09cc1b5838d0a12035433a88cb1479008e00f817b043a08a401185650fda013e2b284af044e031c6e9402382f608a416d84e5003e0a9c01187230a4212b4418837918f60ffc03c81068047198432784e5054e495c00f800d0bc20a3c0e7804f0a121cac46187870cf61a04104802321ea29fa027d25702f6193c1478661054e094c114821d041e00341908aa307660bbc027836b1ad6074c26c42ef8bc217b42e4867b05dd0c8616d8830809f222c3b0906711821d54027872a854f05ec0b9c229043a05cc830832082e70b6c0b9837f05220cd2054c571079601ac29d858f06f20f0c07586eb0dde02a42a7824704c60a9c8a344e58cc2178429982c31e6a048e299856b003e0f2c3ae80af0246208c27240f78a7603dc3e24631843a08a4394854e8b3b0f2c3dd436183d216742ba8087037e0b6c31883608b3b07a42ba80870ee2457c83a86430b3a4372321c5751dda06fc07381948c7b193c428463785b6051231ac41508363b1a318c8b31c7d1896248909881e71b7456b408381e6020a046c08d09a5188e24e86228be719ec61b4495803e17cc2f0867502ae0cfc41284e88417159c24a8f1508fa082a0dbc67b036d03c62b8853b01e1188e1e588068c3317248e646038cf61a0c56945ef9fba428a0e3c06b05b6) (q (ReplayFast.packedGroup 6 0x35e12981d30662489c0e0408d8aea021c06b8546809f142428990e31459004e004888f0026464c027822b0cb612c2027c00502920094002800d100a089472388c30f0e0bcc33e828c8027002444780050026464c08b82c5150a052400d8d511a1a2abc51687d1045d006e002800d0fe640bc0ce40138012223c00282c52326052400d8013001a201411287f3040222e446190670f0e013c6a58a2722962aaa027ce7d0ce63532009cd511a1a2abc5168d6d1ac60c344958e7c80130024009813b079e07bc3fd80150a8201ac0274013801204ec00982e1011a0bd400284da811b2094009ccab0012023400981a702c90236004856d0efa04ec00681650dea075c0d881ed0ec6023467a813701e61ba419b825504ae09e20d8c1650012069e32d817082cb04ec00281651009067640d8b8682cb001433f85b0811b1df40f6921f0026165404684931c9104ee09d82e10ba6002209dc009033a196c3be81a70ade1f9c0b2813a834f196c8c98171043d062e03b850082e3126c1aa83cd0a9a41fa0b2c6f503ad0206329877b093a0f340d683f306b5002e33f8bd28013234c00580530012062c0d3400b801205940d391930316077c447800b010219b433f86b6810305c4006872b1172419c7c08d570cfe020459a418b83160d0c5da867f1595062e4c7867f144105960c58009911e234c00440ab8dfa15fc8178ebf214500260d3800900a602ac0a7c1570ce60486300815681570d0c0b240099622069c055800b024200245ce867f158d002600685110afe0024529400b8cb61bd43908b5521fa164412585d5226e002c01a4121834e0d0c055814f024219fc33c8d1682431bf432d800d0a2215fc4658a532146429433f868506d60b1c0ec81c9016e0c9c1c78d2b024223d447991c2829f053c58d86731631053e37e800d0a2215fc4658a53214642941b581d9071e196c35483271a5604844ca40ab8de2069c8c980ab00a600142d8814f0cfe2efa055c1a7001a00140d880ab037206d20decbbf17862e5c7e18bba837300140dc867f1add06e6002800d038a19fc342866912aa254c68585111196294c85190a5058e072468d41b596762cfc58a8fc3166d06c60d3800d232600140a482250dfa1cac45c9067029e2efc5cb857f0c9a055a0d3c8d3034d034e5e9867f15a9014e25b80d28017014c19982210016034419641a7a32635620ced1930bf5063e3478156829305245e1418d82de14120bbc35700690496222812482e31c0437f8cfc82d30f0c2d1858124a5053e2fd83430211052e2e18ca0829328bc1a18d70828f15fc2d6892b217104de88687850379049e5588bc301c23362092c4bb073a159c237845a81ff250c86a830c81c7038c127820f05660abc03a826f0352251440540e39026205c79f8769101606a413780750561001600280e30cce177c29e40c185f20dfc060401b8e4215c400f80210796006c3f680ff06c5044615882b303fe10f2087c59308861232082c01f0a3e0b0c0ea4101878638741ec81010861006e327824b0e42006c03483d3207e09a4377920081ff0bf4062805281ef2f4c3178bc881c700148c985e104b9034e035801f033a436c2978127021e0fcc41d87c0815701ac00f872103560b2432783f5168a05c43ba80d2810707a404140a1834e103204acbb71f822e3a048c2e9087901fe32781468027164c24b8e48800b007c0028d95000a004c2f08343008a20940844053849646fa009c01f0025010e1f587fc8027010c0f780050bc2004c28480950ada30ec41c40138086001402983cf001a004c055809100fe0282055c6830cf6223c487807f1699004e021888f000a014c1e7800d0ac614ac0558e4711760a7400980e281571a0c33d890f0b1a2d3204ac1ef0efa16fc2378ae680ff07bc24f82bd08fa3c52027c17b0aaa13ba021c0050bc21a0c021807f031e1adc86d823d009e0216026823480ff010c0298005001a01fc042809501422094048c6810d061784260809115ea10e452540a18d0619ec0828603165210e45864085810a1a0c88940958a5e025203fc0430d0619ec0298133000a003403f888f0142391c07b88bb23960a74071407f80861a04341867b00a604cc002800d0bc202ac0508e4711760a7407191cb00fe209457985e1098220b404840e38d0619ec0828603163620b458640ab86f61992050c8c5104a2d32021c6810d06001425b80a10156038c021816881c714440218af281571a0c33d81110a222c6a050c005096e1a0c33d805302660034055888f01c6391c07b82f923962c6c0508b2881ef391c45d87f50d0601fc07b82e101fe2c845898ae90b0a43ba07fc6fd026e17bc46540f78d0619ec2f08111031a2c6c6f98b2881c71a0c33d890f00862d32055c0050bc202ac8e58664815714ec214407f94a2292447d8a4f11f201fa04ac723024a166c25a40858b3e3772040cb41165e39f458c407f9c8e230c3c388b920ce1bf41a2857f06de428c74085ac80a71fec40081e918760014006807f0dfa19ec3418603031e2c3472388bb00a617ac2f2814a80ff07a461d879f000a19ec4274053911a0a7426384cd0d9a3b0a027c2fb0a95010e33086228013422c0ab4005803e013c3be888505b61d8c00481b1030a0014390824b087a0fd419a81710c4e15b400586d7116d001602782db0ec6) (ReplayFast.packedGroup 6 0xcf405a877d000a01740a981d91ba206ec795800300ee2df42b6902a818f007c1a0833d0f5a178c15f8856816b02d419e8341003e29aa05ac00514f20d0c00f8a588153037406d8b50807f125c3d680050aae392401f8599070d00fe724847908ea1cfc00282cb1c92085c0f6877d003e179c01f819d23fa1c9c2028417028e1fbc516403f859614cc0f6856f09a6061c01f842722ce04dc448403f807e031a01cc147184e36045e04037816a1cec01c80a9006e070c3b880fb029e232438e82c50aed03ee0ab80a90046180205ac0b5024102f633c8156816b2f5405a8b6f015200dc0ab8061000a070c5af80570e3a0db44089150816b055c30080b5006e2044030800516be1c0c39588c30f0e22ec3fa829d007202a401182db033208dc5ea40b581521bd439f877d20e2160a01cc0a9007200d411583bc807300dc5c680391022146c00a89ac807301840ab85670152112c37a8913122a02d47b18a6903ae39745da877117aa19e4569803916be02f47368b9c817b391c46187871172419c1a2857f20820dcc1ba90f9214900e62b3837f017a00e41e38124817b0f6c09540b596de00145af82eb00c2055c05a8bd51c8e0db445d821b164502d62b38959015100de0548037016a05ec1158037077902d606b8bbf006e00140e183ed048100de01b80a981ae2efa01bc0371002070a01bc037038602f41eb85710a6e03ec3e68089228d00de05e815714d200dc5ce80b5038500de5da81bf00c215c437b87010e56230c33c878715a600dc0548ba921222f542bf830d0b5a26b424086ad086502a638080610e9e02a4240842f2151070e00286c2837f14444148b9c837b194471986df04ed06e600287e8819b1b2c12d80cc836b007c23341b187c6174430540f7950203da0adc0b103ee00bc3ef40d182b609c409780d12235041e00f8b85020e00145f9833d23aa27d2083cccf000a2fcc19f810683571fa420e86ca820f007c5c240a7905e029c41a40958fb20252065c10b020e032c1bc407b815a170403d41a79c22383c3a5419d8dea41ca0b9c7770cae1f9a0b2d02717a5052e0a5884d1af1052e0a5800518560cf41c28a348297007c5e4409d8e1202720a4c20f03b21e2c3c6830b000a0b941f680ee801315fc3f08008828f00144df413b8afe3aa4206413993de29042418a24826f135458e41358a1e142c4d240f781ee2f02091c0050911047e39a863a822330d424a8c24821f15242d0410d892e0fcc293842a820b1964719410185ba008e16d822b004503ce32f818480b7016c314409d813a0db47e340ef94f22b948f48bec81cf29cc03b8adc81cb0a1c63f40c7838606fc063810c81c7114c09c81f281af001424a40d5839a1254032c06503b6343a066c3c5084d02ae0ff801f046902a62889154812319ec613408d8a1615fc252840d0892233c46a829d0f0e04d46f340878a6602ba041c49b0ff101fe844852f130d01960ed862080a70b6c11586e6809f133c1928424800b007c0024025892e16f2010c389066900362ec8223086d002669f85110d524292002c0090bbe002401085e7001a008400482db004a0014027817b22fe0874114821101a9013e08f800c804b0b1403f4005801a0084004871d020a381c27b82db0efa0e441bf839703b20dac0028bc1155e038c63240218012008401280278456004a012c00d00a600840028805000a19cc3b78a288043002400680250e46196c1938b330041009601391930049009e004800d04ba0b6c0678027010e0442013c2db0eee0e5c29881f080471b9c01a401b8caa0612006c00d0bbe0022009c2c100690036004800d002601ac32d82f6801b004c004871d0036004c0998005062e008c02780271a9e342c4aa8c9f1ada19b466a888f001a2f1c39584a50cd235bc69f88cb11764294851828b058e0a7424281c90186449a013c04f0046006c00980090356009c002888f0cfa328a013d26b000a0bcc002824500d6019416d802680cb04742858cd6804f15fc002802723da0dac898827f0d4d009e0028065004e334400680828047004c0048023009e006c009800902e605ec012404fa306004a00dc01300121c7400480130036013a032c0270d1a003469f404f8026002405480050356460c035888f009e342c5df8aad1ada33546b780e1001a40ba027c005009e19cc684404f800a013c08e80271ae1013e7968005009e35c466c812700ca1e5a027cf2d000a009c006872b11760a740278083175e20b454f4083894a02ac2bf81e4809f33240728d3e804f35445e08aaf19ae358c0708e7d11fe250a00dc575010e0b6c0f491ed01063f644af81bf06fe08740738026802700240278013069a0024002888f02923cd4002834d0efa22141bf82db072e07643b1856d0246043c542801b1a1a28b466b850f0da901fe3be82db0572024444240138012004c027c65b064e2ccc62e86df00430ae4066829080331ddc3374013802600240029193111e03cc04680ef0032035c112804f1a19006616d872116aa01fc27a80210a9e006404f85470c7a11c420f40d7800a03cc0a480d7001a326c6868d630906051a077cbaf14360d0c6a840d781e6052406b87f31c8e06f42bf88c30f6e052a06bc67d1941023616d888f010e15d471f86e7022207fc07786a3011a040406b8491022e079a079c8051ad9)))) (q (q (ReplayFast.packedGroup 6 0x2a02dc6f50caa0b8402d40d3800a007c06980e3803e02445e085df1551034e09980ee812300141f6400b804a0cf41a0801f17a619ec5e0801f004a0d0419e8bd30cfa002c16280d281171a14005405d804a000c02e8069067a0d0400f8bb680d3001451183dd003e269202ec55d0a72009402e833d000638cc38a8a030bea289437d8e39143a27d4252808b00d20c7418d8a1f05ca173c34787ab0d7a23443b2875909da1842045c0051c661c540974069804a017419e80031c661b7c71c8a1d0bea28940458a210d1a19f44f18aed0f861a8c812405d800a38e43bb855d00ea000c2fa801f004a269471c8bb11c661c542ae85090a722ee45da868d172a04543bb86f3020e1294224861b01d2156c713885b20ce19fc80c8091159500960018005004a01740718069183d038e0028343003e2d5a034ce330dbe000c002805d00d2061460e867b09d63062048c36b019d01a6001800500ba2b740348683183101a602e8003000a1a1433f8be5037a307202ec01f004a01a404880b501c638cc38a86dd0eee001433d80f7030a017460240f7800a06dc412831480bb19ec0028185054a2d7c30b805d17ed038e2ae8e330e2a00145ff80e316b2017429c8bf481c70014719871517fe38e4610855d0a121b8c3bb83110a7203645fa8943011a0a7434683af184902d603480b501a3007c06d40b580d2001461380050d0619ec57281851869024605a801f01220df4068409180d2001405a801f01b630d40348005016a007c04880db800a12544df40d1800a0dc461c40b580d200142fa8c290be6022e0028e390aba1ddc03ac2e1035501a600f808b00d238cc2ae86df081e4282034c025000a02d45b0806900ea00d41158685158102d6002802506860fb40dd80690d0a01d2045c0691c4200141f683d480eb00145a7834317d901a64128025000a0f3485086df1c660b146ac83430ab21b0a02ec5190afe1c1c7aa8041053a04f46e6404185fe3d5201fc69907ae050a012c0051382001433c8673130a06144e140038f5a00fc012800313da227451f89f10006009401f89ed113a0b1451f867f132d00fe00187ad004a00fc0c2867d147d00fe01280030d0a1eb44cb4025803e00fc00284950006051c012833f008205ec4da822b2336397c2f1897102161aec4db4041804a000c002833f092a051c44e82c5138619fc4c24025800a12540a38003004a00a641282c5135a19fc4c14025800600fc0028495028e05ec4ce822b0d0a260a005c005240e2df2001c00b0a52007c01f80b5000a149c001849506860d040a385e30a0e043408580a907be1b0c014900d0c66057c5ad4003801616540058529003e009419e80030942126c5e9867d16f9000e01f801f001614a43be800504c2042c27b8025067a04340348527016a16ec2b68b7d0116000c03b8ad505b617e41f9842309fe027c0944025801614a4002801f0efa00948e48885186a19fc0dd40258016149c0208389004901060058529003e00140868029007e02d45b080db0efa0e5c1328b610a4e125c1f985951cce0e9c36484ff0ac615b41d98bf90252305404f84cb02922192014c5270efa001412a839707e6165427f80d124d9002e00f805d00521eb403a833d00162b542ed805710ad002e03a805d0f5a0cf401f80b50526010427b810b024a20940054041807e15ac07185330936010403c40e38f5a01d419e805d0d0a2df203ac05d00521eb4002807501c6178c61340e38bc2001407180ef8d0606ea071c5db04b901d6002805d0f5a00a403a8c270d062b942ed80c78cf630d203ac03f0216001402e87ad16c202d406d802900ae06ec0c090fd0f6a2fb202ec029007e1eb405a8005092a0d0c1a0805d003e2d6408580a900ae407487e8ac1169e466c34e405d803e0d041a18005092a178c5ac4029800a031c00f8029092a0d0c5ac805d0bc62d4202ec01f018e0014014834316a62d6c01f849516b210b43d680b51c4e1dfc46191090a0e1b0a014c01f018e00fc3d680b5000a052c1518b61180e036c07d85f702162fe42528e2710b6219483390af0f1600a402e807501de0b8c17380e317bd03be25286ab0b9e30c2071c005180e0a8c0a580ef18720da41b2905d06d604bc7fc80f70c1213b43ac407581b600140b79089034604f47f4405d8f5a052c00282a3003e031c5b0803f016a036c07d85f70216301c5fc84a51c4e216c85788650f1600a403a87890efa17fc302919517be1aac171830500ba05bc84481a303b23ac409e839704aa3f9202ec14b0c0a02d400f800516c2036c603836920ba3fbc02e80e281df457c0c687ae80bb1df402e825b072e07642da873302a5038e05a801f000a2d8406d814b0fd21f4c7c28c3505b6053431780ee80eb001480685ff0c0a1aac7fa83051e023fc2014c01f000a2d8406d8c07054613cc089813f027a06a403a812108e604dc0148401080e038c09541378806102c1fe81f50257118c5f6412180ea40247c3841d082e401c7ff845720fe2fb207dc7ad000a031c2f182bf184e19ec08840ef81de05c461340f79fd218147f240c78f5a00141a0833d007e02d400f8b9f022a031c5c784f70216389c287883710ca15e43c480fb0fd2007c01f800517a603dc0dd8121024b062c5be40f7803e001417b812f01ee3fa2090c1710cf62f0207dc01f0682) (q (ReplayFast.packedGroup 6 0x39e759850900de01cc03888b52102310c43a83b30ece039c01480dd11fa03b4484857519e6055c39d8675123224343388ed902b103b6759850900e601bc8ff890d0a5a006448580ef120d039e039806f116a21e43c7887310be3acc284908107661e0c62184a70eee1bcc18080e1117e238c46c80c123fa237c47291ff0cfa23bc47a852d120a23a42e386c081bf475403a88ea8123031c4a68941218e24e4254806f00e6007c2a980f310f21e3c45f80fb07f6253c75985090182007c48d80f3012224e42918531020e23b406f8c4281233acc284806f0b0a0eb404840c781da3acc0928091024a007c75987770de6031c07480e6818f3acc3bb924f0256031c759806f00da03844e787db10be250c2a2852d11d104ae75985450051049600f807481db1cf407689010ad2259c339867512d22d9c4ab40ed81da045e00f891681db045c0768936822f01bc03689cf0fae3cfc45f892d022e24cc33b8966822f082c07540ed87f203ae4b4867312cd039e2a288d8818f151447340918a8a23b203ac005018e0cf41a0800b01221dcc323865f00ea456a048c0c7067a0d0400580e70cb2024408286df15da0ef2073c0c7067a39e2063c0c70266198c01240c78266009432d80e7068604cc0028c27004a198406340e7826600943318133004a002c32d80da8073001401c849501d620a40a8403981ce0f4405f801f01d6001401c40eb81ce02fc2908005095a1c54635874718f609641ff833a81cf290c16d8f4d017e14d441840bf817e290c29087ff01ce03ac3a384ad21960d4c8688005038e37442a7909507de03b428140e788d611cc2d540bf87a243442908829017e05ec75982f0817f01ac1e0821d095a0d4c05f40a98ab2043204ac67d0d023092047c163015229bc06f8a58811716bc1b581d91c2500d65ac80e114e9000e01a80e7000500d601a801f0e4a02540028476806b007c00180050116144401a408b8006077c0028495003e339201ac101067e023a001c0d70256000c00f87250cf204941414003822e142406880350ad60b0c00185f1011604d434b412b84ce035c09585e3022f1c9408b80d70006196c168412b9a12145451440e7800a10ea047c08f23aa307a047c53b092a30641a8916b07a201840bb8c0b0f4a196c115808f100e2f9460d846b01ce10d2094cadf092a2b92053c6731a810266095812913ba026438989d513ae1a3c2e780a6807704f409580990e261cb44ea803b13b2172448f80a78256026438b89b3025204dc09e871501f627744e6801f00520b9437d840d119e22bc25280691395026604c84f90255026609589d5007606844ec403b827a04dc07d812913ba04ac01d857f0a5a273201dc12913ba1a34382813d0a1204dc07d80990256238c47090b9119e234446a829d0f4e1ea43c3867d00d214b44e589cd128616bc2528eb9014e12ac01d844905be22bc30681fb063e1a5209eceb3025504de1a6812a826b013406541298252198c09540998256026409a80a313a504d604c862d025604d44ec862f13aa01a42af41358c5a04ac04c80690f9502664eb80990ce6276204cc09913a6275c09581bd0cee2722094c5f50255026609580990252276204cc9d70b96272c316812b0ee6007c3338029136608544e684a50d821dfc8ad88250a1202644e4412b93b6007c01480050b6d04a631784f913a9049604881468197032c21840358b4600d2053c70b036100ae01580a6815b02b467841218caa3882086c03717a5042e6cf88cf0bca4612080c0f3176e04845da877b0216040408640f3821604840798bb48243042c33d8baf0242009c5db4121821619ec5d7811385b60ae411591f0821b035c5d7410b817a2b2a07dc01f16d2042c62d91d501f5042e0028bd9003e0e2a07dc9d1000a0cf45ec40f9805600c47ed40f78d1604ea01fc65b007d03be0d98cc080d301a429c853b01c601a429c853b01de202451640ef8a7614e40348a5c81c7214c4cb40cd8ce628ea034c53b00d2033400284bc819b1dec29d80d10ca60e9431f83d1019a10740dc40d3803e02de19f802880d314cc29c853b00d214ec05b867d0ce628f437b87c713d102de29d85090dfa19f4030872b1172419c05b80d301f239f44f490fd1461034e290853b018719cc50440b781ae142437e80610e5622e483385210a76281407c8a288053030c0408029134d020604080d310ce26ba040c0fb01de26c404080f701c60d3405b40f78ee6141c3288215016d020607789b1135e034c4d38507010202da077c9b1010203bc4d780d3134e141c31f9229222a042a077c0a30a7203bc4d340818ac226bc06989a70102030e1bb899c816f267c4d2874d134248a409a84a501f603dc3b9865d021a269c05b84c7053a0eba05bc65d0ee61a94252870711ba236c1da83b9076e267486c83af0d0e0a74206813b0892250c46a80c30f0e16bc05b848b10aa43ec34880a50b9a0bb2086c9a1075e0a7475c83b31c4612fc4d480cd02ae1204347813a81ef26bc07b810b935201840c78a5281ef26bc06989a721fa1dec07b40fb8ab226b207bc9a101a6269c3298035075e0a7475c83b300c2429424080cc81df034c75989ae81c7269c0698561135d034e2f080da80ef0b5c03b8e50811715ac299875b1899002e0998005003e038c0dd80d31782022c32d8133104a) (ReplayFast.packedGroup 6 0x1de37c82bb0d620b4c4069133005f01d48ed400f8492019c03180310e921bd43a286f30dee1be403e800f0c2a18747ac8f7505761ac40178ea70eea3dfc04280f91e5237bc23481a702463adc22b807b01ae01da017c02f0d620aec1508eb6801f21dc018807d0b2e092403380630bfa1bd437c864f1e7a109c3ba88a11d4e00bc44b879b0f3a0a2436892391e96012c7878ee1001e056c33a821880fb019c03180310dea1bcc37c8dc11b6a184c1298dc51b321ac409180d70425019e03188770c9e3c0a031c3f5006218b443b80631b4a3bdc2138eef016617f437c8075061e476c1cc8007073e1e747798db30096377c032c8770dea1bdc37c824904da1dd422e8293089601f2031c62d0bfa00c443b86f50dee1be4031859700ca1abc35c8f5d0c3a3ccc213824904da1dd403a829300ce1e6c3ce82891b6648e47a283a3009611743d88de880cb018c2fe86f50de61be403a812300ce035c08f87a280c7092c37986f9006236d435c85fd0dea018c03280d7024501966dc80311b6a02e435c86f30c7630d43ca880d0de61be408682e50dee33a443b86f50e8a042c297814505b2347414980e480c718b401887490de61bdc2848455025a1774336403d90ee01c46ef8dd5052a376a018c0310c5a018a018c03d0836370406a840f006221dc78188970f360a240a0846f0806106c79e840f1e520e6c7b683e707ca13b471a84710bfa1b4c36d8745027e137c194807f20ba3c4a01ec6d70da61b6c3a286f30db211b4235847108de125c0bc84fd09be00f400181cd1eda3dc4327827a807b11bc36986db0db21b5c2358179092e11b427e84710e8a137c37986f501aa3a7c01e8f691ec209ec06b8064816321dc131406381aa21dc136403d8bfa21dc7b28db91df63cdc208802f01623c8c031839b1e8d00c60188dab007a36620a0c8770e8a0e4209fc5e90c1d0356238800501aa094c0fe824d08da478206ac87702160ce4002874507220e5c23886d70da61b6c37986d904d611b423585a908de18ac11b811902f2106c06a8f611ee2000c13d413d8df201d2018c031005e3a4a09bc06b0215047608e82d482430c6c0d740d58dea1bcc06a410b8df201d437a86f301b600e207fcdad08f6371206ec0dd01fd03966b68abd0426123a021c04301c903d60908027000a03d40854135870a20e2090c121000a04d2090c01f01b600141c2858b02420e0c09ac01f025739e419f84e882431c643b886a109cd045e19f80a8812b02545f3410b803e03ee39280a9067e0d62037c07500dd03ce00f806980ea01a2077c2e10ca21dcc83d86510ee61b2c207884a81db007c076807523aa281a076c0ed003e2e62076c14b000a0cfc60040378c062b3433f803681d733143458cc681cf1c7c6fa83f70c9e2d143ba401180220ea2071c0110335037e0088dba81a70db41758709094a15fc1a2850b021502de03a812a813701d44f9407380e6026c05b80d31a8a007c3e7854500ea285a069c073013602dc8cf80730b16007c0028075070a00e2047c08f0b1102de05b8281003e001424a8dc6816f007c5d480a7800a449204dc073016e029c04d802724ae029624a80a4814f01cc43380a6819b19ec69a40b780e6026c43380b7018f19fc59540b7867e001405ac67f15b5029619f8c0c8137219c00f86a50151024e19e8c0a811f0504047833d12ed02464f9833d17e101ce0398d491d66007c5d68005182e01cc6a48545111101ce039801f175901ce0028f5e80e301c414d829f1d9901c674382971d1501be05a80d3007101b60838c750906331a02dc0750071002e181800a8073038c0668a3f1476006c421401380d202ba008c06f000a00e4008801f0126004c048822b046201cc036807100b604849198d77011211ac7e6409380ea001400880b711bd004e009801080df007c0028011092a01bc48e4091922a0cfc4914039800a00e2037c33f121900e63398011036a2482008c011069a004401c89570a0e03aa01cc67512cd0046037807300da031c04880df128e049447b8039126e22d443c878b01da24b4008801f0702245c4e78efd12010046063809101be045c039806f018e024406f8947007224dc45a878311aa25ac09288f701da24b4008893d047e2494859836b10f21e2c03689cf120207a4049839501d5024e036806f00e622d443c878b139e067c48040118122031c06f80ed125a039c039806f128e00e449b88b50fea220443c878b10e61e9c25381250126004404d806d0a1608cc38390c5242610fc5a480d908b2245c4e781e30fca3c8487d83e7014a181c3d540ed80e601bc063809101be251c01c8937116a21e43c788bf022d039e039806f018e024406f8947007224dc45a88790f1e15e42bd857d127a25ac916801f125a22fc48b4039818e024406f812511ee251c037807300da1a4c48b80e712d60eac4808039034a1f243eb84a921763cfc49e8551117e1c6c2bc84dd125900e604880c701be251c09288f701ce25ac1d586f700de01cc03881d901da154c82d8551094624f42bc85a70a4a1c6c01c922d0322187c81440ed818e024406f80e712d6049447b8693122e21e43c788bf22be24b2073c0c70122037c09288f70d26245c4a3806f00e62b3c43c878f117e24b44b386770ce624cc905896881bf007c75991d501be039c03a853911cd))) (q (ReplayFast.packedGroup 6 0x1784010802b0d1a005c6638961215900ae60790cd198500863438707003a03bc32083e1234203aa008c01d01de28445008a1713c2120c07b8a14801f00741a6801f004200748ea800f00ea0202007c01d23aa0014007801d1d6614e48ea802100e6004401580750c7100ae384801d1d661424015810714220454020402b803a1ddc04d8f190056034c01d402b80023c6400191fd0d022782010c01d23aa0494509401d803a000c0028495003e01d401089bb181a48cc01180b51825008600f833f000a12545d2801f0006008c05e8ac8803b007464880210d0234d2010c021003a324433e801b1a8900860e8801d803a35140018d41004219e459540218002017a00ec0010cf634d40018053003a1cfc67a819e803b01cc6a0868b000619ec69a80531656315c002809d1829005e60680ef1825003e03a89ba80070014001800f002e03340018017001e031c162805704560ae406490be802f00740138016803b003c00f80b5067e19fc5644017892a007c6e3400f801e007400b80a4803b005c0018d35000619d46a04017800600746a280170006006c0e8401d801e0074053801b067e2b6c3428be2803b003c05380178036001a007c01f00062ea45d58495174a006c003801f00362b243428b7280073acc29c853f23aa14b4001809100e6007c04785090cc6382c37d800f002301d4500400f894a132442d90af001e15fc48884f106360092007c74d0ab6003c508400380e6007c0018a5e801f037404940078ca606b424e83cd059a05fc19740039d66475429c853f0a5a00a45c1810101ba2e4a000c1370002000c43b874508e245b2001c7510003000c43b80310002001c131826b0c9e042c10788770b2e04cc8ed87a10e621d1443b839106d60ce437a86f9000a003c06b86c501ae1bdc07a80050dea1be4008833f02022e1c5e1851721e5004637b80f50dea207c8798c28801f21dc3a2839106d60ce40a281330dea1bcc37b86d902960d2c1a482e50cf601541858813102e419c3bf9019045e35c4297859f0555000e0188001001e21dc2cb86f30df21bd403a812323b61e8c407868305b1000600386f50da61b6c3798d9d0002000c6c5810b002205546c78337002d004643b81828007042c00180110002001c6ce86f50da61b6c379817502ba363c00bc31d0221000e000801d1b561bcc37b8db9098a00cc67484e10005004600e80d9000200c46da80071b3a016400782b71b2e00446de80171b56113423a8db0802f001c43b826b000200c46da80071b3a016400782b71b2e00446de87490e8a1bcc37b80171b5a10246dc81670b8a13ec3364017800200c46da80071b3a016400782b7002236f405c848b10aa1efc23e8dc4800300746d5800f000e367415b8059006236d43588dc5005a36c422680011b2e005c23e8dbc800300846c5810b006236d400e8dab005a36c4226874908c2003c3588dc510ee1bcc37b80010672138423e804301fe36f46dc84ed02ba363a010c10b006200740078db50d62371443b818302c2065200ec0311b6a003c3a48021003a1ae46e0802b005a119200ec00f003a01440108d87005e00c46da86f50dee00d410e803d0896114404f91e51b6100f601080311b6a003c00e8d8700a200bc0038d9d056e471a01ac6f30dea2d2c06b8b3a805f1bd4149829701563682016c0311b6a266c007402b803a042c0188db50dee0ffc20a8db90042361c00780071b3a0adc43b86f50de61be404b809f23e647941498db108a2471c19c81830d62010c6e2847d02310086085802b006236d400e8051001e001c6ce82b710ee1d1402582a9005a471c2258020805b001c6ce801d00620144015804b055236840fc800f1b6a02e43398274804305141c88021030500ae00e80510526018a00ec0070161003e00788770e8a0514085400f803a00c443b8da5000e3ab42cb813d001e1e6c89f86f70df2098c0268f3b1f9e031472288191c49007601888771dee36940038ead0b2e04f401e802b1bfe1bd437b86f9000a00b403280f5092a0074093802f006a09ac3278319067e43cc5dd402b90ee377c007879d1b6644cc3a486f50dee065c0e087b30fc600ac05682931dd6112c77983a3012e11d422e8eff00e2037c4b18ee6805b001437a86f70df200b424a8c10805b001443b8dff0de61bdc0168bf8807b21dc6ff810b007a0124032402d800a00b2032c0550dee1be4379867b02c9015637a86f30dee49e466b402d90ee369401680310b2e003c3cd8055000e3ab43798001063a09ac2708e250c9e04c44c3814b0176391411d823906be038c77f83e308f23bba024c8770e8a051201ec8770e8a051437b80f5000a1bd437c803d092a049a01ec03110ee36942cb800f0f3644b40038ead0dea1d1437986f70df200140008263092a138402481230096221419c82a906d6047476690f312c900be37a86f30dee1be40868cd501c22ab200ec50d0065003e37c802e800f003c003800520ba007443b82af0dea1bcc11686f30dea04a437c849521ad00760078007000a4174126801d007a21dc15780638216012e43b8745028a0222007c00503fa094c00388771065001e03180070c9e3702003c64f10ee00c42cb800f0526019c0318f5900ee3dd430e8f3d084e17f437c807523b61e6c3ce82891b6648e40be8f4b0732001c02580651bdd) (q (ReplayFast.packedGroup 5 0x1d402e836b1276290200dc0010bae00a2000c0010013198c0034001805207a40ec8023003e006c03a805d004a02640038eb30a12000467980090aea290433e89ee8053001c015802923aa008c00f807504f900ae00387771ba100a60038777072600340038663023617d41c34001800e1ddc0004023800e475432e8023030a001c07781250089009e003801f016d008e003876b0cba006a010c007020a196400ec6df2141006e834800680333dcc0034017869a001a00ac1210689000e00884d70005004e23f800280230624001400f8ad2000a005c50b014100262be8742800f0024003800b104a0b1412e400b800e0bc400d90b68013001c6ac8007104a42c2003c01f000e0cfc39280a9104a001c19f800900364602004c007067e035c5bb85df07d1001e00280070012177c3bc40098022035c002800701ea03440358197184a004c004852f001e05b40b5801500163cec33f81c715bd0056002800701ae0252009c00501ae001c39280d1002a1c745f386850251001e0028027000e43241ea4007800a009c0088197000e03ea008c00501ae00440098a75004e291c33c8a768027004400280d7002603449198c250cfe2b7c00280d701a248cc61283610931004e00287250046196c037923301f50046008833f00ea00a439292330151004619f80d714c6009c0088a5b000e053a008c33f01ae298c0138685148900060008002801f07bc0f4800f017e002c0bd869301ce04d2007c01f092a0c4c00f849501ea07640088bf51852003c1c2812a802303d419f8b871786145c00783851776064c5df8e4721e6230418c87650396055a007c517069e12042d980611f7e220a000c00101d1003600091fc80173dcc00f800b00d20042005c00b001a0342005c00d0072002c0074011801a00441e5857106f202bc06586eb1cd5003e02d800d801a0014009801701ae20a400780f5067e2094004400d802e163c07e83cb001a14ec00c849d0f3100660b48036802f003400788250bf5003e29d8168801b00042b89091079603c4006858f01fa004c0028829001e127412e80d7022e0022007c3cb0ae21184414800f0b1e14ec1bc847300d6013a009c013093615c42ee4013810e15c404180470a66004400f807880231b3c00880750025004601f81030796450406d805a801330a46128c1900122ffa007c0f31a71000e00e90c700e60074001800f0146195c00c81731d664754284853f0022005c5fd801f067a2e4a00bc01d1d66142400880ef002e0174046806d0275005e00e80ef002e34a43458d26802f1c1c00e8eb30a1215fc00b87810f4e2354441808b0ea9005e2bf801d01de) (ReplayFast.packedGroup 4 0x7c03a80070cc6475402e8007001a475486380c3000e003c000801f0032475400280090006009c252800b0776271c51b894310b618645178113133219e451e400b800e00344698e0b0dbe475486380090006000400f80190eee19f400581e1107e279c1b5921d110a0422005c007001e003470586df23aa0064000801f0d1a39f433d800b119e0ecc14e9217150a250a007c007001a475400c81250cfa19ec4ef89f7079a0082006c00711a647540028027003224d4003812523aa431c0028017000600040138eb30a12282c4e18a21148225f481884a510b642bc833857f0029002627c80068007219c0034001800e219c0008007000600a40f490c7003e01d45074001800e00240018777005207b4000800d003207a40ec80231d66142409289ff027227bc2d98681110228bc14e86571d7238cc1d9801c8007000c004c009000e00a40f681e9024a19ec50d865700b9000e00390c709f2004c00080c1005207a409781ed03b23acc28486631c16009437086e300061f741b58011056a121a001c5790afa003c00140138e0a1c1c076401188ea043c007801106ca1bbc0094009800e00a40f48023003e431c0048075141500260038009005207a40ec80231d66142400f801b019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38873 : (runProg 6 (evenMask 217) (s38873,get4 s38873 0) p38873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h54 h64 h69 h79 h84 h94 h96 h100 h103 h117
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s38873 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,Z7146,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4868,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1848 100),Z5476,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2619,Z6128,Z2619,Z2619⟩⟩,⟨⟨Z290,Z3759,Z290,Z290⟩,⟨Z1047,Z5012,Z1047,Z1047⟩,⟨Z2030,Z5718,Z2030,Z2030⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6344,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z484,Z4115,Z484,Z484⟩,⟨(R u121 Z1280 121),Z5266,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z5799,Z2238,Z2238⟩,⟨(R u57 Z3021 57),Z6524,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z623,Z4750,Z623,Z623⟩,⟨(R u96 Z1583 96),Z5373,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2408,(R Z5870 u117 117),Z2408,Z2408⟩,⟨Z3318,Z6731,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7280,(R u65 Z31 65)⟩,⟨(R u84 Z894 84),Z4886,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1864 100),Z5494,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2660,Z6184,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z312 7),Z3818,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u54 Z1089 54),Z5037,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u100 Z2073 100),Z5741,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u103 Z2868 103),Z6388,(R u103 Z2868 103),(R u103 Z2868 103)⟩⟩,⟨⟨Z522,(R Z4355 u117 117),Z522,Z522⟩,⟨Z1358,Z5285,Z1358,Z1358⟩,⟨(R u100 Z2270 100),Z5816,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3059 121),Z6612,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z674 u46 46),Z4790,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1689 65),Z5389,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u79 79),Z5982,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3355,Z6887,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,Z7602,(R u65 Z63 65)⟩,⟨(R Z941 u20 20),Z4902,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u103 Z1898 103),Z5542,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2694,Z6244,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5193,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2140,Z5760,Z2140,Z2140⟩,⟨Z2923,Z6438,Z2923,Z2923⟩⟩,⟨⟨Z555,Z4623,Z555,Z555⟩,⟨(R u28 Z1404 28),(R Z5303 u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2286 100),(R Z5833 u117 117),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3195 126),Z6650,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4809 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1740 100),Z5406,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2504,Z6022,Z2504,Z2504⟩,⟨Z3424,Z6913,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3712,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1015 84),Z4945,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1971 u118 118),(R Z5573 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6294,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨Z459,Z3993,Z459,Z459⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z5218 u117 117),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2189,Z5782,Z2189,Z2189⟩,⟨(R u121 Z2956 121),Z6486,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z585,Z4703,Z585,Z585⟩,⟨Z1487,Z5325,Z1487,Z1487⟩,⟨Z2347,Z5854,Z2347,Z2347⟩,⟨Z3258,Z6690,Z3258,Z3258⟩⟩,⟨⟨Z773,Z4851,Z773,Z773⟩,⟨Z1765,Z5454,Z1765,Z1765⟩,⟨Z2560,Z6060,Z2560,Z2560⟩,⟨Z3458,Z7032,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3545,Z7154,(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R Z4872 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1852 100),Z5480,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2632,Z6150,Z2632,Z2632⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3764,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1071 u87 87) u117 117),Z5018,(R (R Z1071 u87 87) u117 117),(R (R Z1071 u87 87) u117 117)⟩,⟨(R (R Z2052 u36 36) u39 39),Z5723,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2826,Z6356,Z2826,Z2826⟩⟩,⟨⟨Z488,Z4271,Z488,Z488⟩,⟨(R u28 Z1302 28),Z5271,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2242,(R Z5803 u117 117),Z2242,Z2242⟩,⟨(R u57 Z3031 57),Z6532,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z635,Z4773,Z635,Z635⟩,⟨(R u96 Z1640 96),Z5377,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2423 u39 39),Z5956,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3322,Z6744,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3609,Z7339,Z35⟩,⟨(R u84 Z902 84),(R Z4890 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1868 100),Z5498,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2664,Z6200,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),Z3825,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,Z5041,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z5745,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u54 Z2881 54),Z6400,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4405 u117 117),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1384,Z5289,Z1384,Z1384⟩,⟨Z2274,Z5820,Z2274,Z2274⟩,⟨(R u28 Z3091 28),Z6622,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4794,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5394,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z5996,Z2463,Z2463⟩,⟨Z3373,Z6892,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,Z7723,(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z4923,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5555 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u100 Z2698 100),Z6260,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u65 Z421 65),Z3875,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z5200,Z1182,Z1182⟩,⟨(R (R Z2159 u46 46) u58 58),Z5768,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z2928 u118 118),Z6446,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u28 Z560 28),Z4645,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5309 u117 117),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨(R u126 Z3205 126),Z6664,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4815,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z5410,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6030,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3430,Z6957,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3718,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4949,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1976 u118 118),Z5578,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2723 54),Z6302,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z469,Z4015,Z469,Z469⟩,⟨(R u57 Z1245 57),Z5228,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2200,Z5786,Z2200,Z2200⟩,⟨(R u121 Z2960 121),Z6500,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z596 u92 92),Z4723,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1498 u94 94),Z5333,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2384 126),(R Z5858 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3263,Z6698,Z3263,Z3263⟩⟩,⟨⟨(R u96 Z796 96),(R Z4855 u117 117),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R (R Z1790 u36 36) u39 39),(R Z5460 u117 117),(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,⟨Z2576,Z6082,Z2576,Z2576⟩,⟨Z3473,Z7051,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3551,Z7199,(R u1 Z14 1)⟩,⟨Z873,Z4876,Z873,Z873⟩,⟨(R u100 Z1856 100),(R Z5484 u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2639,Z6164,Z2639,Z2639⟩⟩,⟨⟨(R Z298 u69 69),Z3787,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5023,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u103 (R u100 Z2057 100) 103),Z5730,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨Z2840,Z6368,Z2840,Z2840⟩⟩,⟨⟨Z492,Z4295,Z492,Z492⟩,⟨(R (R Z1337 u92 92) u94 94),Z5277,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2248,Z5808,Z2248,Z2248⟩,⟨(R u121 Z3045 121),Z6578,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4778,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5381,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2428,Z5964,Z2428,Z2428⟩,⟨Z3327,Z6790,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7476,(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R Z4894 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1876,(R Z5504 u117 117),Z1876,Z1876⟩,⟨Z2668,Z6218,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),Z3837,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5046,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z5750,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2888,Z6416,Z2888,Z2888⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4541,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1388 u92 92),Z5295,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2278,(R Z5824 u117 117),Z2278,Z2278⟩,⟨Z3118,Z6632,Z3118,Z3118⟩⟩,⟨⟨Z683,Z4798,Z683,Z683⟩,⟨Z1706,Z5398,Z1706,Z1706⟩,⟨(R (R Z2478 u46 46) u64 64),Z6006,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,Z7837,(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z4930,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z5561,Z1928,Z1928⟩,⟨Z2703,Z6270,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5204 u117 117),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2171,Z5774,Z2171,Z2171⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6460,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u28 Z566 28),Z4675,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1461,Z5317,Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z5841,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6672,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4819,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1752 100),(R Z5414 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2521 57),Z6042,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3445,Z6980,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,Z4957,Z1025,Z1025⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5585,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R Z2745 u61 61),Z6318,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z476,Z4031,Z476,Z476⟩,⟨(R u121 Z1265 121),Z5258,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,Z5791,Z2212,Z2212⟩,⟨(R u121 Z2964 121),Z6508,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z602,Z4736,Z602,Z602⟩,⟨Z1569,Z5364,Z1569,Z1569⟩,⟨(R u126 Z2391 126),Z5862,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 (R u96 Z3294 96) 126),Z6706,(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z4859,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u100 Z1794 100),Z5465,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2602,Z6100,Z2602,Z2602⟩,⟨Z3491,Z7091,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z7262,(R u1 Z18 1)⟩,⟨(R Z887 u20 20),Z4882,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1860 100),Z5488,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2655,Z6176,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),Z3799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u54 Z1080 54),Z5027,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u103 (R u100 Z2062 100) 103),Z5736,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨(R Z2851 u39 39),Z6380,(R Z2851 u39 39),(R Z2851 u39 39)⟩⟩,⟨⟨Z515,Z4311,Z515,Z515⟩,⟨(R u28 Z1346 28),(R Z5281 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2255,(R Z5812 u117 117),Z2255,Z2255⟩,⟨(R u121 Z3055 121),Z6592,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z653,Z4783,Z653,Z653⟩,⟨Z1659,Z5385,Z1659,Z1659⟩,⟨(R u103 Z2435 103),Z5974,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3341,Z6879,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7520,(R u1 Z43 1)⟩,⟨Z932,(R Z4898 u117 117),Z932,Z932⟩,⟨(R Z1893 u39 39),Z5508,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6232,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z344 7),Z3858,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),(R Z5051 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z5756,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2897,Z6428,Z2897,Z2897⟩⟩,⟨⟨(R u28 Z549 28),Z4595,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1392 u92 92),(R Z5299 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2282 100),(R Z5828 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R Z3123 u92 92),Z6640,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z693,Z4804,Z693,Z693⟩,⟨Z1732,Z5402,Z1732,Z1732⟩,⟨Z2500,Z6014,Z2500,Z2500⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,Z7851,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),Z4937,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1946 u46 46),Z5565,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u84 Z2707 84),Z6284,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z440,Z3975,Z440,Z440⟩,⟨(R (R Z1208 u20 20) u32 32),Z5211,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2185,Z5778,Z2185,Z2185⟩,⟨(R u121 Z2952 121),Z6476,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z576,(R Z4693 u117 117),Z576,Z576⟩,⟨(R (R Z1472 u30 30) u61 61),Z5321,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2342,(R Z5848 u117 117),Z2342,Z2342⟩,⟨(R Z3237 u61 61),Z6682,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z758,Z4823,Z758,Z758⟩,⟨Z1756,Z5424,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6052,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3452,Z7012,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z268,Z3741,Z268,Z268⟩,⟨Z1038,Z4964,Z1038,Z1038⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5711,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6332,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z480,Z4053,Z480,Z480⟩,⟨(R u121 Z1274 121),Z5262,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z5795,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6516,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z615,Z4745,Z615,Z615⟩,⟨(R Z1577 u32 32),(R Z5369 u117 117),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2401,Z5866,Z2401,Z2401⟩,⟨(R u126 Z3304 126),Z6713,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4863,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5471,Z1805,Z1805⟩,⟨(R Z2611 u118 118),Z6116,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3503,Z7105,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,Z7147,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4869,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1849 100),(R Z5477 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2620,Z6136,Z2620,Z2620⟩⟩,⟨⟨Z291,Z3760,Z291,Z291⟩,⟨Z1049,Z5013,Z1049,Z1049⟩,⟨Z2044,Z5719,Z2044,Z2044⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6348,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z485,Z4221,Z485,Z485⟩,⟨Z1288,Z5267,Z1288,Z1288⟩,⟨Z2239,Z5800,Z2239,Z2239⟩,⟨(R u57 Z3022 57),Z6526,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z624,Z4768,Z624,Z624⟩,⟨(R u96 Z1586 96),Z5374,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2411,(R Z5871 u117 117),Z2411,Z2411⟩,⟨Z3319,Z6733,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7290,(R u65 Z32 65)⟩,⟨Z897,Z4887,Z897,Z897⟩,⟨(R u100 Z1865 100),(R Z5495 u117 117),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2661,Z6188,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z314 7),Z3821,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1097 u30 30),(R Z5038 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,Z5742,Z2083,Z2083⟩,⟨(R (R Z2873 u87 87) u117 117),Z6390,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩⟩,⟨⟨Z523,Z4359,Z523,Z523⟩,⟨Z1378,Z5286,Z1378,Z1378⟩,⟨Z2271,Z5817,Z2271,Z2271⟩,⟨(R u121 Z3060 121),Z6614,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4791,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5390,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z5984,Z2454,Z2454⟩,⟨Z3357,Z6888,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,Z7628,(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z4903,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u103 Z1899 103),Z5551,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u100 Z2695 100),Z6248,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u1 Z402 1),Z3863,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),Z5197,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z5763,Z2145,Z2145⟩,⟨(R Z2925 u118 118),Z6440,(R Z2925 u118 118),(R Z2925 u118 118)⟩⟩,⟨⟨(R u28 Z556 28),Z4631,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1410 28),Z5304,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2287,(R Z5834 u117 117),Z2287,Z2287⟩,⟨(R u126 Z3198 126),Z6652,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4810,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1741 100),Z5407,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2505,Z6024,Z2505,Z2505⟩,⟨Z3425,Z6920,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3713,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4946,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1973 u118 118),Z5574,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6296,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z460,Z3995,Z460,Z460⟩,⟨Z1235,Z5219,Z1235,Z1235⟩,⟨Z2194,(R Z5783 u117 117),Z2194,Z2194⟩,⟨(R u121 Z2957 121),Z6488,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z590,Z4707,Z590,Z590⟩,⟨(R Z1495 u94 94),Z5326,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2377 126),Z5855,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3259,Z6692,Z3259,Z3259⟩⟩,⟨⟨(R Z779 u32 32),Z4852,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1779,Z5456,Z1779,Z1779⟩,⟨(R u54 Z2561 54),Z6068,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3469,Z7038,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,Z7158,(R u1 Z11 1)⟩,⟨(R u65 Z856 65),Z4873,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1853 100),Z5481,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2634,Z6152,Z2634,Z2634⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3775,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5019,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R Z2053 u36 36) u39 39),Z5724,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2827,Z6358,Z2827,Z2827⟩⟩,⟨⟨Z489,Z4279,Z489,Z489⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5273 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2243,Z5804,Z2243,Z2243⟩,⟨(R u57 Z3032 57),Z6572,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z644,Z4774,Z644,Z644⟩,⟨(R u96 Z1641 96),(R Z5378 u117 117),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R Z2425 u39 39),Z5958,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3323,Z6749,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3610,Z7373,(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z4891,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1869 100),Z5501,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2665,Z6208,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),Z3830,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,Z5042,Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z5747 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u54 Z2882 54),Z6404,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4407 u117 117),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1385,Z5290,Z1385,Z1385⟩,⟨Z2275,Z5821,Z2275,Z2275⟩,⟨(R (R Z3092 u58 58) u64 64),Z6624,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z679,(R Z4795 u117 117),Z679,Z679⟩,⟨(R u65 Z1701 65),Z5395,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z5998,Z2472,Z2472⟩,⟨Z3375,Z6893,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,Z7728,(R u65 Z68 65)⟩,⟨(R u84 Z952 84),Z4926,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,Z5558,Z1924,Z1924⟩,⟨(R u84 Z2699 84),Z6264,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1186,Z5201,Z1186,Z1186⟩,⟨(R (R Z2161 u46 46) u58 58),Z5769,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z2930 u118 118),Z6448,(R Z2930 u118 118),(R Z2930 u118 118)⟩⟩,⟨⟨(R u28 Z562 28),Z4655,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5310,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2310,Z5838,Z2310,Z2310⟩,⟨(R u126 (R (R Z3210 u94 94) u118 118) 126),Z6666,(R u126 (R (R Z3210 u94 94) u118 118) 126),(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4816,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1749 100),Z5411,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),Z6032,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3439,Z6967,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3719,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4950,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5580,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u54 Z2729 54),Z6304,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z470,Z4019,Z470,Z470⟩,⟨(R u57 Z1248 57),Z5229,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2206,Z5787,Z2206,Z2206⟩,⟨(R u121 Z2961 121),Z6502,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z597 u92 92),Z4731,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1553,Z5334,Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z5859 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3291 126),Z6700,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z797,Z4856,Z797,Z797⟩,⟨(R Z1791 u39 39),Z5461,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u54 Z2579 54),Z6084,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3475,Z7064,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,Z7221,(R u1 Z15 1)⟩,⟨Z882,Z4877,Z882,Z882⟩,⟨(R u100 Z1857 100),Z5485,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2646,Z6168,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z302 7),Z3789,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,Z5024,Z1076,Z1076⟩,⟨(R u103 Z2058 103),Z5732,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2848 u39 39),Z6370,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨Z493,Z4301,Z493,Z493⟩,⟨(R Z1339 u94 94),Z5278,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2249,Z5809,Z2249,Z2249⟩,⟨(R u121 Z3046 121),Z6580,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4780 u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5382,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u103 Z2429 103),Z5966,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3328,Z6857,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7484,(R u1 Z40 1)⟩,⟨Z910,Z4895,Z910,Z910⟩,⟨Z1877,(R Z5505 u117 117),Z1877,Z1877⟩,⟨Z2671,Z6224,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z341 7),Z3839,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5047 u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),Z5751,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u54 Z2890 54),Z6420,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z546,Z4547,Z546,Z546⟩,⟨(R Z1389 u92 92),Z5296,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2279 100),Z5825,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3119 u92 92),Z6634,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z685,Z4799,Z685,Z685⟩,⟨Z1712,(R Z5399 u117 117),Z1712,Z1712⟩,⟨(R (R Z2480 u46 46) u64 64),Z6008,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3385,Z6897,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3690,Z7844,Z87⟩,⟨(R u84 Z1000 84),Z4931,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1931,(R Z5562 u117 117),Z1931,Z1931⟩,⟨(R u100 Z2704 100),Z6272,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),Z5205,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2175,(R Z5775 u117 117),Z2175,Z2175⟩,⟨(R u121 Z2949 121),Z6464,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z568,Z4681,Z568,Z568⟩,⟨(R (R Z1469 u30 30) u61 61),Z5318,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5842,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6674,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4820,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1753 100),Z5415,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2522 57),Z6044,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3446,Z6987,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1027,Z4959,Z1027,Z1027⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5708,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6322,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z477,Z4037,Z477,Z477⟩,⟨(R u121 Z1268 121),Z5259,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,(R Z5792 u117 117),Z2213,Z2213⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6510,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z606,Z4741,Z606,Z606⟩,⟨Z1571,Z5365,Z1571,Z1571⟩,⟨(R u126 Z2393 126),(R Z5863 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3301 126),Z6708,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z811,Z4860,Z811,Z811⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5466,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R Z2607 u118 118),Z6104,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3498,Z7093,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,Z7266,(R u65 Z21 65)⟩,⟨(R Z888 u20 20),Z4883,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1861 100),(R Z5490 u117 117),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2657,Z6178,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z308 7),Z3800,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,Z5031,Z1082,Z1082⟩,⟨(R u100 Z2067 100),Z5738,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2856,Z6382,Z2856,Z2856⟩⟩,⟨⟨Z517,Z4343,Z517,Z517⟩,⟨(R u28 Z1347 28),Z5282,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2258,(R Z5813 u117 117),Z2258,Z2258⟩,⟨(R u121 Z3056 121),Z6596,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z654,Z4784,Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5386 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2438 103),Z5976,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3351,Z6884,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,Z7562,(R u1 Z44 1)⟩,⟨Z935,(R Z4899 u117 117),Z935,Z935⟩,⟨(R Z1894 u39 39),Z5537,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6236,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z387,Z3859,Z387,Z387⟩,⟨(R u7 Z1139 7),(R Z5053 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z5757 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2910,Z6432,Z2910,Z2910⟩⟩,⟨⟨Z551,Z4603,Z551,Z551⟩,⟨Z1393,Z5300,Z1393,Z1393⟩,⟨(R u100 Z2283 100),Z5829,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6644,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z699 u94 94),Z4805,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1734 u36 36),Z5403,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2501,Z6016,Z2501,Z2501⟩,⟨Z3412,Z6909,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z4941,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1954,Z5570,Z1954,Z1954⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6286,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z452,Z3985,Z452,Z452⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5214,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2186,(R Z5779 u117 117),Z2186,Z2186⟩,⟨(R u121 Z2953 121),Z6478,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z577,(R Z4695 u117 117),Z577,Z577⟩,⟨(R Z1473 u61 61),Z5322,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2344,Z5850,Z2344,Z2344⟩,⟨Z3247,Z6684,Z3247,Z3247⟩⟩,⟨⟨Z762,Z4824,Z762,Z762⟩,⟨Z1757,(R Z5427 u117 117),Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6054,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3454,Z7014,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z269,Z3754,Z269,Z269⟩,⟨Z1041,Z4970,Z1041,Z1041⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5713 u117 117),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6334,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z481,Z4055,Z481,Z481⟩,⟨(R u121 Z1276 121),Z5263,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z5796,Z2233,Z2233⟩,⟨Z3018,Z6518,Z3018,Z3018⟩⟩,⟨⟨Z618,Z4746,Z618,Z618⟩,⟨(R Z1578 u32 32),Z5370,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2402,Z5867,Z2402,Z2402⟩,⟨(R u126 (R u96 Z3305 96) 126),Z6723,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4865,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1845 100),Z5473,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2612 u118 118),Z6120,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3505,Z7116,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,Z7150,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4870,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1850 100),Z5478,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2623,Z6144,Z2623,Z2623⟩⟩,⟨⟨Z292,Z3762,Z292,Z292⟩,⟨Z1054,Z5015,Z1054,Z1054⟩,⟨Z2045,(R Z5721 u117 117),Z2045,Z2045⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6352,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z486,Z4235,Z486,Z486⟩,⟨(R u28 Z1290 28),Z5268,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2240,Z5801,Z2240,Z2240⟩,⟨(R u57 Z3029 57),Z6528,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z625,Z4769,Z625,Z625⟩,⟨Z1592,Z5375,Z1592,Z1592⟩,⟨Z2413,Z5872,Z2413,Z2413⟩,⟨Z3320,Z6735,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,Z7292,(R u65 Z33 65)⟩,⟨Z899,Z4888,Z899,Z899⟩,⟨(R u100 Z1866 100),Z5496,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2662,Z6190,Z2662,Z2662⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z3823,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1103,Z5039,Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R Z5743 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,Z6392,Z2878,Z2878⟩⟩,⟨⟨Z529,Z4363,Z529,Z529⟩,⟨Z1379,Z5287,Z1379,Z1379⟩,⟨Z2272,Z5818,Z2272,Z2272⟩,⟨Z3071,Z6616,Z3071,Z3071⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4792,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5391,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z5986,Z2459,Z2459⟩,⟨Z3359,Z6889,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,Z7641,(R u65 Z65 65)⟩,⟨Z943,Z4921,Z943,Z943⟩,⟨Z1902,Z5552,Z1902,Z1902⟩,⟨(R u84 Z2696 84),Z6250,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5198,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z5764 u117 117),Z2151,Z2151⟩,⟨(R Z2926 u118 118),Z6442,(R Z2926 u118 118),(R Z2926 u118 118)⟩⟩,⟨⟨Z557,(R Z4633 u117 117),Z557,Z557⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5307 u117 117),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u100 Z2288 100),Z5835,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3200 126),Z6654,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4811,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R Z5408 u117 117),Z1743,Z1743⟩,⟨Z2506,Z6026,Z2506,Z2506⟩,⟨Z3427,Z6928,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3715,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4947,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1974 u118 118),Z5575,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2720 54),Z6298,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z461,Z4007,Z461,Z461⟩,⟨(R u57 Z1239 57),Z5220,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z5784 u117 117),Z2196,Z2196⟩,⟨(R u121 Z2958 121),Z6492,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4709 u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1496 u94 94),Z5331,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2380 126),Z5856,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3260,Z6694,Z3260,Z3260⟩⟩,⟨⟨(R Z782 u32 32),Z4853,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z1787 u36 36) u39 39),Z5457,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u54 Z2566 54),Z6076,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3471,Z7040,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,Z7168,(R u1 Z12 1)⟩,⟨Z859,Z4874,Z859,Z859⟩,⟨(R u100 Z1854 100),Z5482,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2635,Z6160,Z2635,Z2635⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3776,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5020,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z2054 u39 39),Z5725,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2830,Z6360,Z2830,Z2830⟩⟩,⟨⟨Z490,Z4291,Z490,Z490⟩,⟨Z1322,Z5274,Z1322,Z1322⟩,⟨Z2245,Z5805,Z2245,Z2245⟩,⟨(R u57 Z3033 57),Z6574,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4775,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u96 Z1642 96),Z5379,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R Z2426 u39 39),Z5960,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3324,Z6760,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3611,Z7393,(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z4892,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1870 100),Z5502,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2666,Z6212,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z338 7),Z3833,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),Z5044,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5748 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2884,Z6406,Z2884,Z2884⟩⟩,⟨⟨(R Z543 u67 67),Z4415,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1386,Z5292,Z1386,Z1386⟩,⟨(R u100 Z2276 100),Z5822,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3105,Z6628,Z3105,Z3105⟩⟩,⟨⟨Z680,Z4796,Z680,Z680⟩,⟨(R u65 Z1703 65),Z5396,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6002,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3380,Z6894,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,Z7729,(R u65 Z69 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z4927,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1925,Z5559,Z1925,Z1925⟩,⟨(R u100 Z2700 100),Z6266,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,Z5202,Z1198,Z1198⟩,⟨(R (R Z2162 u46 46) u58 58),Z5771,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z6450,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4667,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1447,Z5311,Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5839 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3211,Z6668,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z716 7),Z4817,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),(R Z5412 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2516 57),Z6036,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3722,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4951,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u103 (R u71 Z2010 71) 103),(R Z5581 u117 117),(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2735,Z6308,Z2735,Z2735⟩⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,⟨(R u57 Z1250 57),(R Z5231 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,Z5789,Z2207,Z2207⟩,⟨(R u121 Z2962 121),Z6504,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4734,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1566,(R Z5336 u117 117),Z1566,Z1566⟩,⟨(R u126 Z2388 126),Z5860,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3292 126),Z6702,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u96 Z800 96),Z4857,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u103 (R u100 Z1792 100) 103),Z5462,(R u103 (R u100 Z1792 100) 103),(R u103 (R u100 Z1792 100) 103)⟩,⟨(R Z2584 u58 58),Z6092,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3488,Z7078,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,Z7224,(R u1 Z16 1)⟩,⟨Z884,(R Z4879 u117 117),Z884,Z884⟩,⟨(R u100 Z1858 100),Z5486,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2649,Z6172,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z303 7),Z3793,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1077,(R Z5025 u117 117),Z1077,Z1077⟩,⟨(R u103 Z2059 103),(R Z5734 u117 117),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2849 u39 39),Z6374,(R Z2849 u39 39),(R Z2849 u39 39)⟩⟩,⟨⟨Z503,Z4303,Z503,Z503⟩,⟨(R (R Z1340 u92 92) u94 94),Z5279,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2252,Z5810,Z2252,Z2252⟩,⟨(R u121 Z3047 121),Z6584,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4781,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5383,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u103 Z2432 103),Z5968,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3333,Z6858,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7486,(R u1 Z41 1)⟩,⟨Z915,Z4896,Z915,Z915⟩,⟨Z1879,Z5506,Z1879,Z1879⟩,⟨Z2677,Z6226,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z342 7),Z3840,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1132 7),Z5048,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),Z5754,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u54 Z2891 54),Z6422,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z547,Z4571,Z547,Z547⟩,⟨(R Z1390 u92 92),Z5297,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2280,Z5826,Z2280,Z2280⟩,⟨(R Z3120 u92 92),Z6636,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z689,Z4802,Z689,Z689⟩,⟨Z1720,Z5400,Z1720,Z1720⟩,⟨Z2487,Z6010,Z2487,Z2487⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,Z7845,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4933 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u54 Z1936 54),Z5563,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u84 Z2705 84),Z6276,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1206 u32 32),Z5206,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2177,Z5776,Z2177,Z2177⟩,⟨(R u121 Z2950 121),Z6468,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z573,Z4683,Z573,Z573⟩,⟨(R (R Z1470 u30 30) u61 61),Z5319,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2330,Z5844,Z2330,Z2330⟩,⟨(R (R Z3234 u61 61) u64 64),Z6676,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4821,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),Z5416,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2535 121),Z6046,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3449,Z6990,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z247,Z3738,Z247,Z247⟩,⟨Z1028,Z4960,Z1028,Z1028⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5709,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6324,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z478,Z4039,Z478,Z478⟩,⟨(R u121 Z1270 121),Z5260,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z5793,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6512,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z609,Z4742,Z609,Z609⟩,⟨Z1572,Z5366,Z1572,Z1572⟩,⟨(R u126 Z2394 126),(R Z5864 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3302 126),Z6710,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5467,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R Z2608 u118 118),Z6108,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3500,Z7103,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7267,(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z4884,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1862 100),Z5491,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2658,Z6180,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z309 7),Z3803,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u54 Z1083 54),(R Z5032 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u100 Z2068 100),(R Z5739 u117 117),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u103 Z2857 103),Z6384,(R u103 Z2857 103),(R u103 Z2857 103)⟩⟩,⟨⟨Z518,Z4347,Z518,Z518⟩,⟨(R u28 Z1349 28),Z5283,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2261,Z5814,Z2261,Z2261⟩,⟨(R u121 Z3057 121),Z6600,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z657,Z4788,Z657,Z657⟩,⟨(R u1 Z1666 1),Z5387,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u103 Z2441 103),Z5978,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3352,Z6885,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,Z7566,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R Z4900 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1895 u39 39),(R Z5538 u117 117),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6238,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z3860,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z5054,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5758,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2911,Z6434,Z2911,Z2911⟩⟩,⟨⟨(R u28 Z552 28),Z4615,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1397 28),Z5301,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2284,Z5831,Z2284,Z2284⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6646,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4806,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1735 u36 36),(R Z5404 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2502,Z6018,Z2502,Z2502⟩,⟨Z3413,Z6911,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R u84 Z1009 84),Z4943,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1957,Z5571,Z1957,Z1957⟩,⟨(R u100 Z2709 100),Z6288,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z453,Z3987,Z453,Z453⟩,⟨(R u84 Z1221 84),Z5215,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2187,Z5780,Z2187,Z2187⟩,⟨(R u121 Z2954 121),Z6480,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z579,Z4697,Z579,Z579⟩,⟨Z1484,(R Z5323 u117 117),Z1484,Z1484⟩,⟨Z2345,Z5852,Z2345,Z2345⟩,⟨Z3256,Z6686,Z3256,Z3256⟩⟩,⟨⟨Z765,Z4825,Z765,Z765⟩,⟨Z1758,Z5428,Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6056,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3455,Z7023,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z270,Z3756,Z270,Z270⟩,⟨Z1044,Z5006,Z1044,Z1044⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5714,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6340,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z482,Z4059,Z482,Z482⟩,⟨(R u121 Z1277 121),(R Z5264 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,Z5797,Z2236,Z2236⟩,⟨(R u57 Z3019 57),Z6520,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z620,Z4748,Z620,Z620⟩,⟨Z1579,Z5371,Z1579,Z1579⟩,⟨Z2404,Z5868,Z2404,Z2404⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6725,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4866,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1846 100),Z5474,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2613,Z6124,Z2613,Z2613⟩,⟨Z3506,Z7126,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,Z7153,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z4871,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1851 100),Z5479,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2625,Z6148,Z2625,Z2625⟩⟩,⟨⟨Z293,Z3763,Z293,Z293⟩,⟨(R (R Z1070 u69 69) u87 87),Z5016,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2050,Z5722,Z2050,Z2050⟩,⟨Z2825,Z6354,Z2825,Z2825⟩⟩,⟨⟨Z487,Z4255,Z487,Z487⟩,⟨(R u28 Z1291 28),Z5270,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2241,Z5802,Z2241,Z2241⟩,⟨(R u57 Z3030 57),Z6530,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z631,Z4770,Z631,Z631⟩,⟨(R (R Z1605 u79 79) u87 87),Z5376,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2417,Z5954,Z2417,Z2417⟩,⟨Z3321,Z6741,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3596,Z7303,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z901 84),Z4889,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1867 100),Z5497,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2663,Z6192,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),Z3824,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,Z5040,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5744,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u54 Z2879 54),Z6394,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z535,Z4403,Z535,Z535⟩,⟨Z1381,(R Z5288 u117 117),Z1381,Z1381⟩,⟨(R u100 Z2273 100),(R Z5819 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u28 Z3080 28),Z6620,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4793,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5393 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,Z5988,Z2461,Z2461⟩,⟨Z3372,Z6890,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z7683,(R u65 Z66 65)⟩,⟨(R u84 Z945 84),Z4922,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u103 Z1908 103),Z5553,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨Z2697,Z6252,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z418 65),Z3868,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5199,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5765,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2927 u118 118),Z6444,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u28 Z558 28),Z4643,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R Z5308 u117 117),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨Z2291,Z5836,Z2291,Z2291⟩,⟨(R u126 Z3202 126),Z6656,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4812,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,Z5409,Z1744,Z1744⟩,⟨Z2507,Z6028,Z2507,Z2507⟩,⟨Z3428,Z6942,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3716,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1019 84),(R Z4948 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1975 u118 118),(R Z5577 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 Z2722 54),Z6300,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z467,Z4011,Z467,Z467⟩,⟨(R u57 Z1242 57),Z5227,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5785 u117 117),Z2198,Z2198⟩,⟨(R u121 Z2959 121),Z6498,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4715 u117 117),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1497 u94 94),Z5332,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2382 126),(R Z5857 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3261,Z6696,Z3261,Z3261⟩⟩,⟨⟨(R Z783 u32 32),Z4854,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1788 u36 36) u39 39),Z5458,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u54 Z2572 54),Z6080,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3472,Z7049,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,Z7172,(R u1 Z13 1)⟩,⟨Z864,Z4875,Z864,Z864⟩,⟨(R u100 Z1855 100),Z5483,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2638,Z6162,Z2638,Z2638⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3780,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5022,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z2055 u36 36) u39 39),(R Z5728 u117 117),(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2836,Z6366,Z2836,Z2836⟩⟩,⟨⟨Z491,Z4293,Z491,Z491⟩,⟨(R (R Z1336 u92 92) u94 94),Z5275,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2246,Z5806,Z2246,Z2246⟩,⟨(R u57 Z3034 57),Z6576,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4777,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5380,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R Z2427 u39 39),Z5962,(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3326,Z6761,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7475,(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z4893,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1871,(R Z5503 u117 117),Z1871,Z1871⟩,⟨Z2667,Z6216,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z339 7),Z3835,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5045,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),(R Z5749 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2885,Z6408,Z2885,Z2885⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4535,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1387,(R Z5294 u117 117),Z1387,Z1387⟩,⟨(R u100 Z2277 100),Z5823,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3114,Z6630,Z3114,Z3114⟩⟩,⟨⟨Z682,Z4797,Z682,Z682⟩,⟨(R u65 Z1704 65),Z5397,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6004,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,Z7804,(R u65 Z70 65)⟩,⟨(R u84 Z997 84),Z4928,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u54 Z1927 54),Z5560,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6268,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5203,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2166,Z5772,Z2166,Z2166⟩,⟨(R u57 Z2947 57),Z6452,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4671,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1458,Z5316,Z1458,Z1458⟩,⟨(R (R Z2318 u46 46) u61 61),Z5840,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3231,Z6670,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),Z4818,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1751 100),(R Z5413 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2518 57),Z6040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3443,Z6978,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z4956,Z1023,Z1023⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5583 u117 117),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2738,Z6316,Z2738,Z2738⟩⟩,⟨⟨Z473,Z4027,Z473,Z473⟩,⟨(R u57 Z1254 57),Z5232,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2210,Z5790,Z2210,Z2210⟩,⟨(R u121 Z2963 121),Z6506,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,Z4735,Z599,Z599⟩,⟨Z1568,Z5337,Z1568,Z1568⟩,⟨(R u126 Z2390 126),Z5861,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3293 126),Z6704,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u96 Z803 96),Z4858,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1793 100),Z5464,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2596,Z6094,Z2596,Z2596⟩,⟨Z3489,Z7082,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,Z7259,(R u1 Z17 1)⟩,⟨(R Z885 u20 20),Z4880,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1859 100),Z5487,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2652,Z6174,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),Z3795,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5026,Z1079,Z1079⟩,⟨(R u103 (R u100 Z2061 100) 103),Z5735,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨(R Z2850 u39 39),Z6376,(R Z2850 u39 39),(R Z2850 u39 39)⟩⟩,⟨⟨Z514,Z4307,Z514,Z514⟩,⟨Z1341,Z5280,Z1341,Z1341⟩,⟨Z2254,(R Z5811 u117 117),Z2254,Z2254⟩,⟨(R u121 Z3048 121),Z6588,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,Z4782,Z652,Z652⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5384,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2433,Z5970,Z2433,Z2433⟩,⟨Z3337,Z6869,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7510,(R u1 Z42 1)⟩,⟨Z917,Z4897,Z917,Z917⟩,⟨Z1888,Z5507,Z1888,Z1888⟩,⟨(R (R Z2689 u20 20) u36 36),Z6228,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z343 7),Z3854,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1135 7),Z5050,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z5755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u54 Z2894 54),Z6424,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z548,Z4583,Z548,Z548⟩,⟨(R Z1391 u92 92),Z5298,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2281,Z5827,Z2281,Z2281⟩,⟨(R Z3121 u92 92),Z6638,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z691,Z4803,Z691,Z691⟩,⟨Z1729,Z5401,Z1729,Z1729⟩,⟨Z2495,Z6012,Z2495,Z2495⟩,⟨Z3388,Z6899,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3694,Z7849,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1003 84),Z4934,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1937,Z5564,Z1937,Z1937⟩,⟨(R u100 Z2706 100),Z6280,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z436,Z3886,Z436,Z436⟩,⟨(R (R Z1207 u20 20) u32 32),Z5207,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2183,Z5777,Z2183,Z2183⟩,⟨(R u121 Z2951 121),Z6472,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z574,Z4687,Z574,Z574⟩,⟨(R (R Z1471 u30 30) u61 61),Z5320,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2339,(R Z5847 u117 117),Z2339,Z2339⟩,⟨(R (R Z3235 u61 61) u64 64),Z6680,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4822 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z5423,Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6048,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3451,Z7005,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z267,Z3739,Z267,Z267⟩,⟨Z1032,(R Z4962 u117 117),Z1032,Z1032⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5710,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6328,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z479,Z4043,Z479,Z479⟩,⟨(R u121 Z1271 121),Z5261,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z5794,Z2224,Z2224⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6514,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z612,Z4743,Z612,Z612⟩,⟨(R Z1574 u32 32),Z5367,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2396,(R Z5865 u117 117),Z2396,Z2396⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6712,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4862,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1799 100),Z5470,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2610,Z6112,Z2610,Z2610⟩,⟨Z3501,Z7104,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,Z7278,(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R Z4885 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1863 100),Z5492,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2659,Z6182,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z311 7),Z3806,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1088,Z5036,Z1088,Z1088⟩,⟨Z2070,Z5740,Z2070,Z2070⟩,⟨(R u103 Z2859 103),Z6386,(R u103 Z2859 103),(R u103 Z2859 103)⟩⟩,⟨⟨Z519,Z4351,Z519,Z519⟩,⟨Z1355,Z5284,Z1355,Z1355⟩,⟨Z2269,Z5815,Z2269,Z2269⟩,⟨(R u121 Z3058 121),Z6604,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z663,Z4789,Z663,Z663⟩,⟨(R u1 Z1672 1),Z5388,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u103 Z2444 103),Z5980,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3353,Z6886,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,Z7599,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4901,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1897 u39 39),Z5541,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2693,Z6240,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z392 1),Z3861,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z5055,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,Z5759,Z2131,Z2131⟩,⟨Z2921,Z6436,Z2921,Z2921⟩⟩,⟨⟨(R u28 Z554 28),Z4619,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1398 28),Z5302,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2285 100),(R Z5832 u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6648,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z702 u94 94),Z4807,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1739 100),Z5405,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2503,Z6020,Z2503,Z2503⟩,⟨Z3422,Z6912,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3710,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1012 84),Z4944,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1963,Z5572,Z1963,Z1963⟩,⟨(R u84 Z2710 84),Z6292,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z456,Z3991,Z456,Z456⟩,⟨(R u96 Z1223 96),Z5216,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2188,Z5781,Z2188,Z2188⟩,⟨(R u121 Z2955 121),Z6484,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z581,Z4699,Z581,Z581⟩,⟨Z1485,Z5324,Z1485,Z1485⟩,⟨Z2346,(R Z5853 u117 117),Z2346,Z2346⟩,⟨Z3257,Z6688,Z3257,Z3257⟩⟩,⟨⟨Z771,Z4849,Z771,Z771⟩,⟨Z1763,Z5429,Z1763,Z1763⟩,⟨(R Z2556 u117 117),Z6058,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3456,Z7025,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z271,Z3758,Z271,Z271⟩,⟨Z1046,Z5009,Z1046,Z1046⟩,⟨(R u103 Z2024 103),Z5715,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6342,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z483,Z4103,Z483,Z483⟩,⟨(R u121 Z1279 121),Z5265,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R Z5798 u117 117),Z2237,Z2237⟩,⟨(R u57 Z3020 57),Z6522,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z621,Z4749,Z621,Z621⟩,⟨(R u96 Z1580 96),Z5372,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2407,(R Z5869 u117 117),Z2407,Z2407⟩,⟨Z3317,Z6726,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),Z4867,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1847 100),Z5475,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2616,Z6126,Z2616,Z2616⟩,⟨Z3517,Z7145,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38873 ok38873)
