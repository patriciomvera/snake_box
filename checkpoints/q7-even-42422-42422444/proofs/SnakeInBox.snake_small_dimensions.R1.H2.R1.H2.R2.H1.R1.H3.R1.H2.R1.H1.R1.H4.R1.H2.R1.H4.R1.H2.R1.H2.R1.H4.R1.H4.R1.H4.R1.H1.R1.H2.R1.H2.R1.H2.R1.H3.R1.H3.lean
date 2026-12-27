import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s38850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178785) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 139648178307096) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839556) (lf 1080987063388209224) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1859683) (lf 7010483408616565243930) (lf 1859683) (lf 1859683))) (node (node (lf 6198790635083801870468) (lf 3178833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 126455112319016) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124497688531337228) (lf 792718204664676378) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7583899689) (lf 8781623046772594769956) (lf 7583899689) (lf 7583899689))) (node (node (lf 11879456905) (lf 3506559) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 1117004865827602476) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 7305793433487435923464) (lf 1745107) (lf 1745107)) (lf 9372026984762366017742)) (node (node (lf 48929945329673) (lf 1008906381418037302) (lf 48929945329673) (lf 48929945329673)) (node (lf 171531867439128) (lf 128658162139236) (lf 171531867439128) (lf 171531867439128)) (node (lf 136904298930389) (lf 8781559983183671934988) (lf 136904298930389) (lf 136904298930389)) (lf 1007723))) (node (node (node (lf 1204363) (lf 3244331) (lf 1204363) (lf 1204363)) (node (lf 15100813471) (lf 9150539907251877609496) (lf 15100813471) (lf 15100813471)) (node (lf 4899528773) (lf 9150539935839179931724) (lf 4899528773) (lf 4899528773)) (node (lf 7315693667) (lf 7969759136447480545306) (lf 7315693667) (lf 7315693667))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782921) (lf 1008898681950765096) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 5682227753418909384712) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962027) (lf 8191264189316566958122) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 1138716) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 6051198665889813790732) (lf 119311307530437) (lf 119311307530437)) (lf 132507124760752)) (node (node (lf 720660063086346376) (lf 981896878281670732) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819292335) (lf 981884780365283382) (lf 12819292335) (lf 12819292335)) (node (lf 122060489244874) (lf 7231844334202947633172) (lf 122060489244874) (lf 122060489244874)) (lf 140204243140798))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 14227767324) (lf 15235080355) (lf 15235080355)) (node (lf 5436416009) (lf 9372062998708729348180) (lf 5436416009) (lf 5436416009)) (node (lf 61029808136231) (lf 7969930273233320935450) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 3228009) (lf 647215) (lf 647215)) (node (lf 96768366002340) (lf 9150566937645734903848) (lf 96768366002340) (lf 96768366002340)) (node (lf 53331750412365) (lf 7453160220494521352200) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693613) (lf 7674737355146901635140) (lf 7315693613) (lf 7315693613))) (node (node (lf 116558434312338) (lf 128652189450284) (lf 116558434312338) (lf 116558434312338)) (node (lf 3959873587) (lf 15033172040) (lf 3959873587) (lf 3959873587)) (node (lf 14967005335) (lf 7674521151578461880332) (lf 14967005335) (lf 14967005335)) (lf 1859795)) (node (node (lf 86871821664394) (lf 1080983766665396314) (lf 86871821664394) (lf 86871821664394)) (node (lf 5033746499) (lf 125351037042746) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862875) (lf 7453376399873705295892) (lf 140202833862875) (lf 140202833862875)) (lf 3293449))) (node (node (node (lf 1122439) (lf 3162439) (lf 1122439) (lf 1122439)) (node (lf 125355399856260) (lf 1080987063388209180) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314768067) (lf 9372063008604333998182) (lf 129207314768067) (lf 129207314768067)) (node (lf 6913040457) (lf 7305658340891777351716) (lf 6913040457) (lf 6913040457))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 15435874348) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 6493992579054663139336) (lf 132506252353741) (lf 132506252353741)) (lf 132507192090855)) (node (node (lf 12282159251) (lf 15435874315) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 128657088397396) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 6272640659568023879692) (lf 66526426865737) (lf 66526426865737)) (lf 17114783975)) (node (node (lf 4228128799) (lf 9150341748868272947224) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 1080976068271767624) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 6272613643467817746454) (lf 53332690018337) (lf 53332690018337)) (lf 3162391)))) (node (node (node (node (lf 155659) (lf 3293473) (lf 155659) (lf 155659)) (node (lf 53328528793629) (lf 8486322012608304431128) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630151028807) (lf 1053967664244621384) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913024067) (lf 7969714100451206758426) (lf 6913024067) (lf 6913024067))) (node (node (lf 756688309946753158) (lf 3375445) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8486322024707362447494) (lf 139649252048936) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 936861435992506508) (lf 909815093511405600) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13282160192310947151912) (lf 7453340380972290916390) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 14027202705) (lf 83572212072472) (lf 14027202705) (lf 14027202705)) (node (lf 7449468967) (lf 1053967664244621356) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 7453376393276635529224) (lf 1794259) (lf 1794259)) (lf 9372026984762097385646)) (node (node (lf 5972959257) (lf 1080963975456096310) (lf 5972959257) (lf 5972959257)) (node (lf 32439015923739) (lf 128658296356966) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 7453160227091591118868) (lf 1794139) (lf 1794139)) (lf 2089087))) (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (node (lf 1008894837821472912) (lf 11274616860) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120453641) (lf 8634103159368411021388) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909316706469) (lf 7231979445490303877146) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 79174300680324) (lf 3293535) (lf 79174300680324) (lf 79174300680324)) (node (lf 2751766537) (lf 1080956277062434856) (lf 2751766537) (lf 2751766537)) (node (lf 14027448523) (lf 7674476113383164837896) (lf 14027448523) (lf 14027448523)) (node (lf 130857656139946) (lf 7453376415266868084784) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7748434236364146507923) (lf 136348770959388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126824) (lf 139650191573046) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 118761551708308) (lf 7010429357724455305228) (lf 118761551708308) (lf 118761551708308)) (lf 958563)) (node (node (lf 972865490711134344) (lf 1080976070084001868) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325151) (lf 1053942375476953142) (lf 17114325151) (lf 17114325151)) (node (lf 999919527894007962) (lf 6493992585651732906004) (lf 999919527894007962) (lf 999919527894007962)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3506491) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 15704342556) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 9150621011627589025888) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941383) (lf 7453232291282698944544) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302673) (lf 3441003) (lf 1302673) (lf 1302673)) (node (lf 96768365985928) (lf 9371972902526925963304) (lf 96768365985928) (lf 96768365985928)) (node (lf 62128917192783) (lf 6051225685288554807304) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574827) (lf 8191327254005001420868) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 30238650343447) (lf 12214951990) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 16107044936) (lf 1499191) (lf 1499191)) (node (lf 16577716375) (lf 7010456379322219577356) (lf 16577716375) (lf 16577716375)) (lf 991349)) (node (node (lf 981871590588432522) (lf 1053968765970890854) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624713411) (lf 139646433034298) (lf 13624713411) (lf 13624713411)) (node (lf 15101321375) (lf 8191264177221939052564) (lf 15101321375) (lf 15101321375)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 11274649640) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 9372063014101892137072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584145449) (lf 7969759141945038684196) (lf 7584145449) (lf 7584145449))) (node (node (lf 5435957261) (lf 3375485) (lf 5435957261) (lf 5435957261)) (node (lf 59926403964941) (lf 17046683692) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069898670284) (lf 8781388844198808289288) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 140203907735783)) (node (node (lf 18143619768341) (lf 16107233392) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 123159932829786) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287234073) (lf 7305676342096147333132) (lf 53332287234073) (lf 53332287234073)) (lf 16577781943)) (node (node (lf 6375596059) (lf 100065759117336) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 1026937269984591944) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315872) (lf 7453223278585886048278) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293463)))) (node (node (node (node (lf 548883) (lf 3162407) (lf 548883) (lf 548883)) (node (lf 53328528744465) (lf 954846689523990552) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736542807803314182) (lf 1053968763756265544) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789635) (lf 7453223280784909303834) (lf 15369789635) (lf 15369789635))) (node (node (lf 352267) (lf 3490133) (lf 352267) (lf 352267)) (node (lf 2751782949) (lf 8486322021404397453352) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 909820591069544490) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 8191264187117543702566) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 83572212432920) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 1117024657037197356) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 7969903241739952013320) (lf 14698569875) (lf 14698569875)) (lf 7584210993)) (node (node (lf 119307280507029) (lf 119856096297032) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 131957099724906) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002698) (lf 7010456383720266088468) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 14093884496544902529086))) (node (node (node (lf 872488965) (lf 3309873) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 1035920280117379100) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 9150666036628746534988) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909249589412) (lf 7969849208440028119066) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 139275) (lf 3408225) (lf 139275) (lf 139275)) (node (lf 401449) (lf 8412634124301227360296) (lf 401449) (lf 401449)) (node (lf 13893198023) (lf 6051198663690790535176) (lf 13893198023) (lf 13893198023)) (node (lf 7584194667) (lf 8781560002974881234992) (lf 7584194667) (lf 7584194667))) (node (node (lf 46731190509573) (lf 11275427880) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030849705) (lf 15301640250) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564352199) (lf 7674512144379207122956) (lf 14564352199) (lf 14564352199)) (lf 1007699)) (node (node (lf 32437539397651) (lf 1026937272601968724) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564849) (lf 8855355989767643299894) (lf 1564849) (lf 1564849)) (node (lf 53332690034719) (lf 7231889370199221420052) (lf 53332690034719) (lf 53332690034719)) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3244351) (lf 13221601413) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 116553870278684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 8855473108646722584676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720846534) (lf 7453367399271520305184) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433739) (lf 3285391) (lf 1433739) (lf 1433739)) (node (lf 90068884478223274941366282) (lf 9150638995239772962856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 7305604282303086018568) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324327) (lf 8191291228506517274698) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10256632915856673923078) (lf 1138760) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3691307031) (lf 126457528238156) (lf 3691307031) (lf 3691307031)) (node (lf 1108007568621060246) (lf 7969687071156861091852) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 8121147447)) (node (node (lf 18143888187405) (lf 1144046256076603504) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1144039658134208570) (lf 14161600707) (lf 14161600707)) (node (lf 17114587355) (lf 6125012669280108625942) (lf 17114587355) (lf 17114587355)) (lf 3211535))) (node (node (node (lf 79790579942186610048679940) (lf 3195211) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952419553286) (lf 1026913080728453160) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 666609718516678668) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121098341) (lf 8781442902787499622436) (lf 8121098341) (lf 8121098341))) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 11068532859376786292748) (lf 119852807815212) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1080987069898670224) (lf 7969741112153366380552) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 140203907735727)) (node (node (lf 2214797335) (lf 16644104312) (lf 2214797335) (lf 2214797335)) (node (lf 1107986125593821334) (lf 136354072559706) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691900407449987481624) (lf 7969786150348663422988) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 8121147481)) (node (node (lf 10805829787) (lf 116558433779736) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 1144030862041055304) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179297) (lf 7453277321781414592534) (lf 123710025179297) (lf 123710025179297)) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884619280) (lf 1080947480969412632) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503843527) (lf 1080992560946430024) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 7969741122048971030554) (lf 15504007331) (lf 15504007331))) (node (node (lf 1400971) (lf 3342681) (lf 1400971) (lf 1400971)) (node (lf 26940786663433) (lf 1116985074618155048) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 909823890007081008) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261609002) (lf 7453367404769078444074) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10403094675) (lf 1053925885017407512) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 116560447045686) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486623812) (lf 8781623031379431981064) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 13577312605488510795824)) (node (node (lf 88520954912905) (lf 128652189450312) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732412989545260630046) (lf 139654083887216) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066955) (lf 7969687075554907602964) (lf 122610245066955) (lf 122610245066955)) (lf 140204310388927))) (node (node (node (lf 1409392645) (lf 3211577) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 4832198684) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 9371954912317672259668) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 7674755346455666966554) (lf 7986864231) (lf 7986864231))) (node (node (lf 385035) (lf 3424613) (lf 385035) (lf 385035)) (node (lf 92919941079177) (lf 8634031081983163662376) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714439) (lf 7674512142180183867400) (lf 16040714439) (lf 16040714439)) (node (lf 7584194661) (lf 7674755366246876266558) (lf 7584194661) (lf 7584194661))) (node (node (lf 117108257235091) (lf 360459) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030800529) (lf 16643981370) (lf 132503030800529) (lf 132503030800529)) (node (lf 16577667271) (lf 5682272791614206427148) (lf 16577667271) (lf 16577667271)) (lf 111830139851395718072385586)) (node (node (lf 85231410240267290920763402) (lf 1144030862913814612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12752126112) (lf 9150666024534118629430) (lf 12752126112) (lf 12752126112)) (node (lf 12913288357932668928030) (lf 7969786154746709934100) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178761))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 92370051022980) (lf 131948912115740) (lf 92370051022980) (lf 92370051022980)) (node (lf 120410282221763) (lf 9150666049822886068324) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108016365720617126) (lf 8191264183819008819232) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (node (lf 1053937981793255562) (lf 13690830892) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553901350691461298454544) (lf 6125039683181291503624) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 110620845065368920025317422)) (node (node (lf 10671562903) (lf 15033524320) (lf 10671562903) (lf 10671562903)) (node (lf 65425170161703) (lf 119860995244116) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 7674566187574735667212) (lf 1777753) (lf 1777753)) (lf 17114800375)) (node (node (lf 1279039888305586188) (lf 756688304174596120) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 981896874993221704) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 7453178242589612261398) (lf 17114587295) (lf 17114587295)) (lf 3326223))) (node (node (node (lf 79791760605869320014209030) (lf 3457357) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 100617059377319) (lf 11274764328) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 909804098797781004) (lf 44535388872717) (lf 44535388872717)) (node (lf 8120999977) (lf 7453376408669798318116) (lf 8120999977) (lf 8120999977))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 136347495497772) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 7453277314084833198088) (lf 5704933443) (lf 5704933443)) (lf 140203773485263)) (node (node (lf 5972893719) (lf 100064618414134) (lf 5972893719) (lf 5972893719)) (node (lf 8120623145) (lf 128657893703776) (lf 8120623145) (lf 8120623145)) (node (lf 14564368537) (lf 8781541968785162420236) (lf 14564368537) (lf 14564368537)) (lf 16712122584)) (node (node (lf 10671579287) (lf 126454038577176) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964839618) (lf 1080983764853276744) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123709958062240) (lf 7674728322658879438870) (lf 123709958062240) (lf 123709958062240)) (lf 3391773))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 819738699897421848) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 1117015860944044104) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 7231844337501482516506) (lf 6913040483) (lf 6913040483))) (node (node (lf 684626317392527492) (lf 3244369) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6715398561535624495238) (lf 128654135607336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912724082885) (lf 909811794976522266) (lf 114912724082885) (lf 114912724082885)) (node (lf 8120770601) (lf 7453250308979743342630) (lf 8120770601) (lf 8120770601))) (node (node (lf 14026940553) (lf 3539327) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 1117009263874179116) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 7453367386077380771848) (lf 14698586323) (lf 14698586323)) (lf 9372026984762366017710)) (node (node (lf 5972893717) (lf 1026920779927552054) (lf 5972893717) (lf 5972893717)) (node (lf 1405189058061467672) (lf 131956697071716) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 123709622493337) (lf 7969930265536739541004) (lf 123709622493337) (lf 123709622493337)) (lf 1007707))) (node (node (node (lf 1335435) (lf 3260715) (lf 1335435) (lf 1335435)) (node (lf 10805780625) (lf 8486484142194890063896) (lf 10805780625) (lf 10805780625)) (node (lf 40136939708425) (lf 9150566957436944203852) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778806341) (lf 7305703371390492999706) (lf 6778806341) (lf 6778806341))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670245) (lf 1026913080728682536) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 5903588682303826657288) (lf 7449731143) (lf 7449731143)) (node (lf 131407411765419) (lf 8781559999676346351658) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 100064886702108) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 128655075131446) (lf 62125695688749) (lf 62125695688749)) (node (lf 117112149942421) (lf 6124985642184786214924) (lf 117112149942421) (lf 117112149942421)) (lf 132507124760752)) (node (node (lf 7969714099905612644488) (lf 1026932874555457612) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819292319) (lf 1008906378532159542) (lf 12819292319) (lf 12819292319)) (node (lf 122060489244826) (lf 7453205263087864905748) (lf 122060489244826) (lf 122060489244826)) (lf 140203706269886))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 14630469660) (lf 12013887651) (lf 12013887651)) (node (lf 5973286921) (lf 9150621008329054142554) (lf 5973286921) (lf 5973286921)) (node (lf 131407143526599) (lf 8781623041275036631066) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81605370723245044590002182) (lf 3309929) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792726454291169416) (lf 8486511172588747358248) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62127843434573) (lf 7674521149379438624776) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315497005) (lf 7969885260326791331908) (lf 7315497005) (lf 7315497005))) (node (node (lf 116558232961156) (lf 131950724382764) (lf 116558232961156) (lf 116558232961156)) (node (lf 12282388643) (lf 15301640264) (lf 12282388643) (lf 12282388643)) (node (lf 14161600663) (lf 7969669056758351577100) (lf 14161600663) (lf 14161600663)) (lf 1859763)) (node (node (lf 981871590588432522) (lf 1144034161448697946) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644392003) (lf 128649974579258) (lf 6644392003) (lf 6644392003)) (node (lf 123710025195679) (lf 7969885233938512265236) (lf 123710025195679) (lf 123710025195679)) (lf 3326217))) (node (node (node (lf 1237127) (lf 3211591) (lf 1237127) (lf 1237127)) (node (lf 125355601207428) (lf 1117018059967332380) (lf 125355601207428) (lf 125355601207428)) (node (lf 8043708269824413548682) (lf 9150666053121420951658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 6913040425) (lf 7453232293481722200100) (lf 6913040425) (lf 6913040425))) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 59926672416811) (lf 15704342572) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085556881) (lf 7305649318299359805448) (lf 123709085556881) (lf 123709085556881)) (lf 140203907735787)) (node (node (lf 12282224791) (lf 15436177510) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 7305658327697637818380) (lf 48933972287513) (lf 48933972287513)) (lf 2089207)) (node (node (lf 6375612447) (lf 9371702677753190219800) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1117004865827602504) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 7453205264187376533526) (lf 53332689952801) (lf 53332689952801)) (lf 3211543)))) (node (node (node (node (lf 286731) (lf 3326241) (lf 286731) (lf 286731)) (node (lf 18143888220177) (lf 8855256894083166552088) (lf 18143888220177) (lf 18143888220177)) (node (lf 56630151012419) (lf 1080989262411497544) (lf 56630151012419) (lf 56630151012419)) (node (lf 106993846205060452603936802) (lf 6125057707475405668378) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1138699) (lf 3391829) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 819747495050919976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260748) (lf 909815093914058784) (lf 114362968260748) (lf 114362968260748)) (node (lf 13282196221107966115880) (lf 7453367402570055188518) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 7674638256168252833928) (lf 756688309610414104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449600047) (lf 1117018059967332396) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 7674737322161552801800) (lf 1728707) (lf 1728707)) (lf 9372022478413690945710)) (node (node (lf 5972893705) (lf 139647305891898) (lf 5972893705) (lf 5972893705)) (node (lf 11585104751532957909034) (lf 131956831289446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909905947) (lf 7674521155976508391444) (lf 52232909905947) (lf 52232909905947)) (lf 69826975227999))) (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 819747494782369820) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 8855464088253328293964) (lf 5973286983) (lf 5973286983)) (node (lf 15369781444) (lf 7305766421785276301338) (lf 15369781444) (lf 15369781444))) (node (node (lf 918813498284261508) (lf 3318163) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 335909) (lf 1116985074618269736) (lf 335909) (lf 335909)) (node (lf 14027448519) (lf 5534689829625983565832) (lf 14027448519) (lf 14027448519)) (node (lf 130857655943338) (lf 7674755358550294872112) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1220629) (lf 139647305891868) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 589882) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 972894631594852500) (lf 7231790286609372577804) (lf 972894631594852500) (lf 972894631594852500)) (lf 974947)) (node (node (lf 972865490711117960) (lf 1117004867103031372) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 140200551833775) (lf 1080963973643829302) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 7453223277486374420500) (lf 1826911) (lf 1826911)) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404707) (lf 16107044892) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979623499) (lf 9150639026026098540640) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941351) (lf 7453250305681208459296) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 3457387) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 8855473075661373751336) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 6272586614173472079880) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574823) (lf 8781623064364780814404) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84022336846697872777953286) (lf 475147) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405351) (lf 16643981384) (lf 3691405351) (lf 3691405351)) (node (lf 16577519767) (lf 7231817308207136849932) (lf 16577519767) (lf 16577519767)) (lf 958565)) (node (node (lf 18143888236565) (lf 1080992562758418538) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 1008922871206674490) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 7969930269934786052116) (lf 140202833862863) (lf 140202833862863)) (lf 3260685))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 92363808931880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 765686711295754248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121016393) (lf 7305703376888051138596) (lf 8121016393) (lf 8121016393))) (node (node (lf 2214731785) (lf 3391869) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 100060390408236) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322190992) (lf 6494001586253917896712) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507192058063)) (node (node (lf 13745439023113) (lf 16107044875) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 125358956118106) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769369) (lf 7453250294686092181516) (lf 66526963769369) (lf 66526963769369)) (lf 2023607)) (node (node (lf 4228112407) (lf 10201022488) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1035944469373550664) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457250336) (lf 7453232285785140805654) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3326231)))) (node (node (node (node (lf 548899) (lf 3211559) (lf 548899) (lf 548899)) (node (lf 10625473221738958618640) (lf 1008889885857742872) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12027736546106405347334) (lf 1080990361923141704) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789603) (lf 7969732114849716273178) (lf 15369789603) (lf 15369789603))) (node (node (lf 614411) (lf 3539285) (lf 614411) (lf 614411)) (node (lf 22542605918217) (lf 9150404808059149271080) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 909820591472197674) (lf 5436465227) (lf 5436465227)) (node (lf 59930565173323) (lf 7453277332776530870314) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1812127763) (lf 1008889885857349639) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 12214288438) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 8191264170624869285896) (lf 1744981) (lf 1744981)) (lf 62129856716849)) (node (node (lf 88520954929289) (lf 123151745351687) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576148527) (lf 136355146301546) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765696389844703002650) (lf 7231817312605183361044) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 14093884496544902398014))) (node (node (node (lf 1409359877) (lf 3326257) (lf 1409359877) (lf 1409359877)) (node (lf 6644097059) (lf 1053934678895296540) (lf 6644097059) (lf 6644097059)) (node (lf 5436416069) (lf 8634058127770183745620) (lf 5436416069) (lf 5436416069)) (node (lf 15369535652) (lf 7969876230037792391194) (lf 15369535652) (lf 15369535652))) (node (node (lf 253969) (lf 3490145) (lf 253969) (lf 253969)) (node (lf 3288670217) (lf 8486421100596199784488) (lf 3288670217) (lf 3288670217)) (node (lf 14966972619) (lf 6272559592575707807752) (lf 14966972619) (lf 14966972619)) (node (lf 7315742821) (lf 7453367415764194721854) (lf 7315742821) (lf 7315742821))) (node (node (lf 10182728842672787832836) (lf 92368305455144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174686383) (lf 15435874362) (lf 16174686383) (lf 16174686383)) (node (lf 14564352151) (lf 7969660049559096819724) (lf 14564352151) (lf 14564352151)) (lf 811091)) (node (node (lf 50031738724379) (lf 1035944471856726100) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564833) (lf 8265096208204882935862) (lf 1564833) (lf 1564833)) (node (lf 69825498701855) (lf 7453250299084138692628) (lf 69825498701855) (lf 69825498701855)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 3277119) (lf 11074183301) (lf 11074183301)) (node (lf 10773348921001831055364) (lf 125351037042716) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813212455107) (lf 9150621013826612281444) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720846502) (lf 7453376406470775062560) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 3309935) (lf 1695883) (lf 1695883)) (node (lf 90068884532267570048622602) (lf 12214255660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553310987325458780586000) (lf 7453178234893030866952) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 61030076833839) (lf 8781587038866296668234) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10256632915856606773254) (lf 13691347020) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7986405415) (lf 128656551526476) (lf 7986405415) (lf 7986405415)) (node (lf 1108004269683425430) (lf 6272613637970259607564) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 8523800679)) (node (node (lf 1279039888305635348) (lf 10200776728) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235342531) (lf 1080992560946430010) (lf 15235342531) (lf 15235342531)) (node (lf 14967070879) (lf 6272586621870053474326) (lf 14967070879) (lf 14967070879)) (lf 3244303))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 1035920280117411880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710789) (lf 666609718919331852) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584129097) (lf 7453340379872779288612) (lf 7584129097) (lf 7584129097))) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (node (lf 11068532857727317475340) (lf 126450682888236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1080987069898653840) (lf 6494019600652427411464) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 140203773485287)) (node (node (lf 48930482233367) (lf 16643981323) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989974220062870) (lf 139652607492186) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12691900407449987383320) (lf 7453340366678639755276) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 991321)) (node (node (lf 10805829783) (lf 119856968712216) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 1026940568519524424) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025113761) (lf 7969786155846221561878) (lf 123710025113761) (lf 123710025113761)) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 10625756950164750401552) (lf 1116976278525247512) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1035941177349128326) (lf 1117021358502264904) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772442819) (lf 8781397861293667696666) (lf 15772442819) (lf 15772442819))) (node (node (lf 1663115) (lf 3359067) (lf 1663115) (lf 1663115)) (node (lf 3288670247) (lf 918826688061177896) (lf 3288670247) (lf 3288670247)) (node (lf 5302214727) (lf 909831586185822270) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261412394) (lf 7453376411968333201450) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 12013707411) (lf 1143997877564981272) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486623764) (lf 5534689831825006821388) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 132507191877809)) (node (node (lf 119307817394325) (lf 131950724382792) (lf 119307817394325) (lf 119307817394325)) (node (lf 11732696719070832476190) (lf 139654620758136) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245066907) (lf 8781343814799604269076) (lf 122610245066907) (lf 122610245066907)) (lf 140203773386943))) (node (node (node (lf 2483134469) (lf 3227961) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 136347495268380) (lf 15235063971) (lf 15235063971)) (node (lf 4899512329) (lf 9150611997831264501844) (lf 4899512329) (lf 4899512329)) (node (lf 7449927751) (lf 7969903251635556663322) (lf 7449927751) (lf 7449927751))) (node (node (lf 647179) (lf 3457381) (lf 647179) (lf 647179)) (node (lf 97318121824393) (lf 9150539916047970631720) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 7969660047360073564168) (lf 16040845519) (lf 16040845519)) (node (lf 7584194637) (lf 7969903271426765963326) (lf 7584194637) (lf 7584194637))) (node (node (lf 117108257235077) (lf 1138732) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686353) (lf 13690830920) (lf 16174686353) (lf 16174686353)) (node (lf 14564253847) (lf 6272568601973985820684) (lf 14564253847) (lf 14564253847)) (lf 2023651)) (node (node (lf 85232590831888008332066826) (lf 1008926172627337306) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 116553870278714) (lf 1597507) (lf 1597507)) (node (lf 12913288357382577569822) (lf 7453340371076686266388) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211529))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 125355601207458) (lf 136347495497756) (lf 125355601207458) (lf 125355601207458)) (node (lf 129206375243971) (lf 8855491124144743727206) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870067985174806694) (lf 8781559994178788212768) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 3359091) (lf 1695903) (lf 1695903)) (node (lf 128654538793098) (lf 14630469676) (lf 128654538793098) (lf 128654538793098)) (node (lf 123709085573325) (lf 7453205256490795139080) (lf 123709085573325) (lf 123709085573325)) (lf 110621361578709332567638062)) (node (node (lf 12282175639) (lf 15301640203) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730988573316399126) (lf 123159530176596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 7969714092754625363980) (lf 53332287332425) (lf 53332287332425)) (lf 16712130791)) (node (node (lf 1302559) (lf 756688305114120216) (lf 1302559) (lf 1302559)) (node (lf 55530236715075) (lf 1008918473160097864) (lf 55530236715075) (lf 55530236715075)) (node (lf 9371954918371161129118) (lf 7969687076654419230742) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178773))) (node (node (node (lf 92918464454789) (lf 3490125) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005338443943) (lf 11274879016) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124497688531386436) (lf 936825696562053132) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 6778593321) (lf 7674755351953225105444) (lf 6778593321) (lf 6778593321))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 1026932871938015276) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 8781442887394336833544) (lf 5704933395) (lf 5704933395)) (lf 140203773485231)) (node (node (lf 18143619751945) (lf 100064886849590) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120623129) (lf 131956428636256) (lf 8120623129) (lf 8120623129)) (node (lf 16711950553) (lf 7674755338759085572108) (lf 16711950553) (lf 16711950553)) (lf 16712122584)) (node (node (lf 12819095707) (lf 128653061865496) (lf 12819095707) (lf 12819095707)) (node (lf 954875284410613892) (lf 1117012562409111624) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709957996704) (lf 7674755344256643710998) (lf 123709957996704) (lf 123709957996704)) (lf 3440925))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 7822239225953552613400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 43435608825923) (lf 1144037459110920264) (lf 43435608825923) (lf 43435608825923)) (node (lf 7181475939) (lf 7453205266386399789082) (lf 7181475939) (lf 7181475939))) (node (node (lf 756683911430455428) (lf 3293521) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 131952670539816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 909811795379175450) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196226605658701896) (lf 7305703377987562766374) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 11879587985) (lf 1138695) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 1117012562409111596) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 7674728314962298044424) (lf 14295916739) (lf 14295916739)) (lf 8855513644349823500462)) (node (node (lf 2214797321) (lf 1035927979182309430) (lf 2214797321) (lf 2214797321)) (node (lf 171531867324440) (lf 136354743648356) (lf 171531867324440) (lf 171531867324440)) (node (lf 136903762026649) (lf 5903633724897170210836) (lf 136903762026649) (lf 136903762026649)) (lf 1007675))) (node (node (node (lf 1597579) (lf 3309867) (lf 1597579) (lf 1597579)) (node (lf 15100813465) (lf 9150593950447406153752) (lf 15100813465) (lf 15100813465)) (node (lf 48933703852103) (lf 8855446073854818779212) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 7453277323980437848090) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 1035920280117641256) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 7231754255613330292744) (lf 7449862223) (lf 7449862223)) (node (lf 129207851638955) (lf 7453340386469849055280) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 9328721948) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 131953610063926) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 6272559594774731063308) (lf 119311307415701) (lf 119311307415701)) (lf 16174940336)) (node (node (lf 972865490711134356) (lf 1053954472319729740) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 17114325175) (lf 1026920777310076982) (lf 17114325175) (lf 17114325175)) (node (lf 122060489179290) (lf 7674566191972782178324) (lf 122060489179290) (lf 122060489179290)) (lf 1148553160883421374))) (node (node (node (lf 9463472261) (lf 3440955) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 15301640220) (lf 15235113123) (lf 15235113123)) (node (lf 99135164195684672269221896) (lf 9150639022727563657306) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131407143526567) (lf 6125057710773940551712) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1187979) (lf 3342697) (lf 1187979) (lf 1187979)) (node (lf 92919873962120) (lf 8486529186987256873000) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750412361) (lf 7969669054559328321544) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7674755369545411149892) (lf 1957999) (lf 1957999))) (node (node (lf 116558434312324) (lf 136348770959404) (lf 116558434312324) (lf 116558434312324)) (node (lf 12282388627) (lf 15435874376) (lf 12282388627) (lf 12282388627)) (node (lf 16577716423) (lf 6125012663782550487052) (lf 16577716423) (lf 16577716423)) (lf 1728691)) (node (node (lf 119857371897994) (lf 1144037459983581280) (lf 119857371897994) (lf 119857371897994)) (node (lf 97322144410151951708749891) (lf 131948912115770) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321423) (lf 7674755343157132083220) (lf 15101321423) (lf 15101321423)) (lf 3178765))) (node (node (node (lf 1368199) (lf 3227975) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1117019159478976540) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 9372026982006338224234) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121098343) (lf 7674593222366639472676) (lf 8121098343) (lf 8121098343))) (node (node (lf 2214731789) (lf 3187075) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 16107044908) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 7453223270889304653832) (lf 132505178579089) (lf 132505178579089)) (lf 132507192090831)) (node (node (lf 6715326495144419672198) (lf 15704580202) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 136353669906516) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 7453232280287582666764) (lf 66526426865689) (lf 66526426865689)) (lf 17114783927)) (node (node (lf 2080595991) (lf 10200907800) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 981901273039798344) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 7674566193072293806102) (lf 53332287299617) (lf 53332287299617)) (lf 3227927)))) (node (node (node (node (lf 548875) (lf 3195173) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 9150404799263056248856) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027628456416746422278) (lf 1117018059967332424) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504023779) (lf 7010501423015074758682) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 3424597) (lf 106507) (lf 106507)) (node (lf 1384489) (lf 819747495990444072) (lf 1384489) (lf 1384489)) (node (lf 112713499443340) (lf 792727000757698602) (lf 112713499443340) (lf 112713499443340)) (node (lf 13282196226605658472488) (lf 7674755353052736733222) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1204243) (lf 10201686040) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 1080992560946429996) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 7969885227341442498568) (lf 1728659) (lf 1728659)) (lf 1974385)) (node (node (lf 88520954929301) (lf 112159514787912) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104751532957909018) (lf 136354877866086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909840411) (lf 7969669061156398088212) (lf 52232909840411) (lf 52232909840411)) (lf 69826438225983))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 92362869375004) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 9150611993433217990732) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369781412) (lf 7453340374375221149722) (lf 15369781412) (lf 15369781412))) (node (node (lf 112159850864778) (lf 3342687) (lf 112159850864778) (lf 112159850864778)) (node (lf 2751766537) (lf 1144006672785145896) (lf 2751766537) (lf 2751766537)) (node (lf 14966989007) (lf 5682263782215928414216) (lf 14966989007) (lf 14966989007)) (node (lf 129207784521898) (lf 7969903263730184568880) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46731190509587) (lf 11275395112) (lf 46731190509587) (lf 46731190509587)) (node (lf 11216124826914795094032) (lf 14227767354) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112082825364) (lf 7305577262904345001996) (lf 117112082825364) (lf 117112082825364)) (lf 974931)) (node (node (lf 1269787) (lf 1144026464867303500) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 1116992771199664182) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690034767) (lf 7453232284685629177876) (lf 53332690034767) (lf 53332690034767)) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3162431) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 16643981340) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 9150666047623862812768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 7453277327278972731424) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 3162479) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 9150620980841263448104) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843418185) (lf 6493947543058389352456) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897103) (lf 7969930297422576746566) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10256524826167014998022) (lf 1138746) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228309031) (lf 17046683720) (lf 4228309031) (lf 4228309031)) (node (lf 1108007568621060294) (lf 7453178237092054122508) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 958549)) (node (node (lf 18143888236557) (lf 1144042957541720170) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 1117009263874179130) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862815) (lf 5903651740395191353366) (lf 140202833862815) (lf 140202833862815)) (lf 3293453))) (node (node (node (lf 40133852274697) (lf 3408201) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 954855485616783400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 909801899371872264) (lf 1679437) (lf 1679437)) (node (lf 8121016361) (lf 7453277329477995986980) (lf 8121016361) (lf 8121016361))) (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (node (lf 59926672416781) (lf 136347495383084) (lf 59926672416781) (lf 59926672416781)) (node (lf 1080978823360118928) (lf 7453232278088559411208) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507192058031)) (node (node (lf 1677910037) (lf 16107266160) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220161190) (lf 128657491050586) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426767385) (lf 7969759128750899150860) (lf 66526426767385) (lf 66526426767385)) (lf 2039929)) (node (node (lf 6375596055) (lf 10201137176) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 1053958868151468104) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401054597152) (lf 7453250300183650320406) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162395)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 1026904284635660312) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736546106338197510) (lf 1117019159478976584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772475619) (lf 6272640667264605274138) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155211) (lf 3227993) (lf 1155211) (lf 1155211)) (node (lf 2751782949) (lf 954855485616898088) (lf 2751782949) (lf 2751782949)) (node (lf 5436465223) (lf 936842188833816618) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 7969786166841337839658) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570256915) (lf 1008889885857349643) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 12214403126) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 8781559980984648679432) (lf 46734814781461) (lf 46734814781461)) (lf 7584194641)) (node (node (lf 119307817394327) (lf 123151745351691) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576148511) (lf 139653681234026) (lf 34638576148511) (lf 34638576148511)) (node (lf 12765696389844702937114) (lf 7453178241490100633620) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 14093884496544365527102))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 1116985074618007580) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 8634085149367948017748) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 7453376403172240179226) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (node (lf 335881) (lf 9150503887250951602216) (lf 335881) (lf 335881)) (node (lf 16040714443) (lf 6493920521460625080328) (lf 16040714443) (lf 16040714443)) (node (lf 7315742797) (lf 7969876249829001691198) (lf 7315742797) (lf 7315742797))) (node (node (lf 83418980732527781374738436) (lf 1080956277062172679) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879653521) (lf 15704342586) (lf 11879653521) (lf 11879653521)) (node (lf 14967054535) (lf 8191020978444014092300) (lf 14967054535) (lf 14967054535)) (lf 811059)) (node (node (lf 32437673615379) (lf 1053958870366240852) (lf 32437673615379) (lf 32437673615379)) (node (lf 12819243169) (lf 9150539923744552026166) (lf 12819243169) (lf 12819243169)) (node (lf 69825364451407) (lf 7969759133148945661972) (lf 69825364451407) (lf 69825364451407)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3309887) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130211) (lf 126450682888220) (lf 125905424130211) (lf 125905424130211)) (node (lf 120410416455883) (lf 8855491123045232099428) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071983720075411622) (lf 7674755349754201849888) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302663) (lf 3342703) (lf 1302663) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 475180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901283135817486237712) (lf 7969687068957837836296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 69826438324303)) (node (node (lf 10268893331) (lf 14228217940) (lf 10268893331) (lf 10268893331)) (node (lf 34638307680295) (lf 131955086458956) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568620961942) (lf 7231844329804901122060) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 8523800631)) (node (node (lf 1279039888305635340) (lf 1116976278524887064) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161633475) (lf 1117021358502264890) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612319) (lf 6493947550754970746902) (lf 140202699612319) (lf 140202699612319)) (lf 3260687))) (node (node (node (lf 79791760605864921497911300) (lf 3342667) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 1116985074618040360) (lf 100616656707747) (lf 100616656707747)) (node (lf 42336231399437) (lf 720652914045222924) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584129065) (lf 7969849213937586257956) (lf 7584129065) (lf 7584129065))) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (node (lf 11068532859376786243596) (lf 128649974579244) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 7453250292487068925960) (lf 1728595) (lf 1728595)) (lf 131407411994831)) (node (node (lf 1677910025) (lf 16644137080) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 125359358771296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 7453367388276404027404) (lf 15101272277) (lf 15101272277)) (lf 16712122584)) (node (node (lf 12819112095) (lf 123155503644696) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 1035947767908483144) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709622460577) (lf 7453340372176197894166) (lf 123709622460577) (lf 123709622460577)) (lf 3293467)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 10805829785) (lf 9150503878454858579992) (lf 10805829785) (lf 10805829785)) (node (lf 44535120453701) (lf 1117024657037197384) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442787) (lf 7305676349792728727578) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 2751782921) (lf 954855485617012776) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 909831586588475454) (lf 6375989323) (lf 6375989323)) (node (lf 109412288167125515646877738) (lf 7674755355251759988778) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14161191059) (lf 92368305192988) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (node (lf 12544308434414017740820) (lf 5682263784414951669772) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16175186128)) (node (node (lf 119307280490633) (lf 139647305891912) (lf 119307280490633) (lf 119307280490633)) (node (lf 11732696719070564040734) (lf 918834384642572342) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610245001371) (lf 6272613642368306118676) (lf 122610245001371) (lf 122610245001371)) (lf 140204243271902))) (node (node (node (lf 4630618117) (lf 3277113) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 12214255644) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 8634112170965712289876) (lf 5973352521) (lf 5973352521)) (node (lf 7449927719) (lf 8191264180520473935898) (lf 7449927719) (lf 7449927719))) (node (node (lf 385055) (lf 3506533) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 9371900844932887904296) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 5682272789415183171592) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 8191264200311683235902) (lf 7584194605) (lf 7584194605))) (node (node (lf 83572884127876) (lf 125353654517804) (lf 83572884127876) (lf 83572884127876)) (node (lf 1080961229026295952) (lf 14227767368) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16577667223) (lf 7231799293808627335180) (lf 16577667223) (lf 16577667223)) (lf 2023635)) (node (node (lf 85232590957989897477251082) (lf 1026940571136852058) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 119852807815226) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 7969849205141493235732) (lf 15101321435) (lf 15101321435)) (lf 3227913))) (node (node (node (lf 319495) (lf 3457347) (lf 319495) (lf 319495)) (node (lf 1026913085091496068) (lf 1117009263874179100) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314784459) (lf 9150639029324633423974) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584145509) (lf 7969930276531855818784) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (node (lf 128654337392778) (lf 15033172012) (lf 128654337392778) (lf 128654337392778)) (node (lf 132505178595533) (lf 7969714090555602108424) (lf 132505178595533) (lf 132505178595533)) (lf 110621361578709332299202606)) (node (node (lf 100615985488019) (lf 15301959780) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841255) (lf 125358553464916) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 7453223273088327909388) (lf 66526963769429) (lf 66526963769429)) (lf 2040055)) (node (node (lf 2214846491) (lf 8412471985918548705304) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128323) (lf 1026932871938015304) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 8191048005539336503318) (lf 1843297) (lf 1843297)) (lf 3195157))) (node (node (node (lf 92919001325701) (lf 3539277) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 119858042454056) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124497688531386380) (lf 693636813839089686) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121098313) (lf 7969903257133114802212) (lf 8121098313) (lf 8121098313))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 1053954470104891436) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 7453340364479616499720) (lf 6107586627) (lf 6107586627)) (lf 140203773452495)) (node (node (lf 2214797333) (lf 954863185889493046) (lf 2214797333) (lf 2214797333)) (node (lf 8120508441) (lf 136354475212896) (lf 8120508441) (lf 8120508441)) (node (lf 15101272217) (lf 7969903243938975268876) (lf 15101272217) (lf 15101272217)) (lf 2040024)) (node (node (lf 14966579355) (lf 131951596797976) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878448541828) (lf 1026943867054456904) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976446263456) (lf 7969930271034297679894) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3490077))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 8264961083723387158552) (lf 1318945) (lf 1318945)) (node (lf 56629748359235) (lf 1035953265466703944) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181492323) (lf 7674566195271317061658) (lf 7181492323) (lf 7181492323))) (node (node (lf 756688309476966532) (lf 3342673) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8486322021408760414342) (lf 136350717116456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114362968260804) (lf 765699905435287584) (lf 114362968260804) (lf 114362968260804)) (node (lf 13282196226605658701864) (lf 7453277330577507614758) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 14027071633) (lf 9060286475) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 1080987063388209196) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 7969876220142187741192) (lf 14295916691) (lf 14295916691)) (lf 9372026984762365821102)) (node (node (lf 48930482233353) (lf 1053942377691824182) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 139653278580836) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117015867454554264) (lf 6272568606372032331796) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 208915397509228))) (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 15100813457) (lf 9372062965723380514840) (lf 15100813457) (lf 15100813457)) (node (lf 5436416071) (lf 9150593979034708475980) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 7969786158045244817434) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112709673787525) (lf 3277151) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670245) (lf 1053934678895558696) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465414) (lf 7453115184498247565320) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857656139978) (lf 7453367408067613327408) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14161240211) (lf 128652189450268) (lf 14161240211) (lf 14161240211)) (node (lf 11215841098488869093392) (lf 136351656640566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761551708356) (lf 6493920523659648335884) (lf 118761551708356) (lf 118761551708356)) (lf 974965)) (node (node (lf 972861642219094152) (lf 1080976068271767559) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114325167) (lf 1035927976699035702) (lf 17114325167) (lf 17114325167)) (node (lf 120410617757850) (lf 7969714097152671875092) (lf 120410617757850) (lf 120410617757850)) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3473723) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 15435874332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9372063002007264231514) (lf 1663051) (lf 1663051)) (node (lf 127008828350631) (lf 7453223284083444187168) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 3359083) (lf 1187975) (lf 1187975)) (node (lf 96768366002312) (lf 9150611973642008690728) (lf 96768366002312) (lf 96768366002312)) (node (lf 62127843434569) (lf 5903651732698609958920) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856929895) (lf 7969930296323065118788) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1237015) (lf 12214255627) (lf 1237015) (lf 1237015)) (node (lf 100067571941522) (lf 15704342600) (lf 100067571941522) (lf 100067571941522)) (node (lf 14966907031) (lf 6272586616372495335436) (lf 14966907031) (lf 14966907031)) (lf 135255098540210)) (node (node (lf 119857170497674) (lf 1053967666459263076) (lf 119857170497674) (lf 119857170497674)) (node (lf 13356277955) (lf 136347495497786) (lf 13356277955) (lf 13356277955)) (node (lf 17114603743) (lf 7969903248337021779988) (lf 17114603743) (lf 17114603743)) (lf 3195149))) (node (node (node (lf 1630343) (lf 3260743) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 1117024657037197340) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058124478226456714) (lf 9372063010803357253738) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584145481) (lf 7453250307880231714852) (lf 7584145481) (lf 7584145481))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 59926403964965) (lf 16643981356) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353681) (lf 7674584199774221926408) (lf 132506252353681) (lf 132506252353681)) (lf 132507192090799)) (node (node (lf 1253401) (lf 15704612970) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 139652204838996) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769417) (lf 8781397853597086302220) (lf 66526963769417) (lf 66526963769417)) (lf 2023655)) (node (node (lf 4228112411) (lf 1116976278525018136) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1008922871206674504) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 7969714098252183502870) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277079)))) (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (node (lf 53328528777233) (lf 1116976278525132824) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217785703672605851654) (lf 1144039658134208584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772459235) (lf 7305649328194964455450) (lf 15772459235) (lf 15772459235))) (node (node (lf 221195) (lf 3473749) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 7822239234749645635624) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362968211596) (lf 891806192560029738) (lf 114362968211596) (lf 114362968211596)) (node (lf 13282196226605524254760) (lf 7969903258232626429990) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 1543675923) (lf 819738704393715736) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 1117021358502264876) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 7674755336560062316552) (lf 14698569923) (lf 14698569923)) (lf 7584211025)) (node (node (lf 84122774184073) (lf 116557561364552) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104749883086422042) (lf 139653412798566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 50033349713947) (lf 6272586620770541846548) (lf 50033349713947) (lf 50033349713947)) (lf 14093884496544902529118))) (node (node (node (lf 1089541) (lf 3260721) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 92363808899100) (lf 2885984291) (lf 2885984291)) (node (lf 4899528713) (lf 8855491109851092566092) (lf 4899528713) (lf 4899528713)) (node (lf 125909249589412) (lf 7674701303260138422298) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 112159649513604) (lf 3375457) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288670217) (lf 7822338313941447966760) (lf 3288670217) (lf 3288670217)) (node (lf 16040730831) (lf 5903624711100845686792) (lf 16040730831) (lf 16040730831)) (node (lf 1071985919098699946) (lf 8191264192615101841456) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 46731190542357) (lf 11274616843) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702697) (lf 14630469690) (lf 11879702697) (lf 11879702697)) (node (lf 14967054547) (lf 7453151215494289850380) (lf 14967054547) (lf 14967054547)) (lf 1007715)) (node (node (lf 32437673631771) (lf 981901276328181844) (lf 32437673631771) (lf 32437673631771)) (node (lf 1144019320927797406) (lf 1144014369366540342) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701915) (lf 7969741118750436147220) (lf 69825498701915) (lf 69825498701915)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 3211583) (lf 11074117765) (lf 11074117765)) (node (lf 10773096719422698307588) (lf 100060390408220) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99740291233317385855918090) (lf 9372063005305799114848) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805189808295) (lf 7453340377673756033056) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302667) (lf 3260783) (lf 1302667) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 9371981909726180720680) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192781) (lf 7010456377123196321800) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 7969930299621600002122) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10256632912558071889926) (lf 1105992) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228309015) (lf 119860458373196) (lf 4228309015) (lf 4228309015)) (node (lf 999917878626533526) (lf 7674539165976971395084) (lf 999917878626533526) (lf 999917878626533526)) (lf 8523817079)) (node (node (lf 15944730714125) (lf 1117024658312331376) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1117012562409111610) (lf 13624729795) (lf 13624729795)) (node (lf 14967070927) (lf 6051225692985136201750) (lf 14967070927) (lf 14967070927)) (lf 3162383))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120682653817520134) (lf 1008898681950535720) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 909801899774525448) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912811049) (lf 7969786163542802956324) (lf 6912811049) (lf 6912811049))) (node (node (lf 5435957257) (lf 3441021) (lf 5435957257) (lf 5435957257)) (node (lf 11068532859376786292772) (lf 116553870278700) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8855446076609906966672) (lf 7674593206973476683784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 140203907735759)) (node (node (lf 18143619768329) (lf 16643981319) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 131956025983066) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691792317210304249880) (lf 7453277316283856453644) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 8121147481)) (node (node (lf 6375858207) (lf 112160387203096) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 1117009263874179144) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025179345) (lf 7969759134248457289750) (lf 123710025179345) (lf 123710025179345)) (lf 3195163)))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 1138821) (lf 1138821)) (node (lf 10625756950164884652048) (lf 1035911484024619032) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15503777987) (lf 1144040757645852744) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 7453232287984164061210) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269899) (lf 3277145) (lf 1269899) (lf 1269899)) (node (lf 3288670247) (lf 1035920280117526568) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 909823889604427824) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261609034) (lf 7453340383171314171946) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10134659219) (lf 1035911486507892760) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 112162400469046) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 7969930263337716285448) (lf 48933972254741) (lf 48933972254741)) (lf 7583965233)) (node (node (lf 119307280507017) (lf 126452897726536) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823216705591) (lf 136355548954736) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765696388194831515674) (lf 7674539170375017906196) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 140204310388959))) (node (node (node (lf 4630585349) (lf 3178809) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 360476) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 9150593983432754987092) (lf 5973286981) (lf 5973286981)) (node (lf 6913024039) (lf 7969885237237047148570) (lf 6913024039) (lf 6913024039))) (node (node (lf 647185) (lf 3309923) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 8412670153098246389800) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 7453151213295266594824) (lf 14966972615) (lf 14966972615)) (node (lf 7315742765) (lf 7453376422963449479230) (lf 7315742765) (lf 7315742765))) (node (node (lf 10182981044251920580612) (lf 1080956277062172683) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16174686377) (lf 16107044922) (lf 16174686377) (lf 16174686377)) (node (lf 14967054487) (lf 8781316788803793485836) (lf 14967054487) (lf 14967054487)) (lf 679987)) (node (node (lf 50031738740763) (lf 1080980468130512980) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 9150593966940080570422) (lf 1450145) (lf 1450145)) (node (lf 12913153249393756454942) (lf 7453277320681902964756) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 3326271) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130181) (lf 128649974579228) (lf 125905424130181) (lf 125905424130181)) (node (lf 129206509478091) (lf 9150639028225121796196) (lf 129206509478091) (lf 129206509478091)) (node (lf 1108012517094375590) (lf 7969903254934091546656) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695879) (lf 3457393) (lf 1695879) (lf 1695879)) (node (lf 95668988559498) (lf 589868) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901350691461298487312) (lf 6051252706886319079432) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 69826438291535)) (node (node (lf 100615985504407) (lf 14630871130) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 136353133035596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568218308758) (lf 7453205258689818394636) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 7986798647)) (node (node (lf 1279038238836817932) (lf 92369177608216) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 1144050653250650170) (lf 15235375299) (lf 15235375299)) (node (lf 17114587343) (lf 7305604289999667413014) (lf 17114587343) (lf 17114587343)) (lf 3293455))) (node (node (node (lf 79791760605869319544422404) (lf 3375437) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127004935774371) (lf 100066832859176) (lf 127004935774371) (lf 127004935774371)) (node (lf 59928551710733) (lf 909804098395127820) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121000009) (lf 7453367401470543560740) (lf 8121000009) (lf 8121000009))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 131948912115756) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 7969759126551875895304) (lf 6107603027) (lf 6107603027)) (lf 131407411994799)) (node (node (lf 48929945346057) (lf 17046790270) (lf 48929945346057) (lf 48929945346057)) (node (lf 3691323417) (lf 126458870415456) (lf 3691323417) (lf 3691323417)) (node (lf 16711885013) (lf 7453376395475658784780) (lf 16711885013) (lf 16711885013)) (lf 2040054)) (node (node (lf 14966595743) (lf 125354526933016) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 1053962166686400584) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709958062288) (lf 7453367393773962166294) (lf 123709958062288) (lf 123709958062288)) (lf 3375389)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 8265096191712208519192) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933166964805) (lf 1144050653250650184) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 7453250302382673575962) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3440987) (lf 42334217805837) (lf 42334217805837)) (node (lf 335911) (lf 981877083783888936) (lf 335911) (lf 335911)) (node (lf 7449731147) (lf 5460866824533992112136) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962059) (lf 7969903260431649685546) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 229387) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486509076) (lf 5903624713299868942348) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16175186096)) (node (node (lf 119307817394313) (lf 954875280517398604) (lf 119307817394313) (lf 119307817394313)) (node (lf 96114251522628260181950494) (lf 954863182198407222) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410684874907) (lf 7010483405318030360596) (lf 120410684874907) (lf 120410684874907)) (lf 140204243271870))) (node (node (node (lf 2483200005) (lf 3309881) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 589852) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 9150639019429028773972) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 8781559990880253329434) (lf 6912794663) (lf 6912794663))) (node (node (lf 647199) (lf 3178857) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 8486484150990983086120) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535523156041) (lf 5903633718300100444168) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315693645) (lf 8781560010671462629438) (lf 7315693645) (lf 7315693645))) (node (node (lf 954846693886673028) (lf 126453166161964) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 14630469704) (lf 1466419) (lf 1466419)) (node (lf 14967005383) (lf 7453160222693544607756) (lf 14967005383) (lf 14967005383)) (lf 2023603)) (node (node (lf 85232590957989897410068490) (lf 1053962168901124186) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 123151745351738) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 7969876226739257507860) (lf 123710025195727) (lf 123710025195727)) (lf 3260681))) (node (node (node (lf 581639) (lf 3195205) (lf 581639) (lf 581639)) (node (lf 1026913085091496068) (lf 1035947767908483100) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314800843) (lf 9150666050922397696102) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121016421) (lf 6494001601647080685604) (lf 8121016421) (lf 8121016421))) (node (node (lf 7600842271574581133446) (lf 3473779) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 15301640236) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 6125057697579801018376) (lf 132506252353743) (lf 132506252353743)) (lf 110621361574202983892762670)) (node (node (lf 10671546515) (lf 15436144742) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 126458065109076) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 7969732107153134878732) (lf 53332287332377) (lf 53332287332377)) (lf 16712130743)) (node (node (lf 2214846487) (lf 8486258962213521129496) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 1035940071326974024) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 8781343815899115896854) (lf 53332690018385) (lf 53332690018385)) (lf 3227925))) (node (node (node (lf 92919001391241) (lf 3408207) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875298467) (lf 125355600674856) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124496039062568972) (lf 765696606900404250) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121098281) (lf 8191327236412815376420) (lf 8121098281) (lf 8121098281))) (node (node (lf 10805715081) (lf 3473791) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 1080976068271767596) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 7969849198544423469064) (lf 6107586579) (lf 6107586579)) (lf 140203773452463)) (node (node (lf 1677893641) (lf 981884783653765174) (lf 1677893641) (lf 1677893641)) (node (lf 171527438139416) (lf 126459138850916) (lf 171527438139416) (lf 171527438139416)) (node (lf 16711884953) (lf 8191264172823892541452) (lf 16711884953) (lf 16711884953)) (lf 1040507)) (node (node (lf 12819095703) (lf 136349643374616) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 1053965465221333064) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709555343520) (lf 6272613645666841002010) (lf 123709555343520) (lf 123709555343520)) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p38850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420e1ab8f96a103044c83fc3571ff541f616a800f037141ee01880a4a0f317742dc50779ffa2082830c0ed09364182839c49300b20f04839507580b241ce214840ea0e303b4250863f20c141b683680c2a0df220426a506d8fa63ff403a502380b200d4117902305a91f663ec80c2a0d71e341cf506980b205bc0a650678d2a1142832c5e31e09418e7fe8882a0c30acc82fc42f0f5f01643d7505d8f9e030a82dc0c30f9e23947fc4f899f1209b282cc1751f2d415e02c8293006a01c282ac3870731414e7fe882ca0a305bc075829905f63e5a827c059006e10ec039504d8bc61362825c1db20913e5e02c8fd511562064135800f000a3e5a7eac0590f821fa47ea4fc59f8a09c2824c78d0739214e4688852a08f178c822c0c31f3b3e7410c504382260794048838706ae06e481a8fc90fe13e9600a80c31f4a1eaa820c8ab104940fe189870a90d72164435503d846e09623e8c7d101853c1606184d91e0a1f3a81dc3130e3940e67ff8212a06f08d412c50358226052a167c387059d235e03288d6a06723ec421c8ed108540c67e48804a05f2344411502d85a240ae0509029904a22ac3e65027812a03ec7f55025844a17fa3d9c7b3110d408e412801511561ec2810c30f0505235e18788d6913b23b444e501f9f9220823ebc7d70185222e476888aa03b20747988326a03707ec1d75019808a03dc0308fdca02f0d041cb838ca02b03e47df50138326021a808c4af01bd403e25d85daa01b03dc3da4f818192033c7c0500b81863e9440f500991ca2072803c5ef0aa54016118864104e5400e0618fc51f0d400647088149fff20147fec8e10f793fd602e82991fe93fee02d80c31f8e054a7fcc8290659210647c88409fef207c7e8832a98b71c4431e8c5a9feb00cc0384ff391ce1f1a7f8cf8506553bae39c87871dd6236a3c9c8f70f253fbe3a48f6511ef1e1c77588f69fdb03f47f5c04f01513fa6048805d04623f7c16888131fcf239c40f4fc59f8a20527e0c05d1fbd1ed604a804501511ece06187b50fb11ea640888190f521ecc3dc88691f813f963e980c28f5f030c3e787d30f521ebc3dc88651f833f0403a4fe391c221927f0c819115621a27efc23104d93f760b380829fb70f0420a4fd982ea3ee2795c0471e553f5e02d80ed055e05d406187cf0fa61ea43d787b90fca3f56038800302953f4e05083270f8e3f46473882a9f9f026c7e6c4a901bd3f2e7e380c29f873f0c0614fc991c21f927e3c7e51f8b23843e94fc38faa3c9c0a548318f6620c27e0c007081d3efe04a8f809f7b23943f04fbb80b600d4075816f1f7301c47c1c0c31f061ee27dbc8d10fe53ed679983269f273e4c4084fb383ca052a7d8c06101053ebe47288109f5b01840404fab91ce1fba7d4c8e510c13e9e06187ef1f4b239c3e84fa381220be40788f9e9f43017414b826b0426204447288009f3f084c0618f9d9f0620020e2c09703893e6e08b81649f331f9c46888169f2f052c0388f958fc23e4e47287b88fbb239c3ee42638132098a7c8c0451f1f064c0414f1f81363c7a7c6c7b310313e2e18d83709f13206406187b30fad098e18b82da84b7096c00d82628393025c0e44f87846209aa0e4c11f03913e1606188291f0723943e74f81809a02a27bfc0c901960eba7bec0650636235e11a8282810f018404347b78f6e235a7bdc01d005609627bcc04b1df13dde04b81c89eeb1c94257870a9ee71ba43cf4f718ed6056c1a1836e8aef15dc3bc4f6f847e09043a34f6d89a2179a7b5c20d0bd13da60ad83709ecf06cc0e94f658e9e3d6a7aec343005917ae3c385eb1eba23aa7b1cf2100593d863aa87929ebf179c4458f5d91da22c27adc77f0f25237646e87389eb3139439147fb8ff62236471888c9eaf1d643cf4f55824a1d1a7a9c75b0eed226e47c889a9ea3164c39c889f11c623727a7c33b0666037a7a6c31705ad3d2e18a82d89e930fc424344f388ba121a274c4e9019a13ca7a3c01900520fea7a2c23705ad3d0e2a3853f02513d060308101057a020279fc11b02793c0e1e78f029e7b026c25883cf08d53cee0c68f39822e04f279bcf371a2e109c6864f37887a10ac6854f3586563cce4088f3191ca20a2426c8e510993cbe06680db04513c9679285529e5b019c3b3841a9e57018407f819901053ca64338f2791a21f9a792c1f70ec6176a06bc0d301ae00b2791c7871172238c4774f21847208ec3a3454f8ece153c03384b108353c7e259846a8eeb1d743ba4f1180c2041c7884f1d8e3a1c941898f1b8976037a78cc73b0e82154278bc75b0ef53c5607f81f3032608a2789c0ff00c23c460cf80829e1f063408b813e9e1b1d643bc4f0b8be612b42784f0980c2040415e80849e0f2184782c8e511013c0e04d84b108c515562aa873d0a9d3c062a8854f0ece3bfa777c09b07923bba77fc4ab1dfb019c1e3841a9df712ac2784ef980c2040c0424ef783ee17cc77ac4ad0bb53bce03084ab08353bc6030810301053bbe24184a908c53bb63c1844b0d6a16443c3889b1dd723e44744ee986320b6a773c23d05ad1a6e3c186b508961a6a772c7830d860bbc771c787104e23644784ee18e8a1cf413e83709dbf1e0c22585969dbb193476a4edb91f223da0e1c12703853b66282850700593b5e57286b717213b5611e83150515309e26684d1184d) (ReplayFast.packedGroup 6 0xa6401881cd030a1f9e81c80708f8f023c17e838704620b543e3829920611f3e6be853b1aed1f1e17e8cdb2186329a3dec08f05fa3a0c6768e491aca0e1c07681cd00620b843f340c3a1de387c6b58cf51f3636cc0bf81cf1d0633d414c80ed00ba079c047803305fa3fd43dc87bb0f7a239447388e10f9e1f1c41680c301460cb423684910e1a130c8698e9ca1df0bf404890ef1c2e334c6a6823101da0a64170901ca1df02447cd82fd03ce0e1c87d823105aa208447090eea1fb32dc0e78ca6a1f702446b28dad05c204440e782d30fe606e27cdc1f300c606347cd50e9810643a487cce251d0e2056749808f070e0c1c1188814a1eb023c08881cb037143a604187e121d233d487a83b8a10f179421f9086a1ef186c01650f59d060a64076805d05fa025407c90e502ce06346d9834d1fea1ee4472881104d608b47f58e66904f236441350e9a1d20ee2879c5670705205616a882111c220527f6c1e1053203b4118805d01220bf404a817b1fea1ee43de88e511c21f3c40e8805105a030c1688219065a0b7c2648e111fda38e2878c17b039643b63f78212a1d3024417e80830fc243a411890e502ce063487788e110420b541c38cd31b2a43ac7c990eca1df0bf440ac81521db01741a690c71f0d43ae0768ff4a1d303e417e80830fc233b470b805901da0e1c8728167031a36b4157803300e21ee4472881d0fc943960f990d980c6059407c90d8a1bf03e405450d9803202a604a80a8a1a3018c0f9819302c94156183881f811e08c41c382d5103e239c42781e7069a4152041c7e101060ee2861c0e705c2073441250af821a045c40c9085a10a07340e58d2ea10b355c0e78da2904b02441c382d5104a22ac3e688190006028283ec2fd205540c641088e1102a017417e9084a05703c4193501da03a0b427e8c34d21913e8617082df1ab9206604881e7070e43640dc47b581fe1ed23f7c091100e200c46888e710461fbc83e47f19fa2207a041c06303e6064c0b2801901051f9e81582d28107018c0c980ff01051f863f887e11d123a947168e971bea0bec0f282310fce393c078900d1ae607341a881711f411f9e118811303ca023c17d805d0fce35cc17082d11042238440a8351215d1f9e17d805d06a20a5c7c3881711a21f9c0a5816d202a36ea3f0c7e11c4a3a1c7498df1011e079c1c3830704620d5c86f47e185fa403487490c31c3e37b46b581e702260d5c07388191cce1f8472581cd02e23f760f390352062084a3f0c04900c203fc7ee8357206a1f843f388e511a220a441b881721c9206602e822d051e09ac40c88ab0fd2054a861c2fd012208c486890c31bb14346118809100ba0bf41ab90eb06ae08c4048805d05fa0e1c86882d4a1d7353417082d121a3434441050e985fa3a0c70b8deb1aca02440f3838702260b84169882511561fd40dc81cd039e3924873cf2b1b59439602e82fd052e0e0c13890db01ea3a7478887731d3d436e332832ca1a3238440a90aea1870e1c16a882111c2205402e82fd218a42be14b8f86a06b079c02e835720691fc63f890d11c593d26015802904c23d240a14f9da15e178c7ce4e91803e00a420d47f1a186436c7438e8319da385c6f590c502d51f96048809505aa08bc7f58e6282d7044c0f380ed00b20e1c04882fd02d606fc3f88e910fca05bc72480f921c91f960f3805905fa40d43f288e110a24152872c16702ee437474747f19ff6054c2da87e910aa0e7a0b5c0590fe223843f2903502de05ac72490e3a02a36b286dd0c3218a436a870c5f509e1436e18390db19a638946ec80ed053207ac8288f971c0a05ac80a8d94a1b70c1c04781e721b60e1c11890df85aa207c473884f20a9436e86d8e92a1bb07dc2f88228a1b70c1c0f38ded19ea416614c9058a1b31fcc16a50d78bb6435628485a6a05f1b8c3d147f3a05e1fca869c10709d9430e86190d103ce43148698e871d0633b46f582fd055e03b40ba90551faa21564558854a1a7079c18390c721a633e46f88d6f02ea038c7cb50d3860e079c8648ded19ea41660769058a1930c1c02e81e720aa43247c350c7852e431a868ce891d4a33f46fa82fb01da0a640ba90cf83ca43361a88f96a1970c1c0f383871f0e0e7c864c81511c22142863c29d19f143161a6834f1bd5430e70b8e2d19a638946ec830705320d5c076817503d63e5a43ac85910e93d060248f408103011c04050c191ca1fb285fc4af091542f604680e705d600ec0504169821e05a40a550bb812e07f4853408580c20212784c0491e1142e60f980dea16f08d412e500ba0160b52774c0991dd142d60258ef0a167163c775508f80ba423a858c0ff1f6142be07a8497018542b603090ac8fab1f5406150ad8afa020a821c05d208542ae08490a98956037a853c109214b12b406f4f8f80c63e3a040c18f0101428e0488ffaa1433ea43dc509f820e037a84ec525027d426e8188218a1330f048334fc59f8a030a84bc3011f0d42560849090a127218c438c8e710e1424604c830d01bd119e04d8466a11f0d341394fc780b2030c3e788e50f7201d40028f889e631e342dd486581863f1c0a647d381861f3c3e988e511c21ee44328073000e1032430cf3110c142361b183aea11715d41fd446b813611aa844c065061e037a843c0791ffe0862840c1e7011e4202842c34d1f0d)) (q (ReplayFast.packedGroup 6 0xe7426185b51196129a40ac16b05f610140418349046220546a682e120720b4240ac23105f6205481cc82120020a5c135502da0023eca40ac2d505a20e1c1708d72880b05ac80684051d4a2054712484f82de3e42202d00d02d6020c1a4884f1c3e3a5c67a81e7053203b42028e4b11c205ec6f68db3009a40b40b381911d3e3fd474e903181fa02a2816c18506920a6417d903104d608b4816503181da3e343e09057205b4084733440586d63a5c0f3808f069240546d98111080a08b4811ce67202f013c86f45f18be217d475084971d393fb62049016880b40546d9803301da0a6417d805d04d6204c7c687c10fae3fb40c080750f563a7c20290178a763a6a7f6c0ed053201c401790de909f05ac17d900d01060d241189017109e33f464d8c9d1c5a393c14c88e10f7a3ecc6fa8dbb10263f9c16882df1ce6056c810484f84620bec1a48fed0532334c1c38fdf05aa3f9c4274fed84620bec1a48fb31026205c7c68fe7100e20f43e082d505a20e1c16f8cd31c0a38440768fed11c207846ca8dd92042059c0c88079043243cc71d50219e7e40763b5836ca02f0d2480e8cfd05323ecc7c687c1202a405c6dd501d8692431c11882fb1f66204c7c68fe70f820b541c38cd3202a365480bc17f21d5401680b82d486e7044440c436b86d61cfc1b94f4984e23f8420743998ee60e0a0b5c0830692385c7448e831d0e0e1c181816b1aca0b84169882310a63f7a0b5ce171d12079c7418303070e3a1c0418349012a403467680ed02d637ac031901d1c920e64802884f1b5a3f9c026811705aa08ac117802d1cc61f9405780fd1e91407670b81e7070e03e418187e5202f208c42983989f3b03d47ce500583ba43c27fac059210d3fbe17c901c904b0c0c4124f49803a3d227e9c08d1fa53e2602e8f889f8b01747e247938efe1e4a7f5c0471f613fa604890229fb7024c8304fbb85f641c23d4c05f0f513d860ef8fba8a9f153c2a8481986062062798c05d21950b3e04882ce91f3125c82648f585fa0cb2479c09320cd23c6049909891df129479848ed860e4202475c05f200923a624e8fda91cf1dfc7f7416983be05a2472c0672155238e0ef906891c3077c82848dd892a41d246dc08d20f523661808fe891ab1e1480b48d38efe3d8203ac05900e901c602c807080ef016403b407380b201ca03cc05900f11a763c0869c8d331e0434c46978f021a5a2cac7830b2916463c185908c4f1d2c31341b9811e06e2135c05d04d5029604680a485a3024416841bb811e06ea0dfc08f037d104602f8410881f017c20740a1811a0282226c0930899103602f840c882b017c20a441380be104a0dec08f037909be02e826e84e70174139426d80ba09b2138c05d04e1054e02d8152829b016c0a6414f80b6053a0a8c05b02a1052e02d814a889f024c22740a3811a028a28fc74d0a3d14763a6851c8a371d3428d42d581220b52228c09308a11e3e3bf878e87171e141c545978f06165a2c9c7830b250e3e3c2838e871b1e141c645198e9a14623c8c77f0f211e563bf879485a70244169408180c60202466c8e311b920d647188349173238c45c48cb91da236a3fcc8ed0ff11eb647087ac91832384460489591c2225241dc8e11075203e470880e8fbf23843ef48b591ca41723d3c8e50f4d216e47288cc9097216c42547ff90b61ffa459c8b51165228e45a88a2912322d4448487b916a21ea3fec8b50ff90f1646c83c4918f2364465487991b221e2437c8d910dd22ee46c88ba8f6323e43d848c591f2231a42cc85911a922b642c88c491572164456489990b22262443c859110d182e455860a91a322ac46948c39156230a41fc8ab107d229e46888a6912f234444b483d91a220f2403c8d1100d1eae47387aa90bf239c42f480d91ce20323c3c8f50f0d237e479878691b723ac3c348b791d21e1a43fc8f10f0d217647787868e73237c39c47b191b61ce2305c8b70c15129e43f84a6878b21741e240158f6200523d6c7ad00291eae3d580148f4f1e9c00a47e781d601643f34fdf870e079c181839882f701640ee80ed02f60a6401981cb0fcd3ece02e90969f23044c02d8fb29f0f077487a4f4d80ca40822bbc75d0aed3d2e04c8f4a9e8b02647a64f3f80a63cfa785c0991e893bee0818efa9dcf041c78544638136118a057c095015d3b760328edc85070194141446581361192234c09b08d10a2e032828a850f0194143428580ca0a12144c06505110b5e04c82d685b3026416c42db81320b6a76ac0991dcd0b7604c82dc8837019c20d416580c60592044c061011102ae04a80aa815b025405641c3812e070a0e0c0970381071e04b81c6903b012c789481180ca3b523f6c04501ee3ec23f0c31f2021020e3f080831f0e3a223dec29901e20774118808f05f60174088817b039600cc7fa87b911ca1e9c3f68811103a00543de90f49f0f0ee474b82311c5a023c75282fb1f3636ec7c38d7301ce0b8401c81cf20593e1e7168f9b1b763a5c118808f1d4a0bec04a80f9018633f407690e502ce3fd43dc88e5103a0b4416f8feb1ce51f1e09a84f91dd51ef60dd8fdf1f0e0b4430484fd07121d5c1718eea818703e40318f9081071f8404190e921f20bf406187bd1c2e334c6a68e1f1c0a0a6404682e104620b443f8907c8f7b079c3de805d0f8e33d46b58e4b01da) (q (ReplayFast.packedGroup 6 0x385c1698e82a22f03f401780371fda3a9a88ac4ab09d5441e883849500ce3aa2889c841116d37060708079085214d46e0511180560ff2885c8b50fb21ee4435910aa1b3038417c844121b1443e87d87c0849f093c702510d887e01e2885c075000e103279ac2fb0c7a1c4479a826ca21309b440d886b0821441e24b910704063aba883c4910932441606f831f1d61440e31e863f1d62430c754506f916a41ba880c31f0e1143fe17c880921f720c419647c78d5a183c30e82608a2f0b4c14b824f85a608c417c8083049e03b428b87c71aae0b8401882d110423ff48788070a1f301c403c803121a635ec21f84290f9d43d6205849721e735dc2a38d7e8f8f0ecc0414517849e03b416982f90106145c3e390f1812205fc6d1816700ba062c0ba8e571bc607fc08b81650a6e0d2429d8e591f66394c0f490999f1a41c2645c3891dd51f1e28b824f01da0b4c17c80830f9a391c3e390671bc607fc64580fd1caa42640c88e57087e436603c87c1213b20c438b832ca13303f472a8117009e05941a48fb31f1a1f040388079006e10fc728909d1cad322e3e68e47009e02a23f9c1b90fe60b523e3c517049e1f34723804f1916322407682d30462017417c80910106368c08890eb00661ee43dd8faf20121e9c3ee826b1f820b4416a860906921d5c17183890f8e06bc05488b50196032407e83af20eb395424c84971cb61e6c72c4517849e0b4c0418517202a05fc83a50819e42098283ac0ed0b6a405c6d54fd39ffa01d273ec4b91df9145e7e990170f9a419c6f48195031a39f46d5811121d600cc3dd87dd21be014473b8517026d3f4e80b87cd03ea08c417c9015210236ac87587b91f5e09ac1a490d88f9b03b417c82df1fa5093e169823101221f3483a824f1aae0b840738fee849f059c84c80e101ce329c7da8d5d049e3cac69750998462024484c90f1194d42660b380ff1f6a4262878c2e11fdd41d63e6816720ea1fb466d502da05a208283ac7cd21de405483a50ef81f241de0b38f0e9f4318fc24a8f888f9b0b4c3e680e101ce41dc6ab8ca71f4201247c790d2a1970ef42074fa181ce08c417c8fa11aba0b44410900104d60d24869824f1f3634ba843c7630f3942068338de9049e36223e6c2d304620be404190772196355c66d82e105a2208482090010f9a09ac1a490872102419c6f181ff21d3045c0b250879aae42148438da2a19708c417c90cb194e0b84168882120823f2480087cd04d60d248748f9b19820794089814ca1d3329c87e9087196d432e79590caa1cb205c41e837ea19703fc84c80491f62064c86982e12195434e8338d3ea19708c417c82d120821f348338d891a7e00e40e780a0a1870c7c855c4b901bd42661189097812216d47f782e11ab9421e01c80a0a0ef0b4c83b804d202a336c07b8fb12103063c83d5077a0ee403466d4ff785f23fdc168507ba0ce378a83bd00d20eb32dc127901719c93c8e7918626a0e312843eb506786a23ecc7cc8f909e1f01147d842d385620b4a752c0f701093a3644d85ad0b210b4e1698e4901e23c3c6768ea500b203c40ee82f9012206142da8e63009e02a407e8e8d088201e4830c7b90f7e1f0445a880710620864264832ca0bb3ff403c504d83ba072c01987e6a05303f47f6c48501553f4e117803505a241dc0384f0f85a63924078900d1d4b35940e682e105f202447e980051fdd3a3e24a88b49bd700ec11780a120520b422dac09105be3fb2169c2f9010616d46b282e101ce0b4c752828d01fe236c6d681cf022200e405087c90f8a1f7c80482d1045e398c0248fad02ce04ca169cd6501ce0b8417c82d31b5a073c01c8fd2897f012485842d39aca039c7958ced00620b4c0b3818d00e237ac3dc81e502263ef40a642d3a09a398c02981f50062016407382e105f202441938fd3105a20ac4148ffd1fe63f9c0388075014a0b4c0c58175035e3a3c6f588b51e1e12fc2ba8e8d020e08a2828cf9500e1413607382e101223fb61178fee9d4b0abc6764c99879a0f2c3a34c9780e23e547c845b5a01a33b415785b5202e398a2dac24f21c510163b185c70f39093e17c82df007e060611782d1049e05ae40788208107020c1a4816b00ba10140c08ea51c4a3a4c64b8c991ade0c0c1c381e7011e08c416a882110463f9c8008fb710a609cc1cf87531fda39340e680e5037a20943e885b505d21b5c81cc8f70f1d3fb67528231102a36dc181838706920b54410900104d60a3486388db81fe06640238fac902b073c1b9418183020ee22f8c8df098f22cc2f3418182d60a5c041816b102a387c2028d6b06d6039c74b81e7011e324464982fb00ba0d2481c8cf5006206044098f8d1f5e236c7f987c10fae20a4733807500e2124419690210316131c0518e9f1d3a11b42f88f83820e13aa0c0ce971ad60dac67a82fb069209ac138800f045a399c8108fed01ce079c04782fb00ba05fc0c08f8321d540860e78fed9b66063481048db8062039c7c687c100ea3ebc4148813101a3fcc17d822d05d6094446d832b0d7e0f8c266847b10f6237a253c4f707c214620c0c03101ce0bec7e982ed03ce324464981810f721eec3e090c1109a3fcc41881bb073a028c36b863f094d060603a80711fda060474f503981fe064c261c4c31cce3ed60248fb08987039c17d822d05d63ed413544a7865a) (ReplayFast.packedGroup 6 0xb4c0bd8e1f011e04dc0c68cf5031605d474f8ded0a6e14ec7508e9b03d23eea1a5cc9907fd06360b382971c3e023c17d818d1c9603c40ee817d031205c46d98e9f1bda045c0ff81650a6e14ec1a48ea11d36128431f8fc4831b43bc6b580ff02ce0a5c0c68ded098603fc0b3834921a20b8e00c8fb0831b05b47958db2826f0b4c0bd82971c3e020c0c68e4b03ba04dc67a82e31ad60bb601881cd0fcd0b8e02e82fb011e0a5c07881dd219e37b41718e9d0b6a40c2171cff51d3e14dc7508497208d04de7258e1f03ba03c414b82fb07220b8c88e8ded03fe04dc0e68213100a2024800883b10620bb413890db07050bb670f8e4b01e20bec14b82e3223a37b40ee81cd042620143ef88031f562024418832705da145c1a4834b07bd145e0e6818f1b6600e488d43df9c3e392c0e681dd1922324c0b2810d0372093e889838a826f0bec14b82e3223a37b40ff81dd01e2023c02e8d6b012a03dc09b83df031e36cc0e58213100a200480088b5049e09c21efc7ed1ad504de6b580f7012a0bec14b82e3223a37b40ff806103ba03c40478c91192601741c8834b0fda063c6d981110396084c4028803101220048008fab106222d47c38327065a12441c586bd01be211c18f88271d460bcc01f813685c707740788fbd1002084c0e68209a01a35aa0c6c2d302f60a5c70f82fb010607d40c680e101ce03b46b58cf5012a011410480610a2e18f431f8ea321863a6a0c6c08303ea0b4c0bd82971c3e0bec1718cf5219e37b463b8d6b006201c43dc87c11f523ebc418818d017e07a47508911032a3a7c67a829705f60cb438685471d3610b41ef8f8f84da004c20743df8c6a0f7c7518f1b8976447a488c29719ea00c403887b91f5e3ea417d90cf1bda244400c81650a6e151c1a48e9f1d3609ac21680130819244614b8cf5006201c43dc8faf05f6433c6f68f1b04d608ac1168e67058e09620c6c29719ea00c403887bb0fba0bec8678ded031a244271cc34904e106360c68db3022238e2488c05d05f6023c14b8cf5006201c43dc88b51f5e433c6f681f51e3609c431a849100c633d40fa8f8f1d42125c25284a11d3a3a8c74d8eff063e14ec74c8e9f0872244484f4f8f8a8e18fc74d4f1b99ea00c403887bb0fba0d240b28f9b021a36cc71cc1cf026531de0bd82d31c3e0a5c1718c769b830d9c1af874687bf19042a38e9a86a70bec31e87110db104de1a58353101a1f7402e822d04a609b43d581370c060f7c32084f918f30f1439c4c7799ea16d486f47cd863e3c6a3dac60f0d5916d6047805d005e0134027805100e236cc7338e990f76044411687dd101a1eac09b83df04a50b8e0bd8e1f0f6a35ac2da82e28f7b3f8420945b5805e011c0248db31cce04440e782eb014204cc3ef87c885c705ec3da8d6b05a6387c8588193033237b41718db28a2f0d447c884c99f3209c2171c039039e04441a88f910fc61f74099424f80c2124406f831f0c7a3a8a104cf8f1bd905ee169823102f60b840738091052e3fba0bdc2d302f6353414b820902ce0b8c12781850fda334a171c16701f240546ca817f1e1e334a104c2d302f60a5c6a680830a2e03c42da8e11009e13240ed80bf03be078c6ec8e3d201a334c17180a901fa38e43de8209015e3ce423681911c7610fc03c906309a51ef608b87bd032238ec2f2843f04363ffc03c47bd82ca14dc1a48e3b1f66179440b880704350b8e14b823101e202447f782e305f60e446ca90eb0f723ebc8048fb305aa0d2c1c68841190a320c45b46cd831e3ec2264c0f1052e16d4708804f0122403466984c91b2a3efc07e90d91c71132607882fb00ba43ac3dc87bf0f8222d440388310152086419680fd099238e228bc17b1a9a381416982970f6a334c3e690171c2105ee04882d305f60174041851701e207740bd82970d9a059c0c4817102fa35f469f8d2f03fe045c0b28537069214ec6bf8fb3213235da366c297046203c4048909718f231dc0ee82fb00ba434c6e08ca70f7a34bc0298f39032235f422180790f721efc3e08faf116a201c4188fc10922086419686350bc21c343668d7f223e36026e0c29721a608c4078909703ba081c0248dc1210a3b460c78f389b830a5c11880f1212e0bec02e8fa3042612444028809200220c47e0832d0c6a1c343668d81063e1f1c382417b8a2e0b4c041900d21fe061414c81dd02f601346e08fbf0196032407e90d91bf63b4476781911e713b4614c80f11da23b4e22180789da303c404882fb00ba1ee43df87c11f5e22d440388311f663f0410c832d0692178436683af1da21e6c7694dc9887e179403c8fff0429370614c906682f70a643e681dd01e2024417d805d02f636ac02780a901fa37147fa8dc71f3a37248308dc09f3b024417d805d1f3943fe0ee80f101220bec02e829721fe059c0c4817102fa34446608cb703fe045c0b28537069214ec6898fb32132342287fc0f1052e16d4672804f0122077417d805d20ce330403181ff2242072c0548cb7019a03f46878f9d1a263ce40c88d110bca086440290ff20021c343898fc11a2a18d488f5123a1ca3eca890c297012a03c417d805d1f46084c2488805101240044188fc1065a18d4366870d1a2a0c7c88080df0f3603f468984971a1d447e3cd9100a23b0d447c84deb85ca37aa88dc1110265446631f8d7685a7)))) (q (q (ReplayFast.packedGroup 6 0x381248ec061057a247406f8a33067a1b943554df18c1e18aa3f9d11d1b111fbe37186aa8f8b0a44723411583ba07946f140c381060c04118809100ba00f4061810101f604140848cd319fa336c6538d6f1a1e0e1c0e687ef0fe60b540dc821500063f9c3e287d10982028a061c083007a030c7168cd3022a38140f0900d1a9a37c46ec8e89069a084c4029001053e3eca744c1d11b2a3a0e0238ed09be30d5c08a8e0503c20a7c7d98825902e06f67938150822b0c04118900d1a9a06f46ec81931e8238441728114837b0c04118835703d606f46ca88db051a0af47d98e1110260b947f382d0837b0c04118809100ba00e4087814b0fc61fa479387ab1f1a1f541dd82730922102c31a841b1c69045614882d1069a40b2061c083060208c4048805d007a030c7418d6f1d0e37c46368c6f19fa336c1c38819104a1fbc16a811505d208544118fe71f6e1f4445b8e8d037937c61808deb1be23c247394df1860237ac118881520863a24745818f1e8237c47234e87813a0c0411881cd210a336c7278047070e0b544108fc9206a378c857818f02793a0e18082311d3a3a0c67e8387102a3a1c16a4e83860237ac74f8e73057a01248098e829d3f0c0411883871032205482182d5021a20848008e93032643447a083491b563ecc14688da9d3b02741808231039e3a6c67e90fd02f70e1c16a817b10453a6e82a8dbb008e236c0cc828d20ce3ce46fa4e939b12236c14690c51f653a0e7418df49d1737c46d14e899be2378a743c823196e05ee429817a9d07419c736c28d010939361a68fb29c4b018c85c40c38186020a6b7c1e703ba393a492d00d0152336c02681cb196d030e01e83010462030c3f3cd7307b70e1c0f3834d2009030e813900d19ca33f41488fd0810700f470b80c319da020c6b283db1ade39240ee892500620ad43f34d6f807a0ed41ed4925839a0ed472443db818633b40418d6501c63a0c70b8e8906060e1c1ed87cb124a39223f2c0dd09d51f2e1db803c87b7020c70b8d65007a07341db8e4882f73f7c1a48f9b2189020e0618ced010600f481382a91cc5020e01e80c319da385c0bd8e4907b61f2c01a80828f9707743f341b9870e0c0c86090090372003c16a43db81f6072c7df8dac83730e1c0f381b882f700f40618e831c2e36dc67690271cc600d407d8303070e1f944108ffd00ee438c3f28821101e00d411781111fd2094c1ed80a900a23a2a061c03d1d06030c3e58d651c2e35bc0bd8e489be30c0c1c389249adf35941468e8311b636b46b78db7876a3a226b7c815045608bc731804904b11f2e061828d007a040402280848187385c74180c31c9240346b2803d02f705ec07281cd03ba00ec17280a10f96201c1094cf98622080c8534c9384061f320b5c22f05a205ac1284c778e121c1c30a86ac951743147ef492583ba43b23efc1011f610f7e1de840c818700f41da80c2830300e40c0418d8dca037a0bdcf091cc504de0808f0e81873a0c70b803d1d120e1c8068d650186398c15e804920260dac8628a8a818708bc40a90e68107409c731403d826e3a1c7128e9300ba0c040478083007a33e48638185031605d40bf8e4d1d5a37c46db90151f3635bc1a4853701c63ecc757853b1f1a07a48388ea8807b3a1c14f8e87018603840b38e930602406401e40c39d0e3a4c118808f060240646b780c31c9a07740c481711d5a37c429b8eaf0a763aa431f84a11f11030e743830107be059c8584083826e38947498e870106030c67c90c720ce37c41d98e4d03ba05ec1768d6e82f703ac0ee81ff011e0c0402e817b01fa3aac8268ff51b6e3ab408b819102ca0d240c6900282f7025407581dd03fe018c047830100ba05ec75487df116a1ee40388079222e10a4755417b812a03ac0ee808f060201744928eab222e145c0388eb10f7205ec45a492581d60774047830100ba441c45a87b900f210fc29d8eac8fc3015c1fd451783fe018c3f040c3826e3a1c14f8137018639340308e871d263894180808320ce37c40ff851701c202dc07280f31ade3aac04a80451f62065c75689251d52440c2158fc1103602ac4358485081e0ef475349259c4a3ab402280951d26419c6f881ff00c212ac06f831f0ee602ac24286ab1d4e10dc3be8c1a922318d420d45179d0e38948338df11c9a0774047830100ba145c0c78db70222072c48881971d5a040c75585e5042a20040c688b49223063c6db81971d5a24446b7803903fe01841188301192631dc754842b124a1f7a649c05d0fa222d47c487dd1002440c09a82150ab6249263bcead0ee631dc3ba8928922307fc030830100ba025407b89111d5231dc45a8801042a151c2f08eae98ef07fc24880df063e3ac40bdc4a502f52446180805d1f3e1f7e24884a32209145e7438e2520ce37c472681dd0462023c180805d0fda35bc0e683df1f62040c75585171f423aa228bc18d0a8e14ec45a8eaf1d5a20042f08214818704dc74380ff01860a341488e6d0987012404240c381fe04dc7498e87060238948338df10326130c061803d9ade03a475590b51d4e00f47d880491cda06061728180898704dc7498e871c4a419c6f8819301fe0c040618d6f1f620f7e02380491b6e39b4169c1cf1bd5063624a84971d5205ee2a38eae818704dc7498e871c4a419c0618df0826700fc09941378106) (q (ReplayFast.packedGroup 6 0x3a6c0c841b5826604ac0418231018602d401e81b51d0e1f9c01e8083018604cc05a80e1025624940dace9d1d36329c0c8c40908160ba2099c0830462030c05880b501c200f40c882ed036a1b5c40f8dbb1c9e04440798eb91e1239cc14880450462017401f81330fb602ac7d787a7090a3f041dd8eb30c6a3bcc1de8eb68daf16d408888190c1335cc0728e4e8b6b368c0728d2e836b020c118803d018602d40c882ed201a06d40c98f4106e613040888819052239ca1b9c2131b7635cc0c08e72842708c410941b5836a37d414f906685db33f41b98cb6836b08c482181b4832306441769085204e13040e587c489830a446d542ed83220a341188e9d05da102c6538d7320260a44024821488170a34813840b05223392205c04520250bb61188409201a35cc1768d3e881308c467e8cc105db0e1c81a901f05a90646176823104260642176c2e91d3a40347e88d7285d308c467e8213870e0d340ddd02d05a906466dd81cb1c9d04d6377879c8187030c01e8083026a064470f829d037635ac1da8e4b03ba0bb20ddc29d1c3e03ec2da80a8832304d40618e1f1922020c01e83211d2e0c1c0f3829d069a433c1098ded1cce0644183829d069a084c73381e719220c84088803300e21ee43dd90c11fe6409c6b581cf037506466d981911ad600c403887b90f7643047d78ff304d6003c17481bb814206ec77280a285d3073472590211f350646183829d069a0644109c22d20ae3e4c1354135807a0ec409a41b18972106a09ac03d018633d4041813505220ba209ac0c3007a33d404181b1007a030c0418e1f1d2e084c09a8e671e82012415e8d6b069a04042048e4b039a3f746f6891d02ae28aa109c0c31ad6020c01e8e1f06263a8c74b834d03ce0c1c047805d065e04d473380490812392c0e68213100a2024400900110aa22d413886d70739102680988db06d636cc0e78a2a85d33c2473341b19d2e04d40c8d0271ccd04d61a68307045a0456872826a8187020c01e80c3026a04540c88d4d053a00c46428c8307220c0411880710f723ebc8048fb305aa0b441a0838d05d2444a0c8c29d022a064430480fb012a0c441808faf1f663f041da83511c0a37640f184ef1c7a12ec25b8e3f0c8238d20c8c0fb012a0c443048301012201747d788b51f6612441a884ef1bb1045614e819103d207740ed8311060206c41da81151aae396401880710f723ebc7d98fc106920ebc3cd8e5b0c82151c72941b183220ed407d809503d2077405f81db06220c0408a8e5900c613bc3e68cf9096e396c72a8e530c8210a43d48fc083230a7426083110602024402e83b50322032408487f3036200c46ab8d7b1fea35f429b90f91afe1ee424b88b4836308c4180840905aa024402e80710f721efc7d788b5100e3ecc7e08349075e41d417682131af606c487a87a683230c04188809100ba1f3c3dc87bf1f5e22d44038fb31f8212441a486350fe607fc27783af004205942058037006200cc6ba8d571a5e08640c88d7d1fea17846bd8d7f1dfe1e6c6bb84a31b01102e1888231060210243e787b91f5e3ecc1a482d50f0a1fcc0ff805d012222d424884ef004205947e087570f7e20f440387bb0fba3fcc1c4840b05da322463c8da30322395c3b9838488170c047d78fc100ba024445a82311aae413410982191a5e06c40c887a71afa102c2f090f28fe70c0486982ed19351f3e03880790062434c21784430f9d13061da829d0622025407d830100ba024426087b9116a12442778fbd1936327482687f2993b03ec7df4c9ba19e378a277c06303fe037a260c29d01f6130209ac0c3026a00f404184ef1c5a0a746a6803100e21ee439ccfaf1c9918263dc9057204e3842277ce2d053a03ec1a68fb31f1a1f04260c071005e02a21eec7630b8e1e8209ac0c301060c04048805d007a04d407d8105021235bc1ee8d731c9e3ae401881cd053a419c6e480711bea3aec3dc8537116a125c75e43dd9ade0c04118838705aa0a7420441358186020c14e8134878b1f0c44384d8842b357440a8daa836b34fc40a8d88835f08040b241358186020c18082310122017401e8de9042a079c6b78c9b193a13046b9803100e21ee43dd8faf20123fcc3ee8fb31f820b541a48757071206bc0da8f9b01461e9c6dd8609026a13e41ee87390c7e0f12260c1e71ade0c0411890151b76044401980710f721eec80487dd05aa06bc09990171ce5085601e8083018637a418082310122017473b840905aa1e141c38389193635cc01880710f721eec3df8faf116a3fcc3ee88071f663f0424883490eae31e46dd8f9b1c9e0734051821508da17742608eb909de1c6c31e8ebe98f3430463c44098602024402e88211fce3ff480087d100e201e47e08491006e00c420486351aea3bf46bb4e77807a020c0618de91cee39e4727904d1f7e36ea73cc09500c60c04118809100ba07cc80a8dbb022200cc03887b91f5e22d43d38fc10922102c06f8eb706263afc2a384a51d7939de1808231012201741c382d510423f9c8138ffd20021f4482b807100f23f042488037081218d473b8efd1cf131e608881cf0f4e06ec05181350c12102c27e83dd18f137a618082311d3e37d41c382d510423ff482b80711bd200c47464e9f8602433a746d0271a7d030e01e83b101853a2e37c879c9d1340346a64a33876a) (ReplayFast.packedGroup 6 0x1ff446f4c6d8c2218aa545c76b02b615e42a84a3381920702515c6130059224e44987ff03ad249626786bb08f9247630986110059236e28185a091b307ec0e0481f8de2037a40cc1fb00d92056463887e8fe704940e047e790821fda3eec3171e151f6e307862c8f9b22dc420838e8f9712b427380de8f7b13dc2cb47ad862e406a3c5c05d10d23f8c7c68fe50daf002c13646098126127c45a45cf812a03e406f45b5803209621cfc387073d166e233846b0792123a2c5c2b309830f042178407881e0e26850807486e707dc08390a486cf016c4748f2902a50bb601b80ed056610ec03a42e98c2a1a9a169c0370846103c10ad0a100e502ae02280aa8427047c86842118b9e14242d041c383f2047c0e041bb8b36070a0c0c70f0c761b620bdc7630f3d05ae1a7814a826714242de85a081d3059429b81aa81870464041c1f10381020621e87730d1901b60e081c5024e1682035c2df045e3fda01ec03d010201ac0368cf5076e0614725406d82ce04041db8e4b02fa3fac6d9406b8102059c01e808302f6038405b80c300d601b407580ef01c603a47028e551aae025430481750426378c72781170622145c27781ff1cb612ac0b28e53069219043de8fb282230c04118838706ae06ea074c0e91a9a40540bf8d9481d30bb480a8213080d030e0bd80e10102059c07480c319a638140728f0f1a99030e074817b016e02cc0708083060208c40408167007a030c088813318da31bc66d82e901ca0844188818902e2329c14f8d1119820254031811703fe145c67c816511ca3454689834906be0d9c2998d091f661d1c3208813102e206c30088d91fce229c42c82d50b6e16e436c83890b161e2c35e8eea826705ec070808102ce3faa088c30102ce1eb47a080e102ce02247d8828d008a16d416980e502d5030e074817b0102059c01e81110186336c0798d0e822304cc07081671e1e1eb2074c0e902223cac66941118f9603a604183010102059c01e80e919a636547a0818081d305ec0708083010200f407483b502220c040b382e91e8240341b982150dae1302088c3b50602059c1748f411e220114044828d06e503a601e83b502f600f40408083022203a4180816705d23d043e68d5d05220dca3e6c083201a0ba23e5c083007a0ed479582e882f702040bd87cb0f9a061470247cd8f9605ec04180810f9a0204041817b0f9606141098e4e8f9f187487b47cd86020a740c290f08c93190c32487468c1305fc0c28da284270a7410942ed876a0c04176817f1b7505ee041830100ba02440408167007a05ec3048cd319b607743d687cd02120ba40c4817106223444660811703fe14dc0b28d13069214ec68484a10fae3e347d988eb051a345438d833c8f9b0774180823100ba0244687818902e2344466085371a26125c2f187d1116a1f547f38801114e0b542db81b3042d1f161ab8fde8f5b336c0be8cb68c1300f408080830102059c7f5860884270c0410946098c1238140be8d948c13059c7a08101060241dc84282d31bd636ac0be8e4685a734bc0be8d5682f7020c1808231010200f4304817b05a6334c1da82e885a70b4c6ca816d0306376471d85f51e291b5e0c18eba8c1300f40418301046218240bdcf2b02f6334a174c30104620ba20bdc3b502f633f2366c5c70bed182601e8083046201740408167022218246698cb70306344408290dd1a260ed40f48497022a33f2304c03d0102020c18081671e8218246ca81819c220a440c08e888c1300f4040808305a7059c7a08609076a0c041b984c1042a35cc1698e72842b08c414882148c13041483b4111820a0c040b38d0f1b8a3d0473d8291030606047678d7b103a011408840838102020c67687cb030a3922104c3d307a21d1a09bc86b0819020e01e808102ce04047f58082822b024418183872015030e0808fea810702046d6808302fa3922041c03d0102059c7a08e631b5a385c11780831aca20546db408382ce04da040c03d0106030c05a8081041233d407580e31c9635ac81183b50229102e7c9826c822b0a4c1168e97069a0452204c357206a3e6413542098102030c3e58e4b01ca0822088c48701550206061803d010203ac08883b71c090446061808101c603ac05a8083007a04446ab82ed080f0ed46b942ed853a084a088c0c301c23efc0618081010600f4176829d0622025407780eb046202c405a80e100ba0ed46d18e55022200cc83d81ff0a2e239472d8e530c823f0440987ab077a39440288fec87b732641fd42ed8186020407780eb010608c405880b500ba00f43e58e4f1b4639541c3811100660b544108ffd20021eb481383bb1c8e0a4c03b8fc1080e18d472981b58956106a040c0c3010600f40408cd3036a38b48068d4d01ca28ca0dacf091c220d341489122810300f41d8808083231404293416b9aae06047234133826603940798d7a8267355c0748e548103030c041813302d606443048081194e039466d41918266020c11880c3016a0ba402680e1010239b483386cd1be9020611880b501c20e1c16a8821104640044298e4d051a0204545416b836a04cc01e80830462030c05a819102d60ba61ed8cfc82d702d40cc88db1e820a341748d731ce603a401d82e502d63ae431290b51d650ba646d828d025608c41c3904305aa20848008e931f660d247cd41918256))) (q (ReplayFast.packedGroup 6 0x249e04d809509c2122a491c09b012e17042d246218132188449181cd039e3672491c621012a026469281cb1aa50e561ca89268787026c04c86b70d820f0a482c44b0b21229627b851a906b026c04b88348d3b1814166844b0d3920d628185a6902b382c1ab8dce8f4f14042bc8528802b0054067802102ca3ac44ba47158f0a026404b838f18fe444a349c6b7059a0e3c34c8637918e211a310c0950132025c6a38dff03a2363a305c8c70d3116c64c38397139916b64e1839712fd130624d84c089ff205434c44a791ee1e421e1c9a50f6a268a1cac1b3137d0d6e04d80970a1217442d4424f92761adc4b3423393921adc49f408b813602643f740418082272c35e894080831ac435b894280731e1412740159242253401080cf02ca00e4045820f0a7a065429d85790afa14dc2ac8785028e034c06880c503660e541c883af0f3a005427880410719022e1a0894880831d2404d8095108a212c4468787091601044db899b094e26a2020c67d0d76263200ac1b30f0a1ba427f83410ea20e344228849109620d4451835b00ba22343a4808b0f0e255427b87bd119a146428d83c3046618843498637008204b4305801489ff25ec3358984872b034c06287a107720e5427f84f0872b026c04a848b072a13fe19b84fd92920de449843958e92034c068809b013231dc35584fd072a256227ec97b0cfa26221cac025002e0fec0d98395131e26744c6899909ee16bc77643958136025c1ca8397137227444e689ad09a20f8472843959c5e38a420e8e2a841f3ae44ab40399d7200e44ab40e3844a3aca01cc0cf0042083c66d894d02ca034401c82250bf23acc2d583af01c624840d984fd012a025c0d9839513720e5c6c88e00872b06cc27b85610b26229442588d513390e4e35d88de81c7248c4be81b309fa15844bd4039819e00841078cdb129a05940b38095012e13fc8688921036600e44be89811b32354466a813101c60e4c1bf8071107e1f021c9c0d10046025c146829d0506386201cc92112b21d441a081b3004243441038cdb0e921e140a3808b0132025c01c838d108a21244258835111a1ff445188b30f0e0d6c0ea805d12aa13dc2ae87bd0b26388466a85190bda11dc2d885ad0602038c21d871520dd00e601090d1019e336c0b2816707260e5401c855d12a900e6068809b012a022c01180971b3238ec6a88cd506f20d3401c805901c601c470c87b90516182445a8e430936193471b44ff841e336c4a684ff124626040d984fc89ff033c0108cdb09fe059227ec095012e13f46cc44ff835613fc1c883b912b2248404b81b306f20d344aa89310aba0aec70c44ff92b224841a081b3071a21144468955012a025c27b855d0a3613f670481d11aa1083e06780211d721d244a6878502ca059c0a380d1012a022c04c8023012e3e6c0c7897707220ebc3b18eb312ae3b1428083470e8e1804768894906821d44482892112b206cc1c68e0919aa35447108379108a083c0188071106a23343dc835b09fa13fc11887a69dcb159c4bd4ed192b2159c4a84ec58042005c0a14ebd90960e324bbceb912ae25dc4a449838136026435b86c11306261a4bbc94d124206cc7cd894d02560ee475e87490f0a034c062809b012a0de449d8931066e237c3c387fd1096075c46a809f12ee254c1ee8ebf89e2122a75ec3b906f224ec49886bd066e25b275dc5af0b253ae604d809721a9260e3da8982930325f42ae89809a9f07440e58d4e9d6f321428c4eb38b8e17e26c8cd9103a235226adc1cf1ab53ac63ae857f0ef13abe18a823d05093ab68278eab9f2a052a754c30f046a0adc1424aaf956e2abc1f18a9c9d4f056c28085270aa2154c25b8efc849f1adc166824e9d47090c12287469d43227445885e89d3f024417c87d69d3b126c1e084152126114274dc49f0782190420a4e978c82104a749c11310c93a366d1846a9d13024c24e88b49d0f0c1c0f78fe482ef05dc0a84e7b8bbe16e273cc7530f2139de0828e7383ea037a736c10503ee037a733c30d1e15398e07f80491f59396e33b867118253966332866b0cbe302a72bc50b0a8a0f4c3a34e558c0a189a729c47108de34aa728c44b1d89085610a840c9c9f34cc0bb8d1a9c9712e43ce4e49820e03e46984389892a10a41c484129c8f14d41e9879d0c86106a71fc69500d538f621484129c6b19341454e2d9166237a70fc6950db5384604c831701bd37d63548f3c821f043c0898d1c90cb016c4324ded80ae00b26f5c7690e8d0b4617c822f05be0b426f4c4a30c76103a6f1c0dd019a37261428dbb803602126dbc7130659100625884009b67077c7e581508ceb36cc6db8a870cea2e126dbc67f0ce229fa6d9cb97150a19e45c14dad8bd236ae459890091fb223447e475f8ebe1dda6d1c5090b45051608c81c08283051400c81409b131b243c84d818a06149a6bfc3191e1510061e7841a87f30fe400e84009afb0f241fd4d778a0614a26bac45d026535ce281852c9adf1b143c74d5d87e214b26abc2c10c1e0c743854d1582b6344e3b585569a131dac1b74cfd866e1c7a179cee305e533d643f88c70d3933b63a0862d0c56015c1e583fa99b714042944cd389c2330619b8724996f11742d34c9d87e218c264dc4e10bfd32463b5815b06dd322628d8c859122237a641c60f0d4d31e622e85a098df) (q (ReplayFast.packedGroup 6 0x35427e5c1ed02993f062418eef1aee0fea7dfc43b08823b02735c2931cd53eee06a801f03813e8e17d8fc49f4318fc14d82fb01e21e2c20a800d002636427cfc5871f3b14042964ed1884e3b427c9c35711c13e1e17580a48f67183431544d78f66135a7b9c0ed05320bec7a8c8b510ca1ee400180709e7308c47c44f0f86023f02753c76b1d4d343e0088414851f0a3c6c84cf385ca33ca654cd0f08ea32a2776c44108863b32772c8671fc63c9c7f2800902993b462108d049d8b18343164ebd8e821cec2a94659860e420a32ac6590e76195275ccd1f1d27077c68d4e859f7a052a730c5011ab938363a7878e998f11743534caf86ae0c1c6d94cad8ec23832651c1e51d2532866508caf193e07346564ca19942328c0e78cc6994307440e58ca0880f004c00284069ca31d643bb4e438f723ea420642d3877a0b4a71dce61054a3a1265fc179197d38be0b88caa9c5732fc0b68cae9b0b06140bf81751b0938a61398f9902a5131e7ad84c71201383603380650dd21962700c60d0cad094e1168863101a094a6ffc01b050537e63df88670852103400380729bc31a8c35286509b9b0a5c1964d9185f63e226c7c17521991ea63d4826c9aff0ef420f840c9afb08b46a9c30904d935267e988829a8f012c0434d4181ae106a69ec31b211934ee06680cb0f361c2a63fc3c908c531de3b2879e93a33dbc14149cb85620cb24e4c58d037d271e0f7830b20d527160f2811302a5270e02d81ed0fad270628583d70e8d26fe1808272937b07ac0a949bb88aa08424dcc3f700a618c24d0c227134126de1d283dc936312d434f83d708c926be0e185508083171c20283dd0aea24fc75980410bee3e6c1af85010a9a149c77f86430e8d26b643f88c70d2d26a642488a30b25269646388a09347166c24549a189c617ea4cfc783068206cc7a8499b8dd2263e3b0879c931b14044c4c76b0e8d261e3b283a50f41261628485a10802155a4c1c1f51c21145639985150c4d260630787b51afe1a9a4bfc45d091925f6316862b00ae35f24aac6c3013e252643f88790901250e3b5854c928316bc2c8491b80a202ba3bcc5850ef1102e2058074807b253401e89198b6225d2487c7611ee51c563a6869d8682180e1cb80388b631d743bb45ad8d6a1a722c7c6030e963baa2bdc09b012e16921e1c3c31a8211bc69e43c388e211d46fc43959b9a061465e435b9c5a17a20cdc57b0ee900f64a48015127600f441a892112ae0d043a4878501a20254011809703660d6c3c387151096163c1c682e105ca0d341a78dd11b9e066c6ea435b8a26026c04a86c30d820f0c4c0848d07e226120cdc2b70505010628085c70ec6154201ec93b03360054490803d059a1adc1a08749012a008400b809900721c54020834f1a7607340e78de11b0e089409f404186821adc166871503661d2401c8397138a0d6c4dd403d8336256449d801512421d243c2809b012a025c01e8041134a1b0c04f87871096163c1ca89230b4a27342d887b08083249c4e586711286271a01ec93b002a2484020803c8b1f0d0469c834f071900f61a087510e921e14068809b012a026401180970d561ab436287410c0218542d38919051600f4361809f121e1b8c45b81b30b5a270c76d87908083026c04c87b5012a009400b8940807b0d043a48785012a025c01e89a5072a010404f8d390f0e0d3c75e403d8ea21d24068809b012a026401180970f6a1ab43008615051600f448c86c3013e3bac487858f138219c44de49198786267c77584f71341243e69c83511a89205644885188337066c490424f8d860f0a0cdc93b0e921e1400a824f0336260c4be8787106a1ffc4bf81b31dca20542ee80cf018a025c4878229041a074c0b68dcc902b025404c80970af2354471082e105ca389c70983b71e1206a20cdc24f033625523d8c5ab11cd066e00a893b049e1d243c2819b0d821e1c4258341106a1ec41c681b312ad1ec641a80151276093c3d8819b072220540d985ad0ec61e7c37186711381205600a893b049e1ec40cd8397072220d41bd85dd002a034c067809b013220542ed891b0af23c64356481592760d0436087150c3e00540688095002e008c04b87630f3e1bcc145826110291ec63a4878503361b041bd878710960d043a880d10046025c3d88835130e24641ca88d5071a27341c885010af21d8c2a9879f1c6a0d341a78dd0930f1e1436088b7118a0d04166860500721c5434c839103661b140bd85ac8f631e1436088b70136025c4da82cd0c0a1c543d881b309ea169c4d7419b8bba1d2406780c5012a02644c08987136a066c2b3898e930f20d44b383410bba1d2406780c5012a026435b82cd03361c542b381b3132126164d889c7106a1adc16689bd03661c524c0c09b01321ed44ae44fd8d8a1e42127c93b002a093c00a855d09f9066e3c286b72226066a27ec5dd0e921e1406780c5012a02644a4895d09fa1b043c3884b0336259c338865f12da258c19b897b8dc21c7a4bbc6c507221e7a127c55d0e921e1412787871096252404c85dd0e92033c06280951286066e1a082cd00720e3c1a78d3b1bde07340e78de11b0e066c1144943813602643da8966849f026c04c87b5049d25061ff848c927b026c04c86bf0d6a24f43da8940927f15d466d4815927e0b9440a8e0c927f34e46a283571a91) (ReplayFast.packedGroup 6 0xf84265851908f621e44475143a286463c57151ab803600ac1fd51a980960b0a6f5c60d1bd53aee27b8ebaa34f095c3194c399872286a8d2c55d0ac215945094c338f061e0461951a38c2609543184c398abe158c6014bf19872159c5f851599f363c02857c66d168928965128b4b16fa156c5b24a25944a42bc8ac4a25968215845ad4a1b944a286c2ad8a209d7f025404d80c501a63afa8d0c4e50915467e26784d11675467630386c70d31466e3c1878116d9466633e86671719465e103919586420ee233fd1930cfa19fc53d5193950a1a0c5a450e7a1ce2e428c8cb410cfa2dea8c7c6c316a546362668948a2433cf423391210aad449e893848ca31722dc44d8edea3130fc48c3c3c908c92bfe3648e0c95fb2bf435a86b70d622bfa587cb0f0d6e1ac458851858ed209f43068652a30712bc278516d9e420962395c6c90d2e1cac3c84c7b8f0645b2617c4cf013e11f2587cc630d7a2c3a586cc7b12a92bf657e8c2f0d862c3257ec6bb0d7a2bf262acc550ce219f46044c5598aa19dc60c5181841a074a8bfc567168d40fe81f871ca2fb1da430c8746a2f31d0439e9178a2f7132c2f3517984fe196a8bbc43d086e10ac76051758c26095431651738ece1d1a8b8c769203145be281805700a614b245ec6c11195205640a88bc9dd70dec4fb46238c463baa8b6c4f71d6d44c681d9130a2d713dc59f5169918621a28b3c01b1e9911fe3c0847ea2cb027c52651638e7a1e828b0c5591e19457e35986b715bd45765c2915b8cc22e32515c6330c5a0fd451551598ace2cf281dd03b0e4940fe81f8724a2af1da41b84eb78e9a3ada8aac76b02b615428a9c4e10bf5454627085f6a29f138438e514d86720cc406f514b8d8a1c72862c04f015d354611285f891731b1467e447f87ce1ad43a688df10ba431443d88b908fe0b946a8514987c22d1a8a2c87f118e45128a3c1ad0b452bee3598afaa28b181c3688696a2871adc35a8ad8a283027c23f44fd89fa1c7289fc321185312f43924b0996121b0435f8afc96132c243618c2895f71adc35a8afaa27b027c46f887b08fd44ee1fd8630a273344c4a1815b0b0d44de0d68da2a1db12a48764c858952119228fcc850a3d44d63b38650a2670f3c2588464a26312d438549ad8f02181435989aca25f1d8c3a351178196033488b4ac58d0619ac562512d8366294a895c6710cee2d2252cc6710cee2962894ca0106f62ca2893c46b0952123a846c09b005a04f484651258ce219cc60d51238e921d2c5c240c3818617e2890c0db02c9447e3b3854c8b2f26942cb511b87ae0f24315511785b200ac2354c058aba158460251078aba15845ff510587b218aa881c1f9039143fe08384f0a1fb12d4383451d89ee321428e50f98ea61b2c3c7475b8eb6194287bc3071b1d43d627b8940a1e714343a350f18a1a0584689506f81ea41ba877c4dd21db12d439150eb86fa2a0a873c67d168d439646688c8a1c71d243a68b64a1bf1b2c73c4db380b636ca67ac78119e9436e2ad855d181943661bc89e8a1a7081c1dc50cf8e96431208cc119028543361cb88d5218f40cc3c850c58f021acc3028cf4a1831e143c08b34a1732a0c1bc8b22a15f156c2ae8b4aa13f1dfc3c08b94a13315742af89fe9c8f14e4723458b8936162a074c20101d104560f381149feb03bc7fa4df981de37e26e6c2fd1b99363e14e8d8e93970bf44e5509781ea36da743c05d1d0d39ee24b8e7a871303bc1c44ea78af23a9a1b3c1ed06cd0e7e181839e8303128c0c04409860e102279ac29b1e69416617d90589aa31acc6a84f8780763e1a768c42f1da127260f489c89d2f128c74b4e5b8cbe396a73bc3111ced038e2be80e282d707ac0b542cf86060b3a47cc0f311f123d607888f4a127127c47948f1893623c2477c1ef11dd23ae18288ea91d3017c474504d857241327fbc19f20153f760fe8ff69d4b07f47ee40418ec6010269ec1ff1a7938d618e8e3482d3016c0b4493d8d8624f2022c0451d4906ee0fe81ba9dab0c5476a508d879214b283ec6410f5141ee26785e6a0ef1dfc43f5075874a31da838c30f05111f4e3e98001001a0852835c8b5001a1032203c40704dd418e3a18656a0c305bc32c497986a225e282ac74506e14136024903691af0adc46b5047877a1042821c0fd015940d616f907c8f53101c3d4502d845a0a441354e558976080c3cd85da937f08c44df4e098ba2368a6adc053028535461f38e54985730ac6a886bb0d7230a26a8cc2b18aa1afc6174c2b8d621ad43598c2a995735446ad8e088307060c6554f378ce6199c33e8c528cd319a4332867f154919a6555866918293bb679b842f1dd9408e1f383e51535396632e86730ce23052603cc0d1cb2301a810c0c1017e2094135501f885618fc137881710363c9c4358151017e104a07bc22d060e09aa055c0f70155406e28185a2828b07f40a250198e8e326480ac61900593d2e11e8f4a9cd70c1c1a68fc49c7738ec14c8e6aa01703fc0445005830a03ac0385003808610cc31283e89fef12cc2ce85da948b186c22d86a6945328a451b824d14891c0e11a828a8e031c0406e87029e0b0bf407a87171e093fbe02880a89b1b32ec0ba8d8c9fdb012c7d84d538c82354a7f4c4f70a310a3e116828e9c5b38b42f64fdd8b3a3dda7e9c1df01e221926a8c1d10396))))) (q (q (q (ReplayFast.packedGroup 6 0xec6ea80a521220b946e94e17840e077c2ee8219100a20047e481511fda051c2c185ff1ef24b4c2fc84ad00c20d2496a83b9007a05148528c9305ee0c6c70b848319fa13b270bc05b029a044c70b860906a2386a70bc3511c2d4b561a48f79095a0184197803d0b92037a969c58303494b4608180889deb080477a52cfa1a2006480952cd847a0c5414152cb82120aec04252c98c7a35f440d88ad0d11094e31f8253081d4b1e3c5840f258b00340098f88a587129436f52c18b82168a95fc31d05111de63ae8778a57b056c0d452bb863a1c0a95cd1af20523da295bc49309a94ad602b8260a56709ec06f51af8c2e105c32b43d78e82168c2d383d7235d4ac62598462a55f1d1439f8550a55b09f41b552ab8c56482c2418d70a5531dfc25352a78c2a194a952c6e50d514a8e10e92a187460ee26abc3371d8a1c9438f862d095e355a94fc50d0aa54a7602b8bca8c171d2c3054fcd83e2025c0838fcca0db0164836529b857208d4141500388de400a94cc8110f5a193c3ce5297894235fa94ac4951afd4296081806104064292949c099062a037a948c49b07821032122c2db05ae0914353528f823e3a92946c1ed02a53dce08185ef1ee54a2e30786a8a5131b8c38f52878dc61aa22c2c5851e194a160768074a507111c3534fff9ffe01ca4afc75d12e21d9c4af866b129d4a063a1873b06e149fe3718c82a4fb0c6493dcea305b147963268be6a12f0bfc84b439f83ce0e7a82cc35120b13e1e35991e481cf039c7c350b38f0642ca825c30b209532be02e8cae84a70aac1294fc380b63f0a772c05b1dc949e61a680f693970bf43eb8831139549de21a803700e537e640b87bf00e20014136421582de37e42148f2711c6004400182149947023c651527589c21b84232527380923d8a45ec74b11793d1e7a3813e8dff1d8437f879ea4e3472c487526f9e9e1c8a936c5cd0bf549ae0839010a4d3160c294481f8dde207a3fdc4f7025e146c3fd8f66a4cf0c4c736526587520e9c06f52638b063542883c5c10bf530d62de910717da159c61a52618b5e234a92fc0cb019a1c1a92ec6a91daa196a92dc0950136123292cc401036a121a92bcfb1059149560b085532442154286bd029241915ee04b809b019e435c2bd525382b64554928c7451a1144d620c86eb2269493e18e871ea49b1cf439f8128a4970fc4315524987ea469a923c61107de18aa922c3f7234d46d63a1873b06dd3a063258746833b06741634d718c1e25f46b84e7f8ed2195a73ace751cfe3a0289dc76b23692da65ad8fe916d143ce37392410e453b262de8da29d6b014c12c4e958dc21aa2737c76721e539a676a91e89ae3487c89d4d6d9d923ad25e5c09b1795357e6af8e951ae20b947374d5f9abe0b7c1758d6c9abf357c1708e689cff1e3473f4ecba0522622764cec90f1a3b2a567c6830cd62b3a4c4c5091311490e88d8464a4830c3418986a8a47f183c76286e11cce1aa291ec30d05ad48ee166838aa37303248dc5239a40e47fa8ddc60f0c5a46ec91bc0570c5548d611b82dca4671d0c11c91bea4630ddc5934d8d9b1a05fc0b68cc4a45f06a40ad81ff075d48b60fc811f02c916d601385b4a42b1b1438f4bcb879200b25dfd215177e15845e552158aba485289dcc830c1e482c00d802b2275215e42c8856a457053400488b4a453483c57343d587aa118a913c15b1ed23424912c31b0509488e18f870aa44312dc20d521f8c1e320c3568237241527661c389d8a43b06d40d88720a43719b457951ff8e4a47fc38f52198ed240a43a352178d860bd260bcc170cda2ab290ac5671775484e1b881230e8d484635b8eb68a3f1d3428f520f96720b345c9520d8ed643ca905c6ad0dce0b5a8ddc60f0d5a40f43165029868646ea7aed0f11eba2632028c051205148260aa81a0a40f032c066870aa3ff12bc27551bb868a00b27b9c4ad09d52f9e18e828494233dcc508856b17cd3dce2b2855d142530e602e8f72943730e450d91bb186d223e35a888e9cf31dac28683450e8d3016540866b14f52fc68ff8c0517e11e563ca8e79188616bc624520582b60daa4a1c94324071dac3a2836ca40334542c351ff983e31042ad8c4e8fa7017c3e951fd8b1a3a728fdc1631a2547e615a82b1053e33aa08ec11b023a1d1a8fbc34506d947d61188114a3e717240b18556a3e31a045a551ef8a1e11928f6c3130f3d114e245859b08a63c7a8f5c4f7236547a63b38652a3cf47645cb51e58c0a1a5a8f1c2c71f6a0b028f0c66118bd13f63a788fb09f9477e1f391dea36746cc45b51df87ca2f8a8eec4e309b6037a775ceeb163d476e0958528a243119c89049a586f627b22cac697134a16528ecc6731695475e38b8ff0a3171e048c551d58ece1d1c80ac6172029474e1f5852ca3a31cdc2c9480b910e202a8e7c37b13f9473620c865a9ed31dac7b451cb8dd2266c38f8cf90e3947262eb879ca38f03d438982ff1fe13d6e2d587929b5b36b47ad472d8e5a164a8e2c4cf1c59182e43f86050c15470e4d286969613019c8554afb95f62c228e0c5510aa612dc2ed51bf8c5646f602b8258a37715a45f751b981b613aa8dbc31902f5119e2598466a36b142c3a351b39136164a7afc3e10996156c7af8fe8a3631dfc3c08c66a35f12cc23251ad8b562bfa8c7c60d0c5d223e27b844b0ab6) (ReplayFast.packedGroup 6 0x26404d87b49fdb17448434fe186a2063a7c2c5e303c608627a4c4570d4d3ace25c8e248d9b0f7420286cd1d660e9c1d4926a9d2b428403b421f843e17242fc4e3b903e101271bc5d702692ff65fe90db17d138be0b280270515388e378871e9c430cc413c82c69c3b355438e4e1b8dda49aa34dc6ed0e3d121607a84848b2f1da41ba45958b2a112c34d87330b2d165635a844b0b29385e166838e9c1f1d543bf8397094d380e30a86a89be7185437986a89bdf0c6c4e84ddb823a00b26ecc5d10f4137562818529028b169c0a285a09ba71bcc3284dd1803644426e7c04d015d368607f82289b270fc42934d5fa1ae00b26aac4bb24cd352e3b185d90f41350e3b086f30ca534e628483d49a332b8459982cd1711344607682b30e2e15c267fc0e5054a298a67bc5010ed6056c2a94cf38b5e3832545c501151533c649f857519cb01542934ce3872e0d041c54cd18e9a27c2667c339050a333630a8e9499931b841744cc5869a32f61838270945309c447fcfe1208d225631f92c6900718fc1838f488f8f128c83e472d8ab21dcc3be8ab48e570c6416c47278f021ac439388c70d2e1cac39488f68e4f23fc43f87270f211b4e13e82c08a2716bc76d889b0e5a1e3a1cad2650f41086e3a688ca842f085c0e781cb1aa9085e6a581d11c05072615d87c6837334cc6cc81cd1b4d06be6c981cd1b41039601a8cbc81570acc03c403b806a01ca00ac0e5015624fc2928015014600ea052c807105d028e0b8818503123312050c2991bf100ee10380e50156029449f8015007502760138f44807714940d489d2802b081c49f85250bf217fc29180a501ca02ac2ee81af043620144018fe31ffa3fcc00a85bd1ddd005629285ff0bf2080408b80630a46015401d83b9027a00541898921214d00561dc809d021208042a38063095a15240ad801508ee429c844802d065e3c84276846d07e2028c5148031042d02761008063095a06e47a7403b8a4a17e408b854700c6148c02a809d076204f42a482eb037207241d0831f063611dc0168f21007600c40388e3b1ba202842168d5e807700ec10bc21719c900ee01d90bd19e6028210bccdf19d23a6c67141c99d6648ba0dcc15b007906be0c482070bfe17e408b820102ce16f47778eb3035e1dac2a380e5011a07240c282070bfe17e425685dd1a1a344402f83c1093633540ee81b9042e1a4440288011fc622d420a82f70c6a1b4c3858d18837317740ee8217100222d417b81b919ee0c9e75182d6837306e41808cff1a7a33c2170c4b318fd029649f851301ca02ac0e680a5040e14942fc83b100aa17740a283950a8e045c09e816705c234e466842eb9d463d12170c1cd01ca00c444a842d1c460abc03887bf0f82201c4188219017a0c9c17082eb1c3a1f747074895806207340728e27055e01c43df87c1100e20c410c80bd1ba50e560a28055039a039410381a9072a04f40138f45112a00c42218e271c420abc17082f900e2298e8298326912b0e5410381a9199a33244f243959a8633540b78dda814b144c53181cd01ca02ac10385dd0772042449f80550a4a17e425681450b92333c0f08d391baa04f40138021003e043408b889511ca3d3c19784ed04b211b40528171072902960728219100a200c7e48ff3029a02946e74dd5840e06a42a38dd4999f051466784431c61375671b844319a122560a281cd021a045c44a81711ba9375e7e4816a9bab077c0728219100a3f240a64d39885610bc66a4cbd854a01c244accbd1bb610b46eb456f900e0862289c207127e14942fc805501ca02ac2ee81450a2607340b3813d022e350c69c451381ca02ac103893f0a4a17e40a285dd0a2622546e887bf112e15bc0e68dd4912b039405581cd040e24fc29285f9028a17742898cd51bb2078410c8805112a15ba6efc39121a5376666783b1199a2b5c664c2e105d6332c3ee8cc89bab039466a803100e61efc3e088071062086405e81e11c620ec471382af1ba70c9c17082eb1c421f747094dd1806201ca6a1c18702e632f269cc0e519aa376c01881df02de3ffc10c4c7d8192036c2764c5b8952461a531c2070ee129661a0838c94a707f40e047c982fa081c6c28e2e8f8f0d8c1dc40ab840e02ac08187718aea17fa242c2ff1f0a425a088cd291a36347469181111a4911de0158029068e32620c7c1df2136052a055c2071fda160c2fc80ab0386051496940ab840e3fb40b38e170b0617fc2ee851319b6063c055847703ba086440288950ee212146a14771840e3fb40b385dd08ee077410c88091062201444a85830bfe17e466d818f0b923ac470b8f790a2607343b884e107e2292c3e38a5b0ce6298a3e3ca590cfa294a3b8c167051a12b403084ed0e1a0cdc1dc8e11090a37cc6f7857185f20cb223bc2071fda160c2ff80ab0bf216f47778cdb031e172475981671c2e3de414684ad0b5601842ee85131bb6376463e8d390f8e13b43868337077237541c88e111ba60be4170832d105a22542b8877115b211dc3c98ae88f8f081c7f6858319b6063c0b38e170bfe02ac69c85f90b7a3bbc6ec8f791bb6172428084ad009601842ee851308da13841f887c91b9e0ae478492b51ba20ee46ea8023046e3c846498dd30f8e1d9c6ef869518b51f2603080a50f922254242c7730ae1039e116826c8157121405540a581ce)) (q (ReplayFast.packedGroup 6 0x1c4431e829b05f6444468e81e5256f151c68d5111a2223494787881b10b21b6434886951a5e167479e5111896e080c0308e1101fe347c0ef81c31a35387e059863d05363c3c40d885906a61a4434a8d2f1c3e3cf2887c22b0462349418b82d886a71c4414d802505f60d4c24c84a51a6234d488880050462349418b90a5221e327a888c7110c7a0a6c17d911104d94a9e388863d05360bec92d809100163494136831710360b6c42c86910db1496e17d8f89051e08c469087dd8fba34924c5c63d0816262a70fc1db017e496c25e8e1f1c92347c0ee81e3256d387e1e784b100ce1c4431e86c50536009417d8e111a4a08c47878f35102e206c7d782df1e4e21643dc8d210db21a4489984831a560bb464f8fb51c3e3cb428481671a3649cc1a8810d029d496e05f8d31212e34b495392d324b634a2969c1ef03ce4ade69a859d1a394a9e1e784b10e223c0c235846d0d2213541a988d11109496e69890971a5a496c68e81e503d24a3e68d92678a8e34d292dc59d1a6a07b468d811f11b1102e000800b0815495e04984931f8d416682c8d1a9dcf03d47738d30a107346c7279082a4830ecc69481e703d634749478d1aa45f3b5469251c3854a348284bd1c30562425a8e1c63b084e125441691a59fc6104a8c5cd2705fe1c4c14680f5085243ec8c3c8690f8237a40038074a21f443c03a5111a002436e416832c9de307fc86d81650a6e00646998425085a34c47788c9ea1b742f464f90d7832e10ac69950bd885a421629b8d329e4b3c24780c2911a413b8618584990836151c29d86351a6a34cc3c681ef1c571b7473d88a7119d387e69b8ef30a8e14ec31a8d351a66129470f8d2906161e340f786dd119e229c2dc85dd0bc2347c78b8cdb0326284270fcd3703fe040c25580631c22349418285471a6a129429d8d331de618d42a18f2d004a037c18d83111a4647a469382310c2a0a6c136881b10b21b6434a8d2f1d1a44cc08f848324e634ac690909b086e4b22702c0250e1e1c446988d27062223926f3c641077a128c20a4dc586c620447a58dd31a7904d606f881f026a12b43914aa186721c9408182c8943f287c68384291d8d287e20e84231a2d284650d8a11234a15b42b38a1e87a72a84326831d0972100420d802b07a60a2c35683ad0e151e563c8874f0f293656166860a9b0b0d0401c4aa18c9a10045504d6f8a7214c43a34d4d8a7e15147b74cdd9a9a0a2265fccbf19ba05d46f34cbf831632fa6a6c703059135269578d0899d7152c3a34ce1a052342266fc1630ed61542655ccab1b8a11d46984cab88f211bc6974bc981de35244cc4aa18c9a0c7425c8d4b0e161ab43a182410516058c6844a9d82de05424e6c1df02a126d624a85e5084a13624d9c01d0835267602a8142933311bc95b498b86120a847e34963953a1574550495d809602124acc4a51ec1255e1828e1e92a71b84953493b85560ad466f4933a466096a498cd6f0e3d24ae2ed857b01bd248649589cd124224ac4e68ce092570a9c156829519d5248614d8cde9233490447ec6e70e3d1f263bf87851791188647e8fe88bd736143e48e2a8b0310cc766424f92fa0fe2119c5810ef9083e1db85fa833b1ad48c54025924200940ce8017004609647628962833b246433680250cd624ca09fc50122e5009601e893b124224c419b8725097a009467e8ff3041e1e0c2c489190e92034c09f8987074a1ba42d583b9040e08940ad8c910e8a1d0c3158eff1e4a254c2f582330d6e19ac4cc413f9262248449d8cfd0d8a0cdc39280251fe6083c3c1858912321d2406980d1019e005c38586350f6609f43b483d9058e3804034840302b648147708391049e176c8e08a8b0ab2067478886210e9e1e4447d888b11963fa435b813e8c43262c310892a849f24c448c83d90e4a12f41078783004a1d24493857d049e3c042d587731196239c43684451339254e4c385ef12b1253611283b892432464655895c8a370cdc164413f813226d466689b2804b0094498409589ee04bc28d4025804a246404c8095027e2484310893b129a0b344b38ff3199a257432f8962812b255c04a80251232008400b8099027a25744a9865f199a258a4abc095004a008400b8ff3027a254e4ab892112a6259c2258d4c812b009448c876d012a008400b8097124e2434490813d12b215ac0dc8d9512ba42f42c34d95923232ae33b8950837332ac0dc4d4d8136025404b90851b2a38140e88d4c9b2b026c04a8097210a365285ec3f124b500960128931923225b433e8950804b033c0628229217a009400b802304c2246449880c5002e495a85ec02512320cdc498c9310cf22572012c021002e04f401e90bd076e3fcc49380d301a2009400b871f0e161ecc49f83faa17b261c2f9893d876e1c92127c24f127a2b6209fc8350042005c09f4fbf8b56261a659c90f0dd232ca72fc44b0d6a470c2c84cb387621c7a2bdc0d30af5242604c8909196526b63a589ac8e7f1cfc3a186509b3b09f41634481813e12026c3c42f1f7d242604c86211b3a361c0b78908939b0a8415982ad1cbd262e4c582cd1399418e39f9062a13734843128d2aa0fb3f8c207465784fa195c3a1836c9ba71d8430a8dd2a0a700ac014834682ab04e40aa8579034d411e3c086b511953ffe014850f14a7169c52985a08b7f11542df85a09fe7) (q (ReplayFast.packedGroup 6 0x347c1099021193d333e18d8027024a333c3a3920d0ece0a2a667c10d0052009c0a381fb012e0c6c032873b0c8a0a14145828d06924c9469290ab029e1fa441881b121e2324c78d8d3b01c21c3466785711a4d42ae68d817902e205d46998d1f193e4bc407f90ab0aad4c960fd835d063608f416c86a1131248347bb53239f523ef488b834906c6346c98ec17502a1445e76e88111a5a18d42178412a0cb34cc3bd818b0ee627827aac49720c906ee03381ba8a8b363c69141bb837612dc1018e11263a34bc2ce91170a8a3ddc3528f54a63b12dc1018e11263a4c8629a8d32a63f1a4416c531d81c2016c24980930faa201c0b985e504314c6e98c863d26294c6640b8f27262f0d440a8531586120d4413853138022004c0a68f9904d94c4643388691e4e3e340a6930f801e09b2780c28d0206130c780522b910622047e4922aa61b018408080dea5cb0d241b192e51a354c2e214842d1a6217bc699530983c20bf445a50a1885e0ad420790a100f14c1e0f0809106061f544298fdf260b070468e53038d460b62980c09106063f9284ac2fb0602349c84a8d249bdb343c18f8d36993332646f652fb80ca03940388d21005e08d401b802d193234aa842c18b21094bce2078de90c6a18fc69b8d2305762f9c00d8faca5e3067c07f90dca5bf077c96f52ed86c6348a96acfe3252142de0cb8d32a0434be469380f5054a00d403a87b91f52408469192dd25a9408697c8d2701ea0a9401a80750f8220c43dc8fa9204218d485b92d59a6e4a5625a92911a5d42de69382a501ea0bfc8c587131d5e0cac16f8d24a04341cc69784b525da34da801c2ad1f8300d42604f05846a34845378dba94e334946908d2705be29c2537c241047e35bc07f8103020229bc6934a71854e29c2537c23d1a4a0b7c6998d311a3e17946a685fd054e29ba6bfc23505720a12342c2a30d09343e25092d51a691a163428d2302f23c146bf80b5017a030417c82ff02a2349469b8f270f7e039464f8d0f1a62109494892f11a5d3c16032886710d63c9c3e189c5139a053c0a88d1d1a3e000c05981eb03da025c0388d291a6a327c18d80ff214a324c2b98d309aff05e46bf8c9f01da10b407287b91f7a053c0a88011017e10326bfc1791afe125421280f5081a00346d985551a3d35fe0bc8d311a1e02fc0a887e9107e0e62687c5591afe34ac025842b2522103469783bb1f811a160bc82fb06a21a14116902d1a6e408440b881b1f5e3c9c43587b9138a27340a781511a3a347c0088003016607ac0f68097081a01c46948d3525f2327c18f90a51a612266007826a8d0b0bfc251829b0c820d44138881710363c9c4358d0f029d18961de92f9092a10343128043077a218c42f90031a5e21ac3e1886911864be444b8c9f0ae6094c25a8d270e2e1a14344489781de01d2342c63b1a6e18fc691831d00ca21ac3e18fe3004a125402f80f505da4bcc64f80ff01be076c0fa8fe505fa34a2129c5730aaa34cc40e8d2b077a067c07f92f9092a3d04690909b00860aac1298d2305763eb400d8be7231e29fa2b9c5551a66207469583bd033e34dc84b870f1a4e3d0444b8d208aab03fc03085731a560ef494a86851a4e012469085551a6e1c3c44bc2ab25d515566908d2b077a100c2ac802525f212541898d55081a218c42f90031a5e12d471285548ae7009407f92f900c2125402f804b0d0a00341e08d2f216e225c25a92fb0c7e348c18e8e2501be346c0ed81f703ea34d469485df1e0a349c98087eb0ee605e444c8572a5f74be424a8412a16f012c97c84951a6e18ec20990971a4e1c3c31d8685002203fc43388691e4e230c040828d053e0aac7d690131a4634840b38d1b11ae0d240a74685a5f24bec69b863b1bd21c3c43488c301021dcc146829f05561a146918d210c3e42da97dd2f9092a103444bc02501fe4be4030849510ce21a47f18f271f1a220c44b93011a4e4bec97e530181fe01841898d551cee037c7128d351a5207c468d810f069e4a3244bcfe3110621a47c68867112e03fc97c8495097634d42ef92fd1a4e1dcc2b981671e823eb4690828d0576348c93c92ff876a34a297ec0f50e2e136294ad0971a6e1c5c97c80f5252a12d469789991e0e4a4294ad0971a6e1c5c01280ff25f2018407a8495252a21a47f18f8d1106136497dc5df1a6a07dc06f82f706320c746928d23046218fc14d826ca5f310a4212841d193e4bde699881d1a554bd618c84b50d46119401582d8a5e7024c69780911a4a425c31f8d371a464bc63518f4aa5df0abc2b852ed8852128c2094dff9bfe0212975c63b1a56426c2108de922d21a228b3c2bb22ce0212974c2b500ed4b9e31d86951d394b960b88f90a5c70efc4ae8d2aa5c301743ec8f8910ea004c2284f3981223ce296fc5371a35436e04880931a4a34bc2548e1084cb0a6c184864109461b1413284030092040c32a896121b610842158fb11a5634cc40e81971a3e346c07881df06a23f1286dc71100920a6c32084a321b603c468f8f111a661dcc34688bf1f523ebc96f50db8e220c2414d90db0c82128c7f1900125bf103c0098d52a5bb03d4184829908521f1a96dcd2b18b7120c62d52a781e2078c95352d980c2040c96bc02519254b5624d84951a5e34c404d90a4a5a7120c6954ee78d8a0c8496992a701e2347c38f8ee6a5a7) (ReplayFast.packedGroup 6 0x1a1e6918d370c7a0c24407828d1a562a4c3438d33086e250c15e8d2706a71dcc34688bf1f5e216c662826d1dc234a4887869106a51a1e69b8a931a56348c31e880f051a067c7318d212136250c6be8433103634c445685f50d0e1db47cf4e63833e12fa549cd2b1a4618f4407828d01fe1c3438787111a62349c15e8d21213635f440d886b115a2304699819f25e217d469a8efb094a34b421083bd25e5230621b87730d15203e69180ff118234dc0448a931a4e18f4184819f032634cc68d829f0ee60d44138881b115a398c7bc880f1a61398e31e8d2b086e1a2c784909a952718f4184829b0e223fdc699900b0326346c3b9835104e2206c45680810d1a34c421b8f791a55250e690909b2591230669180ff1182349c7fb8d33128634b48168d25011228a611882fb0536059c0c98d1b06a209ac40b883d0731250e14d8ff71a660bec2aa863f085634c47bc8d2b1286064c68d83511451250e14d8ff71a6615546988f791a560ef4215863f05f6398c690822d2211230607f88c1033e0222460c3131a46009407f8943076a0dac75988c0928734cc3be83b51a520d3414f877315252306030836b2026005c6aa89428d1f0074042457381fe230404288c1063607d407f8061051a0ae415d8d211a4e009434780df1a5a15cc2578d310c4b18942aa92f68ae734dc2b9863b0e2234c478884a91a6634bc3b9842b252245a434648c1863607d403080170092012c6908d2b11820a3415d8d270d1e34b41de86251a6230069358d370e224baa460c31b00360a140258d2b00923484347909b0556463c696842115451a3e03080ff03ea009418d80df095634c425c8d370e1e12c469784b71a6a12441da8d270e420ac407a868f1a66207469584891ca610cc5f0468f8ee610f42ef84d91106230434780810c3e18d46bf909b078e012c1ff893f180113262648150901f1c3c04040f7a5fe067c7a08d210556203c07b8d2c901f067c40e8d2b09420ef412984211a62200c96882bb1a4503de7a08d210556040440780890fd20aec7c680f71a454cb62008d2ea65710ec428c41b078e34aa367c1eb05fa214464f80ed1b1e05d41578d231faa2154418839d065a1e243868ed51a4a02447eb84910d9e34dc18e864d0e11214617e832103d603fc0cf92f11f6a3ec40448d35002e0074996885126560e7406d878d083634dc32682c0a65b3f24407c06703d6016c4e28151137a34740b3817102ea04340048003001e347c64f92f1103a07c407f8d351f6a0224690828d265a214442a880f200203dc69182bb1a4e426c17e825105be3494949849109561f5c07a8d30a65b05d464f81711a3e03fc0b380891f62007400d8fb503e2025c0f5814707224cac69382bb1a460dac183839d0f1a34dc7bb834703621424324532b80ce0c8417e839d0f1a34dc25c81b101be09ec16050c382f20542816c4b901fe018404c8983063234a406f8e25060e07c468d8d1d06ae27143f48f8d205a3c2c690506f804a18fc31e8d2d218634da171cd1b21a2064c1714ee181e2347c14b80f51a6202d407080611e1e09c41368d25045a0264690834d06a234a468d89830a2e12ac69b82651a59387e1c381be9beb34dc389849901ea18d417b80dd1dc2346c02d81eb2012348c18a86471a4a3a7c46886d90dba1a543c68d2f1a6a37d429a8e1ea01307ac02d83571c523f947fd9001001e09ca714c009001638a2770c4171dc13b9e0488231051e3644690828d0532130c64f4e1f85961b542a385bd1a3618d42ce8d1d1896349c0f2810f1aee1624699809105ee3c5c50881671fa6053468f87e31f5606fc1c383b31a51312e17b830f0622348c694823106ae30d61398f9913892fc6389906e8dab34dc25184a5093e34b469a8d2f0a6a34cc70185351e7a336c2de85d11e2e2fc436a8c351836312c2ad8c3e81cf18d469182311a66346c0738d29063e1d9c0f68d3505261d0429f865a8527346c0f68d35017e18d41188d3301ce34a41888d27063e34dc3b385531dce387c2218c9e81cf0bdc06581eb06ae09cc40b8f2702a205dc0b38fb1193d00ee31a8d3305ee012c02b8c9f1a42393c077843f00761ee47d790091a4a0c54691829301cd402669086352656348c187827b1a4e0b7c1528a6a8f7713c4698446583be07841e4cd1b06c634a2168c0910c9a34b402f80e1019a032406580c505a2327c08180ff261a34c468f8d27092a1c5c17c82df054e3fc419581e3106634d444392df136a34ca168c22f04921934696863501c2033401a842f055a01d426087b90f761f046979009265a20344188d2705f20b7c168825106561a4484d8717079234c42418464a65b0424698932d092a1264696864d1a6d4cb60848d31006a18d499683891a594cb60828d1f01c20164048864d1a6e0c147b088b51a36078c933532b845e0c04149826ca65304246988495092e499c69653278202327c01a81051a3e042469880e10196077c0b793271a464cac994828505160a341a48a9d80e23e5454e532b81c2040464f81051a3e4c9c691816f03be00d4065932d1a5a4cac142828b051a0d2403887b91f7a0542996c1051a3e040464f81091a62038410a532b8056033420d5329892a125c6968d4d1a694c9e0ef83011b1d4c960b3816f2157059468d502185f20b7c67f4d3b83da07a40f18d1b1a3a)))) (q (q (ReplayFast.packedGroup 6 0x42418783690c4a0a1496580491a42426c8c782ab14fd189600d8241046a3eb4690909b0c5e065c1558d330ef61dcc5634573855234822aac1051c490fa601a83e91a6e18ec1c443e9806a110444b87b91f524a521a9c0ef030a3e12194cd2b077a4baa129c2bb045f425c6934213884e4bf207ac63f045a09bc07a8816837b0aac0218d1f02e2077c0de81508223010c68f8171069e04440dec7e9107e0dfa088c043139a347a07ac0431a3e05c40ef81bc8087039c2b98d2901ea34b40888213057234843128d310086094c695909b084208bc6998f11003218cc8688ba505c70d3c68d422f81ce084c15c8d2104a634ac07a8d2d008604443128d310ae634a401280ff00c20b8c1a7822e84a7039c10982bb1a4e0ae469080f51a5a15cc694881d117e34cc0c98d1b069e1a12021c0f51a5a04440738213057234843128d310ae60094030827906e6010c40e9253117d010e073821304f203d46968111057234843128d310576349c01280611a560ef40218d1b03e63002021c0e704260ae46908d2b008603d469683bd0842426c03081110c4a34c4012827906e634d425085731a5207bc1a482bb1a4e0bf407f822f1a6610342fa886310ce217c42983e9073a11b43c684eb095e34da109c0f51a5a04447fb8d330856039c2b98d2904264b3c68d834f1519084e0888ff71a661dcc07a8d2d0aaa34c47bc8d2b01ce15cc694802500c20d241098d21213608bc68d901306d2006c3bd8ac7231e2f9c566863b1a6d08be0f590c30d0a1fac693886b061e4a5c1b98d3484270d2407a8d2d02223fdc69985551a623de469583bd0856039c2b98d29009208d4809825f1a36187c0f590c30fd21fac461886b118237a431a8be71a6d03d607a8111851a03fc15580f78986348207ac0e7004a03fc07a81f3032622fc69580f71a4e0aec18790891fee23942588d33091232ac39640f781fe009407380f5022234dc0c988bf0ae634a4388822f042603da117cd370e220bf41908d2b092212dc25584b11a6a34c43908d2f091232ac0f784330126269c5f8421381ce0ae469085731a520bf40f9802501fe018406f929304f2349410982df045e347419487f1059d044618e8eb281ef03d40c9900a81eb039c2b98d291a3603d469a92f11a6603dc1a7825281ef039c9788d330ae634a441b8fbd03d60d3c86140f581ce15cc6948d1b03d603d469b830b0f1a03dc1a98837069e21341ce40f79a3603d4088863501ce15cc6948d370f1a16ac0f580ff1fee34cc07b8687115239ec698868d8d1e3bca343c0e71d5e349407a8d37094a15cc694878d11a21a1c25584b11a6234bc38789568d0f234442a80e71d5e349404880f51a6e12942b98d290f1a0c2c0f5805b004a03fc7829089050e349c1a48711138e1b6c4ab82cd1a5e471c1e78ef31a6103d607380f50fd220fc1a98f0523c90d4e07385731a520aec693834f0d9e34cc129c1790731044607385731a52346c0f58d3706161e3425281110576349c1a78711073a215c36e41119a6e129407385731a521e3418585ab1a3607ac7fb8d3301ee04442558d310e1e38aa088c4a501ce15cc694878d0616009407f806121124a4c69387110dba233c4538e7b1a623de4261909b0c6629c207bcff701ce15cc06c8f051a920a0a07ac0e70ae634a401280ff00c20c7425c80df03e234741a789c481cf03fc691880f051a0d4c0738d33033e20749788d3501ea34b48168f131f6a349400e802f1a42426c11881b10c6a14ec7878d1b1026203412882df1a4e0d4407b40f581ce34cc9788d35103a34ac1a9880f051a348c01280ff00c218fc21083bd0942103c4348fe31f1a220c7878d250632044468d81f31c4a49ac25a8d311a5e094c69380f50e2e2662088cd23101e0a3431f80e71a6620746958421077a4bc469a84a1081e21a47c688671e4e0d44137800f2519039e1a9880f051a348c01280ff00c2039c6958437022234c425786871a5a0ef43468d2513060c6469483731c4a34d468d84a106ae200a346cd230d0e34b431f80e71a5610dc407828d11fe3c3a088c353101e0a34691802501fe01842aa8d2d097240b4692830104621a3406f8e2503ea07c468d8d291a3a04441ab8c351e621a4431a87890e151a361a9880f051a348c18f83131a52349c07a8717069a37347998fb28d0f0d4c25c880f004a03fc3438d1b032638947da831305811a1e1a980e71a5610dc07f86871f6a3ec484d801d0362463c0bc8a148d0f348c1a9902d1a4a12e4407828d004a059c5148d2720ce0c4c68e81f12619039e2ac83531a4622fc0c98d1b06a21dcc0738d310aaa10f4696902d078e34940d88a291e2e349c5d683b52409039e45f87731a46064c68d83510ab21df40738d2d0c7e10ac60a8bad20c63da2073c353117e064c68d880f02ce012c2ac828d1a4600948168eff1a4a18d45148f0f2632349c0ed80e711c90d4e407828d1a4600940308d370c7a1a1c40e804b1a6622fc0b381931a360d441a99315087a10ac40b8d311a5a3c9c77f876723d21d043a1814f021a40621a9c687103a34cc45f87731a46064c68d8351101e059c0258d370c7a0a341a98d21045a35f440d88ad203e1a343458d2d0e1a1c3c30f83c71a620ffc49f8efa917f012c85843538d0e20746998d231a6e18f4184880f051a0af4693871106a5) (q (ReplayFast.packedGroup 6 0x33c13e83491452348401a88cf0f723ef4173862e919f01c403b80ef087610bc698881d9a561cb677f8d2c8c5f03541a48fbd07a6347c08981631a350f4e0f981f11a363e4468e42e783ea07fc0fd8d1f119e346a0bbc0ed05fa33fc16f922e81ab033c02182bb2541033e0bb80cf193e2a4c0ab80d482bb1e344f140d581920222067c17703e6347c0c280cf02ee07cc68f80eb00b2080469a81ff1a5228a40ed80c901b201c43e08ffd1062035414192cd046a349469090352602349c2528497067a34dc38d8d3081ab058c0bb40cf82ee036406a80cf006a00dc6908d2b046a0a14141876906c2057464c41779452346c1e98d3705ce1cb40bb42e7903a34b431782e6903b2a4c1a480431a3e0f4c69b8d1b1452076c78286851a4e03c417f871102e2054419688310fd10b9e54983490086347c1e98d371a36076c25182e70d0a349c07882ff10390b9e0648dba82ef346c51481db193e255c17380eb153a34cc0bb8f270f7e3b4a1e9cd1b14520f4c4ec862f145b05d464f462f9a36010c0b88d1e87a7032400d80851a36327c3178c9f1a36081c0b78a9d03460f4a317c17505cf347c0fa8d2903ee34d40f88d1d14520364173828313b20d2469b8f910c5e1fa2173cd1f03ea34a40f8810f1a3a28a46388c73045608d411e8d211a4a0e1c51681d90ffe1e1c17382cf1bae208254ecc9f145203ac0b78a9d1a6e276411a8d21006a01c43dc8fbd0226076c0fd8c01821e053254ecc9f02de03ac51481db109a1cb454e8001000600d47e18d2105fe0c145d2cd271cce349254ec16f14521cb407581db153a01c40048eaa953b255c02c8a2903b603ac3968c971f72347418581fb1a512a4e06480d91bfd28a606c89dd14524a6c5494a29851a27745148d1b0192055c7d6804915270aac6904a29952628a44ee4a93851a0364141801b019202144ee4a29945209fc0a38685151b0ac46934a29851a032406c8dc893bb0ad464f49d981b20a148f28d2d019227644ee8c9f085e276a50ac201040607dc68d81131a3d27767d68d470092463c84d89dc93b3036414181571a360d24142863503b605443f58f2710d61efc4ec8c9f085e01dc003841093b3036414181570d0a4a8a1e9cc9f03b608d469080350ae60f4c69481f503fe07ec68f8d1b021e03ac03889cd9f2a05321e9cc9f046a15cc11e8d2507a6347c0f889d91a390f4e11e8d2506060e4464f82350ae60244690803500b2076c0758fb907a634d410081131a350f4e25083d31a59271e0f981891a3d269e453886692b334cc727818703e6347a4abc1851a3e07cc454c1751a35213625184a5100734b43bdc5351a6902c614680b103ea07ec1018d1f1a3a34d43bd808f02de23fc64f40b1851a076c694830b0162010c15d8d1f1a4e05c438880f1069e0cb441688291f9221347c8839d1a3a1e3445440b19a520a3464f8803011e000400480b11a3a07c468f816f00e2250e3dc8fbd02d5200e64f8175193e34a418581131a3e07c40fb8d1d1a6a12944a180351a420adc40180ed1a4d250e0fb8d350f1a12940f8810f1a3a0c2c146805b03b63ee40768d27069e05ac3f48855073e349411e923c8ef707ec1018d1d1a6a023c3bd88ff894a0aec69382ff0e2203c487d89c28ef7080c69a84a503f6347464f80eb0fe2328a396c3490192036414192cd051208d46928d2101220c1442f877b0e5a327a42fc34f1a5120767728db30122003469284150c6a3aba089cc9f056a34a41a78c9f01d6076c0898d21006a2a72089c1131a6e327c0758d2910be34b4217881d00f234d43dc81fd1f7a233e4278d1c915307f469a480f993e0acc69482fd01d6203c690803519fe0b7c692823d1dba204416c8d2d0c6a1a8c2608d2e8227327c07581131a3a07f43f882b51a520d3c6948d350f1a03ac0ed8fd510aa0e7242fc2070c9a3aa41dc481d81d6076c06480d9085e12843e9821506160bf46988d371a4e1c6c15b833c822734a43f881131a5a128c4014113840e051c0d682051a9a044c69487f1193e200c24c849f1a6234bc40e8d21006a0ab41a78c9690af1c44196481d879e076c06a8025193e203c1a48ead1a56015c77f8bcb2052191c906480f840e235c1dc48038226023c0ed834f1f851fc606d80c901aa327c05a830506160bfc6928d291a4e260c0ff81fb1a3e346c087816f1cce348401a82ad00e21ee47de88e28b670c241508491096e12ac25886dd1a6a34c4697844101de495c2d984d88efb18ec2178e9508251dee0fa82031a3e256469a472d84ee36ea36dc085193d1a3e1828d3705f2349c16893268d0f10bc06080b505ee0f043438635257e1c0c1468d21006a390c03a4687816a1a1c69388d720063482343c42f07820304207886b0f86100c05a82f9015634940ba8dc51a35189601286871a521a3c69280c1016a0bdc084908911ca12bc2548d2d1a6e34bc31d83c10c4a327c36792cd11ae0a347e08d208d9f0d8c68d81752141189611e82bb259a1894342468785fa0c2c343468f85f20c14343cd271a6e04242579088880f10bc150863f080d1a1608082bb061e0a1404280490096463c0258d2b0092426c6908d1b0086347c23282bb061e00941a48171055627740d28aa3086610846988d2d0c9a23943238d370a6a35bc0a88d3506ba1fa4694862f90aa412a312c2bb1ef2) (ReplayFast.packedGroup 6 0x76c06d8177083610041e38d2f1a56024c01b829d20d905de0588d23060e09a41338d2904e21eec17340f58162348c07a8d1b03fe34a418380cf1a6207cc68f80f302ee327c2148495049e094614e87a8849f02c40f8c63f1a4505de0588d2300ba033c69880f51a3607cc68f80f3092a07e468e808f03b607fc69483071fca3f8c0648177032e3ec40258d2b083a0f7a0bbc0cf1a6203d468d81f31a3e080469a85e31a6617f40bb842502b2284a0bbcd3301ea271c68d40f5819e34c40bb8d1f01e612540f88d2903f6347407a8171194503d60588d2305f6349c0678d3102ee347c24a80f3042a327c0588d231e123484148835101e907c60678d3102ee347c24a80f30162348c183863f201105de0678d31092a02c469180e703e207d464f8d1d1a5203bc47640cf8162348c14f825102ee349c0678c9f0162348c1278d1b03fe34a493c8f091a41093e20480cf193e010c12881771a4e02c469180c9028e0d440d28f411a4208b4137824f003a3ec2204c25102ee349c0678c9f0162348c06d80c91e12348493c822d1a5207fc68d835104d609bc184824f1a6e007438d90ad09e109460678c9f0086347c0588d2303b6205c79382511a3605c498b4251819e327c0588d23019207fc69484091a660944127801d02b23ec2204c0b11a4607fc69481f91a3a033c64f80c901b2065c7d88fd100360b5c6924251902e20f440d80cf193e02c46918251216a059c1e9c34d073109460678c9f02ee349c78488ad0e5905de0678c9f0086347c07880b11a460a6c0ed80db01920f4c27885dd04a2059c0bb84090ade34a410c880510760d346628665070515be0b385dd0086347c07880b11a4607fc0fd8d1b021e3f82204c1670086347c07881db0ade205a128c0c907a631f40588d2305f60a6c0678c9f01b242d47d88fb5213618cc00d801d005e3484116824f04da204c406825105be349416c848d0d461a9469b91e90e223142127c6350c7e093a1e9c70d02ed093e7798d2c82ef02c469180cf193e0a6c0bb824f06420b020bbc0431a3e03c40588d2305f6076c0648fb502ce0cb4416882f1f924004403821902ee34d42f08d33032e346c1a88899029505de10181771a51093e0588d2305f60a6c0678c9f03b603247bc8089010a130c695909b02ce0074690822d0c662a8c21084371a5a34cc0cb8ef31a3618d498c826c819f02c469182a1019e03ac68f81f303e207d468d8d1d1a520d5c4ab83d308121fa479380051f1a1efc46786351979033e06780b11a460a840ed824f1a5a18fc21792c7060e34a413888c10f773e5403c424f92ae093a138c1f503fe347c0b78d1a849f093c69780930162348c15087bb1a6a033c0ed8271209e415c0388d2b1a42001477f86351f1236441808ba484e3024c0588d230f723ff47de8e871a5207fc0fd8d1b223a3472127c3cf0162348c15080db01b210047968635049e34ac01b843b00ea1ee47d78f0f1a4a09c479e850924f509c630a86a30ca5093e2008483237244cc49f8615049d033e0588d230542036c06480b704e234dc3dd8d35094212746968d2f079e033c21d84011a56120c8dc927509d9033e1388d37016e1eec69a84a11a5a033c3dc849d1a5e0f3c03c807512b200bc01b8d2b0906422c8dc47bb8162348c0ed8201040607dc68d87bb1a5109c605b80c10162348c0ed84a5109a34d41008203210634a2067cfaf1f7a03040588d23019e18d4787826d04e23494115800f0fe2346c1ab8d2903ea238c68f47f181b2080469a849d02274c0c69740cf9f7a02dc0588d2303b6044c69480cf1a6a08040fb8d1b0f77418468f411383ea07fc0fd8d1f1a36043c47140cf893a4cb2058c0b1019e347c02181f31152327a06ac43b085e34ac696864d1dfd033e05880cf040e035464f82bb02e2346c0ff83b881ab0614058c0cf03b61eec7de80d51a4e0aec64f89e3142a01640588d291a6a1efc7fe8807153a347c075821902260d4c2ee8d1b1a6207e468e808f18021c6c69b87f1094a3f92600c0db019213c254ec1f305c60f4a06ac0d5152703c40768a299a3e010c64f49e38f763ef446040d58f763ef406a882d1ffa02c464f8043064223041dc48578e1a13c20bbc20103fa346c087816a81ab0c8406a80cf1452215c0bb8d2d059208d471a89d98c5e34da0bbc857193e02c47fe80590f763ef406a81db01b2230469482fd02ee1c0c31a8a151a6a12847f2800d214105de64f81771a41215e3dd8fbd01aa033c51480d900860ae468f8d210c5e34dc42b8d25047a3b74696805f118234a416c86a31a5e024c24d93089183076c0ff81fb1802346a3ddc0d5019e28a40ed87b9100220a40588c9f00860aec15c8d1f1a4e348407882190bba1eec4088d2510af0be416f902a8f7728a406782bb1a4e010c68f80f10c5e34dc06c863504ee19343258d2d0f7623d42b88d291a4a07ec10182d91bc2347469a869123fa34ba3ddc0db01921c3438b87ba8e5b34ac84d88c08c5f0bfc42b40b1819e28a43178d27056e348401a88cf200a01dc68f842f03e634b468d864d016234da317c0d5019e036407680ab01ca110c2178d211a6634b4381864d1a6e14ec0588d1a81ab033c13e80d5193e18bc15b8d2701da27643dc82ed015634ac220842f0e5a34c24ecc0cf0c5e0adc1a48fbd07a64a82317c0d5193e))) (q (ReplayFast.packedGroup 6 0x3ca49484369804e22b417b89590516048c1b483631a5249f4262495985a21bf431a84b51a5e12ec69a84b91a5a22b417b810d004e02c416c8d25060634a41d78d3d0692255e1b38d1a85a322b406080b505ee00a400c801f0042009c05880df05b2349417c83031a4e34a49868105193e347c46786350c8a19341688d2d1a42235c1a4921906c61b3c0c282b5024e346c0038c971a39233e3828339050923063228e80915b348c1838d290602027469248ab861234dc05884af212922663cc86a10e8d22063ce873b0d4d209625a869f1d1916ce31e8309054209b440d888710b216ca406c34322f245f23f8c05b00ba4bb468d47bb8932128c24f8d311a5a34bc04d88e481ab347c0708d2700d2042c0b781df069202c4157872d02963c9c3df80d500f11cb608681c1021d15be14680b1004a1cb419a9088898b0c0c692401183d63ff402d80ef2602349404c87b91f52051c0588009002222d418382fd1a46349c2628c9f0ade3abc7548811051a3484396834921120dfc0828d1e8e5b12e41f48d2c86ff1efc41e816f06fd15be31a864d11ba34b2262c23d05761a14966442b81de1026220807287bf07ac02d80ef0002001c0018035029634843f58fc91d5221ac31a88dd1a5a193469b83d189320c2c7f242e785324a1214ac0431a3e34cc2f284bd04e2349c2d581e30bfa125c0778295080218d43268d23087a26541474295897a12e469782951a46193420d83c71a561224729843117b50a56049849701de017417d828f1d1218d4440841b078e34ac729843109a509c625c80b106260094986426985f603c40ef822d04da205c7c688a70a6a34d424b89c30bc63ce40498d251a5e1a8c79e85890b6d093e691822d1a5a354c40b881b1f1a3c9c435824e84cf03bc6918d2d045a354c40d88870086347c38789b4849f128c184864102ce01740218d1f082a104c0068011049e34d40a88d3101de10943eb92df1a65093e0b38fcb21ae346a100c313202107fe075818700e507e640d8faf10d61ee4207800700ed07d615d865483b70fa469041bb8c6a104a0c7c09105be3fc20a8c4ad0206054469985ef09e20184058802501be063c1998d26831f063c256810302a234cc2f784f106421c7a0c7c061095a040c058802501be054469980431a3e4b7c05c8d2d063a0c646918d2501ce18fc78785372632346a0a8c103095a02e469680431a3e018405880250856037c0a88d2701e2063c96c831d063234a46918d2503c2039c31f8f0f102e4004403882d043215c42ee8856831f349c0818d2d1a6e1c440c78f79098634841538328831f34b469b863b1a4e018408180b1004a037c0c79293057209ec6928d2105be2bca0c7cd2d1a6e349c69182650581054603084ad020602c401280df1a5a42241898d230c7e1954073832f154903d618d83b8817302e41e783c71a5603d42448cab0a6a34c421980431a3e34cc2f285ff17b503d695b80b9078e0f3c07a8103003a3ec40218147034903d62468f72817312dc0218d1f00c202c491085350a8e34cc68d80b91a46193469b802502ee03d469881032566054207ac49901e905de05882f705fe05da0a8c02500c202c40818f7909864a4c844918f213629c207ac1df00b603bc2f2870f087a48ac26c40b981ea02e469884b70086347c058802501ce054417b82fb02ef4c346934151a44218d42a38d1b03be03cc69480ef1e72328c69281bb1a3903d60218d1f0a8e346c0ef92210c6a03040738351099103ce1ab88251979039e14a829b1a423c2469340b98086347c25b85471a36077c910863500c202c408180b91a6e4b64694802506ae037c0a883190fd23494067cf8d137d02e60218d1f1a36077c780931a8163076c0588d23019e34c407780b901ce327c0218d1f01e634d4100820303fa346c6948d1d021e0c1c1ab808f01ea3f0c262818e81eb03cc69a82011a36039c64f80431a3e03d46968173264103ce0738c9f0172033c69880c901e6059c7d8804b086634aa079c0cf1a62039c64f80431a3e178c24b80ef0162348c02e81db01e6346c0ff81f91a523474183808f208903ce0678d31092e039c64f80431a3e03bc07a8d2d0162348c0bb81fb1a520c1c1ab80f30c6a100469780931b6505de0588d2301ce327c0bb82fb1a4e3c24690822d1a3a033c69880431a3e178c24b80f51a5a076c1a8911d05221fa43f58f8d115609bc31a84011a5e16342db41779a3a023c08780cf1a62125c07780b11a46076c1a88fc281cf02e406784411a6102e60678d310172125c69a80f51a5a4c840588d23019e34c405c84971a6a080c69482011a360d5c0fb8d1f03fa043c07785e502e6063a05cc0cf1a6203bc0738d1f017234a40ff8d1b02e2080c69a85e303f6043c0588fe11a4502e60678d3101de05dc05c80e71a3e03d469680b11a4601740ed83070faa201c0798d1b040234d42f182190a76271c69940f38162348c0678d3101de0c1c80440b9819e34c407780b11a46023c05c8d1d03f207ec68d90091a51039e0678d3101de02c469181db01ce07cc0fa8c9f1a3643dc69440ef81de03cc51441778c6a05dc64f80431a3e03d469680cf1a6202c469180db0192106c200801d078e0f4469784891f62024c729816702b2346c6578d2903f6080c68e85a91a6a16345ec41778c6a03d469680b11a46) (q (ReplayFast.packedGroup 6 0x347404781bd092207d4691805d0fb221d40da802705b20b3e6978d370922023c0de805d0fb221d47f28fe30fae23443488c83059e163469a84b7095a34b4698864107821b6420784cd08990b3e24880290032114422783bf08da0ff469541b58922009c25c84bb096a34b469a8d2f0b1a0f044ac411583ea348c02e811f1a3a023c0de810d004e079c0da824d0fa23edc08a8491097212ec25a87d91a5a34d469788750b1a27241e083870f4a114208ac7d11f6e06d4126811f1a3a079c0fa8d23011e048c09081bd0042009c08a86350c9234b41aa83591a4a0b6416786910d4634d469784a10b1a4b821acc1e7037a04340148231070e3ce478781bf0936204c2c48d2f1fce11ac34882d486ab02c414d82a11a4e4c3464f42cf85b21a844d341158042007c05880df0fa23edc0da824d023e34740f381f51a46048c090810d0052009c4d88a9d022a34bc51482d91e3e34942c48e1e822b00a40da8a9d049a047c68e808f037a079c0fa8d2300ba04840918021003e02c406f89b10fae41043e888531f6e04340138c71138e0b643858d250f121e5c1188387073e0b3c3a38115037e0d641aa86010d6e42ca4e3c05d0d2215243a386a1138d2a760da824d023e347404781bd03ce07d4691805d005204840918021003e02c406f89b10fb221d43e88fb7021a009c69a8a9d1a5e16344e483871a4a0b6435086910e8e11441e0854b1a592a7668e8a2914e3168c2354a2980ba1a4435189c7a3ea34924d8c9b11a6a128424e8d2d1a5e20964128cea9363151c69684951a6226c424d8d2e9363271c27289b1134f15243a347d1836a093408f8d1d03ce07d4691805d011e048c09081bd00521f544d38d350fa21254417c5471a591f460148121024606d408f8d1d03ce023c0de81f51a46017412687d50042007c058849101be269c69a882f102e009c69890a70206349c64f8299065a1c343e88d2d093634bc4e386351e1e4c0c69249c78e0a1c2434f87970e8d269e2508d2d0fa319240d8424d803e008405880e101de037c2578d30836b047c68e81f51a46007c01080b11a6e06d407080ef01be34c425584ad095234b469a8d2f0b1a09323d2c69105b23492126ce9b134e23ba0dacd37023e34740f381f51a46017404781bd049a208c3eb87d51fca3e344538fe3036a34b432084150026423a0dac11f1a3a079c01485470a7634d4699878d1cf606d4698425d9e12327a126c7670c6a34dc08f8d1d03ce0e440fa8d2300ba023c0918121037a04340148019004e1d1c30a860d05b2349411883870fa20b3c16a86951a5e208c3ea8f391f6e0a340df825d0b12348478f824d1a6a1e943c68bd09047048408f84a5094634d47a18d2c8fa3023c0de810d10463f9c7db87d1037e128c24f85891a5a3cf469748ad8fae21547ef486389460a341298c9f085218ec3d741f582c2048c0908027051607d469682d18c8e193c3a341f582460484013828b118234dc31a8283023e34740de840305a207d464f8863115a07a469a84b3095a34bc69889c72315218e251802701de34c425484ad1a5e34d41e0858d085e103c97388631a4a21c44acd31f08a122b646081f5193e34dc251828d0c6a023c82f41f59a6e128c02f8403051a023c02181f51a3e349c0ee80f10fae0c0e418862e85a3048c09080270516230469b8283003e008405880df05a2327c12981031a610b46010801f0162037c07081230242009c14588c11a6e128c141828d0c6a047c68e808f037a417c010801f0162037c0f481dd1a6a347c7248e6d231506f601382f7115a256469b81bd05160b4468d812102462302168c02105ee007c05882d112b234dc01388ad037a0a2c37a80df0dc20a0c1818d2d017a04345148a19193e05d40a64a1980860aec081807f1a3e349c69881710e2e109c50c4a2980420bdc00f80b105a2256469b8027115a06f414586f501be18d41818d2d018202d43f58f2710d61efc50984270825284e6988e490212040c68f8d27193e05bc21780aa837b256469b88ad068a06f4322920c837b0d244ac8d37060634b445680bd016a0bdc0868027050a0a345098d2705fa34a41b18d1b1452327c15c81bd1a4128a60ba814b1e4e1efc50ac42f00f1284e0588ea90576348464f856f0c4a34c24acc3031a5a0b4445680c1016a0bdc01386c506160bfc6948d2712b234bc1e089c706c6346c17482850576327c0ba863b2141271e696828b0506235c31a828d03ea34847e08c9e92b30bfc69383051a4a0c2c69486c5060634b416888ad05ee008401380b112b20a2c14188d7051a07d46908c9f1ba6378431287ad249a34c419a83e909dd0c0e16888ad060634bc4f189c71a6d278e0138e350d3e39e24e3c02105ee007c05883031a5e12c406f88ad004e0bfc69389c7066a0a0a4e3c3031a5e256616883051a4a1a9473c430385a222b405e80b505ee0434013844712b20d241a283031a520d8c68d89c71a6e0c1417f8d251a4e399c69082e9050a1a141468c9f02ea00d4828814a938f346c2868ccf02510c0e1a282d106160c0c69b8d250d4248324e1c01f0042040c8544959888e0b4445682f7004e0a2c71a82e885a322b41688d37060a13167a58d2486d313140a942d1915a0bdc086802705a212bc25c84bb096a34c46968d351a5e25641458349084e0da468d928d098b) (ReplayFast.packedGroup 6 0x7b40a98f2702ea2a4c31a80f11a3606f40508d2305a219340928d371a3a1294651428784a2349c54980290a1a3cb40788d330aa2393c1ac8f270f7e110c055425180e634c4014841b003e008405882870212080484886d480e700a420d863501e2346c0de80ef081634d429a8d330b52327c24983591c9e10fc69387e91e4e09447c687bf1a4601cc00282728b53010c05c81731a3d124e2058d350a6a34cc07883591e4e393c21f87bf0811102e0778029083618d428680f11a3606f408681ed092e3fec0478e291a3a348c09282d088132a4c05542518042009c0588287061e422447287bb04a234c21cdc39b00e90e7e14c82e707370014135435981e2346c08685351c9e053a171c2a108163f12143c0f11a3604340148287061e0c441868d231a52349420d8635137a0b3e7cc89be850f03c468d81bd021a007c01080b101be239498680e1020a34c464f8d1f02de077c0a58fc31e4e00043df840884a3124c69b8d2f0c9a278c467418181e20b8a091c2d10835047e1458349138904563fa88550f8903c60de810d0052047c09081231a3a023c0788115030234dc189831f06320c746938d291a4a348c549838700ba094469685471a6a209469789c9093a3e9a128c0f1030234dc1898d27063a348c14b831f1a520c646928e4d01e2060469b831d1a46017408f8d1d063e34a418c8d25070e08c41898d271526045406e808f037a0434014881320023f9c7d58fe505aa06fc24d869104a1060607881811a4e0c44186830f1a523494691828710260b3c31a834d137d0b3e143881301e20604693830f1a460c44694830d1a4a0b3c696834d11d50b3e07880dd1d210a1e08f8d1d01e2060469383111a520c346928387061e348c118811501ba06f408680291fce3eac16a81bf0d221a54128c58908d634ba0c0c1230242009c0c08d2304a234b416782d102c20a1a167c2511a5a060469180f101ba00a413d841a84a3043408f8d1d01e20604691831b1a520c546928387022a2a4c04781bd04a2327c02c84a30faa3edc0df858910a60abc190839b090a1e243c68d3107723bdc69a425181e20604691831b008646520c0c0f1019600640c0828d05321b6a0c0ca93022a03c406e811f1a3a023c0de8029030234d42528251193e0a3c696891115263ce469283171cd634a2147ca930c820a3c690909704ca34c2128c11500ba047c68e808f037a3f947f187d71f1a094469686411aa6004c20a4251822a047c68e808f037a03c406e81f50a76093e2218d3283eb3f1c836863503cf00dc42841818302128c417418180ba2a4c08a80f1023e347404781bd0fae3e340c08d29022a047c68e808f0a8e34b43208e6a83030c5c69282311aa620ba08ac0f101ba032c08f8d1d037a007c01080b303d207740f38d351a3e34a464980431cee0c6c69b8c9f1a4e348c14c85471a5a42f43e340f1823e34741288d2d01e207a493340f18042007c05880f101be0b3c68f8e49030234dc2aa8d270932093c07081151a5207d4691811f1a3a023c1ac925a859f060469b8823023e34740ee8359030234dc1278021003e02c407880df01c207d4691805d011e06f401387d711a20b3c79c85ba86b3094469680f100522442167c11f1a3a077407882511a5a00a43c4891103ea348c08f8d1d011e06f4010801f016203c406f80e1049e04541678d2884a3094469781811a6e093c010801f016203c406f80e1022a34a40fa8d2300ba047c68e808f024606f40148641094616a468f81dd0fae0d647e288d114e20d2434886df0f120eba128c1811a6e093c010801f016203c406f80e103ea348c02e811f1a3a023c0de8027093e0e7c3c482511a5a19042d48d1f03ba1f5c79c88d10b77349498f86de8b5303840218e49077f4be43e38c9e84a30e7c3c481811a6e127c010801f016203c406f80e103ea348c02e811f1a3a023c09081bd1e8634d40f48250873f02c408a839f1a51060605881151a5206041cfc161075d0d660478fc5258e0d2477842cf9f8a0d241d741818042007c05880f101be038408a8d2903ea348c02e811f1a3a023c0918121037a00a43c487990f361d1c69a81e9030234bc24e82518b1a1f5445385ba849f008407881f506aa348a0c0c69f14e103c60fa8d23036a07d469180f10302349408f8d1d0246093c69684b7096212e469a85a91a5e34dc0f4858d0d2a0b3c5b6424f849e34c40fa8d2301e20604692849100ba047c68e808f037a094469b84bb096a34d469781e9084e4b547f242518462124408f8d1d037a00646a9864110363ce443581e9073e34d41e084b31a5d093e07881811a4a124406681151a5207d4691811f1a3a06f401084ab0a2e12b46968d371a6a19040f48f3881e3045469481f51a46047c09180ef049a34c425684a90b5206d40788c9f01da03ac693820b876a347a078cd1d01de34c42548d2f095a34d42c684ab1a6e19540218d1f01e2349c69180ef1a6212ac696864114be2afc10582bd1446093c69041b58536349c14e8f25193d060624881f51a46047c68e81bd030207a40ee8d351a3e12ec25b84ad008634dc6968d31193e190497c8250830312440fa8d2300ba047c68e808f037a1f5c3ec88d110ea06d469b8359096212a46968d31077e1a440c043bf804e0b621cfc491019a103c46e8425193e42dc7d84359823e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c94687eb10d6063c7fd8091012600346928d2f082a18d47a5828b0d4a0d943a3418f80e634b4126818e830306fc69180731a5a007c01080b11a52060412780e101de2a4c6988d2704020c3c0c7cd370c76063a127cd2900e634b408680f11a36060494687eb10d63f240df8d2303da045468e812500b606f40138ffb260200346928415062a18d4684828a837f09440df8d2700e634b41278d370c8209740788d1b03da06f4086818f1c523fea12ec0f11a36043418683111a4a34a41ab82cf2519093e0df8d2701e2346c0f681bd021a0c4c12681131ff6093c1ab92ff1a3d044e01380910126044c692424f837e349c189824d01e2346c0f681bd021a09ca0dfc0f11a3607b40de810d152606fc64f80431a3e093c69b825d04e705c4432425d804e02440498d251a5e1a8c395424f952603c468d81ed00e634b40de8641053605320dfca9301e2346c0de81ed1b1d05363c592c50829045608a824f1a6e053469180f11a3607940de802101620c4c12681bf261a363c64f41bf849e34dc0788d1b03ca023c0398d2d00b606f424884b5095e1f646978d3110d60f04213840c822b03c468d814d1a460d446938115029a348c0398d2d01e2346c00f8021016206fc694825d0922125468780df1c92327c4708d1e84bb349c54980f10b76346a0dfc1151526053469180f11a3623b40398d2d01e2346c00f80210162124424a80df1a62040c7248c9f1f26347a08aca93049e34dc0a68d2301e206b49268d1b03ca01cc696810d005202c406e831f063234a46928357070e045414381bf0942126c24a85891a6a34bc698846b0df6403c2869006849f053469180f11a36079404780731a5a06f432084a304e60d9c6938a93051e097464f8357049e34a21b3c27300e634b40a68d230c8203c468d830d18963492139c0731a5a0534691864101e2346c1398351031d09ce0788d1b029a348c1a8825d80e634b425180f11a3607940de808f00b61f6443587d71f1a05346918641021a3f0c7e282730536004c1168d27081e3484037825c831f01cc69680f11a36043400f80210162038407780df1a6212b42548d3506ce34ba0a6c0731a5a03c468d810d003e008401380b1029a063c07080ef152634c4693830f21120804853828b095234dc69a83491a5e18ec1b3418f829a063c0788d1b0d420c5418d8d251a520d3c14346a1811e03c468d81e5037a05340c7810d004e0a2c1a48ffa8c031e6c1b7418f80e634b40788d1b003e008401380b10922128c25084951a6e34d4698831d24d6429c14580df0206035464f414d835a03c4013818f0636053414183450a1a04a20a6c1ad01e201cc0a686a11a6206b40c7831b0c0203c468d81e500e634b4086801f004202c4257926b01be347c50981030f72327c7de90688d430a343508d27035a063c18d860101e2346c0f2808f00e634b402d81bd092a42743eb46a1835a063c18d860101e2346c0f2808f00e634b40de80270d4234c436d8f4d11ae218c15d8d211a6e15bc64f46db811e03c468d81e5037a06b40c7831b0c02016c0398d2d0d4234c424a87d51e4e4b9410546a1835a01cc078801f004202c408482010299180603980f1049a05322ddc1e5037a023c0868ffa850f03c468d808f03ca06f402d88ac831f34a40d680731a5a03c468d801f004202c40a6831d049a063c248849501be34c47248a130212040c68f87b91a4e327c7de884f02de0d24407418f81e201cc0d6814d063a093468d81e5011e016c0de810d0faa3c9c0c08152829b493439f86510e8204a2039c073029a0604694414d81e2346c02d814d050e16ec69184c91a3a07940de808f0c9a34dc0c7827b0c9e18d40398349003e00840588e050c0119262558d308c030ebc3c4879d0dba12dc42c80df01c21f62264c125024e0b42128c0f106a2346a0c7c07301e2346c0c78250849f0c4418b8d271a4a2a4c14c8f38831f063c64f814d050e01cc1a480f11a36016c013864d1e9a4b341418d371a4e349418d871115260acc69481eb1d3e20c42b8418f80e603c468d885f01e2346c0218d1f03be053414380730692016c0de80b1049e0a3426489c31a6203bc2dd8d230c9a0ae415d8d3702e23484693870f0172063c2428d25011e4a6468e45bb81e2346c1a88072899318d4065831104f60c5c6938d231a4a2a4c773424f80e60d240788d1b0032009c04280cb050609420a6c07301e2346c127885f029a327c2488287003e008405884c901be384418f86d48993040c05c8d31092e34d2127c14d193e010c68f80f102e2346a0a6c0f11a36093c0ba814c849f124403983490042009c058824f01960acc1508d272112348a127c28d05060a84691414d899202dc05f82870c6a03c468d81bd021a01e40a68f271bf2348c3268d37109a093a264c10d017e03c44e68d1a892734a47088d24881703c468d801f004202c4205428780520a1c20d440b99f20424694908906ae348a1acc70d0e263c6c69b428780e60d240788d1b004e0374145825186a2348a039c073096e34d40788d1b092207b42558d3101de04340de84b11a5e024c7e18167019a00647d88a2c80e703c468d81bd00520064058841b0c6a01cc6988251193e010c4e181031a3e02147d881df051a09ec0b384c91a4509461288d270052143420d80f11a36043414385351a6a) (ReplayFast.packedGroup 6 0x206c43580f31a5a10bc74b40f3993e2a4c693830f1a460a841898d370c7a0c346928f0f102e229c41e83111a5203ac68f80f3028e059c0ca83d31a65051e00f80b102ca151c1a48d350f1a23bc798858901e103ce68d8a931a4e0c3c69182a1062634dc31e83111a5202cc0ba80f2822b327c0878d23004a2a4c69380ef1a62038414680b100c6080469b863d198a206c435832f022702c407080ef1a6200945498d27040234dc47280df1a5a12a406a83c11a5d043e0128a931a4e03bc69880b501c202c4032830f0576422410090a711ca327c2548d371a6a34b4697878d0c760f0406a886911a24b0c34886951a4a08f416c4081861e0a0c1b18d1b02ea020469682850c6a02c41de810f1a6e1eec16980eb0415043e31a80650162043c01280731a61043e07784950d9d0206187828306c6346c1ae82850ed20d2431a8065003e02c48f2820905a234dc34287bb004a381464f88e5005a05d415a8d31005e03bc220842b192e1f043e18d1d1186221c040868909aa34cc30f846d021e34ac65584b10b3e118a087c52107f1043646c8d1c81e33ddc68e40d5885e37a2067c0b100ca1f04418802501be422418e8d271a6e2a4c159862e80e70424100405b993e02dc05f80c100e60094058805b0626429a039c0650a89016e68f8c9f1a4e008424880b101be016c691807301aa327c010816f101d01ce68f8c9f00b6348c01081470f3601cc72a80cf1fba34bc24d8d2d0c9a14d46a6828b1a66068c6bb875f1421033e058879b004205bc05b801f021e238c1d78f2706ba0d943df82af25f501ce0a38491016217bc8ee87cb1e3619343258d2d093634bc69c855280b702dc05f80c11b1d008618e831f1a463e4c694401f8162008400f802901e2346c0398d2d022a3474092812700b6124425184a10936125469b8d351a5e34c42ce846b08c61a7c3a387971dee3f7468f85ef23ba34cc18e8313063e05cc6918d271a5205447c98c9e80b7045468e80f11a3606f4086801f004202c40c08d35019e054c69b81130976037c02d8d311c9242ec0818d1f1a4e327c0b78fd280b7033c0c08d3502a634dc089818f01e2346c0de810d00b6347c0ef827280b706fc06781531a6e044c0c08d35031e053c69180731a5a03c468d805b037a007c01080431aaa4be464f8d272216076c434886b1f1a1f0c1cf814900f1076e0398d2d25f2054c69b81811a6a06fc0218c9f01e2346c0de805b019e063c089910b2522490469741bf82a634dc0a78d23030234d400f8021051a06fc68f80431aaa327c14c8d26837f033c0a98d370226060469a818f00e634b40788d1b037a043400c81df042a06fc4324153830234d4067818f022a34740398d2d01e2346c0de810d0032007c01080b102a6349c85d8d3103b60a341178d1f03be085464f930d020212cc7d68d2f02ce024c432422f819e060469a81531a4e03c468d814f1a46063c0de80731a5a190480492fe83b7033c0c08d35003e045468e81531a4e42ec69880731a5a053c6918641031e03c468d81bd029a077c68f8043077d054e0398d2d029e348c32081811a6a033c0c780f11a3606f400f8021053605340ef8d1f00860dcc64f92dd1a61033e0a78d2300e634b40788d1b037a076c067822f1a6e19048048d2906220c5c6938d250536425c7878d31103621ac74d8de71a5e3bbc69540cf81ba053c69181811a6a01cc69680f11a36043405980ef152634c4693840b06260c340a98d371a4a1fa432080ce845f053c69180f11a3606f4086831f063234a469281eb06ae428a0edc14f1a46060469a81151a3a03c468d81bd021a1674697809303b608bc69b831f1a5207ac83f422f83b6045468e81811a6a16746978589029e348c0398d2d01e2346c0de864120123a746948695062e34920edc0dd030234d40788d1b021a02cc0778a931a62349c2058313061a054c69b8d250fc621c40ed41bf82ce021c64f414f829e0c546928091037a0c3c6938a9301e2346c18d8d2903d604340df82731a3d076e08a8d1d00e634b42c4859d11e234ba0dfc043193e053c1878d27152603c468d831b1a5207ac18a8d250122032c0c08d35037a0434432816721ba393a0a7c1811a6a045468e8127024a03c468d81bd021a009c0c7814f1a6e2304089828b06923fec0f58ccf1a51053e0df81811a6a063c0398d2d01e2346c0868027045e327c10a84291a3e076c31a841310ce21ac79387c304a20a0c1a48175029d09460398d2d085203c468d828d049f05d403c41db845e327c0398d2d003e00840138285051a462c75481db1cd908be0398d2d01e2009c12982830d0a08ba0dfc1811a6a063c0788d1b003e00840588d3106e612b468f80df03be040c64f816f030234d408a8d1d00e634b40788d1b037a043443287d30126108c6978d2b0b3a3bba0c7c01f004202c407080ef01be12b46984181822a3474093812500e634b40788d1b004e06fc69181810636063c1a4828b050623041468d37049e2a4c69388d70576348464f803502ea1df2127c1151a3a16ac0c0818f0692009c0df8d2306360a2c09381251182093469280911a6e18d414180f11a3607b40398d2d00b606f4086801f10ca1f64431886b1a6223a469781711f9a347a126c98f0f59063e0df8d2303020c6c0788d1b03da01cc69681151a3a049c09281bd021a)) (q (ReplayFast.packedGroup 6 0x2c431f863b1a4634dc18e9010822334b40888d1b017634c4081828d004a01840588213032e024404989611a4a34bc25480df25260c6432a42138942054469a41978086347c0cb8d2905fa017c0818a93261220a4126862f0e1a460c69b419780be040c54980250086347c03080b121b6145c69b863b0e220bfc251824d105620a4438885b116a1b740f181dd0f1234d468e8ef5095a3f742c48e111a5e23c469241118642010c1dc80431a3e077c05d8d3102062a4c190828d00c202c486d81111a460b04455863f06a209946f68fc4822302c4030810321b60a3401280431a3e0c6c85280df1a6a12bc47f8d3681770a340218d1f0176348c0cb8d1b03be05c410981111a59084e38b8a930086347c1098219101220c42b888f5042a3492109c0431a3e178c05c8d34822302ec69180431a3e065c68d817103be0ae4549828d004a018484b81111a6e34a410985e31a6a324c5508a188427109c24a821910164bf20cbc0431a3e02ec6918717051a007c0588253032e059423283631a520bf447a837f106634b444384950425065e12980431a3e02ec69182b91a421c5c549828d02ce065c6998773052a34b44da888310760e1214acd33087a12f40218d1f017234d42fe849703c60a544ca899304d3121469b40bb8e2e0a340218d1f05f602ec68d825302e634b41268833110e14ec699843d11f2499a126ca93065905ce17d8495084e18fc97e88831fc640047c740bb85f62a4c14680431a3e077c05d8d2d092a109c44a40bb8792010c68f81df05f6017438b8a93051a02ec0b98d3320b6125c3bd41738176010c68f81df05f6017438b8a93087a3d542d48d348177010c68f81df05f6017454980bb049a34cc21e817324564bf2126c0931a5e12c41e7808f1a3a024469280bb0086347c0ef82fb15260094030801f0a6a100479685310c6a49cc71490091a420d24694826904990f260218d1f03be178c2f28d351a660f2405d85351f4234b21e4c0431a3e178c69a81df05f6017438b8a93051a05c405c832d1a5a3a3c41443bf952608621cdc0431a3e078c69a92df073305441c3c1891a650e0e25a831326190dfe68f80ef097a14ec2a38d331a6a17f40c48497122a244c82242538086347c2f185e504a50d9e24a841d21950d4e0218d1f092a12ec69a84270bc64bf20dfcd2d1a460bec02f80ef0922425c69b84b5097634bc69a80930782109c1a9801f0162078c0f68d1f1a36010c64f929110d221ac7c687c300f20e6c0b381be86b3078c68f428f864234dc25a8d2f097634d421383c10126017c0778491046a08f46908d2505f20a3c1a9cfe51fc61032147c2cf1a7507266938717152612e42588d371a5e072411a823d1a4234941538e3e839312c46978093096e34d425c8d371526007c1458285051a0b3c1478c9f0086347c47f81c91a350a3e220828e859f07b40f783c8851f016404982ff09222fc48368e53005e0f1c06b4287823e34d424b80ef1d52348401a8287097234dc22082ad0e1e01d43dc87c31f7a221c26c85df1a6614ec29885391a363dbc0f6828b06924c7208fc4b7023e0a1e0128272823f14d4699843f096e019402c80b11a4e151c6a68d1b1c9e10243dc8ffd1f7a0a1c08f8d1d012e07fc06f428781de0c6c18a831d1a52349469b81eb01220f42139c0b1045e4222075c18508ca03ac1a48059003e02c41398d27260e0a1c69882b51fea125424b88031a650a1e08480b10922009484442738642377a12ecd2721a606142328207152601a400f836306ca0d7412e8d1b034209cc97d890b04fa245a139c34901621ee47de872d02950976157818508ca081c1a48a9300d2007c1b1836506ba346c0d08fd5106220fc1c1825d12124bec12fc7b91f7a3e44086425d952619942b8422f820a347c0c28ea91a4200d40828d1f021234c403480e1003e08bc8388811051a15bc69280711a6e4c9c3e184410e1e346c44388f901d234d2117c1091a62041468f83491d52348407082ad088201e43df8807107a08bc68d839906a6094e69982518a6e34d2117c0e1021234c42208ea91a420ab403c81051a3e0d241bf4215847a3d146944201a04234920ffcd27056607fc3df883d00d2032c0c58cdd06920e620ffc0e103e234847548d27031602aa0fcc465043107c601a80e103fe01d468f82a5020a349a0edc29905f62a4c00f80b11ffa400403c839f02ce393c0dfc34902c906f66958037087e0a641ac8bc92659065668d81eb2105063e21684391039060677f8d2a82bb183c3184153a0b2327a087d0491a5102de03180691526349c0778d31016e02d407080b1004a03cc10088e5022634dc69688690c7610bc7c688c3021e34cc15a87730efa1a2c0178005006a187c1368d211a4608d415b825e821f03ac68f8195021d053e4548d1b004a2a4c69380ef1a6202c403480f311ca34b421780b7016602d40a78d35214e12b40328d2306aa18fc9899311081d053e4548d1b004a2a4c69380ef1a6202c403480f311ca34b421780b7029e044c209806503e1053e217886710d63c9c3e18fcb00064ba2087c0251526349c0778d31016201a407988e51a5a03ac68f80b701c20ed469482b5029e348c032810f0402429c69b8d350f4605720a7c2b5085e18fc0fc8cc481e7327c5498d2706260c3c1868d371a46349431e82a11e1e) (q (ReplayFast.packedGroup 6 0x12bc06f831f077103de02e8d2d016634dc05280250086347c03080b100e60c4c1c18d3101be34bc0778495084e12ec1e08d35081e078c2f188671fc6201c441821909a6059c729804b1f5902d60598d37014a010c68f831d257e3abc5f38d7f08ca349400d8d21010a024402e8d2d00be038408081031a4e34c417c82df054e12548eb405d816634dc052805d016a044469080f71a4629bc5f340f7816634dc1388d2700ba040c698871701ed044605a80b31a6e09c4693805d020634c438b80cb1afe348c07bc2fb053603dc4428831049903de05a80b31a6e09c4693805d020634c438b8a93097203dc20d40b5816634dc1388d2700ba040c698871715260094030801f0c6a193469182fb053602d441688332002221c136822b045a3484024802d01ef0f1c1e78d2b1a5e10cc4cc40b5816634dc1388d270c9a348c14d82fb00ba040c6988717049901760598d3704e2349c25c80a5004a010c68f80610162037c17b831d06320c7c6918d251a520a6c118805d0c6a09b4800882d206a03da02ec0431a3e02cc69b831f1a52078418c8d25012209c4693831d1a460a6c02e82f71526029405a8d310e2e23d44168829200222d47d9849706ae4a3a059c0a5016618d431e863b1a4634b40888d211afe032c05d4111816618ec696863d1a4618d40528111019629bc1424111814a02cc31a863b1a5a18f405d8d2281cf0b7c19540bb810a378c4d940b582061a32059c0b51a6202cc69680a501733de46958421014a3de408184c31a42426c1558aa3231e2a9205ac0b31a5a425c69381010e1e0294784895d1a420aac19440b3814a02cc06684ab096234c469780b51a4e02e4784895d1a561224729918f213610cc5ee40b9816602d469380b9014a039c6f18d228173010c68f84b71a6a12ac69885e3014a02e42fd8ac2817312c469784ab1a6203340528f0912ba426c2448e53231e2ac205ac0b3096234bc04980431a3e12dc69a81e3095634c42f1870f01de124406686c5014a0c8417f8721016a24d426b895d1ca502d606680a5054e03da059c0b3151a02cc01280b1020242240738d228167009405880b31a4602d46938101211102d605280b31a463c140218d1f016a34d405c8d2903c2044469884990175044605281030112059c0a840bb8e220c8436280a51a621c8449b8935090902e638883210d8a029401280431a3e0c6c85282831a621c8423287f1093202e205ac711064200940bb86c5014a010c68f8061016212940f180b51a520c6c06f828302061fc46988721017324dc24240b5894a1e3447a86dd10b620a2059c02502ee010c68f80b31a6a078c05c8d290176349c5498711016a23d205dc0b31a6a02e4694878d0086347c0f184a5004a05dc03080b1020242446928f0f1e72205c40d80ef114e216469886dd0e1a41e427840b9894a00940218d1f01624a9c6938311261902ce01281770086347c05880b3017e07840ee8d291a3a381488840b3804a05dc0598d2715261c4412680b580ba0094030801f105a20a4800860904da35f4697822b1a420f3c024802c8167009403080b1020242449868d25062234a41a68f0f102621c408080a5003e02c48648d1d1eee16242ce8d2f093e4b8c47940a5804a010c68f806101620a340528d27057a040415d8d211a4602e405a80b301de34c40398d370c7a35f440b8853017612ac4728311066213c4694834d073a1e3469a81510bde0e1a05dc0a51a4e02c401280bb065e4c3205dcd2d051a029469382bd1a420aec69180b1004a018405c80ef1a6201cc69b863d1afa206c43584a91d3634ba05cc0a51a4e0af469082bb1a4608b4080828d004a010c68f8061016202e49868491017602f44558309060e0c046988d371a5234941388383097641bc6968d2f1a6a109c1e085e3081e219c43488a71f1a09bc1a485b90b6e1e242c687ad1a3902ee01280b1014a349c05c930d09220aec691828d0086347c03080bb1a6e01cc13884bb1a6234b469a84270c7e078c96340bb804a02c40528d2701724c3424882bb1a46017415e8d21051a010c68f863d1afa400405d8fe503c634d425692df096e34c41338d328177348c31e86c50126258469784b10ca902e60528d270576348c14680431a3e0bdc1898311061a34dc6948d250c7a078479c8499094a213469883991a690296146802500c202c454980bb1a62040c05284ab01be0bdc0888d37032e0ae47da8d2302ce017431e839b017218bc69a882d1062129480086d70fad065e0888d37004a018405d8d31020602c405284ab01be0c8414680431a42065c07a8d22832f1c4417b8a930086347c31e822d04da3cd480082df105a349447a83171a5104460128061017634c408180b1014a12ac06f831f1a520c7469183191a4a0a3400f8fd12609029605d8d3102062a4c14680250086347c030801f016234b40cb80a51a6e12bc06f831d06320c7c6918d251a52024411881e11b22126c2508d2f1a6a3a947e88d1c814b044469680bb1a620a340218d1f0e220bfc1098329216a059c0a88d3503c6093405283be842702ec69882b904ca348a088c0bb1a6234b40cb8a93051a17740888167216a34ac21083bd042634dc31788611bd1084e2ee819702062a4c0128061016212bc06f82f7063a0c646918d251e1e400441688570659065e081802500c2) (ReplayFast.packedGroup 6 0x1740358d2305f6010c64f8299152602c496e81bf0852125469b80751a4a026418c80df00c6346c04d8907019d026e0f580e71a5101d60358d230086327c02e829905f6125454984290f5218d496e8d37080606fc11880751a520c7c06a80e71a3613bc04b809b1a3a34bc0f483c11a6a1e6c29b922303b61a44410887305aa06dc22840e7863e02c40f28d1d012e3eec06f40d580d6348c04884950086327c214805d05f60a6454980cf80b2442a03ac06b1a4608c424a8043193e10a402e806b1a460bec14c807504d6206c7d787b905ce001c09b407580d60d34691406b80ba035418e8d3700d634c403a90971a5901d606a831d1a6e01740358d310e260c5469282f715260c840218c9f0e420acc2208aa900ea09ec6908401019d02e608f8d3480eb00d415282df14c601d2035c0d5062a349418e8d3700ba2a4c0218c9f05661c440738d2100d602e43488695105a34bc7fe8c5b05da34aa073c05d01aa0c7469b87110086327c15983151a4a019400f8235019e03cc94e8d2b0876039c5548ccd08022a9431d8d2c81e7010c64f82b3063a34dc549827b080234b4317842f1062461a073c043193e2a4c62d8d2b05da1f0441892ee819f08d402e8043193e0acc06a83151a4a0c7469b80dd01a2019400f8d2f0d2a033c1768d2b00ae00b41e383cd1a5a1abc217863b154e09ec60840b7816e333462d40d580ba010c64f80d51a5a0abc07340d581aa34c403280b10956009406f40e78086327c21780e681df0bfc2fa832d0e1a1b1c274846d0899039e06a8d3100ca01745498043193e02c401280df095e34dc181918681ab019402e8a930642010c64f80590162009415987170882037c24880d5039234b484b8d37051e12ec25a828b1a6a34bc1a482cf0126039c68d8363139634a2073c3692522000c43587c30169035606a84191a59035631a8043193e017484b8d37096a1bd4697907310d220c468884c481730be4073405d80ba349a05bc48309d902d62148896814b07a40784077a64a347a02fc43f0bbe0f1444b405d8086327c058802500ba18d402f80771a4601941398ea91a420294696863b1a6e01cc05c40a5861e010c64f82870c9101de02e8025016218f431f8d371a5a0c4c584405d80ba010c64f80671a5a10bc4cb805d00ce0194031906322ae017403380650086327c696842f1a46018c4bc8d1a80bb010c64f82b500ba34dc0128043193e02c405a80771a46195418480a52122037c69280f3062202447878d29102e40047d788a70f7202dc03c8167028e346c72781eb06ae213417140b78086327c2218d330a6a21347438d3480ef02d402e8d37004a010c64f801f0162422424884191a5a1cfc21780b71a6212a425686251a5e34d41e080d510d61f0c07788d71a4200d407b8077029e043e0b3816481df010c64f83c101aa219c4298093085e0d2416787af029e0d8c08740b78086327c2178025003e03bc07b8d2111ae08d43b48c991a560d9c01b886b0f86225a05ac0250086327c05880b51a4609cc1878ea91a4202dc07b8d2d11ca0a1c69840b78086327c058814f016e059c717818b06c61dac6998d290a660454088cf6f050903de0218c9f006a130469784a901730fa469840b580ba34dc0128043193e02c418480a52122037c69280f31e1e3ebc3dc80b51a5a128c05940b58086327c9958043193e079c03a40a5861200940218c9f0162037424880a5016634b44728d310e1e16cc1188d251cce08b469040b3885e1ea2052c043193e007c058814f022602dc43481671f1a38e40b2405d804a010c64f80b100e60c4c69880df01de124425c84b5097634b46978d3520e6024c4348fe31f1a017402f84c1006a34847548d231d0e3c3c3ee8d2880bf010c64f82a1055a348c7548d2080bb02c401280731a62010c64f84b51a5e12e4696907310d61f0c4348f8d1fc6024c25d8d3509221104077805d1a46192c02f82b500e9017e0218c9f003e000c01b80351a56348446b823519320d241b0895680bb010c64f801f01620a84743840700f234a41a493250415010e05a86350086017407b8d2680bb02d431a805d1a5a029402f80b91a61017e02180b50c6a017469680b31a6e009403080b1092a109c38b8151063a037c25a83531a5e220c1e0907c8087040469382b1016a040469381031a6201746968427092a18d40218d1b04a6017a021c1011a4e040c698805d1a5a109c24a80b50c6a010c02fd2fd234a220a021c0b5016634dc0888d230c8a040c69881011a4e038431a805d1a5a02940218d1f0bba178c69a805f05f20bf46928d29259a39540b9c35d1311017e0ef8427092a017c0b98fa9116a003420741738e2e3fe2088c05d1a5a040c6988427092a040469380e1019a032c05a8635004a010c68f835505f605dc0b940b580ba34b401280431a3e02d4691863f0222032c06680e10202040c1aa8d271a6205cc17d8495084e05de1298e93258d044602e8d2d016a348c31f80b31a6e00940218d1f00c202c408881511a4e01cc18983831a62037c6978495084e12ec1e08d35081e3c1c47c41519a4601740598d37004a0184058829b02a2037c25781bf1a61054614d805d1a5a18fc0598d370086347c18c831f1a4a34a47878f3311e9044602e8d2d016a348c31f80b31a6e00940218061016203dc69387171a62)))) (q (q (ReplayFast.packedGroup 6 0x3469a40078086327c693800b1a460a6400280e1003e02c4003816502ce2852003c043193e349c0058d23053200140708349000e34d429b8d33085a02cc03c400785f6010c64f8299000a128401081e31a3e392497c80b5073e001c09b881a8043001407080ce8017349c00280e1018a010c64f8059003e02c400581650ed60d8c1b08d2905fa0abc0108d2d00761ee497d9085030a34d468f84a1059e392497c910b000202d201dc0211a5a010c64f8d270162007c0058165055e0d8c69482fd000a038402c8fa9085e00ec0ff8d330a6e34d425082cf20d500ee058801f02ca1dac0218c9f0c6a09f4006825120c90086058801f001605941b0876b000a03342a182090245002e693800501c2032c06380c50086327c00f815b004234b429d85430a96151c6998f6f13a234d41458e35051a105c69b802d094a00bc388805f001500860ad81671a4e001407080cb0086327c01087b901ca348411a8283051a2852010cfa902b6349c0218c9f004234d4250803b05fe0be469b91171a4900ee02180050196003431a8cdc801b12847d4800501c2010c64f805908261054214800d1c920d6445a4021800a032c021801f0a8215240748f6f1c924be414584950375002e72481aa800b002c0318d2d000a12dc69a81ed0042346a002c0051a62018c69680670086327c02e806b1a460a6454980b1013234a47088d25013618d47878faf0f7200ec29d8d330316443201dc043193e01740358d230532001469880b100c634b403380991a523844692809b0c6a3c3c7d787b900ea34ac0058d1b03ca07b468e8d35012e14fc29a80df00760a4a04dc0991a52002c0028d3100c634b40218c9f00ba01ac69180211a3607b469a85351a663bf40de4021800a34c401080631a5a01ac691805d0086327c29d85471a6634d421f85df03b6220c97e40998016018c05b8d2c80170014698802100c634b4033805d00d6348c17d8043193e0a6454980b10136349404c8d2b006e10d403a906d0f72024c0058faf1a5e09ac2588e11069a34a204cc0631a5a0f1c04d8d250132001469880631a5a019c02e80b1014a106c70880df1a520c646fa40a58086327c02c805d152601ac69182fb00c634b42588d2f053212dc69a8e891052001469884b91b6e34da04dc0051a6200840318d2d00ba01ac69182fb0086327c14c8a9300b2024479c8fe50c6a3ff403a8d2b078e06c41344075806e10d444b40058042018c696806700ba01ac69182fb0086327c14c8a9300b202c42558005004a037c18c8d25012201d47f28f391ffa18d4176818080eb00140318d2d00ce12ac058802501be0c7c06a400580c634b425580670086327c02e806b1a460a6454980b1000a03547088d2501ce18d477f8d2b006e01d44398ffd200201c404d8fb280eb018c69684ab01ce18d420d83bb00ea34bc69b80b100ce001406a8e111a4a1a54010801f212611342c4846d222a03bc0528d3481df151c2f98eb881cf01d46978d3700c634b425580b100ce001406a8e111a4a1a540358d230462008402e82fb0086327c14c801f1e1e204c40d8fe710e2216416a86d90e1a13b4236844f0b1206dc078400580ea34bc04980631a5a12ac010806700ba01ac69182fb0086327c14c8a930162039c79c80050925039e02e806b1a460bec54980751a5e024c0218c9f00b200843ec88751a6e182441480631a5a12ac14c81f50c6a3bfc20d818f1a560eec69980370a763ee468d816f01de347a002c02100ba01ac69182fb0086327c14c8a9300b2007c0588f891f8a00141a483571f72043c68d40d59a5202de0f581ef251d01d60318d2d080218d403580631a5a017469b80751a52008469182fb0086327c14c8a932012346c29d85471a6634d40f78443131502ce021818b193d01d60318d2d095600840338043193e01740358d2305322a4c0588e111a4a100431a80b71e1e3b9c6958faf006e1ee417384391a6614ec29a8d1b03da34d2010c0631a5a02cc0108d37093e4cb2010c0b100c634b403380b3092201740358d2305f62a4c0218c9f053201d401081951a52384436a40b3816634d402e806b1a460bec5498043193e0a6403a8021032a34a40318d2d00ce4b5a059c05d00d6348c17d8a930086327c14c80750042065469480631a5a019c0588497094a12746988d371a5e0c7c7e7402180ea346c24880631a5a019c02e8043193e02c44268d37016634d424b849d1a6234bc7e7840100421bb48708d1e8167018c29a8d2c80eb018c69680670086327c02e806b1a460a6400f80b100ea05941a485430a76151c6998d35092e129424e8d311a6e34bc01283cf1f9e110c18c8d251f663ebc3dc82e705da00bc695902922e23bfa03ac0631a5a019c0218c9f00ba01ac6918299152602c40b3853b0a8e34cc69a8497094a12746988d371a5e00947e784430156145c18c87b91a521ce4692406380ea02fc031409b8692007c0588167029242aa03ac043193e0174549806b1a460bec14c863f0165018e04d806301aa126c2508d2f00ea34d206ac05d00d6348c17d8043193e0a6454980cf8c7e053203ac0751a6212b40218c9f01623f3c067842326164b4c27540cf80ba01ac69182fb0086327c14c8a930f8e34dc18c863f1a4a3c3c40d8faf10d61ee4208800705cd026e02e806b1a46010c0a940758806) (q (ReplayFast.packedGroup 6 0xec69680071a36327c02d8d2300061ee47de8faf080218d498788e28043001c68d8043093e127401b40039a3e016c69180071a36010c64f816f00be00140858d2700b2000401d8d2d01c201c401080031a563bfc31a80a11e4e238a02dc0071a36010c64f816f00be349c02c8001007634b400280e100c6348411a8e351a6e213402d8d33105a110c82e4063800e346c0218c9f02de017c693800501c2039410087c11062017c6938059000200ec696800501c23b744ec400b80be349c0008043193e002c8e1405f800202fc0038d1b000a03840218c9f021234c402ec05d0a89016600080bf000e346c00280e1019a032c0628043193e0d2402c8d2300be041468f816f06aa3e5a02fc00106920164691805f092e34d401d8d2d017e001c68d800501c2010c64f8d2705323e5c29a8e4e80bf001c68d80050086327c6988e490212347c4708d2680b300140218c9f00b2348402e8d311c92042468f8d27054a097202ec03b1a5a010c64f8497093234d469b864d023d016601d8d2d000a010c64f800b00b20adc13e805d1a3e392424b80b880bb010c12e8c9e80b70014070862e80b30014065803b1a5a002c11a80070086327c142864d1a6e12644268e491a66393c0d1844313b500ee0038d1b000a010c24a84a3094234c472480379a6e016c69a400b846a00140658043193e0a34142800b0566349a005c005019602c408487bb1a6234dc24a864d1a59002600280cb046a0a341428769018e03140218c9f003e0d7464c82af1a5602046934001800a031c0628043193e007c00480011a46002c146800f06ba0d9415782a91a4e348411a8013801a0204695400f851a010c64f8f7d0ae5002e0038d1b0086327c0ba800b000e346c0f28d1d0012007c46c400b80120004691800f0016349c0038d1b000a03840218c9f00b23ee40178003006e00d47e18d2b1a420d24031400f803e023c08640018086327c0038d1b02ea0024000803b0f7100060da800501c2010c64f807100260004007403b9f7a001c68d801f223a0432009c005000e346c0ef8d1f1c9207b469a80e10086327c03c92f9087e4c84696400f801e349c0038d1b008630e464f400f800e346c00280e10086327c0828d1f03be363a005c0071a3600140828d1f03be03840218c9f00b23d42004c0071a3600140708043193e34a40f5800f1a4e041468f816f0012348c15086588013001c68d8043193e00140078d27020a347c0b7800b1a52038446b8d21006a004c7b080710012250a009c043193e235c6908035000a001c68d81051a3e05bc0848d3103d6038402c828d259a34949808ffd0855003e0058043193e003c15282990076348411a8d22801f00140708043193e01640038d1b1a5207ac0098fe520023f2402f8d2306ae017400789bc80bf002c0038d1b1a5207ac0218c9f00b200140708013116a1ee40108d2b00be00bc01a8d2100c708d400280cb018e03140218c9f003e0a2c31a802d17960f1c6978fdb1a59017e0038d1b1a5207ac0218c9f00b2001407080131fb100860218c9f006e0082009c00b1a52001c68d8005018e010c64f801f0122024c00080091a4a34bc0098d21046e4a74695803b00421ee47de817502d501761ab826a807700140658043193e0a3414c82831a45008600280e10086327c00f80b100ea01c47248076802734a40218c9f000e346c0ba8043193e00240038d1b03d60014070834f0025002e0058d288027052c7ca80e48017002c0478d1d003e02c40e0400b800e346c0f58043193e0d240058fd71a4d003611a8c98801700140708043193e01640038d1b03d63f947e48349003e02c40828d1f109e4c12003c0050086327c00381051a3e06140098d230086327c14e80131a46002c7d7800d06923ecc692876b000a001c0828d1f021234c40658043193e48f4193822b0a6609ac69980bd1fe9004e0218c9f000a001c0828d1f001a0d8c69480eb1a4a08bc13f923c801b001c0028043193e0034691822f0ece004a006c0b1003e05940028007020a010c006800b1f52001400381091a62010c64f8429092a18fc20940138162007c0b2800b1f52001400381091a62032c0218c9f045e235c31a8d21006a004c4e885431a5a4ca471e4013800a010c64f8007045e18d40848d31020a0a341c4800d835614ec696400b800a001c0828d1f021234c40708043193e007c05887b90016348c1178767001a34cc29d85331a5a3dbc21480131e9a4c9414680788027001400381091a62041468f800d1a6614dc69a85e30016348c40080e10086327c0c281f8801b00140218c9f000e002c691822f0ece1ee40828d1f021234c407080c7018a007c21f818703e249dc6908d2b11ae08d41b08c9880171ee40218c9f053a001400381051a3e042469880e10086327c0058d330a7634b4214818500f1002e21f818700f1001e0038d2d0a7634cc693800b1a460bec0218c9f053200140708013087e34c4724800d1a3e063c40381870c6a37e2009c0071a5a151c69a853b1a66010c64f8d270016348c0ed88051106003469884970bbe4bf2006c0071a5a151c69a853b1a66349c0218c9f000a041c68f818703c617841df40079a4e002c69182fb0086327c14c80070f723ea47d7800d0c7e09b40098410801b001c3dc8d270016348c17d8043193e10b4699863f0a6e) (ReplayFast.packedGroup 6 0x15c90c41ed837e2e040f681f1171233f4541875f0cda2e4a0fac2851d52184c31641f199fa1ecc762860d0ed2015c81b865283db07b40f7c5b1172507b667e90b883d71d8c0f58777172507ae5a3896712ca49c43358b88837f06fc0c68b790b622e4c4b2896703d61d8c71b90c103da16ac2ec8f4f15c622f445885e70cbe12f45c486e90e4107b60f585b11726266c32f8b8883d716c45c981eb0cf22a0a0f5c5b117262e543a7909f066e07ac10383b915c60e4445e88fb11721e420f5c337213e06345bc874b15c61b046148e2c83cf1ba483a41bf837e2d1a0f2c5af098d06fe0c68b790ace15a40f28b92830316ac5ca874f030106ee0d685a6830306345bc81bb13f63ac45c9917f037627ec0df818d16f22e547588b93030207ac10383b907221c9425e84c6837706fc5ca818d16f216c45c9856b03ce06ec0f5c5e9115e3b6c49841e7831a2de41068a48837f079c5c081bf1d622e440c68b79172a27ec0f58b8921f224044598b4709a215a42f341eb8eba07ac29a8f1683d71834700875b063a07720f3cb91168e1ae43a5909f119606345bc867d1726134445885e70ad2079675889fa83c31d3464441df836646ca0eec4bb0e0d06360c681dd037d017e3a6805e83bb06345c88b470cce3d4c5c441db80ba0ff20e4c57d1aa106fe8738b92836f1af442e4009895e00220dac3dd0012101208fc11f0a4d06360c6819b1725063e1fc8dbe831b2d1c0c6818f0d06061c0db418d968e06342ac856d036a17e20dec3b70e4506ee19b90ea836f25944b387250e3e2d1c27384df0cd6037c3768b88836b08944fd418f831e2d840c68221034715d42fc41978a0a01748e9418f831a063c8a48b530442454a0c7cb470442036c0c691530cee2e048a19243026631ec5b6418d831a13845a9818f16c212f40cd8ae30b8e2d1c1f08b930e92427c4aa8a48832b0f644aa418f831a17bc2de85010a4e0f640cd8b93031a13845a9919b097a1d24524895515c506360cd8b930e4a06060c0818683171da432b4187866e2a0a0c1c0fb08a5016602c8ecc83031a0c5a3417782ee317c3688c6282ef1b243658c5c82df318463486c718cd05ae3b38552817712ac0818061061e0aec96580bb22ce005c3b38e7706e649442a8415380da16920a8c09f1dc60bd20a7c6f305d105363a5874d17d1052e090834682931ab435383190e11051e70e8724826f070c2a741238b6a356a08fc5f722b217e208ac60d22e5044e02a85251e8d04461b7837106360442087cf6f17cd04362e8850918f1041600f8741196d03f600786528027183c00f815d12fe08dc027801281f349946a5881e81ef1d842e586fd0f3903ce7b280f191f6210c44e91d1071903be0e081c703fa1682075cd0508e2340a073c3c31bed039607280e7156103a6013802b235628ac1ff40e7955e03941f08aa281cb408c55740d581f202b2067c6e320e9031e07f898281831d843d040bf9a8a38541728e0a817b12a423140b988de11cc2f8402f859a00ba05bc6990c6e0e2a05ac62b1be2184489340b398de3d9a058caad0cf2303a055c5af1d42164a052c29f127500160028f37014a19dc3358c50814b3cdc62c861f1e6e4782050c02b05ae0b7418c8a448137187400f40998092021a040c6b30c1501e6371879e80ef0cc471140758dce0632038c3f30a5901ae30b84170ca1019e0298049034d018e01c8af080bf04bc644405d8052007409e405b80b6362c0bf8cc280b705b40ba8cb880b3287c21a8d0c801b01940064043814632fa01dc5011b2500de361913c806b1b0c04f82f2805f1ac48ce4021859a338a00fc45d0d59004e05480cb01fa13cc16c40118f061d348f5400f8e861cec1b6400b9b1a05e40c5818280130c7c7394007846a3aa415b825b237a1eca002cc071cb6396460e40038e021c2425a86ac8003001c68d801110be00441a4800f1a46001c68d8001000a000c46b8d210d1e349419a92cc800700441a4800f1a4600240038d1b0086327c0018d1f02de0004060800501c2349c08582ff05f2002c69b8d251a5a204434386350c9634bc1698de125b5004600480071a36010c64f80031a3e05bc000800501c2007c0088d2705fa002c6948d2d085e097c0554011801e348c00080071a36001406380c50086327c00f822f002234a40108d250d1e0c146908d3711ae08d415b864b06ba004a010c0111a52003c6918009000e346c0218c9f0006347c0b7800501c2007c11e88d91a3a325c01780351a420adc12c4011800a0424698800f1a4600240038d1b0086327c0018d1f02de000406080bd01c20c2c1ef8d3700e21ee40088e84801f000400f83071a5204340038d1b0002001406388ab1a6200240218c9f0006347c0b780e1223a3c9c3df844100f1002602189dc800700040028043193e041469382fb05fa348c6948003001e0a940048d208007000400281051a4e0bf469482f91a4a0bfc69b82fb1a46030405e8043193e000c0028e490086327c0828d27001634b421480071a360384127400b80020bf469482f91a4a0bfc69b82fb1a46030405e80071a36001407080c50086327c00f8edd06ba0d940ba92fb00074c8c3dc4001800e346c00280e10086327c00080bf0016000c02e8e488017017c6938043193e0a640058d2280070004021805f000a042c0108d2f1a3e))) (q (ReplayFast.packedGroup 6 0xc6c19483e718560734080844b10fe26b443c870f08f50ca65f98c0909ee44b40ce431b97822f143388bc6862b1b14196430d8ce22fea0a7c31505fe053c59d8b3d06522d0c18d8b4306520c345fc431b861a0c6a194c32900090cc663d832d880a2efa194cdd31e06053a17fc73d07aa0bfc7454315862a3d4c1948b3a86572f8c5f0867117b90c5618a8f031ba6001218ac315065a2cec195832986522d0c59e830d861a0f9c8b08c7a865b0c54002832b8c2a1bcc3574315862a0cac3ac8f571d461bec16b432b829e0012194cbf317f20c6e32e8bf4862b0c5c16b824504862262186c6bb0d7e302a185c3f7137214b2184c0af1236013c0ae430388ba007c35586151e350aee22e88190b490aae5f791df18190a2e03087ce83db186c95841cf8de6263a0e6c7c90f0a1e045e18783177a067e3b185d11fda09ac12986f3130906663b080c10f3a0e44362838b0e6a1a62075c3eb0a4d01960758ca480c301844af877680c325c40cc8061125a253c19b867d12d101860328061058e24b40ccc9710d06253a0c9cced1a250566663874118f103e607c815918a619ec60a41598cde198c60640f995562b1c3308acc81eb1a9c3568319064d03a608e852303d502ee30982350c5902161d68d4a80d303e4932817a8037191c3278199039a040c00d8047010a09dc01282e6803706640e6801b033e064c32680bb0e3d006e0cc864d00360aec38f401b83320734081841900c2021400b801b02b2422407a80de803706640e68103010a0114326904d00d21c7c20c81a50afa13ac326801b01d2463c91e8ccd091a111c0f681cf15ce483c8678b84839f073c53f86831685073e0e790cf059a19e453c41cf8cf229a20e6c64d0e39072e0e581cf039a36920e5c001039635620ccd04d01d201a48c78199043609065c1867d168506668268069231e03a45c280e90435040662a8c57224a318a072c2ab01c903a62bf8f1681a7027c0004087819243a2034c04b078e413403080690202021c181841b01a6037406d828b047e09040748501225e0ebc3d3819907710c0e043804b209a01841e383070c9e14042bc830902723dbc012802c810f012c1e3904d00c2021c85a8fb10fda03140668f2d0836191c13b82e7061214d4181430999b60c1a181c3c7083600b428686470c9a0c241818ed50d510c2626485a2860f3b141ff4303878e106c1818ec507f90c0e235848a80d3012c1818fb100960c0c0428275078e09f46a083450576143490e841b24421dac1ec8403209a01a48aa8a8b0ab215fc2be834b07b6438c3ed89bb060e0c245c5830b10da21bc445830d187a30cc358887e861b3fa433e8c428617111433e84d118910c26333866b172d0c1e5a58b49060b19945a24303878e012c03080c5019a40a420d827f0c8e0be2180c4210b010bfe2cc84b307a90bf6364872685f73b6429642f9a276357a141c31d05050bde3a382f58a22143c01640e78786039c69f84791bf50a663078299029100263d085f9001217da179c4e70e450bb63bf878517ad0a6e14d8f1885cf01840238dda85cb31042af8c4e85c71e7c6aa87a082ef0424278416f82ee05ba16fc091011a35a216cc4e10e4a122c07d82d589163fbc24342d385a630b43618b0a85a71b0435f8b0085a3364c3a08c9c859f187412342bd841a157c3fd42b983fa071215ac50103f20ac2126c763078e093420d42b18a021e9c2bc822d02760f1c293427381fe130a093c1c7024e00a4139423d847a07140fd8c9084e71dac11e81c52206036c0fe91fb03f609cc20d42a5a05200b430e898c81e716bc07942a18b92337a14fc029003a050a094c16102510a6e9108ebc85331bdc1744295836613dc4d48a5885271f9c46a40f3836603ca068c0d120520a4a10fc57d043d0a4e3b58f8b19c10a3e4ff8a4d025e2d92061c575018624fa143d11311a9086e89591e683a3086c458874d07c2132c2ad851f0bda07444a4427b8fda351c968848e84e70b441ba427189c21c92137c5090ba23fb4704826704d6168425a81c31c8e344a09bc1330b7a04da136c509026e1682135c5090ba238243b189ae84d323542d59136826f142409b8da284cf14242e88e090ec61e84897826583f61fca12fc25313090976307862d12fa2602129c5370386368a061cec90b7a030a128c5090ba23fb4704876311b6070c2ab89850de644ca127c6e31fd909362eb8e4a847b04940e3413b827204ec0164009820e0022118c4591ffd0826104890e818f0184063406b8ece01aa080c10122cd08be30a8d42845b15e467b42198ece46ba10ac7631c6d084e2808cf084170d149094209995a472a100c3a7236d03b6076858a83ff1dac8f941f9868645f20f8c677158907be3a48b7083d7014c7b141bf827a050402a8d80831b08741dc41878e7a415202cc059143e10b4212841f1a09016602c8187087210c468541879d8210fc680405980b23b0a05cc7490aba13dc46f8c7b114602e42c841818302439c0f7418183de2d1c0c38b6d03d606040f58b95031a2c8c3aa81ed0d8a368c59a81ad219906363af8b93037e2db45a38187831a2de40f686c503d62e546798901116616bc2b385e7097a061a0dfc1eb037e2e043af8b93030207b44b2896703e1061e34181870e4907c6284876b1b4616840e1911b1a26261432187b31d8a) (q (ReplayFast.packedGroup 6 0x123c3c78afb11ed11ee2c1902488e311c420942b5889a009415a447988e211ce01283150e4911c6375871c828b140c0a2446f8dd61064328446d804a0c5434d80de85d70bac16c4467999a3b544a944658a12174c8fd44598e92232c47d914b1c19114606480cd0bb51136216844c889f1b8438e444d889a19dc33c8a7a889b27dc1be8a7e888b140c3a3443f84d60e2207ec76901f910e627380de816302c43418677159110d68af81808307060c138416b8c9a19140b5816306c22624807443199ca14a2217c76d085e2ff433c8962885f1a0c33b8561156d051e0128146885b1da4209802504fa086419b82c11b3a01241a58371085642020a3c4e122a2051c64d43fd842615d41fe819088571d042a18e7e884b07ac296442380ae46a2210cb2b0cee2cc220fcb410cee2dd220ecb3d0cee2d7220acb4d0cee2e1a206c5030819104e89582408823261c25d90748013171c00441518d860542207c33507710c461d0828107721da4188831301f910368b7908088170e4405b44098746037a203c34b05f1100e285839e81e30e5c93085af036603c2134cb4b033f018c58a8403169a2cac5a18b41147e0e5c0798b3f039a067c1cb826888072c540318b4306f62d3459589ed072e08942be8ad70bf21b043d842698e9222dc13488e6823f140408f43e98aea064208fc93f0aea047a0e9c225193500560e9801503ad0f7e1cb8edb1082234c2d583df14b10f9e2d7879287bf06b480d428783660a1a1edd2cd23d10f560318b4c84d3210413440f98dea1bdc06f406380c615dc07c407980f20e9c1d486e303760ec409a43d39d460b7207cc0f9169506ee19d8f5881f32d0c07c819f8d822b5a07cc0f9033e261c2e88b3e833f03e45a1874900c6073459588b710822c541a08ad7167e140c0cf81810c0a0b3467a838f088e06ea07ccb430e9203e40e68b2b07a6033c1d2898720ea243c2d586c507aa06cc0ef87330e6e0f6c349818087b7197c57943d581f241d436280cf039a28e46ca8a5687a72cac5a1874901f2073451f81b3162a22dc4208a590722243c32f8b4487930f241dc43d18ec6376205cc07901721e7207cc0630aee03e21e7c2cd03010cbe19a832f01bd0f36280839e801300243ce421b8ba2086a171c5d701bd039e1da82e280cb039c0ba8065195211bc23c8ca687930e9401e8366878b173438287a2878711dc1fe43c184fa08641c443bf858a0b0402587de877b0b0498682c480d3085403440e981f602b2030c06101d10bee03082fa85ef018417b42f580c20bd2004c06100110be603082f88563018415842b580c20ad2152c061054907ae03081ea85c70184171413b80c204ea068c06101a106d603081b4828f01840a343bb80c245321d6c06120290e7e03091d4873b018495c407580c201d2034c06100d10e6e0308fce8733018464c439580c24a72039c06100e50e2e0308ce0826b018409a438980c248621c3c06112390e0e030892a86ff01841ca437380c2386a1b4c0611c750d9e030926486b30184935435780c249ba1aac06117950d4e0308eca86a301847ae434f80c247721a5c06120510cc60308a2a865b0184846432b80c2173a194c06106e50c6e0308c92862f0184853431580c23d3a17fc0611e39037e03080de805b0184016426b80c23b6212fc5c118f105362e092c123de1692031c14d00c617444cd821b8ec6097c135414d9ca22d0c5958063029a086c60e87630ba2261c3d08bad072219741a08c15039e306c01c8af884372d0c3388b48820301843b080f70729018e7288b3d00c6040410d8a2500c2156449386cc8437040410d899117e62fec32f820917e9086e5a5814d02022cac27b8b43147e0c5c17f80cf04360c5218bc4f7039a0d043a88ad70d82188c63d42ff839a2bac360831503be1b8c2d5865f05fd0c560e683151f7e077a18ac1cd10ba077c2d5865f13362e9c608860506510c364d28b1485ff266c3ce8765174d0bae054801d1e3d086e36086b315e907b604a812f1125053e30a925c82032cf407c8eb1167e03e4595819b13da28fc15e8b4081f3086c5a140639ca2018a05cc0b9062e091417f82ea81731fbc0f6928680c72cec08083f9029a053c5a180f90ec21ba44cd890f20ea0e4418a846701722fdc5d0834100c502e648783910dd241d405c8bed173e0d0418d40b9933616ac27b80b91836112c2c888a1118e0c3205cc4f707ce243c1d383a9133616ac37490750d7e0734012867905b602e422586050b223a6444f82cd15d60ca61a08751119902e603085ab039a2a9c19b872101721f2c5ff43158c2a3324781865081f32d0c07c8bfb0cbe2fd207ccb43029a03e418a8bef0cbe2faa18dc03915dd0c560e684f7062a306c60a860506361b1431c9075175a2be41a090e50b590c6e302844b039a397c7c385ab1192261c5d683410eae233218ac65f1822112c23f8af281f31b8c18a8cfd01f10c5637186790cbe33f4552430d8b5a2be20cec0610dc61c74944808b11021a9c67c873b00f1053e0808bc1178e2ef45dd83e70d7e053c5e1844b18f60c544d6414f977a2eec371833082033944195814f02022f945dd8bed17d2112c86782cd15dd04060a78c2b029a073418d832902022fe460c8c1d0c0a112c27b83e71d6e0674867876f191504060a6814f06360ca4186814d029e) (ReplayFast.packedGroup 6 0x11b2005c3f1001618ac3d9831082e7001c058800709c2006c25e819306b205cc3bf81ff07b218cc2da836083ff1d240ff8365071a255490d8a6a871b2a6c3368bde86cb28bc3368a5486c72b5c59d8955147d0d8692380250c561d0439d842486b3137c27380250c1a010c06f82a18a0215d41504193800e02c40c942d98f020b6218bce2101bd0b6646590470d6e2b62058ccfd01620c7c1d181e083ff1d24341866b14e628c44aa8ab28327006c003819302b607fc215837d1809096e3358a8083ff1dac30681ff0432142c1b087468327006c00382d904b61c741c68e7d03261f6c3b592330739064e12d903f048a17140c9425b8ed6138426f8ced04b617bc689841b1dfe31b216ccec51ef607fe76281ff0e4a409c22787b300ae1dac306846f004a02641a9859b05b107fe30680430ed611bc01284e109ce33b404c80df082e07fa140c60f1cf1080e10185da82d71b9463f40f38c260a1400740438ed21bb414086528017010c73040078036001c0b580f30015096e676829b0aa618ac1e3809884771dac92a40f3866e33f46ab872523fe12bc7c18103081e481c163860f1be226046b8835d06ca111463f40a5878e18aa04cc62b0fc218b2021c117027a014c217400b8036001c0b5825b08560c5c005804301321d0405281170a51029600d86130e761d0c3a08025085e0e6421640998c5a48cc4c640438132010c7978f831279002e0b58359235646f40b583592356006c003825b08560c5c005809902e61d2431687db0e861cec20f839106c602940e183d701e608ea1acc01b000e05ac12d842b062e002c04c862b1be218cc3a1873b0c26107c1ac81c3072205cc3a483d701e60ec48fc823a801702640a0800a862f096c003876d0b0e1dac280801b248e009418b81610a6e14ec217842d00ae18a41a8442d8036491c0128425085d0c5e1ce923308590c463a1831684b7006c003831084771dfc54d8aa5154e096c54f40f38d0619ac11d8a97146203cc55f442f804a18cc31683f7070d10b6319862d0a421d0c39d811086230c4420ec7430839026604c8d470c6510ae215866d0d06285a215c9db0cd6277a20fc36d050a2f9c199871e880f02ec12c438d8c6618ac91983178e760e72139c02d070e06e61f6862a82d709cc00d816b000e00940dc9249066e1c942728fb11c420ad41d18163062d06e60b58273000e06e40b943178ed6009414d862b07da0fd41a58317080d06e600d803b02821db4508876b004a107c0b1816108560264919838d07b20e64314800d1e42262480e84f50a86440c1c883a1056a1c9427e8eed204e0ed444581b90a3229421c6c42b004a18ac309838706b2013c00783a1071910ae01283318c660fb4198441f8ed60a6c1ce841da46618b2139c16b000e1db400d80250b0e491c1f885011cc21dac319862b24b2014c79f838702c243c4088876b06de080c01280d106e20ad415b8724834f069c13981a4873b0dc41b780bb24490e3615a848e86d30ad4392435997ce3aa438f433f8af200ea18bc0bb06e90a6e308829a82d7006c003816a8623489c175c0bb1ed10ad627284dd01bd08ee341866b158505ce5678c1682d705ac1fa83ed02b6009415a834b071613747b4872501760cdc912416b82b618cc3158df104761d0c8da922707420cdc7ba8cfc800f1db4003801a80d748cc6f540078f663b1402b860d004a0bac003806b248e14041c4406b8ed20fec6768587043201ac20b816b0a99001e3d98ec500ae1da4012839d04fe4134003924702aa00b2003cec50ed200943d98057073a183423783fb19da105c68a8173000e1c920b9d1b9047e05cc2ed42eb804a1ecc762805707da0d2c30687691bd639e4006842b06e10ad6012834b02b6324406883a301be1394239429f86d20eec273872484b71ad42259144848b453c270913105b1087e2ac84f523b5087603b8025010a0854102c3bb01be139439241bf837e35da0f0c337004a1c9467e84af087102c601283370e3e1c941dc894d095e041c11080df063a478a00dc01b01622dfc3358b4281fb0ca41dc40e58a02155a058c65f0cee2d12022c2450d55006e2098025089a011400d84e709be0894188821f01bd006e022841303ce113421687690e920094233909f00361b14257871b0dda4a8c1ac80df01620ee4272874f07222bec253401b88261134022801b07420e8c07287690ca21d0407e8d1482af06940d480471df103f601283170e3d039601288e50e3d006e20982b503ce1da4233909f008a12f4226842d004a03f414080e5016208fc27280df043a055c8da836f0ca20cfc1a28417003606a40d0853502563e044ce8205091a06b4223843504b610bc3a488b7118a21040c0841d084207841c687330f1a1a5a12dc42f0e9217c420f40e5885a104c3b4825b056a01140f3876d095a137425580b1085e0fe43288741240239d40728d6c847f13ac7c18109077101162098045074611e2022c413089e079c226842d004a1c9419d909f008a089438e85fb016212ec2d582ff0b8608fc17589a2847f2bec22c40458ed21134209844f056a079c84f872506760ccc216876d004a11c405880df043a055c38e91b506de49441b586c50c9a08fc1a28045053e3e044ce82e7091e06a457d92010b561162022c1570e9e1db43a481a503424804022895d0b56))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8407b825b15ae28fc0c08b2b167e0d0416681b3071d0b663a48235043a0bbc0e688b71db6099404c8007061a06045a48b4d235a498a132c235043a0bbc0e68749116e237c42088c51166099404c8235000e1db410e826908560bbc3b98ad7030246445a48b3b1656108483d4265846a073404c80070eda0874134842b0e920bbc43f87b7116e3b6c1268751039a1d243b9818123222d245a68b3b0d9236241c8842c849b026411a80070eda0874134842b05de07343a48ba915d62eac5278b9d05b2237c47d87fd10f609345d1826500822eba132caff0b56498c186424d813e0734267892512aa111c22583d9174235cc28185a7025606b40eb421d849a101c0038235049a0874186425b8b82053422282650f4108d611a867d04b610d420a8099000e109417b874908f6160c25e867f15ca2d545258195089910d604c825b085718349254425a39e2c9220ac2350cfa0bdc12d80990c1a492c3a48415086e10f42b38b07184a25545304415846a096c04c860d249619f4003841523220bdc57e8749119622dc4588841118a06045728b55166e45ec210c2cd0b56066220acafd164a1d2417b88b7108206045728b3700422e6212dc23504b50e7e6c38ed11a0210cc685429f82761e9a11ac099053e0e7c11a4407873e02621ebc2cd013e35aa1e3ca7706f6275a1cfc7b3248e3b14012860d0ece018449f429f846a02643d983f71d8a009410480070a020a7c19b92330b6a0e7a1ddc3370e4a47fc8dc8cfd095e032c1dd429f8c1a492c39291b90f660fdc3b3829f08de1bb41ddc3af047d0e7628085a10b4e11142e987f2853f3b143068cfd080e47a210ec099000e3b143d9860d0ece14042bc829f1aee1d1c9198239068e04849578cfd1caa087214fd247004a018211ac6830cee08d453f8337000e060421a87811dd608741c88751004a082438f86c5053d08d633b8007163d026611a8b3d046a026433e8b6285ef1e143c08bd2846b1dcc04c82f705de073411a8761049a1834003874903022b5c58a8b2b068200e41c8879f0d8a18ac1ec837485ef19f411a809905ee09321b9c14100010c861ee85c713420d9a17bc60d0e92060457287810d6e441463d8b6f1fda2cdc362837485df0bbc2158c1885df1ac435e8af4846b026411a800715ae1d240c08b4d162a2d2436486b71c1e2caa11ac0990cfa0f5c003874903023b5c5928b9915ca1e1c4258021166d051e7f48b6e81330bbc59e877301320a341e3409985de0934762860d1ef6026411a85590aba051c5a04235849a183476287b300ae096411a91e90d8a0f64012820906e6001c1bc839c85df0934003802504123b14341841505de0cdc8ba824d0f661c9462d802504123b1402b860d000e1d9c1dd82f716322d6c5b38a41165a03c45ac42ef84922af45478ab914da2a543a7839700421adc16688471096209c48182ef0f220c8490a44158d0615841e3c767049a3b143d9805707b20094104860d000e427c1b9917519fa0cdc362872518b60bdc1dd839d03020f1c35b8ae915ba2b6c56a80f1146d0f1e3a483c706ea31ec56d43c798f62cba1ced09f073a06021ddc7671d8a1ecc02b827108ee0fea1cec74915a61adc5898ad306eb0b3475b873309fd0bde012850905ee0d1c09285a686e7001c53b8025041206045348a890e2a29e212dc67d0cee2e0a126c413049a001c775824d041e08741c880070e922c7c0c0825b15bd0a7e3a488cb11f61e4420a425b9b0a1082126c0070eda19dc134421d804a0cdc392871f077206341b94219875a194a107c007033e1a0c33b8a7e840b09e48f140fd81fa1c920c3c025040903ce94587b50df2118a042c00d06d9006e227868304b5001e003801b030e083c20f4007803603cc0038187041e00940428215060e49141dd924701be0d2c392898d02060e7431482c8841f1404012860d0431061e1078187083d083e0c3801b01e60f1c003876d0e92009404282150776087414f8725097a0e7467683d9049a060451291390f0216ac2e8914310ba17c44468b68830f006c07980250c1a09f473c820e81e7001c1d28007030e1d943d0842501e646f41a182351e4215041ba40f3800e064c183801b01e618aa227d0af14f51096003818703260c1c00d80f30c5904463a18110853f009410a829e8757143411d439d8eca009404282150c56469c1dd87430c220e1c38f921d02c21804878430787561bc463b421983f218ac0b9c3ef02e5083e10c8365231e0c1c02582c4800f083c003801b073a107e212841e889b009431985270a0a10e62838364885b133c8e291970e3110ae35b8af6814b02941b244258cfa0c1220fcb8b0cd62d221ebc77f0f0231921e3c76b004a183c3ed8df1050245d41b28395079603d21cec60d04fa086473c8025071b3b141b2d17504ae00b21b0c26b00150d6626d85fa841f001c0c3819283ff0364064833c8327064c3b68669155219b460941938d0619f43358aca830f064c00d860d0ed2061c700827f237d061e0c98f7b0b6a006c3068769004a07fc02b9233071200342a1818683ff1ecc00d41939d8a006a0b9c60d07ee10fa058d25f2305002e09d9268800f001c0588007003605cc0c9871d0e4a11ec19d800b03fe0d6425d820e86b31c9419d903b248e009481f80df2376088423182a18b8617ea0ffc6eb0542) (ReplayFast.packedGroup 6 0xf6a142d2051ee20a12207c22502b615f40ab9024878f089c20742e7800e0f1a0d2c2e7009635ca0a1c2250afa069495e829900fa050a209c3370da50f1e1e3852508250cb61bd8565163100a60158029003a0cb21e3c00b078e18543708cfd07b50f1e292876d04d219dc1d5c66b16fd0df61e3837d21b10e6e2d581c883b714a421881db0a4d0cce2818460853300a41d540eb8a0a03aa045c785050d01e6045807881bb037414c42ff84460ee20cec2ff190902f60ce92890dc60ccc19d871d07360ea481785d50179153e82989c082e720d42818d8103f205ca2a6c6c52505152e753854082d7183c356816b251504463a081108843181c210423b8a020fbc11d83f707de101a2a1c3ef0a4d14be11092a088073b14753438b906a094c1c543d38bf614bc2ff42dd880600b43a284170aad090e3b482631e960b7477483d3048620342a18596873b1dac280825302220e722a2c5010af21dac0ad91c08623140466d84310621150649f82130a0215d4188c05d047604f216dc3110c590696112857d02b60692100c20105b514e6165928a828f051c5b142d985b22a1229ac22700e914c61d987a28a4b1f6c00545239842027c58145198de64a2a28bc0af015a006451945158df61be406f45118682385a287c03912ee0c32285c1b30b29141e1d386fe89ff0e3c3de84fd8596111c3da44f3813e308a277cdf100150f1606c80db07520f1219cc33916021aec58842bb84023c2a117c2bb045d137644888a4885332546358429191d129e36284a68923307c3308c6085571244155444d889a11ea26cc74b1e45135e13a82790005085e35686a70df63c2a0d7c217035e000205ec19d017202f439d928689ab1e143c08bd489a73ba4131879e83f707140fd81fd0f41133e5768a3b03662c1219cc6c30d7a30c215bc33905e50a2e15b871e81430a2c050802c899303e435444a18ed616f476481c313091256250849485773b546f940bd8dc64a2438e923d005602f205cc6e30171097e2e0825f0576458a263c3410eaa1d2c3c387930b1e212c2d584f5228e2962082c2cb035a0412179d20705e513163bf8783188d130604f8c748803100446d8e57244112ee4dd845d029112c630a86a91daa194a252c4011cfa1a9a251c277058512860138a5289270f8c8c6446f88de2c4435c8b0a836310040d8802b0925121e7848486893f431455080ac893748b429b901a883f30fc20f8bcc893321fc28f8eb71176145222dc61b0143028422d44938c3611ea213c77f20710c068bb83011d8e109c76144918922124c61d41378afa04da24ac6ad06321a9a249c3e107ca30b2248c3e307ca3082227cc27089d121e03f91fe890b16c42c341b1883606c420080dd008911fe66686150dc239a223dd20b0d4d1186014846088f31d8c37c91c888e71e0c3c28bce88e308c42bd802c80070b5c001446188c2294a22dc45b0d590b961728a268423117c108446f8d7a1b0462c446d8b0e154a1d6c4d1176109b62e9826c83bb07741d6446988d20aa414e8e6488d3339c1488cee875b1d9c1d6865a88cf4484014846888870374066833c887b027c90b44378b92171418a442d885a2b42219c433088610dc21e8d0488b30c6c39144459576158c4f044039cde100c016443b880206c464142fd872e0bf2219c445086610ec68b444f983a2f8c2678c0287b71b841ed8ccc889b4a94231400380061aa218cc31905ad111676384411a0d00ce06580d9045100c60198031000105e668b8179198510d61f884e8885b2ad42258ac088430b34186441f859a2c0a20ac4cb1861101e1c3834b13190bfe01481c0806f0f6401b41918af206420c1c18305fd0dd61658ce2827f183409f42e38bb20b8a1b1c249077d0a6e306829a80131d8c00441b98c2206e2187c50523a5077e3c281de861b1e0427f40b38f0a02ca0fac30f03e902063c0808085f71b0c61742f7809a449a177c34f0bf50b661bc8b2484cb05ec2eb8366827704ec2ae856b1409096e11281aa849b08342f6423596f615745b1421d8356045c0d4418799ba0b1a03bc07706f22a0203bc00700ee2a4209dca070aca2eca07bc4f71209026619b82c9058e493c3814077800e19b4590400b8132002c20f401b8b7a047a005c00b01ee02645a2865f1686006c03b9175248e00940038b15039a1d241bd89ed0276491417d83d906c60cdc61440f7801602645a2865f168601dc003833f0619002e03b8099003619ac52380f70cd62d4433b8b7f248a00948ba826b248e001c590821d0016061a10ec66b15c206043c0867716fe1d245bb84cb1a32255401a83d9049218ca07bc66b0cee2dfc0038b21067e061a03bc21d000e067c0e6807701ee02643a48181083e2d1459e8ad7162a2cac35b82cd0c0e1d5c1a08cfd066e1b141388699016e1a4c67688c9072e06b44668b4d258245aa10ec7730cd601dc07b80990e92060420f8ae116be430459986b7066e33f413886c516a20f841ba407780ee06360e680f701321d240c0841f168a2b5c59586070d6e0b3445c84fe830f0dec4fc40778cd603dc04c80070e922c840c0841f15c2291c5af90c116662ddc35b87150682074467e837b171e00e45a883370dde27e403b8391031a061a07bc01b0133099404c8235049a001c3b6821d04d210ac30682ef039a1d2445b884105b2)) (q (ReplayFast.packedGroup 6 0xc1c19b83a501fa261a058c203080502963a98dac808b1a04022409d9b0205cc11d40838d7a2b9a03ed28b0301011600380450ebe2a1a016c45b005a0d941fa815c808b011403d875f233101ee306918504fa39fc25c807b00860cba03dc27d0c1a1da41058e7f014a1b4a03ac0eb05a210e46c940458ebe000c0038b84801f003c14882a919b1007600e804480e30fb41fa834a809b373c0d540038ebe000c0038a870cf62d2a024c12b127d011e3a58498808b36a41578cb080870e8c0b1836a803b0a8c1548cb4801f391414e8cd68007009403e80030ebe001c0078371051d003e001800f066e1d7c03e800715ce010c907804504c600740a08b650c3e2d2c1f28db104e20fe200ec75f0c3e2d2c00e915a808b0cdc29783c7040a0782021c75f08fe15c2015c1b316e1003e007800700fa000c015812b127e0a3a015c00f000e000c4db802b05da001c5b2807d009a2d2c2b189fe8057000c03e8370801f066c001c00300fa001c015875f051e0cdc0a0861f008a1da413e84131b3a012413083430c320db402183a306d2003a022c0070ebe15c2015c02b000601f400380450ebe161c26a828f02822844026841f048636d2022c75f082d00ae001807d000e00ac3af861f02820a3c022800f9422161c00740458ebe11fc2c38299008a1424118826d038232da022c75f14220a3c0a0858708fe0a640e38d990ebe0a3c267875f019e0bb40238b648057000c03e800700561d7c147850902821dac022845d18f201c4529809d060501c665b8c79038607f43f9836e8057187c01590750de61d7c002402b800601f4003875f005501165088587082a13a46e5402b898a0a3c0a080451422161c6d3802b009b187c237851f07ca2d2a023c74b16fa237c4488b7121322292022c4c5051e05040228a110b0e185473c80831b32023c13e8daf1e5e43fc6e586350066081c146874b0c3e11bc5be835b03d2125c02392ad1e2a1554163404786920e8c1da82291b7203847d140459e5e00cc1478709098a1d2c30f846f11be228c4488b7116ca2df402284f7114a111c4a082e48057288461b820d14b9003e155818e800715dc001807d0c3e003c19b802b008e0e942088987060e079c1dc81f706520cac10d89a2808f0cdc02383a10746007422740478a02065c19b83b900663cbc00e844f083607dc8fd402b866e00ac1d28987060e03f2015c61f003a00a619b923919f9007619b87690826367428080492101003e001807d082e00a400e83a504de003a00ec0290a0209f43b4802b001e0e841d1801d22ae4a041a1834503ba0fcc038804d008e02c46ce865b08320cba00ec27d02c20d7c00e8f9d027a3a0c02982c4803b0fcc1e6400f8a0209f4007822d003a0fcc17b8070805709f43b4861f1376103401583a107460ef2015c27d0ed24ab48fb8253037d00a620b827d0056187c28081db005214b4187813d008e0ec46ce402b8c3e155c1df4029a55a14ec0c5400380fa001c014802b07460c440018337254206c40fb81f324a247ea001c02b06220e8c06c876b0a02058c16791b51a96000a015c02b01a20cdc23f80cf08b606c407783a107660ad403a807b08a243c415240ef88b6033c1dc80331e5e08a419581070bb606ec8d0848f0d3e0fcc1a840d181a2105c1d8876904fa1854105898d0e8a0d0c0508071008e014c16440d1882e1da413e861501f208b41dc83f300663cbc114832b020e123a015c50318f232dc0fe845d0ad60ccc077810d028a070c3f98019096e0e2c068821107660e0c01591a1201a17ac4ff402ba2020112014c07d034a0b4c1d1802b066e4a840f9925106d646d413a8ed508f600a4226402b87460c446a580db01b21c2402284630056186c00143118746058c95642d3834a0c44218845f066e0e941c8800708e6187c169846080eb037c03a90ed008911863a588cb092223ec90a879488bf105c218c5010c2a37043b5857301ea39547818d12862301f41888417066e0ee47978f830e490c463b5827d01f20ee411480ff058d069618880db034a0ccc20d84648623069418883a10422037c3b5861f081a2a8420b4311834a0844197807d077208a407f831106660e2c8b782c8834b140c3b4827d0c2a07e4199820b08c210c4529916f08be069415f832f0746094c95645738c2a03d4781814e81f3185419a832f01f2473203dc07b014e042a066c0cd08ae136c16a42cf868609d47908ea3059d0c3e1a28117096d0b761d0834e80fb001c30f82dd0ebe0c3c03e8571971a19845a5407d866e104c6ce807d04c1105e30f800485bb001c75891d90ae10776050802d05ba105c0ee4571800e3ac45cb455388ba03d224cc4990e5e1cc440a8626889f0ad422792070e39113e15a80df21de0b5220ac44f189a105460e44cf8d82133a169c75f05a515166b98447028912de13e9156850b0e940f38307050910fe029826086e31dac109893f027a0d140b0837104fa1502187c3430aa508b62808e79061e0e22094c50d0251080e545822d096e15e42a2820303ee481482692bc861f04f418744318c2a10fc4c68745086102c605890fd091115be2ed900f1e9115b633b861f033d15ae22e8dd480f31d8c03c45618b0617fa2aec1b31d75156e23c83208a6b088429a45579ba24ad22a9c2751ed11416371840488c318541c443db8c2a) (q (ReplayFast.packedGroup 6 0xe5c06e86c502b21aac2d582cb11a640cc67140718fb6117403840dd8eaa0e5c3c888fb1086338c08288d481b31ac418640d588ae42fc64140d1824a0d1a066c60f08ba142424a40c783660a4c7b340b58b5e43d42a684268163188493040218eaa0082056c0011dd5029e29083fe80eb000413440298b622d2c5a48305000216c45a5819f162a0dec4f6837914f62d243a489511d8a092412b825515ae1af40148b41001a28fc03a81b9165604dc0718b3f01162d3203ac1cd167600d4595825d079d00a62d88b4b0002067c56b860d0e9201d40058df107b2029c9258029147d029e6f883d916922b5c35e8749039a2cf451f8eb718f613d459f876701fa00a60e68b3b0052255203ac5dd0b622d2c0008b1506f229ec0cf8ad70c1a1d244a881cd0ab2289403a862b167600a40ca8a3e804300841cb90c6814b000458a405d80ba04ec5da855f176d028611c814a8113399c38f4085800215b203dc23705ae399c47e923480e31ed406e8f0a80bb04ec506404f853618c2021c0cb0fc900b6013801904c1000601280008053467c5a4401d8396381c0e58d4f1b2d00362c1836104d6150a000c0070001000e22e91ba800300a44db8029005a103c0068003005a00a402780011d8a1ecc7bd805707f6010c1384001805200b4001800d009e0504068828f15ce007402e80e9000203ac037d1f1172d017622181ff0c1a010c3198f7b0b6a409c73381c1091e123476484e3099211aa021c60d07ea0fb4038838905f20ec413f9202803b00a4001800d009e0504068828f17361dfc306852f003a0ee41d08e7903823b2402e804300020334526405d8c1a39e43b4834f07a617ec6f581f91b821714038835d01be123c05381dc803b00a40168003001a013c0a080d1051e2b9c1138089003a0354052800101d62e5c5a5832500de32d200ec003001a1834014802d009e0504068828f044e022473c852f01062e6c3bf876907660704764801d202e02d40388084803b18cc00e83d915762aac222851e809f183449f82130a0201741c4400d805a00a4207800c8087431448d8632801b00a401680030a8205040068043009e1dac06884a100f605041478ae7011202942f581c3015a00040758b4b00de3284526407b8676139c17983d30bf6183c07a911b2561013e3b584e11936454c1e984a10b92171429b81c5062a0d5c08880e504f60ee43a383a101b2488c1a1810b014e0282021c0290a820504068828f15ce000c02180d5000245945ab4043844e138403d82d50942446c23583b721d9003601485410282034414790e3005a000c06380b10a820504250812701ca0cc4499800d016a18ac0278386801b1dac1cc800d1e42010c1b682dd07a503ae51a809f1569031e01680d100522b9c2a08003051e03ac0a080d50002031c04f8b5681d708842a081410ed612840e283b301ca0cc480b8933010a02d2072c3450251036606f84df08b217ea068c19b0051033e91183b880f7138429a81bc808b15d401d402d8052000c4db802d066e01ec0228d570a5e1c942a58143056e3ed426f8316805b066c4db807b0a96050c871828f028200b4058c2ed018e128405840c794b629943338a6681630ce406680010612145c0b78701018e02c46cd40cd8a46033427b84f31609033619c80cf013e2f8c0668a1c819f279c57c80cd8ac6017a016c07b0a96050c0a0819b051e438c4db82ed094200b4587816f0e02049c6cd80c701622932063c16f161e31146218b0508422f3a058c1b3178e283c5e688df0ac61372016c9b70ed6183c14080cd09ae116c016814900860d941a191a3059e091c19782bf203a120c06383d28007000c014819b170902ae04f8001201a03a486282c8814b279c50e8141051e02b406989d4809b403406a804c8107020c5cb4029800e00a43af8b4a8053001c014409da2ea49241394045a2ea1f6c140921f072a37c2014c75f16fa0114137802880d7181c1864029808a00a4146875f00062e14284806b008a1d7c0148003170a2e6c1468b8d0a121dac5738a4d0efe02748718b6501f22d5c07e8181241e1adc075409d8a121dac04e839d04a6446c088830b06a501ae0358ec4808b00a4022875f014a2e5c5b88ae70eca0a341429075130e033c4ff86c50b562ce40fd8a4d04020604907806f0366142c665827b16ad0296014828d0ebe02945738b71173616bc0588b651ebe2d5c3af8b7116ca13dc5128b9b0b5e29341a48b390aba06cc15e889f015627fc1c0888d02b6034411e8837114a37747de8168816329345cd8b710b5e02c44ff8569041a3dac59c88b103661fe40ea9181013e04ac7308b5681a303940ad845101b205147bd812301a2130c78f81a11dee405c244414582b60b6a072c7b301a23b1206cc60f0ade07dc95081f5008503461fa807105d60962052c0030ebe2e12014c0450ebe000c06c8b85150e2e5c0688b9b149a00a43b59175248a491c158809d080e0d4c1a589ff0ab205843068401041a03946848b8d0b560e4405240fd8c1e154a07cc6c303a100a68ba85090ed60cdc6ab8cfd0e4a095c25780ef005218341e040298052488c385847104f247da077c60f255503ae30386d106190366022875f150e2e5c0688003170a29345b88b9b0b5e0cdc6ab8cfd0e4a2ce436284bd0366144c45785e7144a15a410189fe81a3) (ReplayFast.packedGroup 6 0x1545ab86c10e9602c45a5809f092501560208001164e00e45cd8ae716720e5c360874b0eaa01540b3800880ab2df41f380dd16e101163bf84a70e3d01060008b2700722e6c59c839706822b9c36081812452181405b86c50d9233f45cb403982ce0004593803100aa00cc0228b8d0ec22b9c0418b3901a2134c90783410302017401c850f190e0834058403996720d04283804112ea1ca43c3887f0072212c463839103320ee419a82e280bb0154022816700662e34068818100022c9c59c834115ce483c3b084d30106141c020860d001200c45cb8975040e039c02e83910f3e030436285ab03ee0ca476291750c5602c46d08249058e38d4032872906b600d450d810f16ad019606c84291695017601c8729191a1c4405b405592ea0004104809900aa03fc0344055866e0ee4392871f07520c7c3cc8103026901160b3801906f62e5c8ec8b8480831e1459c403380320dec5cb8667169500c600c80150b6227d41bd8b7c8033005400c8001163900662d88019003600760008b26803700042b68eea803316c400c801b002a0004082801d19fa0cdc39291ff020612bc0628099047e08247bf401d803600640208015000213a401485690062011402e801d00ca372c019805521d206140648fb11a2d01960bf817d1a2e22fc72e401d820a00542c3811312360194000922d016200740f9822880cb000491680150196032419a81650162048400e8da1027e061a02ec015000237c402e80650fda10cc29d839e80cb01947638d8308ea3b3a032c015000214ec1cf8f9f010e3faa02ed1330602161c299853d0936119a022c01509d2006c02e805f00520004315860d0089017e0258fb101fe017c08980651bca05b46d2406582e205f46c5405f9bfa05c472e405d802a13a400d804100b604ac02e8113014600ca02ec029002a13a400d8df1073e44cc6e780648083000458b4033800239746e58f9b1e5637f40ba81788063132c1d64019803616c4082801500623afc04e8019003600a42b4800101620834020803307e201162778b8d0cce2ee2019c01b016200540008141010a161c6d38033076e42c40c3404188563b140a080850b0e369c79784bf21fe32ec2208dca8063006c00a80010b6202c40828cfd066e492439284e520623ec48f180990c9a18d421587b30282017404284850906370c65d8db91b8e00c4076401b800216c45068a030082002c335801a8083280c33e8a0a806f1684315897d090616fc63c903e802b066c00a800913fd006e23f8a08802b00042b680ad0eda0024009874913a624344f4801501fa02744fe917513ca1af44f58785003600dc4f981b3116e2104288855b030100de00c82f50b7e0c8200dc00113d227ac1a0878513ca03f44fe86bd0e9228041cb828713e601c401c8180802b00244e980010ada02b417389eb13de2794124800113d21e1400a9129001627944f787490c1e37c401b8216802b0d043c286c30e920e5c707803500721b14165807c801300040cd80b100120dec00a8141010a006c06982e680370004004837b00362c6c6ba800a8037066c058800906f6000400a8b19065a2c4c3c28ad30e9204140d9809503da223404f8b1719a606dc2124015801200042b680ad023e006c1f480450a4a0b844c0800a8013066c0588001164e2ce4004893f003601041f4812b16e22e6c0d988d50fce0052004c19b16720004573803d020a02c4147814116ca00240558b568013066c0008b2719a6020c5cb811116e2017c2ac81890012031c5cd405f89ee1e1402f41118a1204cc6ba85bf088e060419082fd173504361478372820b00041be923100020df45434037888e00da069cad3162e431406940b181620dec52640b1800228f2042c12f1631004e000837d13fd001e0098b6f000e2d8c082888d149602144fe85650129021604280e301610216082888d010a004c0038235003e051a082cb37010a002c0008b250682004c5b7800716c6041444f884509fd04160d98a4a81a31bcc28381cf0ec20412058cb99166e001c5b1801316de02140008b25072e03445bd8235016103460038b6300262dbc5cc8b3700022c941cb811114960e6c14a40b1803e02c2009cae501a2060459b82cd149603440c0878100260214292824916aa1d2401a8ae481a3001c5b1801316aa03445cc8ae5021a2dec3bf8a4b01f22d22086c5bd03920442068c0850c1e099a00fc3d909dd004e005810d00161174042860f003e25b400983f507da14241a984bb21aa1d9c3a38ea301a1001e0918a4b024a2dec5aa8749000e15b45c184ef07b22d2427484cb15ca246c04f8b0c824b02144b685250002044416c825504ae0032091c123010b02145c14123867e04460008424821f1e241f883d50ad2159c08781111d62042a088c78907e20f544ba8b9700d206ec374915c821f0fc43c483d50ad2159c087878907e219cc1ea410f93ee16145c2410b93fa03f62d8800113fe0df42b6833713ee33f4924872509ca3ec407e86e9140200043c4890d0eda0df42b6833713ee1c946ab8cfd013a12bc27084e504aa478c7da8e35063a03f406f842b0c9614340af846c820b14640a7853f064d03f6000809906f903d6221833d06ce47b2075c2890ec22742074c921021e03a415982a719d103a667d82ad1ce103961329086817702ec14140dd88ba)))) (q (q (ReplayFast.packedGroup 6 0x19c5cd800f07222ce401582950b56421c05d8e19052e0a741488e2719aa3c2470940678eea00c41bc809c809f440c02780670232069a03dc37900ee0a341ec807b11122104054800f07222ce40158a58809b023c3ba805906f2028c03b828d16ae01345b283e101562e6c00780e3075200c451281c50056132c4478e411c660604274808707f102ae146805906f2023c3ba8b57009a02ac02a8b850d7e01ce1bc90e300ee022c59c404d811e1dd402c8379051a00040268b9b0156089402a811f0ee20fa41fe81570a9211da026c501051a01641bc808f0eea2d5c000800f0ec60ea41c88def038a2ce40158ae7011201346a28a59052e0a440398846815701641bc808f0eea00c404e807680b3023c3ba801d011e1dd434180a280ab089400b80291aa217242e280ab04b606a410e854700b20154276833f133a356c3194055844a0004065810900aa0ee202cc561133a0162055d02502063de42618632815302745cd40a380022c541bc8b4a813b03c459c408f851a023c1078eb1012b2d2c049c67b1709023e2bf828d0ab215e40478b4b00ee1e0c0008b6509ee19bc3408b8d000e0f6c3d9818107b24844573408f86f200043418b1480ef01dc1bb805b00ee0de47588b7080ef000458d40418dc60102039c8270879003e00785ab0025003e00780138ec61e82007ce5100ee2ce41e8808f000e0f745be82b9001e081c1db8a8716e211cc5738a4d0056020c192801119022d940ef80b3043e0d6a007ce5107a2004c15c8077000200f404783dd16fa0ee40ff844302f61e5c189807301ea4c3407d8a8716e22c9c5738a4d0056020c0088b650af2140466d8155064e03ac293847703d6003c05f84690bca0d347184077811e464c0bd800b0cca1bcc03b408f9ca2004c000803d011e01a2048ca3514ea2d5c216818107ae2a62047c33b05fd023602d857f1e1902265ab8a4d013e2b9a03dcb651fd22dc2028c0a901120274047896b04ae014404a8093011a0244660807b206235ac77784ee813b1c34014867d0129023e292809480a3025400080510eda1d240478091000e251c4a58785068224e435e87cc80a3000404480950ada01444ad4089812a02241bc892e80a333f4660809500161494277860f08fe4aec252805112c2027422e80a28153000404a856d12b5029e004805a812b02540cd8972814725840468091014635846b192f50c76359a051c08d0c7a18fc6bc86a305bd0276049808d2232359204ac03112e63ac448f808f011a024402d820d03aa1fdc420894b071e0d04044c001128d00661d08408801300641bd85b1001100660b38018805700ac59c4087842a093c63f927e810b11e43b1837f01ca1bec171407d824239ba038c057210101b61e580a680cb1b0c8a04007800e2e5a02fc6c309010176280893f0aea068c1098f3b0aa1010602087da806301745be8eb1006101760058b41232219ac23f8b7680ab038c1d740379246015401b8227036900de202910700aa170402e80c91342086c0e780370299017602e80550791017688380550b82248c38d810900e604041e2825f09d901562e080db00aa441c254815280ab036c2e08153096a14c201cc0550072042a02dc01b1ca201544f6810b0cfa27fa02ac05b002601544fe805b13fe1d244f7890d003608244fc89e50d8602f467e81810d8a10844f5405b9ca2006a02ac01b0072015200dc05b003627f44f6866700bd016e4ff801b007227f200dc0fd0b62016c4f889ef19a228043bf89ff003627dc00b89f513da0f8426589d312aa279202dc0fd13de280402d89ed00ba27dc3a4876d0a4a01b4124818113a601744fb877f13ca00d4032853880db27fc348800a80cb27fc00586e10cd627e202fcf5313f1017600d805b8aee27fa02ace5113fd006e30f801a807319f44f64037833a01b200bc0170029008e91b862c802f072400b871f0e4a139c012831b00660ee200bc337002e00dc01985c50b8e008c21b80cf0e3d008e3b387b30c1a3b1401c8023127e491c030402380ae3dec1fd40178336005c01182590a4a25d2022c1810da22e6a01cc03309c200e4883926d22a6249c01b8182807300dc01c8ec5048900e6019915309c2249c01b80390916114c25982a1062a09c201cc4e1204e1c92019c2250029004e0198012806f3fcc01b84e1008a00e41db8045808a183c01b8055204e03ec31883f50151015601b915309c2183c8798ff301aa01542e480de80ab0cec022c271006d00e629a8722806f183c315860f0c5a00e4282860f008a16f40618509006d011630789191e1605aa020c089251500e691f897a8013059c00481048067059c082400982ce2d2c0008b2700722e6c3aa8b39072e002419b872519fa00c405884bd0d8a15a41268dab0f2100260008b2700722e6c59c8397068200240b38b4b00822e145738755172e00c4019856909a22e340f2842b16e2438c0388603030100260b38b4b16ae00e45cd8001164e1d545738041170a2ce41cb8045172e13344ba8009006200cc2748569171a0794306876716e214243a3800120a618340b38ec50c560e34050811b00be016a022c6c302ce0cdc3928009006247fc058849f008a041c10684c0808301545cb80b1008211fc5c68001164e00e45cd8b39072e2b9c360874b0efe0a1c2638b7080ab00e45cd8ae70efe) (q (ReplayFast.packedGroup 6 0x663bf88b7113602d487a8753088e33240584013818e01ec04080a1002600cc0288007006e268426d81c900b6016404288b71db600ac86f808f016200643b4805d011a02a40a080731b7a17d46cf405989b6028419040378066410c0448093002612f4063807b01021e1c4a487ff03b204ac01b893f016500de931803680a312f403f807b002e138400580930112410c028805f10fa1ffc0ec81d5025606b402c80a907f208940d74059835a01c40d98090806700cc2fd402180b20082009c2070bf6022c00b800b0026022404980c7010212f402889488117004c04980c700fe01ec003803912aa0f641f48037812601b404640138026021410380c700f6020405089a122a617ec00384bd09b621fc45b87b71db6437c058802b011e00643b49195000e020438c86c509620162015c08501021d543c880c301160242009c0a7130e023c01e8007006e081c03f807b0102028404e9263002602343b183a7075213dc3ce809103660a5452c81e3108e212441387fd11461ef424e82ef0126022476f84490192075c0c082cb063204c4096851505e208ac0708323005503263de844709ee00f476f8181039e1ed400240c78efe1e0c01b80848187021400386c500b21b2c05880bf05d10076337801c818319ec00e401f8b4e007a05fc45d003d02ee2de801e812b00f46ab408380060252040c083017601fc36086c30016024c066803d010a020403d40bb817e0602040c01f0102001c048807f0d82002c00b80bb006102fe35b807e81031c34041406980d2001c8cc801c80d308bc041800701221e140c080690d8a1b1c02c80b10ec241d43cf808f07220d0491d8841116e448c21590e280d302bc0c08083000e02440108785006201a487188b711be01ac42088c5116602c40cc85ab003a28947b640698102002c00e842b233100860c08091010a008403440bb81e201a6000808e807b00042d8803d00d2060201eccb301621a44303808f012201fc05783410d6e00f43b190e3011a02ec2d580b9196602c43ab860709ee267c03d403d996602c401e807580ea002a05ec00300f102ee3ce87a10d8a102a05cc5d1003d02de2808579223d002e0058b84801f002c007408980160222022c00b008902ce005810c8163002c5c640af801648a2041c00b010502b600583388157002c17640a980160a3a052c00b2361028e00589aa8143002c4ba409d801625ba04dc00b1251026600589ce812b002c1c2409380162d5a048c00b1671023e0058b26811b002c5b2408780162512042c00b173501fe0058ae680f7002c526407980162a1a03bc0e3014d01d6330801c80e7158c00e405980162e6c02c8006801700040054071a036007a037c60d0c5a24cc09f406d87c20072034c763049e01e405c406788460b0c0369080806f00dc00f402d802e0eea005c76d003a19f400380670016029c2928069002e01bc04c802d090d01be30786e1051647a2034c00b0006007433e866b23260f6c540406780ce15b412040678ada0074005847f0755018e14f80a680b31b240c040558cce0072028c3e300390106339801c801f1b14365800e8073133400e401f800216c45b8801d0cfa007a016c60f2496010200fc5b103de2dbc5b8856d16d6007c00e800b0d06010453e401f802e00c456d802d16e6290c01c8b4f003e007201cc33f001200e200fc77f0996007c4aa402987ca0076004805b1d6200740c68b4a803b01d40008ad7169600a400e8b1500820de453d40418c1e18b412a8cfd01de330200ec0410c1e1d2429282490c56492c1ec8b4d147e007459d403b8642171c1ee83b306b100b6005800100a21f6c028802d01a2010412a8192805b0144307802d042e14341ca862a805b00b422d805101a23fcc30787630eda1d1c1a380a10b6a047421d8d5d0ab6021494f8587044601fc01d402d801600b4028852505761d8c307821701e600042a7405180a2018c02a876d000a0cdc0f8405580a21db4005928900090146117800a805b174402887630f420ea4173802d03823822028c21b0c1a099a027c103030d00f63b1804f07e20fdc0208501000208542bb918909a6094401e820900d20cec38f87250d8a040c04c80af22da03a42928090809f1ecc02780010a0200f4034833b1f3a18cc3928f210206026475a404f8e7618aa026cf2100e210fc295403b82364822015c0511f49008e02887aa803717ac0d0805a801f380c5c640038006006c1bc806f00063d4c014866f0d022e2a001c01b00060de40078f530129003e00d837700b6000c1bc8eb122ba2d2a001c01b06ee016c007828d00061de472880228007006c1bc8b4b00062e6c659866f1719000e00d837915ce003c00b8a4d169600c40018b65067e2d5c0448b3909961b0c1ef887700be11f41ec85448007005c018877f00360de4573828d01f22d5c00181810e2a2ce200ec77f12aa44fc0a8401b814a000400e801b00120234594401b8f1200743ba80090afe006a00ec6830039008e7a987770e7a1cec316862b00463dec2da8259207a0fec04d8a5308aa316c81f400f811e1dd402c8379149a023c3ba805906f2028c026800f0076024a007c04d011e1dd402c8379051a003c02a80e303a62e145cd80070d7201ca007c059011e1dd41bc80a30126023c3ba8059144a00c41bc8b6500ee0a34000807b009e) (ReplayFast.packedGroup 4 0x25c0628ff30146026c04c84ed003e060404f8039089635ea016c33f000200f40168024804f009c004805b0af20a6c3164027822e10ba012c5770179005600a807a803b06cc03d401b80fe01a4050803a802b21fc3ed887904920bec27e80348027066c02480a901c60214048804900fe00548718001011e0e5c3aa8f5b0025005636086bd0016005c003400d804e084c01b800d003a0fbc013802500360424081801504aa128a00dc01b006e0fc400e800d07de009c01284ed095612bc32a8277002b0d8400a40378016010400d8006804f009c00d817709d213c4081800d0ece140421a867507e642041644027814e003425584ad016d006e00e801b00ae012c28d401b800200340138767003618341e1401b8002009c00687670786003489a80270ece0074012801707de3b147c184eb06ca040c030807d0035009e00683eb003a0094013827700c5009e012800d0ece00741f883eb007a120c66480a5001606043598605004e086438d8501006e15e402682c0806f0fc485a813d00ce14a2013c00b004a009c14f83d906c6136200ec01d0016030403c401d80de00362bb800d00560fc421a80b1003a01e4021833723fe0004027400d84660032019c055003a2a12006c0b10056005400b801d00aa2a141fb802522ea0032015c0750161))) (q (ReplayFast.packedGroup 3 0x2ac0468029002215645128013044a17e428e80ba8023001c0048095001600a401e80ab0102004403f80471d6e00fc12584f909f60274011883901050046040851e800b0034871802501221e1400f803d000e024c046807f10fe22dc4638841004e060400881cf002a0012008c00d011a024400f85ab017200740084027801a438c04887850726228c00f802f059a02c40cc85ab01ee02e2012c0770061007e01e80ac801b009c0128577003e002c02085010a4e00346608006803f007c013c579014d007e66d80a7004e0644280857700a60cfc09c83ef005a007c20e8115006602c200fc25506ca0d5406b90c5010e) (q (ReplayFast.packedGroup 2 0x21041ba800e8007001c001847f000e0604048803d010a01fc87180088007001c00190e3007a0204058802b0016001c046807f007a02148718081002e487c307803100f6111c00c9077017e21e4049806d00c9002e0c080af008a01aa004c0010d3a023a001c00300f2001c004805b012a002c871803d0102) (ReplayFast.packedGroup 1 0x2d8800d00061c34000801b00090006048807f00061c3401080850efe438c0408001011e1d541cb88b72552)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38850 : (runProg 6 (evenMask 217) (s38850,get4 s38850 0) p38850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h64 h94 h96 h100 h107
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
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
  have good : Claims4 f s38850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R Z4798 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),(R Z5690 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2507,Z7298,Z2507,Z2507⟩⟩,⟨⟨Z188,Z3689,Z188,Z188⟩,⟨Z961,(R (R Z5083 u26 26) u90 90),Z961,Z961⟩,⟨(R Z1950 u46 46),Z6249,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u52 Z2685 52),Z7563,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u71 Z366 71),Z3885,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5266 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6856,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z2872⟩,⟨⟨Z561,Z4344,Z561,Z561⟩,⟨(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R Z5404 u26 26) u90 90),(R (R u28 (R Z1417 u26 26) 28) u32 32),(R (R u28 (R Z1417 u26 26) 28) u32 32)⟩,⟨Z2280,Z7026,Z2280,Z2280⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z794 96),Z4866,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u52 Z1821 52),Z5715,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2561 52),Z7339,(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨Z268,Z3738,Z268,Z268⟩,⟨(R u52 Z980 52),(R Z5131 u100 100),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1995 7),Z6715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2758,Z7675,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4060 u26 26) u78 78) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5322 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2164,Z6887,Z2164,Z2164⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R Z593 u92 92),Z4524,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 Z1584 96),(R Z5446 u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7074,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4942 u26 26) u78 78) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1837 52),Z5788,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2632,Z7388,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),Z3795,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5170,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2032,Z6758,Z2032,Z2032⟩,⟨(R u62 Z2790 62),Z7798,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4240 u86 86),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u57 Z1248 57),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2228 107),Z6912,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4640,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5526 u93 93) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2430,Z7152,Z2430,Z2430⟩,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3642,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5039 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1914,Z5868,Z1914,Z1914⟩,⟨(R u52 Z2669 52),Z7494,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨Z1079,(R (R (R Z5203 u26 26) u86 86) u90 90),Z1079,Z1079⟩,⟨Z2070,Z6795,Z2070,Z2070⟩,Z2852⟩,⟨⟨(R u107 Z535 107),(R (R Z4295 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1381,(R (R Z5378 u26 26) u90 90),Z1381,Z1381⟩,⟨Z2256,Z6959,Z2256,Z2256⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z713 7),Z4766,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R Z5660 u100 100),Z1723,Z1723⟩,⟨Z2461,Z7190,Z2461,Z2461⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3473,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z762,Z4808,Z762,Z762⟩,⟨Z1771,(R Z5694 u100 100),Z1771,Z1771⟩,⟨(R u57 Z2521 57),Z7303,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z192 u100 100),Z3707,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z968,(R (R Z5087 u26 26) u90 90),Z968,Z968⟩,⟨(R Z1973 u118 118),Z6325,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u52 Z2689 52),Z7599,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u71 Z370 71),(R Z3976 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),(R Z5299 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6863,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z2876⟩,⟨⟨(R u28 Z565 28),Z4360,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1464,(R (R Z5408 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2295,Z7047,Z2295,Z2295⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z806 u78 78),(R (R (R Z4905 u26 26) u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1825,Z5739,Z1825,Z1825⟩,⟨Z2596,Z7362,Z2596,Z2596⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3755,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u28 Z984 28),(R Z5135 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2007 71),Z6726,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7712,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z436,(R Z4116 u78 78),Z436,Z436⟩,⟨(R Z1204 u32 32),(R (R Z5326 u26 26) u90 90),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6892,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z597 u92 92),Z4544,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 Z1589 96),(R Z5450 u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2347 u125 125),Z7084,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,(R (R (R Z4948 u26 26) u78 78) u90 90),Z864,Z864⟩,⟨Z1876,Z5845,Z1876,Z1876⟩,⟨Z2656,Z7417,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z320 71),Z3805,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5182,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2038,Z6765,Z2038,Z2038⟩,⟨Z2827,Z7812,Z2827,Z2827⟩⟩,⟨⟨Z499,(R (R Z4256 u26 26) u90 90),Z499,Z499⟩,⟨Z1341,(R (R (R Z5360 u26 26) u90 90) u100 100),Z1341,Z1341⟩,⟨(R u107 Z2234 107),Z6923,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z651 u93 93),Z4696,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1692 65),(R (R Z5531 u93 93) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2434 107),Z7160,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨Z935,(R (R (R Z5057 u26 26) u86 86) u90 90),Z935,Z935⟩,⟨Z1922,Z5872,Z1922,Z1922⟩,⟨(R u52 Z2673 52),Z7508,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3873,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1086,(R (R (R Z5207 u26 26) u86 86) u90 90),Z1086,Z1086⟩,⟨(R Z2077 u100 100),Z6805,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2856⟩,⟨⟨Z547,(R (R Z4302 u26 26) u90 90),Z547,Z547⟩,⟨Z1387,(R (R Z5390 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2260,Z6975,Z2260,Z2260⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z720 7),(R (R Z4784 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R Z5666 u100 100),Z1735,Z1735⟩,⟨(R (R Z2477 u46 46) u64 64),Z7209,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z776,(R Z4839 u100 100),Z776,Z776⟩,⟨(R Z1789 u43 43),(R Z5698 u100 100),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2541 121),Z7314,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3713,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z972 28),Z5097,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1977,Z6469,Z1977,Z1977⟩,⟨Z2719,Z7620,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z392 1),(R Z4004 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),(R Z5310 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),Z6870,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u52 Z2885 52)⟩,⟨⟨Z576,(R Z4484 u100 100),Z576,Z576⟩,⟨Z1553,(R (R Z5412 u26 26) u90 90),Z1553,Z1553⟩,⟨(R Z2316 u46 46),Z7059,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4916 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z5750,Z1829,Z1829⟩,⟨(R (R Z2611 u118 118) u122 122),Z7366,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z3759,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5142,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u71 Z2016 71),Z6734,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2774 62),Z7722,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z458,(R (R Z4128 u26 26) u90 90),Z458,Z458⟩,⟨Z1215,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1215,Z1215⟩,⟨(R u107 Z2217 107),Z6896,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u57 Z2943 57)⟩,⟨⟨Z605,Z4568,Z605,Z605⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5461,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2405,Z7110,Z2405,Z2405⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z887,(R (R Z4992 u78 78) u100 100),Z887,Z887⟩,⟨Z1897,Z5854,Z1897,Z1897⟩,⟨(R Z2660 u116 116),Z7462,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3823,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1046,Z5188,Z1046,Z1046⟩,⟨Z2047,Z6772,Z2047,Z2047⟩,⟨Z2836,Z7834,Z2836,Z2836⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z4268 u26 26) u90 90) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u28 Z1349 28),(R (R Z5368 u26 26) u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u107 Z2238 107),Z6928,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u57 Z3022 57)⟩,⟨⟨Z663,Z4728,Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z5576 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2439 107),Z7175,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3384⟩⟩,⟨⟨⟨Z162,Z3663,Z162,Z162⟩,⟨Z942,(R Z5067 u86 86),Z942,Z942⟩,⟨Z1928,Z6029,Z1928,Z1928⟩,⟨(R u52 Z2677 52),Z7521,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z342 7),Z3877,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1100 u30 30),(R (R Z5250 u86 86) u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2081 u100 100),Z6814,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2860⟩,⟨⟨(R u28 Z552 28),(R (R Z4306 u26 26) u90 90),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1391 u92 92),(R (R Z5395 u26 26) u90 90),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2265 u43 43),Z6988,(R Z2265 u43 43),(R Z2265 u43 43)⟩,(R u28 Z3081 28)⟩,⟨⟨(R u71 Z733 71),(R (R Z4789 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,(R Z5671 u100 100),Z1755,Z1755⟩,⟨Z2487,Z7242,Z2487,Z2487⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z783 u32 32),(R Z4846 u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u107 Z1808 107),(R Z5702 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2548 121),Z7328,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3732,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z976,(R Z5113 u93 93),Z976,Z976⟩,⟨(R u7 Z1987 7),Z6511,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2741,Z7661,Z2741,Z2741⟩⟩,⟨⟨(R u65 Z418 65),Z4036,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R Z5317 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2157 u46 46),Z6880,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z2902 u64 64)⟩,⟨⟨Z583,(R Z4500 u100 100),Z583,Z583⟩,⟨(R Z1574 u32 32),(R (R Z5416 u26 26) u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2332,Z7064,Z2332,Z2332⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4925 u78 78) u86 86) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z5773,Z1833,Z1833⟩,⟨(R u52 Z2618 52),Z7383,(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3778,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z999,Z5153,Z999,Z999⟩,⟨(R u71 Z2022 71),Z6743,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2783 62),Z7782,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z470,(R (R (R Z4191 u26 26) u86 86) u90 90),Z470,Z470⟩,⟨Z1227,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1227,Z1227⟩,⟨(R u107 Z2223 107),Z6901,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u57 Z2948 57)⟩,⟨⟨Z620,Z4588,Z620,Z620⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5506,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R Z2426 u43 43),Z7124,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4999 u78 78) u100 100),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1902,Z5860,Z1902,Z1902⟩,⟨(R Z2664 u116 116),Z7476,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3830,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1072 u86 86),(R (R (R Z5197 u26 26) u86 86) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2055,Z6780,Z2055,Z2055⟩,Z2848⟩,⟨⟨(R u107 Z526 107),(R (R Z4288 u26 26) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1359,(R (R Z5374 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2242,Z6941,Z2242,Z2242⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4754 u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,(R Z5655 u100 100),Z1712,Z1712⟩,⟨(R u107 Z2446 107),Z7182,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3390⟩⟩,⟨⟨⟨Z166,Z3675,Z166,Z166⟩,⟨Z948,(R (R (R Z5074 u26 26) u90 90) u93 93),Z948,Z948⟩,⟨Z1937,Z6079,Z1937,Z1937⟩,⟨(R u52 Z2681 52),Z7546,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u71 Z362 71),Z3881,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z5256 u86 86) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z6833,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z2865⟩,⟨⟨(R u28 Z556 28),(R Z4322 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1403 28),(R (R Z5399 u26 26) u90 90),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u107 Z2272 107),Z7021,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z742 71),(R (R Z4794 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u100 100),(R Z5684 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7267,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),(R Z4801 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z5691 u100 100),Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z7299,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z189 u100 100),Z3691,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z964,(R (R Z5084 u26 26) u90 90),Z964,Z964⟩,⟨Z1951,Z6269,Z1951,Z1951⟩,⟨(R u52 Z2686 52),Z7572,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u71 Z367 71),Z3886,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),(R Z5275 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z6857,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2873⟩,⟨⟨(R u28 Z562 28),Z4348,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5405 u26 26) u90 90),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2281,Z7027,Z2281,Z2281⟩,(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3522,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z801 96),Z4878,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1822,Z5730,Z1822,Z1822⟩,⟨(R u52 Z2563 52),Z7346,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z269,Z3739,Z269,Z269⟩,⟨(R u28 Z981 28),(R Z5132 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1996 7),Z6716,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2761,Z7677,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),(R Z4064 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,(R (R Z5323 u26 26) u90 90),Z1186,Z1186⟩,⟨Z2171,Z6888,Z2171,Z2171⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z594,Z4532,Z594,Z594⟩,⟨(R u96 Z1585 96),(R Z5447 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7076,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4944 u26 26) u78 78) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1838 52),Z5830,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2651,Z7394,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z317 7),Z3799,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1019 u116 116),Z5173,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2033,Z6759,Z2033,Z2033⟩,⟨(R u62 Z2792 62),Z7799,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4244 u86 86),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u121 Z1276 121),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2230 107),Z6913,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z647 u78 78),Z4648,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1678 1),(R (R Z5528 u93 93) u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2431,Z7154,Z2431,Z2431⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3644,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5045 u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1919,Z5869,Z1919,Z1919⟩,⟨(R u52 Z2670 52),Z7495,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1080,(R (R (R Z5204 u26 26) u86 86) u90 90),Z1080,Z1080⟩,⟨Z2071,Z6799,Z2071,Z2071⟩,Z2853⟩,⟨⟨(R u107 Z538 107),(R (R Z4296 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1384,(R (R Z5379 u26 26) u90 90),Z1384,Z1384⟩,⟨Z2257,Z6964,Z2257,Z2257⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u7 Z714 7),Z4767,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R Z5661 u100 100),Z1724,Z1724⟩,⟨Z2463,Z7196,Z2463,Z2463⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3475,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z769,Z4810,Z769,Z769⟩,⟨Z1777,(R Z5695 u100 100),Z1777,Z1777⟩,⟨Z2530,Z7307,Z2530,Z2530⟩⟩,⟨⟨Z194,Z3708,Z194,Z194⟩,⟨Z969,(R Z5088 u93 93),Z969,Z969⟩,⟨(R (R Z1974 u110 110) u118 118),Z6327,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u52 Z2690 52),Z7606,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨Z386,Z3980,Z386,Z386⟩,⟨(R u7 Z1149 7),(R Z5301 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6864,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z2877⟩,⟨⟨(R u28 Z566 28),(R Z4420 u93 93),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1469 u30 30),(R (R Z5409 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2308,Z7048,Z2308,Z2308⟩,Z3228⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z4906 u78 78),Z811,Z811⟩,⟨(R u52 Z1826 52),Z5740,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7363,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z295 u78 78),Z3756,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5136 u100 100),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u71 Z2010 71),Z6731,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7718,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z440,(R Z4120 u78 78),Z440,Z440⟩,⟨Z1205,(R (R (R (R Z5328 u26 26) u90 90) u93 93) u100 100),Z1205,Z1205⟩,⟨(R Z2186 u122 122),Z6893,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z598 u92 92),Z4548,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1597,(R Z5451 u100 100),Z1597,Z1597⟩,⟨Z2401,Z7089,Z2401,Z2401⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z871,(R (R (R Z4949 u26 26) u78 78) u90 90),Z871,Z871⟩,⟨Z1879,Z5848,Z1879,Z1879⟩,⟨Z2657,Z7428,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),Z3806,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,Z5184,Z1023,Z1023⟩,⟨Z2041,Z6767,Z2041,Z2041⟩,⟨Z2830,Z7814,Z2830,Z2830⟩⟩,⟨⟨Z514,(R (R (R Z4259 u26 26) u90 90) u93 93),Z514,Z514⟩,⟨(R u28 Z1343 28),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u107 Z2235 107),Z6924,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z653,Z4712,Z653,Z653⟩,⟨(R u65 Z1694 65),(R Z5544 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,Z7163,Z2435,Z2435⟩,Z3376⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,⟨Z938,(R (R Z5061 u86 86) u100 100),Z938,Z938⟩,⟨Z1923,Z5981,Z1923,Z1923⟩,⟨(R u52 Z2674 52),Z7515,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3874,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,(R (R Z5210 u86 86) u100 100),Z1088,Z1088⟩,⟨(R Z2078 u100 100),Z6807,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2857⟩,⟨⟨Z548,(R (R Z4303 u26 26) u90 90),Z548,Z548⟩,⟨(R Z1388 u92 92),(R (R Z5391 u26 26) u90 90),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2261,Z6976,Z2261,Z2261⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4785 u26 26) u90 90) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,(R Z5667 u100 100),Z1743,Z1743⟩,⟨(R (R Z2478 u46 46) u64 64),Z7221,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z779 u32 32),(R Z4842 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1790 u43 43),(R Z5699 u100 100),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2542 121),Z7316,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3715,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z973,Z5100,Z973,Z973⟩,⟨(R u7 Z1981 7),Z6471,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2725,Z7637,Z2725,Z2725⟩⟩,⟨⟨(R u1 Z398 1),Z4021,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6871,Z2136,Z2136⟩,Z2888⟩,⟨⟨Z577,(R Z4485 u100 100),Z577,Z577⟩,⟨Z1564,(R (R Z5413 u26 26) u90 90),Z1564,Z1564⟩,⟨(R Z2318 u46 46),Z7060,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),(R Z4917 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u52 Z1830 52),Z5764,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7373,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3762,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u52 Z989 52),Z5143,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2018 71),Z6736,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2777 62),Z7770,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4144 u100 100),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u96 Z1217 96),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2219 107),Z6897,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u57 Z2945 57)⟩,⟨⟨Z609,Z4572,Z609,Z609⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5466,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2411,Z7112,Z2411,Z2411⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z888 u26 26),(R (R Z4996 u78 78) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1898,Z5855,Z1898,Z1898⟩,⟨(R Z2661 u116 116),Z7468,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3824,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1047,(R (R (R Z5193 u26 26) u86 86) u90 90),Z1047,Z1047⟩,⟨Z2052,Z6773,Z2052,Z2052⟩,⟨Z2838,Z7836,Z2838,Z2838⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4272 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u28 Z1350 28),(R (R Z5369 u26 26) u90 90),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u107 Z2239 107),Z6934,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4735 u26 26) u78 78) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5581 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2440 107),Z7176,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3385⟩⟩,⟨⟨⟨Z163,Z3665,Z163,Z163⟩,⟨Z943,(R Z5068 u86 86),Z943,Z943⟩,⟨Z1930,Z6031,Z1930,Z1930⟩,⟨(R u52 Z2678 52),Z7533,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z343 7),Z3878,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1101 u30 30),(R (R Z5253 u86 86) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2082 u100 100),Z6818,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2862⟩,⟨⟨Z553,(R (R Z4307 u26 26) u90 90),Z553,Z553⟩,⟨(R Z1392 u92 92),(R (R Z5396 u26 26) u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2267 u43 43),Z7003,(R Z2267 u43 43),(R Z2267 u43 43)⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R u71 Z736 71),(R (R Z4791 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,(R Z5681 u100 100),Z1756,Z1756⟩,⟨Z2489,Z7244,Z2489,Z2489⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z784 u32 32),(R Z4847 u100 100),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1814 u100 100),(R Z5703 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2550 121),Z7331,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3733,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 Z977 52),(R Z5127 u100 100),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1990 7),Z6577,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2743,Z7667,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z421 65),Z4048,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R (R Z5319 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2159 u46 46),Z6884,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z2914⟩,⟨⟨Z585,(R Z4504 u100 100),Z585,Z585⟩,⟨(R Z1577 u32 32),(R (R Z5417 u26 26) u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2334,Z7067,Z2334,Z2334⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3583,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z4935 u78 78) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1834 52),Z5777,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2619 52),Z7384,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z310 7),Z3780,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1002,Z5155,Z1002,Z1002⟩,⟨(R u71 Z2023 71),Z6744,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2786 62),Z7783,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z481,(R (R (R Z4192 u26 26) u86 86) u90 90),Z481,Z481⟩,⟨(R u96 Z1228 96),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2224 107),Z6905,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u121 Z2955 121)⟩,⟨⟨Z621,Z4624,Z621,Z621⟩,⟨Z1659,(R (R Z5522 u93 93) u100 100),Z1659,Z1659⟩,⟨(R Z2427 u43 43),Z7139,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z5000 u78 78) u100 100),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1903,Z5863,Z1903,Z1903⟩,⟨Z2665,Z7478,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),Z3833,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z5200 u26 26) u86 86) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2058,Z6787,Z2058,Z2058⟩,Z2849⟩,⟨⟨(R u107 Z529 107),(R (R Z4291 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1367,(R (R Z5375 u26 26) u90 90),Z1367,Z1367⟩,⟨Z2253,Z6942,Z2253,Z2253⟩,(R u121 Z3046 121)⟩,⟨⟨Z705,(R Z4756 u100 100),Z705,Z705⟩,⟨Z1715,(R Z5656 u100 100),Z1715,Z1715⟩,⟨Z2451,Z7184,Z2451,Z2451⟩,Z3412⟩⟩,⟨⟨⟨Z179,Z3677,Z179,Z179⟩,⟨Z950,(R (R (R Z5076 u26 26) u90 90) u100 100),Z950,Z950⟩,⟨(R Z1945 u46 46),Z6083,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u52 Z2682 52),Z7552,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u71 Z363 71),Z3882,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R Z5262 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),Z6838,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2866⟩,⟨⟨Z557,(R Z4324 u100 100),Z557,Z557⟩,⟨(R u28 Z1404 28),(R (R Z5400 u26 26) u90 90),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u107 Z2274 107),Z7022,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨(R u71 Z745 71),(R (R Z4795 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u100 100),(R Z5685 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7278,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,Z4803,Z754,Z754⟩,⟨Z1766,(R Z5692 u100 100),Z1766,Z1766⟩,⟨(R u57 Z2512 57),Z7301,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z190 u100 100),Z3694,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z966,(R (R Z5085 u26 26) u90 90),Z966,Z966⟩,⟨Z1963,Z6271,Z1963,Z1963⟩,⟨(R u52 Z2687 52),Z7581,(R u52 Z2687 52),(R u52 Z2687 52)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3910 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R Z5290 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6858,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2874⟩,⟨⟨(R u28 Z563 28),Z4352,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R Z5406 u26 26) u90 90),(R (R u28 (R Z1420 u26 26) 28) u32 32),(R (R u28 (R Z1420 u26 26) 28) u32 32)⟩,⟨Z2284,Z7038,Z2284,Z2284⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z803 96),Z4887,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1823,Z5735,Z1823,Z1823⟩,⟨(R u52 Z2576 52),Z7347,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z270,Z3741,Z270,Z270⟩,⟨Z982,(R Z5133 u100 100),Z982,Z982⟩,⟨(R u7 Z1997 7),Z6723,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2764,Z7699,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4076 u78 78) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1195,(R (R Z5324 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2177,Z6889,Z2177,Z2177⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R Z595 u92 92),Z4540,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 Z1586 96),(R Z5448 u100 100),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7077,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4946 u26 26) u78 78) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1840,Z5833,Z1840,Z1840⟩,⟨Z2652,Z7398,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z318 71),Z3800,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5178,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2035,Z6760,Z2035,Z2035⟩,⟨Z2825,Z7803,Z2825,Z2825⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4248 u86 86),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u121 Z1277 121),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2232 107),Z6919,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4672,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1680,(R (R Z5529 u93 93) u100 100),Z1680,Z1680⟩,⟨(R u107 Z2432 107),Z7158,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3645,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5049 u78 78),Z917,Z917⟩,⟨Z1920,Z5870,Z1920,Z1920⟩,⟨(R u52 Z2671 52),Z7496,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,(R (R (R Z5205 u26 26) u86 86) u90 90),Z1082,Z1082⟩,⟨Z2072,Z6800,Z2072,Z2072⟩,Z2854⟩,⟨⟨Z540,(R (R Z4298 u26 26) u90 90),Z540,Z540⟩,⟨Z1385,(R (R Z5380 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2258,Z6965,Z2258,Z2258⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4768 u26 26) u86 86) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z5664 u100 100),Z1726,Z1726⟩,⟨Z2472,Z7197,Z2472,Z2472⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,Z4811,Z771,Z771⟩,⟨(R Z1787 u43 43),(R Z5696 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2535 121),Z7311,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3710,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z970,(R Z5090 u100 100),Z970,Z970⟩,⟨(R (R Z1975 u110 110) u118 118),Z6449,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u52 Z2691 52),Z7618,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨Z387,(R (R Z3988 u26 26) u90 90),Z387,Z387⟩,⟨(R u71 Z1158 71),(R Z5307 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6865,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z2878⟩,⟨⟨Z573,(R Z4472 u100 100),Z573,Z573⟩,⟨(R Z1470 u30 30),(R (R Z5410 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2310,Z7049,Z2310,Z2310⟩,Z3231⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R (R Z4907 u78 78) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z5741,Z1827,Z1827⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7364,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3757,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u52 Z986 52),(R Z5137 u100 100),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u71 Z2012 71),Z6732,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7719,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z447,(R (R Z4126 u26 26) u90 90),Z447,Z447⟩,⟨(R Z1207 u32 32),(R (R (R Z5330 u26 26) u90 90) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6894,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u57 Z2940 57)⟩,⟨⟨Z599,Z4552,Z599,Z599⟩,⟨Z1598,(R Z5452 u100 100),Z1598,Z1598⟩,⟨Z2403,Z7101,Z2403,Z2403⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3606,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z877,(R (R (R Z4950 u26 26) u78 78) u90 90),Z877,Z877⟩,⟨Z1894,Z5850,Z1894,Z1894⟩,⟨Z2658,Z7438,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z3818,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1032,Z5185,Z1032,Z1032⟩,⟨Z2042,Z6768,Z2042,Z2042⟩,⟨Z2831,Z7823,Z2831,Z2831⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4260 u26 26) u90 90) u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u28 Z1346 28),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u107 Z2236 107),Z6926,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z654,Z4720,Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z5549 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2437,Z7173,Z2437,Z2437⟩,Z3378⟩⟩,⟨⟨⟨Z159,Z3653,Z159,Z159⟩,⟨Z940,(R Z5063 u86 86),Z940,Z940⟩,⟨Z1924,Z6005,Z1924,Z1924⟩,⟨(R u52 Z2675 52),Z7516,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1092,(R (R Z5233 u86 86) u93 93),Z1092,Z1092⟩,⟨(R Z2079 u100 100),Z6812,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2858⟩,⟨⟨(R u28 Z549 28),(R (R Z4304 u26 26) u90 90),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1389 u92 92),(R (R Z5393 u26 26) u90 90),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2262,Z6978,Z2262,Z2262⟩,Z3071⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4787 u26 26) u90 90) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z5668 u100 100),Z1744,Z1744⟩,⟨(R (R Z2480 u46 46) u64 64),Z7232,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,(R Z4843 u100 100),Z780,Z780⟩,⟨(R Z1791 u43 43),(R Z5700 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2544 121),Z7320,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3727,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z974 52),(R Z5105 u93 93),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1984 7),Z6473,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,Z7639,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z405 1),Z4023,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,Z6873,Z2145,Z2145⟩,(R u52 Z2890 52)⟩,⟨⟨Z579,(R Z4487 u100 100),Z579,Z579⟩,⟨Z1565,(R (R Z5414 u26 26) u90 90),Z1565,Z1565⟩,⟨(R Z2319 u46 46),Z7062,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z4919 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z5770,Z1831,Z1831⟩,⟨Z2613,Z7377,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z3763,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u52 (R u28 Z990 28) 52),Z5146,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u71 Z2019 71),Z6737,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2780 62),Z7772,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z462,Z4177,Z462,Z462⟩,⟨(R u96 Z1225 96),(R (R (R Z5336 u26 26) u90 90) u93 93),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u107 Z2220 107),Z6898,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u57 Z2946 57)⟩,⟨⟨Z611,Z4576,Z611,Z611⟩,⟨(R u96 Z1640 96),Z5471,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2415,Z7114,Z2415,Z2415⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3611,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,(R (R Z4997 u78 78) u100 100),Z894,Z894⟩,⟨Z1899,Z5857,Z1899,Z1899⟩,⟨(R Z2662 u116 116),Z7474,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3825,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1049,(R (R (R (R Z5194 u26 26) u86 86) u90 90) u93 93),Z1049,Z1049⟩,⟨Z2053,Z6775,Z2053,Z2053⟩,Z2839⟩,⟨⟨(R u107 Z523 107),(R (R Z4276 u26 26) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1352,(R (R Z5370 u26 26) u90 90),Z1352,Z1352⟩,⟨(R u107 Z2240 107),Z6938,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4749 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5582 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2443,Z7177,Z2443,Z2443⟩,Z3386⟩⟩,⟨⟨⟨Z164,Z3670,Z164,Z164⟩,⟨Z945,(R Z5071 u86 86),Z945,Z945⟩,⟨Z1931,Z6041,Z1931,Z1931⟩,⟨(R u52 Z2679 52),Z7535,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3879,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1102 u30 30),(R (R Z5254 u86 86) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z6823,Z2083,Z2083⟩,Z2863⟩,⟨⟨(R u28 Z554 28),(R (R Z4308 u26 26) u90 90),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1393,(R (R Z5397 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u107 Z2269 107),Z7010,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z739 71),(R (R Z4792 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R Z5682 u100 100),Z1757,Z1757⟩,⟨Z2498,Z7259,Z2498,Z2498⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z790 96),Z4857,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1819,(R Z5705 u100 100),Z1819,Z1819⟩,⟨(R u121 Z2551 121),Z7336,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨(R u28 Z978 28),(R Z5128 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1992 7),Z6579,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2744,Z7673,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z422 65),(R Z4052 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R (R Z5320 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2161 u46 46),Z6885,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨⟨Z587,(R Z4512 u100 100),Z587,Z587⟩,⟨(R Z1578 u32 32),(R Z5443 u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2336,Z7070,Z2336,Z2336⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4937 u26 26) u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1835 52),Z5779,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2620 52),Z7385,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3782,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1008,Z5156,Z1008,Z1008⟩,⟨Z2030,Z6748,Z2030,Z2030⟩,⟨(R u62 Z2787 62),Z7784,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4232 u86 86),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1231 u86 86),(R (R (R Z5353 u26 26) u90 90) u100 100),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u107 Z2225 107),Z6909,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u121 Z2956 121)⟩,⟨⟨Z623,Z4628,Z623,Z623⟩,⟨(R u1 Z1663 1),(R (R Z5524 u93 93) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2428 107),Z7141,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z913 u86 86),(R Z5019 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1905,Z5864,Z1905,Z1905⟩,⟨(R u52 Z2667 52),Z7479,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5201 u26 26) u86 86) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2059,Z6789,Z2059,Z2059⟩,Z2850⟩,⟨⟨Z531,(R (R Z4292 u26 26) u90 90),Z531,Z531⟩,⟨Z1378,(R (R Z5376 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2254,Z6953,Z2254,Z2254⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z707 7),Z4762,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1717,(R Z5657 u100 100),Z1717,Z1717⟩,⟨Z2454,Z7185,Z2454,Z2454⟩,Z3413⟩⟩,⟨⟨⟨Z181,Z3679,Z181,Z181⟩,⟨Z952,(R (R Z5080 u26 26) u90 90),Z952,Z952⟩,⟨(R Z1948 u46 46),Z6169,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u52 Z2683 52),Z7553,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z364 71),Z3883,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),(R Z5264 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z6850,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2868⟩,⟨⟨(R u28 Z558 28),Z4332,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1414 28),(R (R Z5401 u26 26) u90 90),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u107 Z2275 107),Z7023,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z746 71),(R (R Z4796 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u100 100),(R Z5687 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2505 u128 128),Z7283,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z4806,Z758,Z758⟩,⟨Z1768,(R Z5693 u100 100),Z1768,Z1768⟩,⟨(R u57 Z2518 57),Z7302,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z191 u100 100),Z3696,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z967,(R (R Z5086 u26 26) u90 90),Z967,Z967⟩,⟨(R (R Z1971 u110 110) u118 118),Z6301,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u52 Z2688 52),Z7582,(R u52 Z2688 52),(R u52 Z2688 52)⟩⟩,⟨⟨(R u71 Z369 71),(R Z3927 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R Z5295 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6859,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2875⟩,⟨⟨Z564,Z4356,Z564,Z564⟩,⟨Z1461,(R (R Z5407 u26 26) u90 90),Z1461,Z1461⟩,⟨(R Z2294 u100 100),Z7041,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z804 96),Z4903,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u52 Z1824 52),Z5736,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2585,Z7349,Z2585,Z2585⟩⟩,⟨⟨Z286,Z3754,Z286,Z286⟩,⟨(R u52 Z983 52),(R Z5134 u100 100),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1998,Z6725,Z1998,Z1998⟩,⟨(R (R Z2766 u118 118) u125 125),Z7706,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4108 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u32 32),(R (R Z5325 u26 26) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6890,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u57 Z2933 57)⟩,⟨⟨(R Z596 u92 92),Z4541,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 Z1588 96),(R Z5449 u100 100),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7078,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,(R (R (R Z4947 u26 26) u78 78) u90 90),Z859,Z859⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨Z2655,Z7405,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z3801,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5181,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2036,Z6764,Z2036,Z2036⟩,⟨Z2826,Z7808,Z2826,Z2826⟩⟩,⟨⟨Z493,(R (R Z4255 u26 26) u90 90),Z493,Z493⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5359 u26 26) u90 90) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2233 107),Z6920,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4680,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z5530 u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2433 107),Z7159,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3647,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,(R Z5054 u78 78),Z924,Z924⟩,⟨Z1921,Z5871,Z1921,Z1921⟩,⟨(R u52 Z2672 52),Z7506,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1083,(R (R (R Z5206 u26 26) u86 86) u90 90),Z1083,Z1083⟩,⟨Z2076,Z6801,Z2076,Z2076⟩,Z2855⟩,⟨⟨Z546,(R (R Z4300 u26 26) u90 90),Z546,Z546⟩,⟨Z1386,(R (R Z5381 u26 26) u90 90),Z1386,Z1386⟩,⟨Z2259,Z6970,Z2259,Z2259⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z719 7),(R Z4782 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5665 u100 100),Z1729,Z1729⟩,⟨(R (R Z2475 u46 46) u64 64),Z7198,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z773,(R Z4824 u93 93),Z773,Z773⟩,⟨Z1788,(R Z5697 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2538 121),Z7313,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3712,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,Z5092,Z971,Z971⟩,⟨(R (R Z1976 u110 110) u118 118),Z6465,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u52 Z2692 52),Z7619,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3992,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),(R Z5308 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),Z6869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u52 Z2884 52)⟩,⟨⟨Z574,(R Z4476 u100 100),Z574,Z574⟩,⟨(R Z1472 u30 30),(R (R Z5411 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2313,Z7056,Z2313,Z2313⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z35,Z3548,Z35,Z35⟩,⟨(R u1 Z817 1),(R (R Z4909 u78 78) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1828 52),Z5747,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7365,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3758,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u28 Z987 28),Z5138,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2013 71),Z6733,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2771 u125 125),Z7720,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z453,(R (R Z4127 u26 26) u90 90),Z453,Z453⟩,⟨(R u96 Z1213 96),(R (R (R Z5332 u26 26) u90 90) u93 93),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u107 Z2216 107),Z6895,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u57 Z2942 57)⟩,⟨⟨Z602,Z4560,Z602,Z602⟩,⟨(R Z1605 u93 93),(R Z5453 u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2404,Z7103,Z2404,Z2404⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3608,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u26 26),(R (R Z4954 u78 78) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1895,Z5852,Z1895,Z1895⟩,⟨Z2659,Z7455,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z324 71),Z3822,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1044,Z5186,Z1044,Z1044⟩,⟨Z2044,Z6770,Z2044,Z2044⟩,⟨Z2833,Z7833,Z2833,Z2833⟩⟩,⟨⟨(R Z517 u43 43),(R (R (R Z4266 u26 26) u90 90) u100 100),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u28 Z1347 28),(R (R Z5365 u26 26) u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u107 Z2237 107),Z6927,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u57 Z3019 57)⟩,⟨⟨Z657,Z4724,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5564 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2438 107),Z7174,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3382⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,⟨Z941,(R Z5066 u86 86),Z941,Z941⟩,⟨Z1925,Z6007,Z1925,Z1925⟩,⟨(R u52 Z2676 52),Z7518,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3876,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1098 u30 30),(R (R Z5248 u86 86) u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2080,Z6813,Z2080,Z2080⟩,Z2859⟩,⟨⟨Z551,(R (R Z4305 u26 26) u90 90),Z551,Z551⟩,⟨(R Z1390 u92 92),(R (R Z5394 u26 26) u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2264 u43 43),Z6986,(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R u52 Z3079 52)⟩,⟨⟨(R u7 Z725 7),(R (R Z4788 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z5670 u100 100),Z1746,Z1746⟩,⟨Z2485,Z7234,Z2485,Z2485⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z782 u32 32),(R Z4844 u100 100),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u107 Z1805 107),(R Z5701 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2547 121),Z7326,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3729,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z975 28),(R Z5110 u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1986 7),Z6509,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2740,Z7654,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z415 65),Z4032,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R (R Z5316 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z6874,Z2151,Z2151⟩,(R u52 Z2897 52)⟩,⟨⟨Z581,(R Z4494 u100 100),Z581,Z581⟩,⟨Z1566,(R (R Z5415 u26 26) u90 90),Z1566,Z1566⟩,⟨(R Z2320 u46 46),Z7063,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3254⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R (R (R (R Z4921 u26 26) u78 78) u86 86) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1832 52),Z5772,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2617 52),Z7379,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3773,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z997,Z5151,Z997,Z997⟩,⟨(R u71 Z2021 71),Z6742,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2781 62),Z7776,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z464 u26 26),Z4179,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u96 Z1226 96),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2222 107),Z6900,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u57 Z2947 57)⟩,⟨⟨Z615,Z4580,Z615,Z615⟩,⟨(R u96 (R u94 Z1646 94) 96),Z5492,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R Z2423 u43 43),Z7122,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3612,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,(R (R Z4998 u78 78) u100 100),Z906,Z906⟩,⟨Z1900,Z5858,Z1900,Z1900⟩,⟨(R Z2663 u116 116),Z7475,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3829,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R (R Z5196 u26 26) u86 86) u90 90) u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2054,Z6779,Z2054,Z2054⟩,Z2842⟩,⟨⟨Z525,(R (R Z4284 u26 26) u90 90),Z525,Z525⟩,⟨Z1358,(R (R Z5371 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u107 Z2241 107),Z6940,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4752 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5586 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2444 107),Z7181,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3388⟩⟩,⟨⟨⟨Z165,Z3671,Z165,Z165⟩,⟨Z947,(R (R Z5073 u26 26) u90 90),Z947,Z947⟩,⟨Z1934,Z6077,Z1934,Z1934⟩,⟨(R u52 Z2680 52),Z7540,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z361 71),Z3880,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R (R Z5255 u86 86) u100 100),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6825,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2864⟩,⟨⟨Z555,(R (R Z4312 u26 26) u90 90),Z555,Z555⟩,⟨(R u28 Z1402 28),(R (R Z5398 u26 26) u90 90),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u107 Z2271 107),Z7016,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),(R (R Z4793 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,(R Z5683 u100 100),Z1758,Z1758⟩,⟨(R (R Z2501 u110 110) u128 128),Z7266,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,Z4861,Z791,Z791⟩,⟨Z1820,(R Z5707 u100 100),Z1820,Z1820⟩,⟨Z2560,Z7337,Z2560,Z2560⟩⟩,⟨⟨Z267,Z3737,Z267,Z267⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5130 u100 100),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u7 Z1993 7),Z6713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2757,Z7674,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4059 u26 26) u78 78) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R (R Z5321 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2162 u46 46),Z6886,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨Z590,Z4516,Z590,Z590⟩,⟨Z1579,(R Z5444 u100 100),Z1579,Z1579⟩,⟨Z2339,Z7073,Z2339,Z2339⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3586,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R (R (R (R Z4940 u26 26) u78 78) u90 90) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,Z5784,Z1836,Z1836⟩,⟨(R u52 Z2623 52),Z7387,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3793,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1017 u92 92),Z5167,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2031,Z6749,Z2031,Z2031⟩,⟨(R u62 Z2789 62),Z7786,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4236 u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1235,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1235,Z1235⟩,⟨(R u107 Z2226 107),Z6911,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u121 Z2957 121)⟩,⟨⟨Z625,Z4636,Z625,Z625⟩,⟨(R u1 Z1666 1),(R (R Z5525 u93 93) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z7148,Z2429,Z2429⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z914 u90 90),(R Z5031 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1911,Z5866,Z1911,Z1911⟩,⟨(R u52 Z2668 52),Z7490,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3839,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1077,(R (R (R Z5202 u26 26) u86 86) u90 90),Z1077,Z1077⟩,⟨Z2064,Z6793,Z2064,Z2064⟩,Z2851⟩,⟨⟨(R u107 Z532 107),(R (R Z4294 u26 26) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1379,(R (R Z5377 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2255,Z6955,Z2255,Z2255⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z710 7),Z4763,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,(R Z5658 u100 100),Z1720,Z1720⟩,⟨Z2459,Z7187,Z2459,Z2459⟩,Z3415⟩⟩,⟨⟨⟨Z184,Z3682,Z184,Z184⟩,⟨Z958,(R (R Z5082 u26 26) u90 90),Z958,Z958⟩,⟨(R Z1949 u46 46),Z6245,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u52 Z2684 52),Z7561,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u71 Z365 71),Z3884,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R Z5265 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),Z6852,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2869⟩,⟨⟨(R u28 Z560 28),Z4340,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R Z5403 u26 26) u90 90),(R (R u28 (R Z1415 u26 26) 28) u32 32),(R (R u28 (R Z1415 u26 26) 28) u32 32)⟩,⟨(R u107 Z2278 107),Z7024,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z748 71),(R (R Z4797 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),(R Z5689 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7295,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38850 ok38850)
