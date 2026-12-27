import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s15765 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1053965465221333044) (lf 548869) (lf 548869)) (lf 4228243499) (lf 140202833862815) (lf 9060401196)) (node (node (lf 112159850864778) (lf 112157031841868) (lf 112159850864778) (lf 112159850864778)) (lf 1564735) (lf 1958097) (lf 1144030862913814612)) (node (node (lf 819742003734659206) (lf 5534689829625983565832) (lf 819742003734659206) (lf 819742003734659206)) (lf 1777801) (lf 3195163) (lf 6711361564)) (node (node (lf 1318945) (lf 6272631656766815633428) (lf 1318945) (lf 1318945)) (lf 5839167571) (lf 3391835) (lf 116556286296108))) (node (node (node (lf 1597579) (lf 1053942375476838454) (lf 1597579) (lf 1597579)) (lf 3288719405) (lf 123709958062240) (lf 6845530123)) (node (node (lf 1695903) (lf 1008922872817385556) (lf 1695903) (lf 1695903)) (lf 12819308705) (lf 1859763) (lf 123154362826848)) (node (node (lf 3825475605) (lf 6493992579054663139336) (lf 3825475605) (lf 3825475605)) (lf 44535388921925) (lf 3375413) (lf 139646433148956)) (node (node (lf 8338730055520019054755) (lf 7231862349700968775702) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 119311307415701) (lf 3359083) (lf 128649974825004))) (node (node (node (lf 13221601413) (lf 1008906380142968886) (lf 13221601413) (lf 13221601413)) (lf 31339772698647) (lf 195719848296484) (lf 100064618807350)) (node (node (lf 11879456909) (lf 128649974808662) (lf 11879456909) (lf 11879456909)) (lf 15235375299) (lf 8523604031) (lf 9060679782)) (node (node (lf 119857371897994) (lf 7010429357724455305228) (lf 119857371897994) (lf 119857371897994)) (lf 7449731147) (lf 3350935) (lf 100059182432300)) (node (node (lf 100067236438150) (lf 7305649331493499338784) (lf 100067236438150) (lf 100067236438150)) (lf 8120901719) (lf 3539315) (lf 5771837492))) (node (node (node (lf 1138699) (lf 6711590970) (lf 1138699) (lf 1138699)) (lf 1515577) (lf 130857656139946) (lf 112159246434380)) (node (node (lf 12013723795) (lf 1053965465221365856) (lf 12013723795) (lf 12013723795)) (lf 14564253893) (lf 3318163) (lf 3892740124)) (node (node (lf 2080595991) (lf 6789140486433576091660) (lf 2080595991) (lf 2080595991)) (lf 1513254010252525584) (lf 3375437) (lf 100062269456428)) (node (node (lf 95668988559498) (lf 8781478931584518651940) (lf 95668988559498) (lf 95668988559498)) (lf 122060489244874) (lf 119855827861532) (lf 116556286296116)))) (node (node (node (node (lf 286739) (lf 128649974808628) (lf 286739) (lf 286739)) (lf 7449600047) (lf 9371954918371161129118) (lf 6845464587)) (node (node (lf 81605370723245044590002182) (lf 1008918474770874444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11732696719070564040734) (lf 15973613744) (lf 9060679766)) (node (node (lf 819742003734659206) (lf 6493920521460625080328) (lf 819742003734659206) (lf 819742003734659206)) (lf 99739700883462732043010058) (lf 3440925) (lf 112158239719452)) (node (node (lf 15100813457) (lf 7231862348601457147924) (lf 15100813457) (lf 15100813457)) (lf 14698586323) (lf 3539291) (lf 6845808684))) (node (node (node (lf 7158066364012550996100) (lf 954863183272247350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1466419) (lf 1859683) (lf 8053489675)) (node (node (lf 1140957193) (lf 116556286443604) (lf 1140957193) (lf 1140957193)) (lf 1450145) (lf 8523817079) (lf 1053965467436007520)) (node (node (lf 5973155861) (lf 6494001586253917896712) (lf 5973155861) (lf 5973155861)) (lf 1495239061920104460) (lf 3506485) (lf 1144034160575987740)) (node (node (lf 6778429477) (lf 7969822184643240591382) (lf 6778429477) (lf 6778429477)) (lf 118761551593620) (lf 3506539) (lf 1144042956669141036))) (node (node (node (lf 73735) (lf 100063612026934) (lf 73735) (lf 73735)) (lf 93696104703966975552176150) (lf 13208400238163494748198) (lf 123154362794042)) (node (node (lf 14026940553) (lf 8053899350) (lf 14026940553) (lf 14026940553)) (lf 11953940561512599404548) (lf 140203773386943) (lf 139646433280011)) (node (node (lf 18143888236557) (lf 7674512144379207122956) (lf 18143888236557) (lf 18143888236557)) (lf 14027448523) (lf 3227973) (lf 5771788332)) (node (node (lf 2617548809) (lf 6789149504627947126816) (lf 2617548809) (lf 2617548809)) (lf 8120967257) (lf 3449251) (lf 8053538868))) (node (node (node (lf 614411) (lf 119854821228602) (lf 614411) (lf 614411)) (lf 466999) (lf 69826438324327) (lf 112159246712908)) (node (node (lf 1220629) (lf 123153356210272) (lf 1220629) (lf 1220629)) (lf 1712327) (lf 3244301) (lf 123151745187868)) (node (node (lf 6375596055) (lf 7453250294686092181516) (lf 6375596055) (lf 6375596055)) (lf 15101206735) (lf 3244369) (lf 119852807700524)) (node (node (lf 26941055131661) (lf 7231952430489609371686) (lf 26941055131661) (lf 26941055131661)) (lf 1826911) (lf 9328951324) (lf 6711590964)))) (node (node (node (node (lf 1138821) (lf 8053899316) (lf 1138821) (lf 1138821)) (lf 16040468655) (lf 53332690018385) (lf 139647305891884)) (node (node (lf 1433745) (lf 1008922871206690900) (lf 1433745) (lf 1433745)) (lf 17114325151) (lf 811091) (lf 1008926172627337306)) (node (node (lf 5972877333) (lf 5903633718300100444168) (lf 5972877333) (lf 5972877333)) (lf 120410416455883) (lf 3227943) (lf 1053958868151468060)) (node (node (lf 2885984291) (lf 8191093040436098662420) (lf 2885984291) (lf 2885984291)) (lf 14698569875) (lf 3514795) (lf 1144034160575987756))) (node (node (node (lf 2483134469) (lf 1008906378532274230) (lf 2483134469) (lf 2483134469)) (lf 12282388643) (lf 6913024067) (lf 100064886734902)) (node (node (lf 2214731785) (lf 119853613269078) (lf 2214731785) (lf 2214731785)) (lf 4765294659) (lf 8523800663) (lf 128649974808587)) (node (node (lf 5973155849) (lf 5534689831825006821388) (lf 5973155849) (lf 5973155849)) (lf 114362968211596) (lf 3359035) (lf 1144037459110920220)) (node (node (lf 11074289796) (lf 6789149501329412243482) (lf 11074289796) (lf 11074289796)) (lf 47834326425623) (lf 3309935) (lf 100061329932340))) (node (node (node (lf 1122439) (lf 1144014369366933558) (lf 1122439) (lf 1122439)) (lf 105015642742935) (lf 1630363545429098538) (lf 128649974464523)) (node (node (lf 7674638256168252833928) (lf 119854821310554) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 14295801989) (lf 140203706269886) (lf 3490021404)) (node (node (lf 1279039888305635340) (lf 5682272791614206427148) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 13893198023) (lf 3260743) (lf 6845530156)) (node (node (lf 3825606693) (lf 7305658340891777351716) (lf 3825606693) (lf 3825606693)) (lf 52232909840411) (lf 3187075) (lf 112158239719476))) (node (node (node (lf 1663115) (lf 1144037459110920250) (lf 1663115) (lf 1663115)) (lf 8120639541) (lf 110621361574202983892762670) (lf 981901276059746388)) (node (node (lf 46732801187861) (lf 8053899364) (lf 46732801187861) (lf 46732801187861)) (lf 1712325) (lf 3244303) (lf 8053489692)) (node (node (lf 12819112095) (lf 6789077440436839301140) (lf 12819112095) (lf 12819112095)) (lf 1712333) (lf 3391829) (lf 8053538860)) (node (node (lf 1351106279510458380) (lf 7969822193439333613606) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 69825498701855) (lf 9329115164) (lf 139646433148980)))) (node (node (node (node (lf 1204359) (lf 139646433427508) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 123710025179345) (lf 119852807651339)) (node (node (lf 1695883) (lf 116556286312532) (lf 1695883) (lf 1695883)) (lf 1564857) (lf 2023651) (lf 1053962168901124186)) (node (node (lf 3825393673) (lf 6051252706886319079432) (lf 3825393673) (lf 3825393673)) (lf 8634004080183119200394) (lf 3309867) (lf 123151745466396)) (node (node (lf 11476983971) (lf 7969822183543728963604) (lf 11476983971) (lf 11476983971)) (lf 1531272257522516036) (lf 3457381) (lf 123153356161068))) (node (node (node (lf 10000343173) (lf 8634058111277509328950) (lf 10000343173) (lf 10000343173)) (lf 1387137825643986964) (lf 128658095751330) (lf 1008906381418037302)) (node (node (lf 5436088337) (lf 1053965465221333078) (lf 5436088337) (lf 5436088337)) (lf 13624713411) (lf 17114783927) (lf 9329115236)) (node (node (lf 50031738724379) (lf 6124985642184786214924) (lf 50031738724379) (lf 50031738724379)) (lf 6376005711) (lf 3506491) (lf 8053899292)) (node (node (lf 6912663591) (lf 6272631663363885400096) (lf 6912663591) (lf 6912663591)) (lf 66526426882133) (lf 3391859) (lf 100063611633716))) (node (node (node (lf 1122313) (lf 1008922871206674490) (lf 1122313) (lf 1122313)) (lf 9076653869361651925142) (lf 131407411962059) (lf 139647037456442)) (node (node (lf 10403094675) (lf 1144034160576086106) (lf 10403094675) (lf 10403094675)) (lf 12027736546106338197510) (lf 3162371) (lf 6711246876)) (node (node (lf 2214846491) (lf 6789095450437302304780) (lf 2214846491) (lf 2214846491)) (lf 16040714439) (lf 3195211) (lf 100059450884140)) (node (node (lf 1400875) (lf 7231952429390097743908) (lf 1400875) (lf 1400875)) (lf 1558295504352788506) (lf 9328492572) (lf 1008922871206674484))) (node (node (node (lf 81000834017446539126980612) (lf 8053899322) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1414164371814629418) (lf 17114718415) (lf 116557293076564)) (node (node (lf 116558232961156) (lf 1144042956669141094) (lf 116558232961156) (lf 116558232961156)) (lf 1613961) (lf 3227927) (lf 981884780365135900)) (node (node (lf 14966579355) (lf 6051252713483388846100) (lf 14966579355) (lf 14966579355)) (lf 15101206673) (lf 3408215) (lf 981901273039798316)) (node (lf 3288719403) (lf 123710025195727) (lf 3892674571) (lf 119854821228596))))) (node (node (node (node (node (lf 155659) (lf 123153356161076) (lf 155659) (lf 155659)) (lf 7449468971) (lf 1144037465621479630) (lf 119856096297004)) (node (node (lf 112159649513604) (lf 112158239801420) (lf 112159649513604) (lf 112159649513604)) (lf 69823216705591) (lf 1958065) (lf 9060515926)) (node (node (lf 86871553228934) (lf 5903624711100845686792) (lf 86871553228934) (lf 86871553228934)) (lf 972891882010476680) (lf 3277083) (lf 128649974464540)) (node (node (lf 6509830173) (lf 6493992585651732906004) (lf 6509830173) (lf 6509830173)) (lf 6107603027) (lf 3440987) (lf 1144030862041055276))) (node (node (node (lf 1335443) (lf 100063611666486) (lf 1335443) (lf 1335443)) (lf 3288702993) (lf 123709957996704) (lf 128651921014836)) (node (node (lf 1695919) (lf 9371954912317672259668) (lf 1695919) (lf 1695919)) (lf 12819243169) (lf 1728691) (lf 123152013983755)) (node (node (lf 5972959253) (lf 6789140484234552836104) (lf 5972959253) (lf 5972959253)) (lf 44535388921869) (lf 3391797) (lf 1008926169741606940)) (node (node (lf 1351717) (lf 8191093041535610290198) (lf 1351717) (lf 1351717)) (lf 118761551708356) (lf 3391851) (lf 8053899308))) (node (node (node (lf 11074183301) (lf 9371954895824997842998) (lf 11074183301) (lf 11074183301)) (lf 34638307581975) (lf 61029808365639) (lf 100064887242806)) (node (node (lf 14026940557) (lf 8053882966) (lf 14026940557) (lf 14026940557)) (lf 1613893) (lf 69826438225983) (lf 8053899275)) (node (node (lf 119857170497674) (lf 7231790286609372577804) (lf 119857170497674) (lf 119857170497674)) (lf 6375989319) (lf 3547567) (lf 3892740140)) (node (node (lf 819750800901554310) (lf 7674584212968361459744) (lf 819750800901554310) (lf 819750800901554310)) (lf 66526963769429) (lf 3252619) (lf 119852807700532))) (node (node (node (lf 106507) (lf 128649974693946) (lf 106507) (lf 106507)) (lf 3825655861) (lf 130857655943338) (lf 981896878281670732)) (node (node (lf 14161207443) (lf 123153356193888) (lf 14161207443) (lf 14161207443)) (lf 1630405) (lf 3449251) (lf 116553870114844)) (node (node (lf 4228112411) (lf 7010501415318493364236) (lf 4228112411) (lf 4228112411)) (lf 1513262256791076880) (lf 3490125) (lf 100063611633708)) (node (node (lf 1053937981793255562) (lf 6789167522324991524902) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 122060489244826) (lf 119856096296988) (lf 1144030862041055284)))) (node (node (node (node (lf 548899) (lf 8053882932) (lf 548899) (lf 548899)) (lf 11879702699) (lf 1144037465621381278) (lf 9060679724)) (node (node (lf 1187979) (lf 112158239916108) (lf 1187979) (lf 1187979)) (lf 96114251522628260181950494) (lf 974947) (lf 139647037456470)) (node (node (lf 2214780949) (lf 6789068426640514777096) (lf 2214780949) (lf 2214780949)) (lf 99740291179273090748661770) (lf 3490077) (lf 1144026463994478620)) (node (node (lf 123156108132496) (lf 7305649324896429572116) (lf 123156108132496) (lf 123156108132496)) (lf 14295916739) (lf 3277151) (lf 8053768236))) (node (node (node (lf 872488965) (lf 8634031089679745056822) (lf 872488965) (lf 872488965)) (lf 3691421747) (lf 6913040483) (lf 9329115188)) (node (node (lf 2214731789) (lf 1144030862041202772) (lf 2214731789) (lf 2214731789)) (lf 12416589985) (lf 8121147495) (lf 123154362990688)) (node (node (lf 3825475593) (lf 6789149491433807593480) (lf 3825475593) (lf 3825475593)) (lf 114362968260804) (lf 3522869) (lf 123152013983772)) (node (node (lf 55528894341157) (lf 6051252716781923729434) (lf 55528894341157) (lf 55528894341157)) (lf 52232775721031) (lf 3539307) (lf 139646433427500))) (node (node (node (lf 188423) (lf 1144014369366786102) (lf 188423) (lf 188423)) (lf 105015777091735) (lf 1925227) (lf 6711361547)) (node (node (lf 11879587985) (lf 128650914381910) (lf 11879587985) (lf 11879587985)) (lf 14295802051) (lf 140204243271902) (lf 128651921129578)) (node (node (lf 15944730714125) (lf 7969660049559096819724) (lf 15944730714125) (lf 15944730714125)) (lf 14027448519) (lf 3342661) (lf 119852807651372)) (node (node (lf 3825606695) (lf 6494001601647080685604) (lf 3825606695) (lf 3825606695)) (lf 15101272277) (lf 3473785) (lf 139646432919604))) (node (node (node (lf 1155211) (lf 123152013983802) (lf 1155211) (lf 1155211)) (lf 8120639543) (lf 61030076833871) (lf 112159515148364)) (node (node (lf 3557007381) (lf 1144037459110969440) (lf 3557007381) (lf 3557007381)) (lf 1777863) (lf 3326221) (lf 6711312412)) (node (node (lf 6375858207) (lf 7010555458514021908492) (lf 6375858207) (lf 6375858207)) (lf 1712335) (lf 3293521) (lf 123151745237036)) (node (node (lf 24741897609229) (lf 7305739406784581795878) (lf 24741897609229) (lf 24741897609229)) (lf 53332690034775) (lf 6845333515) (lf 6845808692)))) (node (node (node (node (lf 1204357) (lf 139646433280052) (lf 1204357) (lf 1204357)) (lf 11745452199) (lf 6510338129) (lf 100064618266676)) (node (node (lf 1695889) (lf 116554944135252) (lf 1695889) (lf 1695889)) (lf 140200551833775) (lf 811059) (lf 119853479051275)) (node (node (lf 2214780937) (lf 6789077433839769534472) (lf 2214780937) (lf 2214780937)) (lf 129206375243971) (lf 3260711) (lf 116556286296092)) (node (node (lf 2886000675) (lf 6494001592850987663380) (lf 2886000675) (lf 2886000675)) (lf 981901281160872082) (lf 3375461) (lf 123152013983788))) (node (node (node (lf 4630618117) (lf 100062269718582) (lf 4630618117) (lf 4630618117)) (lf 12282388627) (lf 6913024035) (lf 918834388870463542)) (node (node (lf 3288473609) (lf 119854821228630) (lf 3288473609) (lf 3288473609)) (lf 5033730115) (lf 7986798679) (lf 8053882887)) (node (node (lf 10330573028833030750228) (lf 5682263784414951669772) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 1695823) (lf 3391803) (lf 8053882908)) (node (node (lf 11074289796) (lf 6789167515727921758234) (lf 11074289796) (lf 11074289796)) (lf 52232641372183) (lf 3342703) (lf 1008906378532012084))) (node (node (node (lf 1237127) (lf 112156897542202) (lf 1237127) (lf 1237127)) (lf 135802505322647) (lf 1630363545428901930) (lf 9060679738)) (node (node (lf 1204243) (lf 1144034160576069722) (lf 1204243) (lf 1204243)) (lf 954875284410613892) (lf 1040505) (lf 100059182366748)) (node (node (lf 1279038238836817932) (lf 6051225687487578062860) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 14966972619) (lf 3293511) (lf 128649974415404)) (node (node (lf 3288637449) (lf 8781397866791225835556) (lf 3288637449) (lf 3288637449)) (lf 1558297154224275530) (lf 3219847) (lf 1144026463994478644))) (node (node (node (lf 1155085) (lf 6845923386) (lf 1155085) (lf 1155085)) (lf 991289) (lf 17114718443) (lf 981901276328181844)) (node (node (lf 10000416900) (lf 128650914381924) (lf 10000416900) (lf 10000416900)) (lf 14027366537) (lf 3260687) (lf 139646432870428)) (node (node (lf 14966595743) (lf 7674521155976508391444) (lf 14966595743) (lf 14966595743)) (lf 15101206733) (lf 3490133) (lf 139646432919596)) (node (node (lf 1351104630041640972) (lf 8191183122324250886182) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 69825364451415) (lf 139647305891868) (lf 1008926169741606964)))) (node (node (node (node (lf 1335431) (lf 954863182198292534) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 123710025179297) (lf 123154362794036)) (node (node (lf 1302663) (lf 1144030862041071700) (lf 1302663) (lf 1302663)) (lf 1564849) (lf 2023635) (lf 119855828107354)) (node (node (lf 5972877321) (lf 6789122469836043321352) (lf 5972877321) (lf 5972877321)) (lf 8634058124478226456714) (lf 3391789) (lf 6711590940)) (node (node (lf 12013854883) (lf 7674755343157132083220) (lf 12013854883) (lf 12013854883)) (lf 1531272257522515988) (lf 3506533) (lf 1144037459110920236))) (node (node (node (lf 11074084997) (lf 981884782378696758) (lf 11074084997) (lf 11074084997)) (lf 1387139475112755220) (lf 195719848542276) (lf 100062269456395)) (node (node (lf 5436219409) (lf 123153356161110) (lf 5436219409) (lf 5436219409)) (lf 14161584323) (lf 1693419988264353848) (lf 139647037456484)) (node (node (lf 85232590831888008332066826) (lf 6272559594774731063308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7449747535) (lf 3522875) (lf 128650914381852)) (node (node (lf 88859811120685952352403462) (lf 6493992592248802672672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5973401685) (lf 3424627) (lf 1144014369366392884))) (node (node (node (lf 73733) (lf 116554944118842) (lf 73733) (lf 73733)) (lf 9076626847213796245654) (lf 131407411962027) (lf 139646432919563)) (node (node (lf 12013707411) (lf 1053962167626055770) (lf 12013707411) (lf 12013707411)) (lf 12027736550504854511622) (lf 3187075) (lf 8053424156)) (node (node (lf 2214846487) (lf 7010456379322219577356) (lf 2214846487) (lf 2214846487)) (lf 16040845519) (lf 3244363) (lf 954863182198259756)) (node (node (lf 58827831877675) (lf 7305739405685070168100) (lf 58827831877675) (lf 58827831877675)) (lf 12765570287405265141786) (lf 100064886702108) (lf 116554944118836))) (node (node (node (lf 112709673787525) (lf 128650914381882) (lf 112709673787525) (lf 112709673787525)) (lf 1414164371814629402) (lf 17114718383) (lf 116557293224020)) (node (node (lf 14228299908) (lf 139646433427558) (lf 14228299908) (lf 14228299908)) (lf 1777873) (lf 3277079) (lf 1008906378532012060)) (node (node (lf 12819095703) (lf 6789122476433113088020) (lf 12819095703) (lf 12819095703)) (lf 1712273) (lf 3424599) (lf 1008922871206674476)) (node (lf 4228259887) (lf 140202833862875) (lf 9328607276) (lf 1144034160575987764))))) (node (node (node (node (node (lf 286731) (lf 1144037459110920244) (lf 286731) (lf 286731)) (lf 4228243495) (lf 1008928926708908190) (lf 123154362794028)) (node (node (lf 253969) (lf 1008918473428697164) (lf 253969) (lf 253969)) (lf 11732412989545260630046) (lf 16040730801) (lf 9060532310)) (node (node (lf 100065692762246) (lf 6051198663690790535176) (lf 100065692762246) (lf 100065692762246)) (lf 1663051) (lf 3293467) (lf 8053538844)) (node (node (lf 53328528777233) (lf 6789140490831622602772) (lf 53328528777233) (lf 53328528777233)) (lf 6107619411) (lf 3473755) (lf 123151745466412))) (node (node (node (lf 1597587) (lf 954863182332723254) (lf 1597587) (lf 1597587)) (lf 1450159) (lf 1013431976446263456) (lf 128652189450292)) (node (node (lf 7600842271574581133446) (lf 116556286427220) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1515697) (lf 135255098540210) (lf 123154362843232)) (node (node (lf 3825377289) (lf 7674584199774221926408) (lf 3825377289) (lf 3825377289)) (lf 42336231399437) (lf 3424565) (lf 1053962166686400540)) (node (node (lf 3557138469) (lf 6789149499130388987926) (lf 3557138469) (lf 3557138469)) (lf 118761551708308) (lf 3441003) (lf 139646433280044))) (node (node (node (lf 13221666949) (lf 100062404050998) (lf 13221666949) (lf 13221666949)) (lf 93696104730989123407855654) (lf 61029808136231) (lf 1144014370239397942)) (node (node (lf 10805715081) (lf 139646433263702) (lf 10805715081) (lf 10805715081)) (lf 55531042086981) (lf 140204310388959) (lf 9329115238)) (node (node (lf 981871590588432522) (lf 7305577262904345001996) (lf 981871590588432522) (lf 981871590588432522)) (lf 7449731143) (lf 3178821) (lf 112155286732844)) (node (node (lf 3288653861) (lf 7969732118148251156512) (lf 3288653861) (lf 3288653861)) (lf 6510288981) (lf 3375481) (lf 123151745237044))) (node (node (node (lf 221195) (lf 8053768250) (lf 221195) (lf 221195)) (lf 3825655861) (lf 129207784521898) (lf 112157031759883)) (node (node (lf 12013756563) (lf 1144037459110953056) (lf 12013756563) (lf 12013756563)) (lf 13356277897) (lf 3178765) (lf 5771788316)) (node (node (lf 6375596059) (lf 6789149493632830849036) (lf 6375596059) (lf 6375596059)) (lf 1513262256791060496) (lf 3178833) (lf 112155286781996)) (node (node (lf 128654538793098) (lf 6789194543922755797030) (lf 128654538793098) (lf 128654538793098)) (lf 122060489179290) (lf 123154631229468) (lf 119852807929908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433263668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11879702695) (lf 1144036915530023070) (lf 8053424139)) (node (node (lf 1187975) (lf 1144026463994675276) (lf 1187975) (lf 1187975)) (lf 17114325175) (lf 974931) (lf 139646433148939)) (node (node (lf 1543675913) (lf 7674512142180183867400) (lf 1543675913) (lf 1543675913)) (lf 99740291233317385788735498) (lf 3522845) (lf 116554944118812)) (node (node (lf 1335331) (lf 7674584206371291693076) (lf 1335331) (lf 1335331)) (lf 14295916691) (lf 3318163) (lf 139646433148972))) (node (node (node (lf 4630585349) (lf 954863184614424630) (lf 4630585349) (lf 4630585349)) (lf 3959857203) (lf 7181475939) (lf 139647037456436)) (node (node (lf 3288473613) (lf 1144030862041350228) (lf 3288473613) (lf 3288473613)) (lf 104465954111648) (lf 8121147479) (lf 1144037459715145824)) (node (node (lf 5972959241) (lf 6789194527430081380360) (lf 5972959241) (lf 5972959241)) (lf 114362968260748) (lf 3359031) (lf 123152148201500)) (node (node (lf 11074289796) (lf 6272631660065350516762) (lf 11074289796) (lf 11074289796)) (lf 52232775720983) (lf 3260783) (lf 100059450884148))) (node (node (node (lf 319495) (lf 1053942376416755766) (lf 319495) (lf 319495)) (lf 101717107859607) (lf 61030076604459) (lf 6845579275)) (node (node (lf 14027071633) (lf 139646433427542) (lf 14027071633) (lf 14027071633)) (lf 117111747289283) (lf 140204243271870) (lf 128652189565034)) (node (node (lf 18143888187405) (lf 8191020978444014092300) (lf 18143888187405) (lf 18143888187405)) (lf 14966989007) (lf 3211591) (lf 123151745187884)) (node (node (lf 3288653833) (lf 6789149506826970382372) (lf 3288653833) (lf 3288653833)) (lf 15034163412) (lf 3506553) (lf 112156897542196))) (node (node (node (lf 1269899) (lf 123152148201530) (lf 1269899) (lf 1269899)) (lf 8120639543) (lf 13503516619794991923246) (lf 1144026464867303500)) (node (node (lf 5704491029) (lf 1053965466160939104) (lf 5704491029) (lf 5704491029)) (lf 14564253833) (lf 3162383) (lf 6845530140)) (node (node (lf 10805829787) (lf 7674737324360576057356) (lf 10805829787) (lf 10805829787)) (lf 15101206735) (lf 3342673) (lf 6711361580)) (node (node (lf 26941055082509) (lf 7453313359374526644262) (lf 26941055082509) (lf 26941055082509)) (lf 69825498701915) (lf 128652189450268) (lf 128649974693940)))) (node (node (node (node (lf 1335429) (lf 128650914381876) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 53332689952801) (lf 100064886702132)) (node (node (lf 1302667) (lf 116555078352980) (lf 1302667) (lf 1302667)) (lf 140200551833759) (lf 679987) (lf 119856096378970)) (node (node (lf 3825475607) (lf 7674521149379438624776) (lf 3825475607) (lf 3825475607)) (lf 129207314784459) (lf 3309863) (lf 1144030862041055260)) (node (node (lf 11208532131) (lf 6789149498030877360148) (lf 11208532131) (lf 11208532131)) (lf 1744981) (lf 3391845) (lf 123152148201516))) (node (node (node (lf 4630683653) (lf 1053942375477067830) (lf 4630683653) (lf 4630683653)) (lf 1387139475112869924) (lf 15772442819) (lf 981884783653765174)) (node (node (lf 5435957257) (lf 123152013983830) (lf 5435957257) (lf 5435957257)) (lf 5033746499) (lf 7986798647) (lf 9060679780)) (node (node (lf 1269787) (lf 5903624713299868942348) (lf 1269787) (lf 1269787)) (lf 5436465227) (lf 3440955) (lf 139646433263644)) (node (node (lf 1351812) (lf 7453313352777456877594) (lf 1351812) (lf 1351812)) (lf 103367511432038939215151126) (lf 3482023) (lf 100062269456436))) (node (node (node (lf 1368199) (lf 112158239719482) (lf 1368199) (lf 1368199)) (lf 7010591510958326464662) (lf 1630361895557480490) (lf 8053538827)) (node (node (lf 1812127763) (lf 1053962166686498906) (lf 1812127763) (lf 1812127763)) (lf 56630687883331) (lf 1040481) (lf 116553870049308)) (node (node (lf 1279039888305586188) (lf 6125012663782550487052) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 16040714443) (lf 3342663) (lf 8053489708)) (node (node (lf 3825508361) (lf 6789194542823244169252) (lf 3825508361) (lf 3825508361)) (lf 1558297154224275482) (lf 3416479) (lf 116554004594740))) (node (node (node (lf 42334217805837) (lf 128649974808634) (lf 42334217805837) (lf 42334217805837)) (lf 1515702) (lf 16040943823) (lf 1008922874092453972)) (node (node (lf 116558232961156) (lf 139646433427556) (lf 116558232961156) (lf 116558232961156)) (lf 1777861) (lf 3293455) (lf 100059450884124)) (node (node (lf 10671579287) (lf 7969669061156398088212) (lf 10671579287) (lf 10671579287)) (lf 14027432081) (lf 3539285) (lf 112158239719468)) (node (node (lf 1351106279510409228) (lf 8781478932684030279718) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 105784551419033653416149022) (lf 3490021387) (lf 119853479051316)))) (node (node (node (node (lf 1204363) (lf 1008906378532044854) (lf 1204363) (lf 1204363)) (lf 16040583343) (lf 123710025113761) (lf 123154631229492)) (node (node (lf 1695879) (lf 9371927890719907987540) (lf 1695879) (lf 1695879)) (lf 1564833) (lf 2023603) (lf 119856096542810)) (node (node (lf 5973155863) (lf 7969714090555602108424) (lf 5973155863) (lf 5973155863)) (lf 8634058124478159274122) (lf 3457325) (lf 128649974693916)) (node (node (lf 15235080355) (lf 6789122477532624715798) (lf 15235080355) (lf 15235080355)) (lf 119311307530389) (lf 3539301) (lf 8053882924))) (node (node (node (lf 10000375941) (lf 1008906378800791606) (lf 10000375941) (lf 10000375941)) (lf 1499191) (lf 195719848542244) (lf 1053942377423388726)) (node (node (lf 9731940489) (lf 1144037459110920278) (lf 9731940489) (lf 9731940489)) (lf 13624729795) (lf 2089087) (lf 139646433263627)) (node (node (lf 85232590957989897410068490) (lf 6493920523659648335884) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 5302214727) (lf 3277119) (lf 1144042956669141020)) (node (node (lf 95668720124038) (lf 6789140497428692369440) (lf 95668720124038) (lf 95668720124038)) (lf 66526963769431) (lf 3473779) (lf 112155286782004))) (node (node (node (lf 139273) (lf 1144030862041055290) (lf 139273) (lf 139273)) (lf 9076653869361651826838) (lf 131407411765419) (lf 954875280248963148)) (node (node (lf 14161191059) (lf 1144034160576233562) (lf 14161191059) (lf 14161191059)) (lf 98531217821735768159698950) (lf 3195139) (lf 139646432804892)) (node (node (lf 4228128799) (lf 6051252709085342334988) (lf 4228128799) (lf 4228128799)) (lf 1712209) (lf 3260747) (lf 981884780365135916)) (node (node (lf 90068884478223274941366282) (lf 7674674287159932289060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 122610245066955) (lf 112159246352412) (lf 116555078336564))) (node (node (node (lf 79174300680324) (lf 139646433427514) (lf 79174300680324) (lf 79174300680324)) (lf 1414164371814563866) (lf 140203773485231) (lf 116557561659476)) (node (node (lf 5838921751) (lf 1144042956669255786) (lf 5838921751) (lf 5838921751)) (lf 14564335753) (lf 3293463) (lf 100062269456412)) (node (node (lf 14966579351) (lf 7969714097152671875092) (lf 14966579351) (lf 14966579351)) (lf 15101206673) (lf 3490135) (lf 116554944118828)) (node (lf 7449485359) (lf 123710025195679) (lf 112159514787884) (lf 123152013983796))))) (node (node (node (node (node (lf 548875) (lf 6845923380) (lf 548875) (lf 548875)) (lf 7449468967) (lf 1144037465621479582) (lf 123154631229484)) (node (node (lf 647185) (lf 1008918473562914892) (lf 647185) (lf 647185)) (lf 11732696719070832476190) (lf 1712305) (lf 6845808651)) (node (node (lf 100066162565254) (lf 6124985639985762959368) (lf 100066162565254) (lf 100066162565254)) (lf 58829979623499) (lf 3326235) (lf 139646432919580)) (node (node (lf 15100813471) (lf 7010501419716539875348) (lf 15100813471) (lf 15100813471)) (lf 5839151171) (lf 3490139) (lf 6711590956))) (node (node (node (lf 1597603) (lf 8265096208204882935862) (lf 1597603) (lf 1597603)) (lf 1450129) (lf 123709555343520) (lf 9060679732)) (node (node (lf 1187857) (lf 1144030862041186388) (lf 1187857) (lf 1187857)) (lf 1515681) (lf 2023543) (lf 123152148201483)) (node (node (lf 5972860937) (lf 8191093033839028895752) (lf 5972860937) (lf 5972860937)) (lf 44535388872717) (lf 3473717) (lf 119854821228572)) (node (node (lf 6778363941) (lf 7969741119849947774998) (lf 6778363941) (lf 6778363941)) (lf 117112082825364) (lf 3457387) (lf 128650914381868))) (node (node (node (lf 13221798021) (lf 100063612010550) (lf 13221798021) (lf 13221798021)) (lf 93696104730989123407855638) (lf 13208400242012121219110) (lf 9328836666)) (node (node (lf 11879456905) (lf 128649974825046) (lf 11879456905) (lf 11879456905)) (lf 11953868503918561476612) (lf 140204310388927) (lf 139647037456486)) (node (node (lf 18143888236565) (lf 7453151215494289850380) (lf 18143888236565) (lf 18143888236565)) (lf 7449862223) (lf 3195205) (lf 116553870114860)) (node (node (lf 3825524773) (lf 8191093047033168429088) (lf 3825524773) (lf 3825524773)) (lf 8120901717) (lf 3408249) (lf 6711361588))) (node (node (node (lf 352267) (lf 119853479051322) (lf 352267) (lf 352267)) (lf 66524279136309) (lf 1957999) (lf 1053954472319729740)) (node (node (lf 14161240211) (lf 1053965465221382240) (lf 14161240211) (lf 14161240211)) (lf 14564335815) (lf 3195149) (lf 119852807651356)) (node (node (lf 4228112407) (lf 6789167508031340363788) (lf 4228112407) (lf 4228112407)) (lf 14027448525) (lf 3211601) (lf 116553870164012)) (node (node (lf 26941055131685) (lf 7010591501604692099110) (lf 26941055131685) (lf 26941055131685)) (lf 120410617757850) (lf 9060515868) (lf 123151745466420)))) (node (node (node (node (lf 1106053) (lf 128649974825012) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 1843297) (lf 9329115180)) (node (node (lf 1302673) (lf 112158239932492) (lf 1302673) (lf 1302673)) (lf 17114325167) (lf 974899) (lf 139647305891926)) (node (node (lf 3825393685) (lf 7969660047360073564168) (lf 3825393685) (lf 3825393685)) (lf 113813212455107) (lf 3211559) (lf 116555078336540)) (node (node (lf 2617548835) (lf 7969732111551181389844) (lf 2617548835) (lf 2617548835)) (lf 14698569923) (lf 3342687) (lf 119854821228588))) (node (node (node (lf 1409392645) (lf 9371900852629469298742) (lf 1409392645) (lf 1409392645)) (lf 3959873587) (lf 7181492323) (lf 139646432870411)) (node (node (lf 5435957261) (lf 119853479051350) (lf 5435957261) (lf 5435957261)) (lf 1597507) (lf 8121147447) (lf 1144037459983581280)) (node (node (lf 5973155873) (lf 7969822176946659196936) (lf 5973155873) (lf 5973155873)) (lf 112713499443340) (lf 3408183) (lf 123153356161052)) (node (node (lf 1351842) (lf 6493992588950267789338) (lf 1351842) (lf 1351842)) (lf 48934106488855) (lf 3285391) (lf 954863182198259764))) (node (node (node (lf 581639) (lf 9371999931821271629878) (lf 581639) (lf 581639)) (lf 135802102669479) (lf 1630363545429098570) (lf 9328967738)) (node (node (lf 14027202705) (lf 1008926171352268890) (lf 14027202705) (lf 14027202705)) (lf 14295867589) (lf 140204243140798) (lf 139647037456504)) (node (node (lf 1279039888305635348) (lf 8781316788803793485836) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 16040730831) (lf 3227975) (lf 6711312428)) (node (node (lf 3825524745) (lf 7231871364596804927524) (lf 3825524745) (lf 3825524745)) (lf 1794139) (lf 3539321) (lf 1053954470104891444))) (node (node (node (lf 1400971) (lf 123153356161082) (lf 1400971) (lf 1400971)) (lf 466997) (lf 13503584176538449985582) (lf 116557292945492)) (node (node (lf 5704687637) (lf 1144037459111116896) (lf 5704687637) (lf 5704687637)) (lf 1630345) (lf 3211535) (lf 128649974415388)) (node (node (lf 10805829783) (lf 5903633724897170210836) (lf 10805829783) (lf 10805829783)) (lf 15101206733) (lf 3375445) (lf 128649974464556)) (node (node (lf 1351106279510458404) (lf 7674674288259443916838) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 69825498701911) (lf 9060679708) (lf 8053768244)))) (node (node (node (node (lf 1597573) (lf 1144042956669141044) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 53332287299617) (lf 112159514787892)) (node (node (lf 1433739) (lf 1053958868151484500) (lf 1433739) (lf 1433739)) (lf 1144019320927797406) (lf 1666396739890462770) (lf 119853613269003)) (node (node (lf 5972959255) (lf 7969669054559328321544) (lf 5972959255) (lf 5972959255)) (lf 8043708269824413548682) (lf 3195179) (lf 119852807929884)) (node (node (lf 11476967587) (lf 6789167512429386874900) (lf 11476967587) (lf 11476967587)) (lf 48933972254741) (lf 3424613) (lf 1053965465221333036))) (node (node (node (lf 9463472261) (lf 100063611895862) (lf 9463472261) (lf 9463472261)) (lf 1387139475112869908) (lf 15772442787) (lf 1008906381149601846)) (node (node (lf 3288604689) (lf 123152148201558) (lf 3288604689) (lf 3288604689)) (lf 13356277955) (lf 7986667575) (lf 8053882891)) (node (node (lf 32437673631771) (lf 6051198665889813790732) (lf 32437673631771) (lf 32437673631771)) (lf 5436465223) (lf 3473723) (lf 128649974824988)) (node (node (lf 6912532515) (lf 7674674281662374150170) (lf 6912532515) (lf 6912532515)) (lf 1777753) (lf 3359091) (lf 1053942375476805684))) (node (node (node (lf 1630343) (lf 116554004594746) (lf 1630343) (lf 1630343)) (lf 9076653869361651925158) (lf 13355938164155175485482) (lf 9329115194)) (node (node (lf 10134659219) (lf 119854821326938) (lf 10134659219) (lf 10134659219)) (lf 12027664488512300269574) (lf 991329) (lf 123151745122332)) (node (node (lf 1302559) (lf 6272586616372495335436) (lf 1302559) (lf 1302559)) (lf 14966972615) (lf 3162443) (lf 139646432870444)) (node (node (lf 3825606665) (lf 7010555471708161441828) (lf 3825606665) (lf 3825606665)) (lf 1558297154224209946) (lf 3383707) (lf 981901273039798324))) (node (node (node (lf 81000833945388945089052676) (lf 8053882938) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 34638576050203) (lf 16040943791) (lf 116557293060180)) (node (node (lf 14228299922) (lf 128650914381926) (lf 14228299922) (lf 14228299922)) (lf 14564237449) (lf 3326223) (lf 954863182198259740)) (node (node (lf 12819095707) (lf 6051225691885624573972) (lf 12819095707) (lf 12819095707)) (lf 1843409) (lf 3359063) (lf 116554004594732)) (node (node (lf 1433647) (lf 7453313361573549899818) (lf 1433647) (lf 1433647)) (lf 105785658228184424664121374) (lf 100064886702124) (lf 1053962166686400564)))) (node (node (node (node (lf 1335435) (lf 100062269489206) (lf 1335435) (lf 1335435)) (lf 1450033) (lf 123709958062288) (lf 6711312395)) (node (node (lf 1433759) (lf 1008922871609426004) (lf 1433759) (lf 1433759)) (lf 12819308721) (lf 1859795) (lf 1144034161448697946)) (node (node (lf 2214764553) (lf 6125057697579801018376) (lf 2214764553) (lf 2214764553)) (lf 1679437) (lf 3522861) (lf 8053768220)) (node (node (lf 15235113123) (lf 7969714098252183502870) (lf 15235113123) (lf 15235113123)) (lf 117112149942421) (lf 3359079) (lf 139646433263660))) (node (node (node (lf 11074117765) (lf 8634085132875273601078) (lf 11074117765) (lf 11074117765)) (lf 34638441930775) (lf 1603336999258325028) (lf 1053942377691824182)) (node (node (lf 10805715085) (lf 6845923414) (lf 10805715085) (lf 10805715085)) (lf 14161633475) (lf 8523735103) (lf 128649974824971)) (node (node (lf 86871821664394) (lf 6789068428839538032652) (lf 86871821664394) (lf 86871821664394)) (lf 6375989323) (lf 3309887) (lf 139646433427484)) (node (node (lf 100066766635142) (lf 7231862355198526914592) (lf 100066766635142) (lf 100066766635142)) (lf 6510288983) (lf 3506547) (lf 116553870164020))) (node (node (node (lf 79174032212100) (lf 123151745466426) (lf 79174032212100) (lf 79174032212100)) (lf 9076653868811560468630) (lf 130857656139978) (lf 954875280517398604)) (node (node (lf 10403111059) (lf 123152148234336) (lf 10403111059) (lf 10403111059)) (lf 113263053914246) (lf 3252619) (lf 100059182432284)) (node (node (lf 6375612447) (lf 6125057699778824273932) (lf 6375612447) (lf 6375612447)) (lf 12396644407632502292496) (lf 3342667) (lf 1008906378532012076)) (node (node (lf 90068884532267569981440010) (lf 8191183121224739258404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 122610245001371) (lf 112159514787868) (lf 1053958868151468084))) (node (node (node (lf 918813498284261508) (lf 9371900864724097204300) (lf 918813498284261508) (lf 918813498284261508)) (lf 1414162721943142426) (lf 1144045712696787118) (lf 1144030862645379156)) (node (node (lf 84023517546408279781031942) (lf 5460866824533992112136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1712265) (lf 3408153) (lf 1053942375476805660)) (node (node (lf 14966841503) (lf 6125057704176870785044) (lf 14966841503) (lf 14966841503)) (lf 1728595) (lf 3359067) (lf 116555078336556)) (node (lf 3154468903) (lf 140202833862863) (lf 116557292929068) (lf 123152148201524))))))
set_option maxRecDepth 524288 in
private def p15765 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xca42b0853104f90d7621182a30911054630486a707b616a42b183290b561434032806302a2108a194c06900c60d741b983290cc90f6e032806907d20fec34b8687070a0f6a0a8c18102a109f60328067050209f43264aab845a09fa554c19703c51afe03480670c41182626b86c288a701a4033846708e6114a2a8c5510c11188621684548aa3019c031851d03e60694310445388a61afa18dc06b017e02920d6c01303590a2e13b828a85bb0c6c18e82b9066101fe02583b305ba154407f4037806e01fa553c175154b037c09f4aa385a60bd41d24aa182da04fa54fc13f0282039c1f04435886e10d254ec0d70b852a6e12182849533035c54bc16f0205144e033820104ee144a54ac5970b060f4a549c47909952a461ab82de951f0ce42ab4a8d803a0422545c0c1148d2a260098a0a94db11cc2314a69841e05fc53a4a1182fe2842533c41706bd299615882d688eb11d40524a6382f6014c5444a11843a2842529c22d04f1292e1d980fe8a7714ec24b45d78b1a11ba15bc2b705bd175615882d88b7b15941af457d8afa16f22e9c0d7020517460b28556893b14b4290425d8072282a12ac255093a097228ac51505b1137e03284de8b9302ec1b045c1816a0d7a2dfc06914c916ee0348a6c8b6b081453445b3809e294a16ec33f05b916c60318a6680f3018c03c41dd80ce077209dc065027504f6032813c85b3013c16c430b80d20c2a16bc04f05ad0b6e02782da837701340dd40ff809603fa184c069061101de031807683bf019c0ef430d80d20c322d7c0531495165e2e485ba8af717242bd45918b92165a28dc5d50a35155e2e88a6289b3174426c45438ba2155a29dc5430a7514ae2a1852a8a3f150c28f450d8a8614322bec5910af915ce2c885728ac716442b1450b8b22142a2d3c5b50b4d16662da859889bb175c26e45a18bae16822cfc5d70b3d15062a085b28b1f15042c7456d8a8215b22a5c5410a9516362c685b08b1716bc2c5400d8ba600322a3c5d30a8d125e2e084968b7b16fc24b45b78b7a125a26ec5b7092d003626e800c89b31364006428584ee058c1008284944301bc5104a1b80de286a18bc071062d020e0358082863301c418c41c380aa070a0dfc055037d070602a81c083c301bc0f041e380de078a0f2c06f03c9066603781988213014c084407f80d601fa040c06b0101040e0298102827f01b409f414380da050a4fec05513f92a2610e8a50820f014c0834435886a00a2543c0d7020b014c0824a8583e62a0e293851d8b6a147203ec06b00f90406029816f02012906029816f148100fe01f8a8180d602fc03e42df80ae0b7a53fc173081929f623984d08a7f163429f4a7b8936133a2afc5410abd29e61b8832a8ed3086c0dec0550379144e28981de89e70d34244408989e602223b2c769060e1d92506c03b141929de01d8a1894eb033c539c34d0149017e00d801500bd2906520810094e3014c0818a4180262902276c0671491136e04484db09d929be2b2841306c529b615a8a648ab3174c2ac431b80e20c6a18ec071063929ae02a820d014929a60b1806501aa090c5244a67805601e227bc4f701112996226830c94c713b404445b98baa16e424b453d8b5e14f228cc58d0a31281e20a8a068b87014c0be81028a93170c2a445558a82155251bca3714ad13be2778088940f0ce40448363140e13b2299c5d50a65298602880391481297e2b6854109d5297626988168ddf296c3ef80ed0ddd296e07580ef0e2116062ea858089eb13d404445718baa15c252cc22d046d295e116823484f708bc141827a94ab02fc5234a51869e02922a9c0bd0aa5290e04780951485145e1168a508a270224289851694a7064c22281ba8a23170c2884a498096022452480fe94a308d451a827a8a63175c29844e78ba6139a527c43d148b125c5228592949b174c28b455380d600dc03e44f189e202222a7c5c30a9d145628a858d0aa50b7615a83b305b9292e01c805e89f3170c27c4a4989f2170c2784a4780d6290a281c5af0a0514062e9850089b7136c2b2836089bf0cdc0278165011213b427884db09be15942a7835f07d60b5a289c5d309dd0506036814089f713ec2d78512948b175c2db4a1380e2284a270c4e10a29168e2ea85a2836b145404484e109e906be0d780150369051603680df0289290e01e807c9483031402f4a3f80da051251ec357081928ee16783a2946b28d4298419b833606742524a398272053a51bc5c70a471754291452d8bae14b251ac5d70a4128ce1c1839a848f03f41234245845606e412245bb8b76125a518c3750911161e1ea827b0a73161c2c885388aff175c2bf4a2f827209fa271c57b07a6138c2c14a2d87aa125c2c185c90b7515de2b785d70aed28ae11b85098a1214962e485249453089c11280a4944f008c0128438944b12dc1df8a2381fa0ed2510c21503c1287e18a832a943b0e041cc4a1b832e078250cc051018e017a203c2bd080d285e0388351057a0c7250ac0930142062a2a8c5510b5e13ea509c353063928461ad80a4941f03741c94a0d818a282e028805e9413035c07a4a078ba21592203c07106a20c5a201c4070142100a0ccc19903c1281618384529407171c2cac5d50b29280618383d886d30da41bc80a493ff0e2c1c6802893fb066410981c293f70fac4fcc38507a5) (q (ReplayFast.packedGroup 6 0x172619d85c8806300c44a84643839e190a31cc2610c71185e0b2861692ab083c55a45bf82e62aea2ddc3410b7d16ce19e85ba8407080c2d94409866a267a0bcc179081116c60bc8958805f00bc4aa40a9815216c24fbc64b13b301940338aaa93ab06ac0f949cf8796107a0cac195038515de0778576936f119c4dac28d0c3926ce10681c0835b008c0d640c381860202301c1930c0504a60948900806f02f401b4039807228224d7c197036126b61c483e2934305e407d499f85660c84184440986a60f7c204499d933a1b440d486d8933b06940d386ea932f08340de497b808201f22a3c90f023225d21edc327006602bc19b82b107b629942a6854f0a8e15a416383c506bd0f6e1938033015e0eec1df82c707b60d7a4b9c3bb077e0f044504969823e267a4b3c3830731256e20c83cf080925661ef8a3e92af01cc1974955829a02ac03b495183da01e248dc113126924560e48984921b06ac366c23b0d5f2b7c22046a988ba078a2e2c4bb09ba171234fc5590a1d1a7618a845e8d331a041d34691856a0c22347c5a90d03006400780f2887710ac21d467380a601443394097812e1a9a33ac22b035210ac35384b5148919ce33686730cea242c33ec115120119d602980510242042c489467380a619b402889111206043c48d466d8cda04ac089811f12e119b6336897b023225ba336c10d024a2672335c1bb09f603fa333c91502162432331c113023e25ca32fc0ef14b214a42b985768c9f15d452c46459226246c085890a8c8707340e489d48c7318d4309c26904de184a31ac05500a60a3412a463382ea040a318c2b9062d187625c84cc8c2f0f4409e461582c2035407f4611809605a427a42c185821292303c01501e5180e0ff81ba8bfb169c2c245fb85ba0cb22fbc5a10a4117ce29585cf097517b62f680eb01de1c322f6c6eb01da1f6a2f3c67701da179a2f1c22f027228b22efc42d08751766246848f159916ae25c828d099d0ed621685930b42113a169c041010508fe216843d012f16ac2ce402184ea008432b8631012e007c0e1826b047e06e4327423f8bf601ac008806f003e278c4b281eb0362273207cc07100d60cb204ac0ed0aed008607c807100d601bc307802115921a74169866b012a1b340ed830712d201d42f8409581f209d41da802105a62b2434e860f0be219ac5468097012a01ac0368075027225444ac823f15860a5c4ad42d395921a74307807100d60044037801f05a61b3423186b9065a12142f8862b036604e40d589ae85a7183c0ed8ac90d3a183c008806f003e01b42f8862b03661ae409c81ab13590086010807100d60dc41964021951a09d407c83b50bb219ac33e860f0042004400f86b905a606c416281a713b2268412089ce8bb7069c22045d9812e007c0e143b58c8603e62ec84d701f2176c31c83b50c6a2b5456043b5827201ac037806d09a61914561863f03b6255c03a8adb0c6503e613a85d909ae03e42ef8ac909a60ed42f186af15861aa22f1c4d300d601b456d85e300ea17f430a89588bc7199c561866c876b01bc03681db0c0e0ed42f1826713662b6c33145e395b6185a1dac691027217da07cca8d04ea176426b801d002201bc2f184d30be60ed43578ac30d52076c07c861d01e2099c4cb43b589a609d4546807100da17b456a83e507ce1a3c1f4837f076917b62698adb0c061a7c33681390bd9180e56186030bda1a640ed86068c0701bc036866304d6199c0ed89b28bdb025c035801f00da01d42f645f389a6025c035801f00da19d43408adb15aa197c3398075027217b60e186028bcb0dbc21345e384ea177e2f284d30be62b6c56a85df0bc6184456185ec8c2301c403781db060e09ac4fb460780d601bc03a826b12cd180e4ac8951048225522fec1390d322b0c34f45f780de01b40ed826b136517662fb827504d6176426b8ae509ae181c2fe84d30c2226d409c8ad50c0526d6038806b00da25644da832306ee26da572cadb0c0d2b8e1e583a295c310f456fc5990a4d2b7611580eb046d275e115823692d725e40a4893683cf07ac0f3896a8cc7177c09c866292c7258c0f489d695b701c40358ad986e60cb256bc1a715892b56038806d07f60f9234cc6990bd917361c1839b0ae6173425d4ad3860e113a568c30707a52b26038806d1591091e25b82468aef0e041dd839a876b12dc07e83bb01da0ed42bb839a959f0c1c22a4acd87362b2e11b85758a5615d24d7c06b00de01b44a989ad03d226ba564c38907cd2a3604a8a8c958f069c3534ac5885a10f234cc1390d312b0e038806f14d9185613582710c292b062698644957f11cc24441998426066255ec19503792aee20d840a957301a419f8556956f112c0f14ab5819605c40524ab381962ac60b980a4955f082c50d4aad885a10fa527c94b023624c2364c0cd017e2522361c3d1061106460fc819103ce0772084c17501be0422353c42b08791a5e2cf85928d0f10ac52740fb81b204fa07bc0fb002603da0a8c1510d85199616783a88c9b0e2451d460987120e8a2f5c5910b4916ae29582348b530e241d245638ae2165421d8491073115861c483a68aa30ddc213415182a2134c3644453862a0f821edc5470acd05460a885510b090d760bb813e865311ec052427d88f611e40c480a482a3182435383db0bd6054422984d106ba) (ReplayFast.packedGroup 6 0xf4041496d86b62ce248ec38515a1243e06c80dd07c524061b9832a915b06940d3880a8ec322b43da81a50ec122b60d481a70e811ae635c860f035618aa179c18105e60e842bb424f838206f4127819a912f008c510457785e2109a210c89701e50bce17981810aee048c1e58427115a108241ac177153d15de0c088350aed20e61a98630906b0bcc0c088391202044c20c8835025a25d241cc181107224061e584209073106441a8838915b20d448e4839921e045c4804835883205f41d2838d020520ae1e583a48cfb05f4083412182420604336867d0c890946128824d0559208619d834512d904560858115127d0bce0c082f305ee109a2a5c54b09d51ede1a882bd05bd1dde15c854488e30d1c23846cf862a0f9a365c3fb07c51ab610d81c087f30fe445683e08d570ddc4e746a586a60c5a2a3c7771445011e02385468d330cdc1d78a648d1f0324028817f14e5192603782130149079619e82b505ad067e0f281e1033e117a2d8c0df0b6118e60b48a4a872f0ac41cb82c6879b11cc230408d8d4a18e4302808d09ae1a22046c60516220f3432480fd01190f36355809b013a10141e686051622181434c86050cbe135c347867a879b18145888605079a1a6626b8652879b026c04e86ab080a0f341c486a5045a1ab44da864908e61b2c34c82c30d6a06a455646ad8c0a135c32046ab8d4a19242d586408d4b1a9432486ce8d4b135430246a188ba0c62046c605013602340298019001e17bc079818b030603ac4b7464989ae181231bc22d09b918d634b84488c370bd41d346058d56181431a86ac8c0b1a943508605158e167429586490c362cfc302463584c209ac31a86368517058c1454031815a00c220ec4ad09750f5620e837707aa20ac2bbc3cb084d15be2f98a5887ab10741bb8999107220d45a5838107aa15dc3db43d587d220842b7857f07aa04e437f4b4b86ee10742114b4981e229625a2ca290911294620084228c7f0334528463d9472142452c441d883a18fc31e8b45099e2a4c5a34b4587fe107431f863d168a13345a3c18913512d16200863f0c7a09f220ec29d030e062431f863d168a0ffc20e84c5014a08942444b45830e062431f863d09a20ca623c8328968711ec2684b4187fe2a4a59cc211156526a6148828f014926661fd8422925f04944cc892f021a26a2197c06b00e20cba584c4a109320962292c5251682233a0f7c1db03dd25a658487988c8b19b4322445183b62cfc2fb8450922f0dcc198454780e225a2134c26904de1ee2092c547024a043c48b4b3383b628d24bec8b31672232a4b4c2b90051247648e897d121e044c4ba491d923a25a448b491d8216043448e492391fa1d52425c08f16651eae42583e68c87087423f423384661eaa246c48d1246190c4e64b3f834a295a496c25b01c6129247ec7c903b62052119c8fd03b621f2118c2310465123659f892c846708cc0144399891a0e625a0c3ef11652cfe0e981c5125524b64f286431259225e06d80dd09492076116822b1039144e0c98512871f0e3c18c430f878e225a16ec32d05ba0c3c5094777878e0f043bb48978782225a511c78107761e2a271c4b7070a0c1c1f984e3144529865308302967b1e8c0d58810967710b42274b39860e220a511c3f314452cde2e384ba94470e145114b21870a12dc5904b358ab2159a590c42d16412cce049840c95fb0ffc2684a0187062bf245ac3c1116917f62fe8a00966309c413687b4955b2ab411a4b2f89ae2052596c44f165717f41eb4a79859e29e2166c2cd074d2ca61de83c30eed2c9e2a184e496272c4c2904b2583562c7a591c22b04ca2b2a556cadf15592c860d5822b09ba164c5624597845612dc2cb4b1f83521d5a58ec42d08a12c6e0d5823e89ff148c27f42c186aa0b0418e43938bfa113a013c02707252aae0d58aee92cf0b144b38aab08812c660518217080a134258bc0e302092c1658289fa962b0c14161832a962715fc1ea4af98456069457c4a25870a0fac5124acb81de2b2a2a2c3530631136626c85450591212e1a9840a895312a425784ab10952c4626b8626961f12bc25687b0961b2c343fd83eb0fe12c361f783ed0fc92c2e1e483c10fcd2c261df878a960f069411a4b058af6160a581c07514552c0646784d511b91646012801701e514961f983ed117510fe292859104722c0421f4a2b845603ac1328a2b02a52c0616180e9074d2bfe570823a95fb0e143bb48e589ae239257dc0ef07352be613182349033267c40c4563858a158a57bc07502a92bd6133809695e7149c2cc86a695e308ac25a84dc95df08ac11a4a0995be08ea39fca090e7d2bb62168ae095972b2c2bb4aeb86e6108a574c07306612b9e1b9841e85830afc1604ae58f5613543cc499f89ae267a504c4d7141123d647a84d511c522b61a4841e9143228426a84d711591cfe39f84d50e5d206640c84d5100529161a48a44959b06a43534ac1858a287255dc0d901e52ad616780f3074d14e629c827e955715cc2cd4aa38bfa0f620a2c175028908de2e385230ae208dc24a839a951b02ec26d4a4586aa122251acaab146a295a516c5970b49228e284823a9143228426988a29413134c398499f89a62012356c6ad09a61aaa4b1c4a9095e1eea4a8c0471545144e0b1851283cf079c4b1407f82d201fa145c2010515))) (q (q (ReplayFast.packedGroup 6 0x8c4a6840b128e0f4430b82771276078c225830d056a0ba2205c93306960d3e1f1831c86970134225845d0683144c49d4285850a25341a182e985be2512142c10505be251419b8949050a0cf44a3428586ea0df42a284730815063e043810701be24cc0b182051272013403281f70112063c19b83350509063e04380df1266058c03281f7040a24e402681070112007400c8105066602940c7894d129229d406482af927a073447f418f86720d0c2a08944820f006400e8105014e045c052834f1291021e06f893302c6081449c81f701a6006400e8023020a253c08380a7022e02944a4834b069a0d244a2894d128e111426183d1010e16b42ae84710b66061622581e31275021e08b8949069a25341a4894707a2021c281858b02760fdc2078185142a24d2083c94f01be24cc03281f702c6081449c804d051613dc2af84f50b1a13840c7894d020e11144a287b705d2251c171894907a210244a141078986081449c81f700460414238844b03c624ec301823d020d063e14580251522251433e82051272111402680df126601940fb816309ea138411e8603037624ec0c782db126e2abc49e428b868a0d04142c9450f6e251a104c4f50a7e0a120ffcab7061907de0ff81f7040b008c0de41ff927208144a081ff112e24ea0bec29f127905ee082810282eb057c503416d840e0ecc222861482af0b6c49e412f89c2180a095c30b1261045e05a80b9025d04160828945022e0bbc47f41178412240c082c1051292045c4988175126601940ab812b127201340b78935017205ec4a0820502fa281c4a6411782da24d408988ff022e0aba0b6c10512920cdc0958939007605b40b9817111fe24cc4a68941016a0ecc2da4117820a252419b812b12720ebc08b8935007605b40b888ff1266250405a85b4820b041417f88fe820b0414240894e816702cc243893c832b02dc059812f926a00ec47f412b88de24c40b78935011e027c09588ff141600540e1824d127e04bc157412b88de24c40b78935013e0414095894f127e0a2c126819488df027c1a388ff020a253c55e828a868f00ec49a830b822e0aba145c93703a62082082c1050413252c527812d02de24d2082c105051624d2082c09f022604ac498893f041224e4126810484130d1c089893105d625140588157009205ec4a0820902ea24cc03284f10a9e0c2c17a846f05b10c2e222890285170d1c0b7816d02e605c44988933129a25041458939061616d41d9890385d625121a3c347120625340be8a4e92070d1419d894505ce2522145c113126a012c145830b816602d4185893c851705c44a0820902e62534261834702da24cc0328157013e022429e81c1033208f4145893a8d1f282c47f42df86b20b7a185c487129104160e180230209017e19a82b3061500ee177894500be24e401d894f0d1e0714410c48312791a3e50689368cd724d408b894a801309dc09e400582ce012c121800309e2292428880090375000e00180050cd519260fb820d041e24e44a08193048618560dd84fb0c2916c647f80cb1235153614f89408a830ba44a444db853e24fa1eec051018e02920aec15d03f6155a100c067040213c21b0c34f0992106420542af8602252a155c343055e253202fc03b129e031410d805f037900ee155803b12790aae0628a77141624dc00a89971272071c155893e8077031450580c505f2250c1ee834500a2005c01d8937038a24e4180894b05fe29944a4854d0a9e02ec526856906c20d8c18f8903082225340b983530a8a19242258191127511be158894287bb0c044a583af126205bc538425b86a6096a1d5c2b505662514172894285b707140e6893711fe001e003810985fe2522003c445068a02ec0e688ff060228344a58935082e15a42a782d905b60ad400383ab128e04244a642af867a0cdc4a3894900e21a3a084c15b02b224cc2d88930800f0ad44a382b11286001c15781fd01760cdc02784f709ea136c2b685410a320c7c1b1810908da11bc22289391042253441c83dd12a224dc0c88a41833224ea410c0bb06c61044261894b12820bdc10c88ff157a074c49b4109863e0ad44a382af08961514209894c8203042449a810101be24cc0b182a1128104260ac81091265145617c894305de0bfc4a28821088a0ac428a8067040e11141018345047a290449a82f912860ac402682ff060225244a582d90172153c2b484f114ce057c0ac8903129a16c449944f3814a0ca42798a9294e722844cdc81901e21cfa224c42b08911e6e57284d309ae1e6a36ac99b0daa03bc368499b81d603b43a34911870a0e4a481c90313360c944a44903864e0c844a34417866e105c1b1470f86c2159c2ac830a8cdb297c1b046458e1e03bc376458781de03b437941218272161a087c66d0c8a0484481810f1221292e2178ad287370e041dc839a94470f2c2a84393860e0e4c1e941eb83d607a44c1496b92d625da4aec95d1356052c4bc41ef967e2a0c0f74597870a0c1c2cb85a5089d281650287e09443135c3d94a05858a1f424d0c4d3114d25be3fe81a70e991c4e0d481a50f25124e2498234872f1c4c07786f0806b00d41cb449192de0c1c5028491154525be1838b2c925b08b413fc1db04fd0afe0d48263045608fa12dc2bf07ba0c7212bc25704b605ec496810287c30f9c4d083e08107) (ReplayFast.packedGroup 6 0xc49c81690766001c49980e5009607dc0118a49040224ec10980b30386253c12c84b909861a32043c163128a034c004893100ba18e427c8003127205a4025808704022902043c0071266039c0ca893d00ff0834127405d800624e411e8023037d000e00489310006090c08089408007017449e8163128a021c4a7844501c600244988169076607dc069807f00062922080c05d127a0024498824109b5038e0b18945001224c4069820b041e24ec4a08243021218e2043c05d127a0024498816902c625141d981f701a6084408380b31492021c121893501a30a8c4a040b38046019c034893b0d52251a043c05d127a08440838009126205a40b18945076607dc0698a490412045202ec009126207341a388fe800f0174003894f001224c400c801d020a08440838101000e253c004893102c201940b18945009607dc199835506b613dc4a3894d0aaa0ad41d982d680bb0024498805d016624e4121894104820a6449f405d927a01740b18945001224c400c801d020a021c4a080d106660cdc15580e30149034649e808712820654003894f001224c40b0806502c625140fb80d3003200740828a4907660ebc4a6894b06b6284426483610b7e0c04068408780ba0654003894f016624e4004893102c201940b18945009607dc00c801d0046041409e84ef09ea16d40c785590a7e0ecc49d894d010e078c052844b08ba251c15a830d079e212c25e8288827b058c4a280091262006400e810506660cdc05289490192038e36480e280bb0654003894f016624e4004893102c2058c4a280d3004a0414051821d042e250449d824304ee01740c7813d06860cf41e7894d128e0c7423e840c800f02cc49c80091262058c4a2824b02da24f40ca800703fe23fc1218185128105b612580a302c625140598939088a0024498816101a60414105820f127625040c9864904ee090c0b683af040607fc4a6894b0a1e045c280894912b604f2125c163128a02cc49c8445001224c4126819500fe092c49e424d82c62514059893902ae002449880b3127207fc125c241127e0826121854c83ff058c4a28345001224c40b081f700ca012c27b855509ea13840598939088a06ee0dd800b05b101fe0b18945001224c40698019003a04140538117014a25241a68349129a01fc4a340b3804602cc0efc195132e24f2059c1df00460814109821912762504059818e83bf058c4a280091262006400e810506660d1419b894f1292086c31f80a50192038a0c7c009126201940b081f7009608220c2c20f039a24f2067c0091262006400e810514d2033c4a08a6b048624e20bec119022624fc153893482c70024498816311fe0bac527416380760bb4335410989f6180a080c0a507ba16c2071c91b11fd038652480b3847a06fa02ec5050a7e2a6a004c00900ba253c10d893900260244108893d01130734347405d81c20024059893d041a24e402680df1266082c49d808900ca07dc14584ef0a2a017447f40e181be24cc00480b3127a083c4a0820b127609dc10689390326022405181f701a60094526850103be04f4225844d079e0c744a340b3816624e407088ff0046075c49f824d037d03860048091151102ce0e682db11fe0bbc4a24007838a001c49b40898012028c06f8933003200740ac8163126a250401d8955043223fc49e81cd127100260048941040a24e4044894505de0422044c01d020a02cc0048941040a24e4044894f05b624f41ee81848113009406f80e101c602cc00e8019020a02941028939050a029c0048941009a24cc03281f702fa12940c784c9129a059404484f70b16157c080894708b20d3a0c7c105052e120c125893d039624fa0bec4c704a60a5a080c165056a0f44186844b0c8612f424083f708262522059c0091282081449c804d01be24cc0fb801d01260ccc059810102fa25140c7894f14c60d6c1aa8949129a251c0b28ab914dd063e49d82db127a14540c2c8ff039e136a0bec205127202cc080893b066600244a0804d01be24cc03281f706ae0d441ac894d128e253c0b283d109ee157c2dd83ab021323fc0e781cd02fa24fa059c1171292042405988fe8213045c084410180122504102893901be24cc0c28159126a00ec47f81cf127e092c08041858666081449c804d01be24cc03281f709ea13dc2c6855f010e253c0c28351128a11140c7844b08d9063e01181e2830b037c499806503ee0ccc1028939009a13dc2af80870046078c4a3894f066601940fb804d09ee157c27a858d089606141e8894d06ae2514222846c830b0ccc18682b5056625141718942810f0ccc011835906b60d544a2894d128e0f4415a81fe8013081449c804d01be24cc03281f701a6008c0b18087020e063c281800906660d641ad835509ee25144a689470abe0f4430b82b504ee06141864009803a006408280a5031e140c043810701be24cc0b182051272034c0128023050a0ba414389470696078c509893b079e0022143c025010e0ba416f8945020e037c499806503ee058c1028939009a0384071801d00320414052828509ee157c0c7853d00460ad41a081e308fe24ec25e8277050d0d06026810508960c341e7840b094a116c1a0440b898a1032174c087020e037c499806503ee058c1028939009a0094071801d00320414052828509ee157c0c7850301a6)) (q (ReplayFast.packedGroup 6 0x2b1c300401b8032135c302837709a6015c028868b095a027400d83cb06061b1c35d82c30976280c21d401b8032134c345867f0cb2197c316401980320ccc33d817b0d11006600c808c801f0154028800f00360aa40d882a70919006634486c100ae014400c83770d6a0c0c161843b0b36142c2b9805700a20ddc18182c30aa206042f780ed0cf6026c167860b01d22bdc33440ed8776287200cc0ed003219ec0bdc6530cbe189a00cc6c100aa014c00c800f02f6190414684b904be03cc25183a482f717bc1fd869b070a0fa425986b50856178c32940ed8b5619041bb85ef00a6006400789cf0cf603d4076817a8677197433082db0bb902761e0868a8137027404d85a9081a273a199c3cb01190c5e1e383c10cdd0c3618689da8397072c490430d888a2782185c3770911064e21881928167164c2ce85310a3e14ac0594121870a048217ec35509950bb618289fa85d308bc11687b285b703b41cd42d5893a0922157cb290f0a0ee43bd42ab864602a214bc4d311c90a2e47081db10d50a26389896e828f051c4b5414d8e461c641f98730828f25740a6814712a5092e586824b0fe5001620a800480f30cd4191835f14be01e2143c3cb07510a1619d836282e7109c0b9841e84fb0e7c50742538aa20ddc530424f86aa1a82126c0650ba1001619a80b9000a16f2125c80507e61f9a123ca370975090e2e1825e8483069c58f423d847a0eec1e38836847b20941e0882c843b0cec54641eb83d6000a10dc06703f213c210cc32d12f60caa0adc3850272056a109c4b907f6133a108c38d01e508362c3871501d61f8a00ec01d01e505e609c8b490a1205e2105c7ad0dea03c440d42098c9e28ca102c39701da03ac3f0420385fa0cc2100c575047107fe29288dc837702e420b409f813e06ea0fbc33d0d21077e190805e83870cdc53241bb851e2c62022c0f301ee011430441b7867e0c8420a8409166a17020dac21708ba2aa20cdc219038106561408246832710ac21984d8811302245978800831f04d41f34185845e091a0bdc0fd077625d2044c81501121fb425683b7101e202413984bb0b8e1654563875281130ddc20f8377102a022424486230c4a134c40b840107fe28a2044c81514ba063c1db881507d20fec3fb87ed030a1f7c0bd85c70ae2160450e89f905860c1448087cf011220220c7c6250c46109c0b9881509a609f440b41858c4618942008329079605f60c4842682f7188c31284d3102e10041ff87ed095a12ec1308a29091210041ff8a2909920ca40c482ac82f303c40a7416d953e0f920b5c3c71135042607e810882cf27244d281131255058e10c81c282b70c1c2fe844e82af08bc2dc414b80660b1c2a58076827b06ac2ca8523092610f2099c085093e1b3a097c5910872289c303412b885612cc24b412987120c541f083a6824b191407680eb0fb9047605f8080822f11cc4da411586920c5a088c33f0d8504260758265026613fc4eb410783522bfa082c52511dd040618a8a6c81ff10dc04240e788e61332072c47708e9038e25684ab1161033e4b980cf078e0f2444840e180e20d4c55840d184de1fba067c973117625cc1e2889880bb24bc02e80cf12e2049c48940cf8236044448540b3845a06ac49681db13aa052c11c408987722b02043c3c10975021618a846480bb049408e81310251016e19c816b0aad00ee06c8a3e801302e45474003800624c4004817d11fd00360cd81bc801300ec49a80030255001e19b85d48007000c0bd400582be2ae2001c02502c62514003893301ca039c0018333068a0d0c19e8337129e25344a3894907be0c7418b8459094a13141b78178800700144a780e11272000c4a68019003a002449a803b12da0aba004c0091262044c18588fe800b00244988013010a24f400289350226286447f400580b6000c4a68085127a0034004893101c224e402e81f702c62514222800501a102160b1894501c20b6c49c405b801a038449c8163128a002449881f7010a016c4a78445000a25041078156810b028c00680e11272000c4a68163128a002449880d3010a045c0ca8949127a033c108820b01fe253c49d84fd088a04ba02dc00d01c224e4004893103ee034c10e8217128224ec0b3824309d900360708939000625340b18945001224c408283af1296003408b819500ba252449e80a30832033c108820b080a253c49d84450c061a7c043400d801224c40708939001a056c0b38935128200ec47f81cd054624f2006c009126203f40b18945001224c41d7894b009607dc04480e3129e02cc277810105aa038449c80091262012c06981b7001a016c18088fe8203002449881f7009613c4288854f01c224e40b181bb1289038e070893902c625140048931009607dc22280e309e2153c28881ba81c7058c4a280e1127211140a8408981c624f404880e11272004c04440e381c224e40b18945001224c402581f70422082c4a7893b088a019c0da860281c3000c4a68205042624ec10d894f00ce07dc106893d032a0024498804b043225040b384f70abe021c27a853f0146034c011810501c2059c20684bd01fa0a22043c0071266058c4a283cf07be16cc4a3405d8032007408280a7022e02941a689488007000c49c805d0432081202ec0031272008c0ef8941010e058c4a280d3001224c402e863909f2) (ReplayFast.packedGroup 6 0x8bc0448807085e10643ed87e907030ee41c085c4890f020c561847b88e6114e243830a88831bf4414819f10650f2636c870d0e360ee424943998e02216c43083b9046d0dee1e4845281870f04431408386f6020c2698b250186135c1cc859d0a56295c438439989ae2c9435388ea8187020c26980c306f62c941cc813d0b8e11042ce852b14ae08ec07587068883110421e82c3091612ec1db805687332c9436e83990b3a14ac16643998d4e1e921bdc8190106134c06182410eae0204267896105a70a9c51141f58d4e204a061c0c303ea21fc38582c5878e08da0facb2503ea0b4c293859905890b4e106823a858b176c162847a83eb1e0c36e82c501e21b32061c7e30eae1f4c16285db0b3615cc1e382c5073207d2041c4d309c209f41bd87350f3e20340d28a23030203ac451815481030b4c061811d010602042b084c289c31cd440688a7081608da26dc2a908fd136614487fd15de20f21dfc4d7077e20644758b2506a1133e37980750fa5015e3048056898f0c0424686ad061501e605780788987212c211438f871e158225ec2f50aed0bc617882f5083d07c60f881f2893b06e44af423781e2176411b84ba892f135c3af4493895e17cc57c449189ae1d32243c2a905360cf42438a5089031f9409c86e483af061c0eb447f8912109c0b980e58312039223ec3ff02f90e3e2c8838e83e307440f8447b9156229c563878285ef249449384151231099e0ed847a84070bdc10141a1894a0684133445b88b625a2101c55304050da6239836909110d0e1a18ac488e312dc238444d8efa1de43bf8a01089911ee09c849088ef12d40dc8635158d10161e4840488df0f24237447589ae209a238c57d144911be1e0871888db11b441b84b3109111b625a84b711910f8625d85c70b2a069c5638ac507c1116e1e483c10f0906fe1e08786833b06fc4fe819d0799114e1e088b883ff07fc47944478cc6199a0b8c171099d038e25684ab01c622544408967117d0f0e25684ab117d0dd6215844684ab0dd41dc83c310bd026e1fd8255013629ea226c42b02ad0ed61e383830b89094e1b8842083ff21dc0ed879c838b1a5c21e41318f560f8a082c525020a07fc1f588cc8237135c3cb4119920a0714483408d811a27c408d89a4811b04c408c89a680e3118423180710119075e0c48316839f075c0ea81cf139508261da8ac4827f0f04323405787520ddc355825302e628f2012c29509720fec02b816d06aa0c641048025027d11162ca85a30bbe2c5459d4439859e158212dc2cf04b510de0d48aee886b12ac25d4433846a123c25d443193661ab424442cd81d608ea12dc36f15c60cac12d89ce8577135c3fe428581760a1214bc0b9086109f614b88f482ef099456e414182ee050210ec2bb04f9057e1c582cc820f09c4083415d83fa087205bc0b702b900260af800888630cdc533439b878e0f0442b438f871e0c6405080fb0735105e1e083850b89033e1db8427019d0fe61e488b484ff08bc13f43c587961824326838907f20f141658318877b0ef420b8826877b0f0c1de882488430b3c19842d185a2010c1d44419895e12ac4224417877220c2209c0eb0c79103644f819f116d102e1e388a68727061c1c94029808600a2202c3c110bd0ff626b86fa87ef03dc4c243e189ae239a1eec22f03b628ba1e2c38f0b51000e07b8002836308b40d843bf89a6135c421419f969203c40cf8528877712b425587ea85270a4c23d861c87270ff4211437590ae0ef442c436786ea0d9c052433f885e0e4a14ac4b9052a0cfa1d5c3c110c10e7e1e083c711250e6e4d68353071d0e5e0978420871f0e241f0437b8e6a1e7c03a888c86d7135c144436986d60dec052429d878e0f043ea416b878205aa0bec29d02fa02921adc5ab06b626d21a2c34514b106c61c080f103610d862988a5285e706042f2414f85e6053a19dc0e7051e0a44239835905360cea059c42d01650d661138a30816702cc21e418f860a063a1abc1ab15e90d461158096869f0c1c1c281390a720f621a6c3c1095a0d2e075856e8213060c1df8108868f29641c2834582722c4a1a1c5930b422c72022c5a907f6243c0224341845a2c6a199c28d00420cca19fc401099d0cf611382c7062e2bf2070c0c10101003e00780e081cb003c0724047801e011a19dc00f09e50cce00789a88653003c5a3431b801e2d1218bc00f065108c6007823085bb003c55942db801e0c6a163c00f1451029600780a4853b003c1b44029801e00a2133c00f13fd09561fd8452842b0c144ab420987f61b2c1c783e4833f15cc1cd410188e60c54080869d033e126410a80e68403030c04080c1091107d62b18b3683932b7c56340ef870603bc0d8c20115f505ee1338246802f0dcc573842705ba02fc5408219002e284a076c0ef04ca0822013c023004d027601e83a681370c5441a83e4811b003c21a405787f6132a02ac2b1058d014e116809680a326f44ef841513b9006e4c989090392260a007c00f0c26014c007826100aa095414e86810ce5006603a81f4801f006426b860506ee006c0078a2313320c5c02884ad0976171c2ca85710b02015c04686770cf22b1c2ff408d862e287451982c3011a0c5c2f38ac1067502364808aeb060a0fa44fc40578ae219c416d85e080a3288c18b8685095612ec34185c70b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x7ac13b82a3130d04a62c8815e8237127c2518256820308b408040b3835602ca080c1ab0d0d03b61c48130815f11cc55f80e7099605fc1b340ab94760844332400f801e0bf2022c1af004900861398045015e008405540af804202ba072c18f0c41030e12d8174804305d402280210896096a04fc467088900860228021013e02ae05582bf092d02ae58d84d71039027e0228021085a288425784d70fb21f1417483810fcd025e14483428043027c04b81750042011407280ab057e05d40618b1b035608b4562820b1411030e3ae8759037e1d6c0bc83b705e502ae15f86d306821bd204fc045085a05d40108097013e2c3c06180e501561d1c3df87d50fae08bc09c838501d902ae2168101045e1d0c05587c082030e043e087490fca12041c180ed8a7609fa072c37303ae0702061cb0f0e821ebc3d880ab877212ec2e3859515ad027e58786e10dbe1b8c372822f0701025e02284d3012e027c15f80e4813f1c1c1a086dc812f10b43f189630f761f2c11783810fe1011602280c3012e02ac0ba809f09a60efa04bc175008a008404b80ef04b5025e0ba83730186008426980ed15ce17940b9818904320d4c163847f040e1ea411581ab012e23e2076c3b70952080425d85c7027a1dcc1a6878c818705d4022808901da267c04fc101018611cc24d849908c2027c0f0801500462ad2076c1750042134c1b98b0f01de1eec07685c7044d03b63e5859501da1fec3f8838502ae10ac40940ed82520b0c21d881281cb0b14417404581ca03b4022815b0157046c0d584d70155056e0ad84af02fa0824157823709761d9c22685c6841308ac257813d0356135c2e380970976103412a417d89a605d408083be82b70ef411b8474808b039451084af09ae1f643e287e7008a1ffa076c17d07fa08ac26b815a81cb03b426980e50112296c10384af13ae14ac2e7830f0975081e1ea884e81cb05d41b9802109a60394077820d040e0b143c1882f10ba2274486813905862ba45154207961e1f8c3fd83c70b9903be1b980ef157e061c151833c84031b743798707095206ac12340ef95d60dcc2398abf14a20ffc1ac8225014903b60ba84d30042080407780890e221bfc3818725078e03b2077c17506e6008410382090b8e03bc257822789760edc20f847f084e0894113800f043103be37a86f70da61be411681ab078e03ba104c523027a1b544eb86d2840f1b8458786df0dc61b9c11783b508561bb2100c3730382067c39e81d783ae2662072c3730382287c07284bc83830dcc1c98adb06b2122410c8311058d06fe36982370eb5067e1b98315065a287c10c80bf0979066e1f7871681cb061c07240578796015a0bec4d70dd105d60d780e2827f0aec25d85c70a46135c09f415b8df61cb41ab86d6827f1cac0bb883c81c709cc01240e184c610da05cc0b902e9030e561833a8107134c106407f80fe097a026c0eb068900960418025009a030c08b89b508ce03840d484d701c6056c116813e82b72c6c04b88e6827f045c42f84ad080a0f82071c76b00a61e52070c0890922069c1a184d703b61f12061c083009a0a3410989b508ce009408b80e103520a4c08b828d04260a542d583e9136a119c071813d0b8e030c11f848f045a12ec1db839b027e099a061c0c3045a025c463873711aa03ac1a340c390c6030c20e40e381c608fc104822d0ec9038e3b780530f410386044842d01c2069c1a1820903b61ef418387c281c31d1436887490e96056c3a1404d809a009404180e10352135c40e823f012e08d429385990a3a10f421487950156221c39683cd00ea07644ea40e1809a0094057c49109ae1f143d982e9095e1ffc2158ac7037211dc2c9852d09ba09241d887e6815720fc1a888e6809b020c012804d091e12bc3b080ab07aa08fc587404d804a038c0d4802102fa020c148802106ee013423c84c903ae0b1c2128275098d01361bb819b0522008418580e1053e0a8c16389cd137a25844f089dd07fe01341038063015e05d44ef417d810605f40eb848304ea0ab20bec4d107fe1004163830a81570084239817d04020a4414781c106d20a7c15182c7139a26f44b089e107fe0db402682070156018c4ef817513b9038e041819f011200940718ad70b32172c0df84ba84cf11f435541bf80420a7422981d71445038e3a08743045e0224216874901c60f1420b874a833f020c010847a82fb29f4200833d06ee2afa071c7410e861d443a48747008b08bc2158380804b020c01280e3022e0aec26b879305122214395886b008a2cfa071c0250106038c26b87930512221439584d9008b0a2c02240e388e6080426b8793051222143958075107a067424e88de808b01d45424025890e020c02289b50b56009423383e904ce038c0cf83c305260a541ad81bf034a091c1db8a2302fa060434a84130bd1067e43a885310e62184433842f1221038e0418487008a00944da84670b560fa41338399033e06942f6839f01c615ba0cfc19f0db1099e3a787cd0dd602243e382670fe901160418487069e10641e483ab037e069459f82470a420edc298804507821c6c460883307ba22ba0dfc6d9037e0d2a1d5c76d103e0eac24943c9873211041e4819f073e124a0cfc787033e1df21a7c4870e9e1f3437580890f6a1f1c0ed822f09861fa41a783c50fe9130e24387c70f6a) (ReplayFast.packedGroup 6 0x278c15c863103f20c64225800b149a1464277861102ca269455289b0801707a40fc82b9009e07740c8818d001627340238391009602b40b281691362037c4d2404b8a9e0b5c1d9895115322692004c063009e03244f78339014e02e4004856500960d7c495832705f227a205cc041019227bc19c804b1256031c4f281f913c603fc2b485670a9e156427380b913da0ad419181e502220c241d989b1079e05144d240b9819227bc048845d00b600c455489cc80b70c7c193824f057227a2025c0590302023c078404193ea01044f280c70196053a020c063009e03244f78339014e07f414285650aae016c126816913ce04cc4d84005805227ac02789f3019227bc06080bf13ca272402589ed00d200144fa81fd017100164f682b5017e272406089e5017a24ac02780c913de27cc2338005008227a2002c02d02fe0c842b48567000a074c2a4855903f20b241a181de808327b403480bf139203044f2804f019227bc020818513c5010602080c1017a26bc037404b819227bc19c80a706c602fc05e804f019227bc19c80a70aca075c0a3402993e6012c0a089ed005225940ebc0bd018227940fe81f913ea278c0da806e805327cc06489ef067200a4275856d01fd00a64f9804b028227b415e808b03ae24ac06380c513ca27240fe81f913ea278c127845d063e285c018802f139a265448781970051075e0a089ed03b2279406589c903ae047c4ca41d9857a07f40fc89f513c6093c18f82210151075e02c808f03ad050606489ef0672023c0ec85670ab2139c0a089e50182032c063896513920c8c017899503af174c0b34141819227bc0fd89e703ae10241e783d1028226c20ecc0c913de029c1af832103ad012e06489ef13e60ce40258965017a02fc07f892b009203244f78339014e15940a3c24d02ce2a9c4d840ff819227bc0538362809703244f789f30672029c03180ff134a012c0b4855709ee15942c7835f063e0c9c19189e913da101c1e783f5075a0b844f840ff80c603244f789f30672029c0a389c9018a24ac02481d9049a016c4d880ff13cd076606489ef014e15941af832703af0b8c4f44079925600ac4f280c913de024403c81e900de075650d89e2828f018c06489ef13e60ce40a3800900920bbc4954147819227bc053856506be0c9c4f482e113e20b940a341d1932a27b40a489b101b225620dec1b513c5067e2e989a4819b059c08f8a9d1329032606480cd029f023c49589c901e3059c08f80f0828f04b44954133934a03fe06f835c81e3174c4ca409581a20084598408581fe03c4447808500e6094a042c8110e720254474808501362122078c811010a212439c87a3012a23a4072c075013703ac0bb8183028d02560428849102208ac4788b3d012a23dc04d80f10379026e04a88f711e21e8c04288491022232459088d701ca21e204ac7a3010a212440888790136025446b409b8f461ce44088085109204cc43c88f1167a0214424881104561ce40cf809b11ae04e40e881d7029d07460758738829f08e429085290afe142c1ec8153029e08520cfc81111e22cf439c8085109208ac07882390a4214c443c86c501de067c47d88d7027209ea0c2c1f9017104ce4478075145604e443c409b90f220443d1808510920256464873904ca05dc29085290a5a15cc0c28095050622a447d838901361b2c4478135160503fe45480851092204459188c881cb1e8c0ed881104560e242168b3d087e14d42d280e504fd021639c8085111e1e8c03a887901fe14a4285813303a2055409c88d703aa0a34109818311d1075643c8739010a223c408822d026603fc294850b0f4601d40aa818101a223ec26a88e911922b2c51188a882671ce4075881081ff1e8c43c8811045a0344583408590f2204411688f103aa1ce40688b3d14ae1484298808503b2066451a8279026a04e414088d7062a1b3c1f2849b09460e44121408583aa21e406881e111ae03fc0998085062a04d455384a10932118c28b82810ed2097a0f0c87901a2295c290857f03aa1ce409c851703c2119418283d707d213042d588fa83c3034443c8a570a4e166447884290879075e1c288c883ab21e447b87a3102207540688451085a23c20eac8f70f46119c4da88fb10f203440ed81a514ae148425f836083a3054c03a87a2839f17b40108204839b0f7c35241cb85660c940888b2700ed071e0d481be838306fc45681a90ea906fe456879c837b2bb411c41b3870a0fcc54a41b1845606e416a8af8834f06940f7407f8932128403f8b0880df01bc246409f86e6027c244419b879619920c7c36f084102b6056821a82ff0cd419085c082fb106c55083e28237126c08d412f825e12920bcc39d043a0c0a0b9c61b0749057e1f6819a81a309cc068802682b71e043c586db03621dc20abc26f0fa1009e137880a801b06f4013800c81a309cc068826f0c55051e284815481e322a4078873881a309bc0a382730fc21d543788811158e166c2b9809501a1051e139826f0de2051c3aa8157011223f42168ad70b2616742d0851f08aa07c4182807300ea2b643e841578262051e13782730eaa069c0a3808911fa0d0c4db8818828f045c40c413186ee0f2c26d8a2280df01bc0e781cb123d01be0e881c703aa24a2036c1cd12fd007e035801100de007c03686b90c1e06cc0a3898112ee)) (q (ReplayFast.packedGroup 6 0xe1453c8305079e00a4420803511da00ec02084b9009223a423382c10966113c1148a2c808322ec1828042805309941e588bb096e03f447481b10f31004e53c830504a601cc00980290fde026c38f4029960a2892009ca79079e0f2c009804b0896206402087b8802713541e5801306e2094c1678047157e0c0408b82a5055200a4545810e808f0f3c1b88a790796002c09481c7035e0c745098a15148a0a9402840418b5604a45094031879600c402080470096013442688cb01a20e14042887b0f4e2cfc116852b025623ca026c3cb09aa012c009808508e626d441b88230ec6211c23683850201004e1e788cd020a004c1c2887d009a1cfa025c8190112045c3dc40478096015404487ef08e60e14023822f0f9101561e58818809713541e5804b119a042439f404b8096232c084873a80970214025838511061e2c072871e809711cc11580470cea230a023ca2508e215e4214858105da117a020c031079622ec476838511c600d4420880311d210ac578852102ee1cba01ac3cb100603441e588bb070a0f3c08b81050e5e0134437403187960edc018888911760c1c1c2803b006a210440180470092119c22788e90b4e12cc02085b6809312e430e84cb05020fa4437822d02421cba023c803060e22ec021c8ef096206cc020c22d10dd00d627188ef006a200a01dc3cb085a238a01ac22b04ca12dc1c283070b2e2a542dc846707d214bc0ca84d0806300d426a88cd079e112c018883712fa021421787ef0f1600ec29385a708aa076c432403b84ca2aac461403181a216ac4da83e908ce00c40424035879600d41f5838510321f4448e85830af628943dc89b508ce0cfc042403580761c1401d83eb08960f3c38480350db624740ed85850b4e1884399403b87d6060c07583850076055c1a28854807724742c4850d02aa28e403a877080730344010402f81a200bc04440358e761c9c1838708806716ac13a403192fa220c45987ef11961e2c19f842f092a113c2fb8b06805f098c426402d885e1142015c2410f3e06944064029950e2c5c1d3401381a209cc4284003840a000a005c0d104e609a2004c03d157500161b581c0800300144e480091256000404689f1024e2a644ca400180020bec4f7400980020bfc4f7400781ee03cc06e83a28003000400380051392061c2a9892b14aa2a044ca8013021a040c4d24001800e154c00289c90002062c0b789a5000e24ac0868a551329001e004800713d20be40d7806e800f001c004c00505522722003c007125625944f2800b0a92001c49589e512ca0024005c32709d2156c2b480a9006217240f489cd13ea278c0cb81b5042e078c4f6844b00bd00264f2892b064e00cc03180051392153c03781d300122654021800b005227ac54c82eb011900a64ca8055072a03d2005c9950092034c06b80d9134a02344d8816102ba0bac4f582b1066e0b640e182c90966064c0e28374801300144e4810d134a06b454b400792ca0c0417789f107b627aa002c001000a24ac00389a5021609744ca4007800a24ac003899502460c044f84007800a24ac00085ae800b060402c811f025a059c4ca89f101ae00244f9800502062a9c05089b1056e1edc4f489ed05ce0f440db89ee800b01640c0812d13e200244f9811f132a059c06b80b113d600144d880f7072a0e844d689e9005a0ac40798591007a25940a481cb02960c9c4f6831f022a27ba002c0590302047c4ca816701ae18ca000c0011256001c4f8808d024e265404785d28003000417789ea800302f44b280c51392001c4f88005019227bc00589e900020c7c19189ed057220e40e683cf136205240ac80290276034c06a85c3134900a6283856d0375000606489ef066e03144e480bd12ca001c4f88005011e0a5c2b485670a9e1564273802f132a00a400082d7075e067a014c0bd12ca03144e4802f132a029c0478077008205241e7803b1361002e06289c9017a259406489ef064e00cc14b85690a9e152434c8055006a26941ca80391329001e180802912ca0bac4f5800501260244045892b008e272416e804b00de002c0d1808b012602444e482dd13ca03244f7802b0562016c27484eb0a9e15242b681c3000e0b242e484b306ea1a5c353405b8116024c04882dd13ca02a40f481d480970c7c002802912ca03244f7832313da0c9c4f487770116024c048804713920b7455f85be808f06040044041814e023c017807703ee0742014c005017a02fc004c9c9019a24aa002c0c913de27cc002841113e2002417589ea8013023c0488093019227bc4f9841513920b6c4b2841113e20024193800b85ea27a2004c00913da023c0488093019227bc20a89c905b6259403180c51256012406589e50672002c0f681e9139a278c0da8aa913ea112c0fe815d0b920fc42eb856a8017023c0488093019227bc20a89c905b62594062892b0672029c33680a8801303244f784151392032c4f2808f0122024c16d8965018a24ac19c82b50646002415584e909ca153c2a181e507d60c22004c0c913de0c8c053809103da07a44e689e31552112c387400593e600a44f5800512ca00244e480c50196002c03c89ec8017031449580cb13ca010406489ef0672029c005835f0ace01bc27380a903d206f2005c0cb13ca018c02780c913de0ce40538093011e0c7c193805b13d2) (ReplayFast.packedGroup 6 0x12c0d889d30502039c24c845f0f6e27441d8844315e1003647988c310ee07fc399800b010a12cc217880b045a1e7435981bf160e069c01680470a4e1484110822308d604dc09c851d0b4e18dc02481f308aa0e1c2ac8075061100260d5823a800b0034000800500120034010827c801b094c00980168013066c0c7803d079602aa002c371059e00142b08253143e096c004800d148603b2006c03d09720e5a002c0050252094c53c831d0126291c002825314f204a418e80a100d60b3c0298055001a0e9c24d848905360a9412c400d800a29e42418a4500690016167802907520bac02c83a7093e11841c6849b06fe10842a9819b065e0cac1898055060a00fc068831f079a120c0d781430806015c0188039002a1da408d82a7000a006c0c182f7001a047c4c84039835e154c54081a1000a0944223801b082a00e2014c42100b200f4014807108c2037406b803b091100a621080090aa60b3c197832b062600f416f83030796116402a8179094a12e420184a7076e295402c803f01a20c7c5218a8b156a014c0d68005003600e4082800d0496091c0c18028800b00144dc89c11386271c48c89bf135626ec0fc82b1016a137a02cc059059e0e9c195845d0332046c152848880b30b3c195845d084200f41ac807c80af00fc290852b0afe173c1e9801d02090156251809d0461014e2e98103071a0e9a021c2c300ad00fe021803e80a306ac02940438002134c0214045840a00040414039924e271c08989a2800f197c43b40018002045c04a800700022b0c0778044800f0254010841907f204fa000c001012a00e4000802108320dac0034039803a171c29184d700630a2401c8030800f001c0284001800205d2028c4d7006220f40bd8028801b00340a6815f0e4101360dc87b88097002c122401d809a135c06884d3003a012c45e401d81a201442698055097612b4255878d0fd606ac00e4055800e05ac0988a230d5602645648a7e80a3134c02588c4809b034408b80070976123c25684ab07761e244638b1b0785012e2568086801f003c05b4049801e13ba023c1a5166500fe3fc88d1010a00fc0d48acd0b3a14ac52b88688003000412d80f6808723743fd82710f221ca446981ab01d608ec29385990d4e2362020c089035223ca01fc0d11076098c3fc40258fa21bc403a8754801f0194033800f007e012c0248024807f00fc020800f00ca019c010804301a2022451a86508083003c01f806500ce010401080d109a6045c32d8a350c5d01060258049001e019403380258c3e28d4325400f804a00fc00780210c7612bc0248047000e12ea012c03f001e008402086bd0092068c03084d70d4603bc012400f801e00fc032806900ce134c02581a90c3218bc4da85ab022e119c1f4808916562c72025c03f09a6003c032806900ce1a4c35e89b50b56045c23383e90d6205442178b2b08ad012601f826b0c75003e01f806500ce012c06884d3009218bc00781a9146a196a025c03f0042003a024c03f01a2011c08b8007086a0542007c03f09a61af426b800f0d45011e2e385a30a6600fc02586bf0092008408b8046809727dc30f4047807e14cc28d806300ce011c4ea84d30c5d012604489d90ca1011e2fc89d90be9010e56285eb0d7d0106269803f8c5219544ec85370a3a1834031806713aa1ada00ec0d1097610cc2458ae08023004400e403b853601fa01cca57005100d6094831c801b05341f7800c80370a240c1899c802f199401e80aa800f001c00d83f8800f0f0401a837b002e096c1db80890072038c38e81a305a203ac003823b05861aba01ac01b08de2c2c22d80b30809006e0618017861e005c1cf829d0a8e2c6c116839a802f0344136823c801b0fac394400186de000421183ff001a13145288adb06350006006800b097209d40cd836f086200d4000801705e2245c01f81cf122a242a00bcadb098a10041ff831a801b0dbc020819b001e2d0456d803b001602440068049035e005c02385e50406010c2fd80c1003501261b7804116822b6c01d800f15ce108c02180bf0bf5011e1b78041168203e401d800f040a04942f684ab002e033c2f284bb0086171c2fd86ef0182027a00bc00f0836032c55f80168087024405782f50182245a020c40102e2294201dc317014a13341078488806b154c17c83308037006c08c81d300d900ce4e28919024e25e2003c007075100c640187fd004200a44cf89b508ce1d3408b808903b6025a014c02910d621b4215886f01a21f143b581af006200941db810701d2199412a403181a204f42e384bb095621b2014c86f004221aa011c15b0ea9003e56a83fb001e008c0c3832903122d0c0524023801e0fec4cc802309a20de4199402380460df44cc402387f6003c199802300660ab2011c4851331003e1fd80a1001e26641a4816c801f028404980a307f616ac0b6834906aa003c20f84d1093605f415082a30046058c18081ad00dd004e1e580130052233c58088b30ff21c9c084883b01a2045c4da88db08ce02143c7802d10d100a601483cb10321cfc07583cb15ca09f404288190356002c0e4823a805300a42398117010a0bec1758431001606bc0e08275061a0002014c3890052094c21c8a43148e03ec03d80f306b226b406d84c5025d00a617a838e80270f2c018801310060f2c01880131176))) (q (q (ReplayFast.packedGroup 4 0xf2c41586ab071a170c17c805c80430004010803880530f8c01f402787ce00fa010c01900850076010802b00a200b200cc007136a045c00a8001007a119c1a180410d4e167429580d10076295c11d80eb0031001e01e800100822bcc00080410856001c02380270052002c25a822f087a1a1c2c9852d0b3e00bc12483b10891001e000800b01c2295c00e40018002001a023c0010099009600080248027000400940238002008a001c001000501060008084807b00040e0403b8002248a00fc001003d00e60008a04806b00041194031800217c2017c0010fdd00b60008774805700043e8402980021f22013c0010f7100860008854803b0004411401b8002195a00cc0010e09005e00086f0802b0004020802f000e022443d8a570a4e16645668084801b0e2401f4001800200140ba400180020054139801709a61cd4406800d046d005e4d0801589a6008400e85c70a46034400080150ee600ac52b8756802b0084068801d0b8e04f42ca8001005607d2006c0010815001e46180271016003400388a4801b1e74405800b10ee1ccc0758a590a52142c293851d002a00340df81af000a222c0408075003225840a981f3043e09dc14c81e6802b09f4006c00d022e211c3ce880b037e06bc461822b00162c1c290852d08e612dc042819d0372) (ReplayFast.packedGroup 3 0xa4000400381ee0024015800b007a06bc0078021000600c40124021931e00dc08e8905025a00ca004c00b04c200ac01e81af001e0edc011800105ea01044c4842b00120082007c3770056103c18f80f7131a0a6415282a7130e260c4bc85e501760bac1b2898b0aca013c19b800e801706bc00c8035103200d400581a5003d002e01a800b003222844cd83f6806b002c015803d07ed00c6000800b005608ec293859900532b34020401380260e8a013c0270a8a00a2017c469006900b600c873e803f00643cd401b8b361674285852b02a608ec012400983562b840044011803600c4008801e8057011407482d3050e)) (q (ReplayFast.packedGroup 2 0x1674295800900560044098400990320b340164005800600141c582cb0026000a002c03d000200540688019008210ac21e85930b4200240028acf005e292a002c59d0a56000c002800d004e05cc09a80e90476006c00b40098006001400e4003800600645398019000620640058261003e069411d85270b32) (ReplayFast.packedGroup 0 0x38041000a00f4000842b000600640688001087a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15765 : (runProg 6 (evenMask 217) (s15765,get4 s15765 0) p15765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h94 h96 h100 h107 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s15765 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5399 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1143 7),Z2437,(R (R Z4218 u86 86) u107 107)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5720 u107 107) u115 115),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,Z1553,(R u120 (R u116 Z2910 116) 120),Z4588⟩,⟨⟨(R Z540 u76 76),Z6731,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u116 (R u100 Z1864 100) 116),Z3443,(R (R (R Z4973 u78 78) u93 93) u114 114)⟩,⟨⟨Z758,Z7083,Z758,Z758⟩,(R u57 Z2086 57),Z3735,(R (R Z5275 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5427 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u20 Z1183 20),(R (R Z2503 u110 110) u128 128),(R (R Z4295 u90 90) u115 115)⟩,⟨⟨(R u71 Z331 71),(R Z5772 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u96 Z1638 96),(R u121 Z2962 121),(R Z4650 u114 114)⟩,⟨⟨(R u12 Z558 12),Z6795,(R u12 Z558 12),(R u12 Z558 12)⟩,Z1925,Z3563,(R (R Z5028 u78 78) u107 107)⟩,⟨⟨Z859,Z7207,Z859,Z859⟩,Z2177,Z3801,(R (R Z5303 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5492 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1349,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4362 u124 124)⟩,⟨⟨(R u71 Z363 71),(R (R Z5803 u107 107) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1704 65),(R u64 Z3221 64),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z6892,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,(R u7 Z1993 7),Z3613,(R (R Z5193 u86 86) u90 90)⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z7404,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R u12 Z2252 12),Z3841,(R (R (R Z5331 u90 90) u93 93) u107 107)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5553 u93 93) u107 107) u114 114),Z194,Z194⟩,Z1394,(R (R Z2767 u118 118) u125 125),(R Z4518 u107 107)⟩,⟨⟨(R u65 Z427 65),(R Z5839 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u100 Z1846 100),Z3326,(R (R (R Z4938 u78 78) u90 90) u93 93)⟩,⟨⟨(R u7 Z716 7),Z6949,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2053 u36 36) u56 56),Z3671,(R (R Z5216 u86 86) u114 114)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z7530,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R (R Z2342 u110 110) u125 125),(R Z4090 u78 78),(R (R Z5380 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5404 u90 90) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1149 7),Z2451,(R (R Z4235 u86 86) u115 115)⟩,⟨⟨(R u7 Z317 7),(R Z5736 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1578 u32 32),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R Z545 u107 107),Z6737,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1893,Z3454,(R (R Z5010 u78 78) u124 124)⟩,⟨⟨(R u96 Z804 96),Z7087,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u121 Z2115 121),Z3741,(R (R (R Z5280 u86 86) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5467 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1235,Z2507,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u7 Z335 7),(R (R Z5781 u115 115) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 (R u94 Z1646 94) 96),(R u57 Z3019 57),Z4660⟩,⟨⟨(R u12 Z562 12),Z6807,(R u12 Z562 12),(R u12 Z562 12)⟩,(R (R Z1948 u46 46) u54 54),Z3569,(R Z5035 u78 78)⟩,⟨⟨(R u20 Z879 20),Z7253,(R u20 Z879 20),(R u20 Z879 20)⟩,(R (R Z2188 u110 110) u122 122),Z3808,(R Z5309 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5501 u115 115) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1365,(R Z2637 u52 52),(R Z4394 u93 93)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1735 u36 36),Z3257,(R Z4707 u115 115)⟩,⟨⟨Z654,Z6896,Z654,Z654⟩,(R u71 Z2007 71),Z3635,(R (R (R Z5199 u86 86) u90 90) u107 107)⟩,⟨⟨(R u20 Z973 20),Z7413,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u12 Z2261 12),Z3861,(R (R (R Z5338 u90 90) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5564 u93 93) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u20 (R u12 Z1402 12) 20),Z2836,(R Z4546 u124 124)⟩,⟨⟨Z440,(R (R Z5845 u115 115) u124 124),Z440,Z440⟩,(R u116 (R u100 Z1850 100) 116),Z3375,(R (R Z4945 u78 78) u90 90)⟩,⟨⟨(R u7 Z723 7),Z6976,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z2061 100),Z3691,(R (R Z5227 u86 86) u93 93)⟩,⟨⟨Z1079,Z7589,Z1079,Z1079⟩,Z2401,(R (R Z4100 u78 78) u114 114),(R (R (R Z5384 u90 90) u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1165 71),Z2459,(R Z4252 u86 86)⟩,⟨⟨(R u71 Z321 71),(R Z5754 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1589 96),(R u57 Z2945 57),Z4624⟩,⟨⟨(R u12 Z550 12),Z6749,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1899,Z3501,(R Z5017 u78 78)⟩,⟨⟨(R u1 Z817 1),Z7092,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2128 121),Z3763,(R Z5291 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5474 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1276 121),(R u57 Z2521 57),(R Z4316 u93 93)⟩,⟨⟨(R u7 Z339 7),(R (R Z5791 u107 107) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u1 Z1663 1),(R u57 Z3030 57),(R Z4679 u114 114)⟩,⟨⟨(R u12 Z566 12),Z6884,(R u12 Z566 12),(R u12 Z566 12)⟩,(R (R Z1976 u110 110) u118 118),Z3589,(R Z5041 u78 78)⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z7322,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,Z2204,Z3824,(R (R Z5318 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5508 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1384,(R (R Z2741 u54 54) u61 61),(R Z4407 u93 93)⟩,⟨⟨Z386,(R (R Z5826 u114 114) u124 124),Z386,Z386⟩,(R u100 Z1753 100),(R (R Z3261 u125 125) u128 128),(R (R (R Z4921 u78 78) u86 86) u90 90)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6901,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u71 Z2016 71),Z3647,(R (R (R Z5203 u86 86) u90 90) u115 115)⟩,⟨⟨(R u20 Z981 20),Z7494,(R u20 Z981 20),(R u20 Z981 20)⟩,Z2310,Z3866,(R (R Z5371 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5571 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u20 Z1409 20),Z2851,Z4558⟩,⟨⟨Z459,(R (R (R Z5855 u114 114) u115 115) u124 124),Z459,Z459⟩,(R u116 (R u100 Z1856 100) 116),Z3385,(R (R (R Z4950 u78 78) u90 90) u124 124)⟩,⟨⟨(R u71 Z739 71),Z7043,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u120 (R u100 Z2068 100) 120),Z3708,(R (R (R Z5233 u86 86) u93 93) u124 124)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z7593,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2411,(R (R Z4116 u78 78) u124 124),(R (R Z5389 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5417 u90 90) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1172 71),Z2485,(R Z4283 u90 90)⟩,⟨⟨(R u71 Z326 71),(R (R Z5759 u107 107) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u96 (R u94 Z1633 94) 96),(R u121 Z2955 121),Z4636⟩,⟨⟨(R u12 Z554 12),Z6779,(R u12 Z554 12),(R u12 Z554 12)⟩,Z1920,Z3524,(R (R Z5022 u78 78) u107 107)⟩,⟨⟨(R u65 Z849 65),Z7133,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2157 u46 46) u58 58),Z3780,(R (R Z5296 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5484,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1313 u30 30) u58 58),(R (R Z2556 u114 114) u115 115),Z4344⟩,⟨⟨(R u7 Z343 7),(R Z5798 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1692 65),(R u121 Z3057 121),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z609,Z6888,Z609,Z609⟩,(R u7 Z1986 7),Z3595,(R (R (R Z5049 u78 78) u115 115) u124 124)⟩,⟨⟨(R u20 Z926 20),Z7399,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2245,Z3835,(R (R Z5325 u90 90) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5544 u93 93),Z141,Z141⟩,Z1390,Z2757,(R Z4418 u93 93)⟩,⟨⟨(R u65 Z418 65),(R Z5831 u115 115),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1788 u36 36),Z3317,(R (R (R Z4931 u78 78) u86 86) u114 114)⟩,⟨⟨(R u7 Z707 7),Z6922,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u71 Z2022 71),Z3663,(R (R Z5208 u86 86) u93 93)⟩,⟨⟨Z1023,Z7523,Z1023,Z1023⟩,(R (R Z2320 u46 46) u61 61),(R (R Z4056 u78 78) u86 86),(R Z5375 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5579 u93 93) u115 115) u124 124),Z270,Z270⟩,(R (R Z1469 u30 30) u61 61),(R u120 Z2859 120),(R Z4570 u115 115)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5865 u115 115),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,(R u116 (R u100 Z1860 100) 116),Z3425,(R Z4958 u78 78)⟩,⟨⟨(R u71 Z746 71),Z7068,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z2074 100),Z3718,(R Z5269 u86 86)⟩,⟨(R u7 Z1132 7),Z2429,(R (R Z4199 u86 86) u93 93),(R (R Z5395 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5401 u90 90) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u7 Z1145 7),(R Z2448 u107 107),(R Z4224 u86 86)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5723 u107 107) u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z1566,(R u120 (R u116 Z2911 116) 120),(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6733,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u100 Z1866 100),Z3446,(R (R Z4975 u78 78) u93 93)⟩,⟨⟨(R u12 Z771 12),Z7084,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u57 Z2089 57),Z3737,(R Z5276 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5429 u93 93) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z1194 20),(R (R Z2504 u110 110) u128 128),(R Z4298 u90 90)⟩,⟨⟨(R u71 Z332 71),Z5773,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u96 Z1640 96),(R u121 Z2963 121),(R Z4651 u114 114)⟩,⟨⟨(R u12 Z559 12),Z6796,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1928,Z3564,(R Z5029 u78 78)⟩,⟨⟨Z864,Z7212,Z864,Z864⟩,(R (R Z2183 u110 110) u122 122),Z3803,(R (R (R Z5305 u86 86) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5493,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1358,Z2625,(R Z4364 u124 124)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1712,Z3231,(R (R Z4703 u115 115) u124 124)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z6893,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,(R u7 Z1995 7),Z3620,(R (R (R Z5194 u86 86) u90 90) u93 93)⟩,⟨⟨(R Z969 u115 115),Z7406,(R Z969 u115 115),(R Z969 u115 115)⟩,Z2254,Z3854,(R (R Z5332 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5555 u93 93) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u20 Z1396 20),(R (R Z2769 u118 118) u125 125),Z4524⟩,⟨⟨(R u65 Z428 65),(R (R Z5841 u114 114) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u116 (R u100 Z1847 100) 116),Z3333,(R (R Z4942 u78 78) u90 90)⟩,⟨⟨(R u7 Z719 7),Z6950,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2055 u36 36) u56 56),Z3677,(R (R Z5220 u86 86) u124 124)⟩,⟨⟨(R Z1072 u86 86),Z7568,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R (R Z2344 u110 110) u125 125),(R Z4092 u78 78),(R Z5381 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1158 71),(R Z2452 u107 107),(R (R Z4246 u86 86) u124 124)⟩,⟨⟨(R u71 Z318 71),(R (R Z5741 u114 114) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1579,(R u57 Z2939 57),(R Z4618 u107 107)⟩,⟨⟨(R u12 Z547 12),Z6738,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1894,Z3456,(R Z5011 u78 78)⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z7088,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,(R u121 Z2117 121),Z3754,(R (R (R Z5283 u86 86) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5469,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1239 57),(R u57 Z2509 57),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u7 Z336 7),(R Z5782 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u96 Z1649 96),(R u57 Z3020 57),(R Z4666 u124 124)⟩,⟨⟨(R u12 Z563 12),Z6808,(R u12 Z563 12),(R u12 Z563 12)⟩,(R (R Z1971 u110 110) u118 118),Z3570,(R (R Z5036 u78 78) u114 114)⟩,⟨⟨Z882,Z7293,Z882,Z882⟩,Z2194,Z3809,(R (R Z5312 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5502 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1373,Z2719,(R (R Z4399 u93 93) u114 114)⟩,⟨⟨(R u71 Z368 71),(R (R Z5812 u107 107) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u100 Z1740 100),(R (R Z3258 u125 125) u128 128),(R Z4714 u124 124)⟩,⟨⟨Z657,Z6897,Z657,Z657⟩,(R u71 Z2010 71),Z3641,(R (R Z5200 u86 86) u90 90)⟩,⟨⟨(R u20 Z975 20),Z7490,(R u20 Z975 20),(R u20 Z975 20)⟩,(R u100 Z2279 100),Z3862,(R (R Z5339 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5566 u93 93) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u20 Z1403 20),Z2837,(R Z4548 u124 124)⟩,⟨⟨(R u12 Z452 12),(R Z5846 u115 115),(R u12 Z452 12),(R u12 Z452 12)⟩,(R u116 (R u100 Z1852 100) 116),Z3380,(R (R (R Z4946 u78 78) u90 90) u114 114)⟩,⟨⟨(R u7 Z725 7),Z6983,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u120 (R u100 Z2062 100) 120),Z3694,(R (R Z5228 u86 86) u93 93)⟩,⟨⟨Z1082,Z7590,Z1082,Z1082⟩,Z2402,(R (R Z4103 u78 78) u115 115),(R (R (R Z5385 u90 90) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5411 u90 90) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1167 71),(R u64 Z2462 64),(R Z4254 u90 90)⟩,⟨⟨(R u71 Z322 71),(R (R Z5755 u107 107) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1597,(R u57 Z2946 57),(R Z4627 u114 114)⟩,⟨⟨(R u12 Z551 12),Z6754,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1903,Z3503,(R (R Z5019 u78 78) u124 124)⟩,⟨⟨(R u1 Z823 1),Z7096,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2131 u107 107),Z3775,(R (R Z5292 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5475 u107 107) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1277 121),(R u57 Z2522 57),Z4328⟩,⟨⟨(R u7 Z340 7),(R (R Z5794 u107 107) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u1 Z1666 1),(R u57 Z3032 57),(R (R Z4685 u114 114) u124 124)⟩,⟨⟨(R u12 Z569 12),Z6885,(R u12 Z569 12),(R u12 Z569 12)⟩,Z1977,Z3591,(R (R (R Z5045 u78 78) u114 114) u124 124)⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z7333,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,Z2207,Z3825,(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5536 u93 93) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1386,(R (R Z2743 u54 54) u61 61),(R (R Z4414 u93 93) u124 124)⟩,⟨⟨Z387,(R Z5827 u114 114),Z387,Z387⟩,(R Z1763 u114 114),(R u64 (R u62 Z3265 62) 64),(R (R Z4922 u78 78) u86 86)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6918,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u71 Z2018 71),Z3649,(R (R Z5204 u86 86) u90 90)⟩,⟨⟨(R u20 Z982 20),Z7500,(R u20 Z982 20),(R u20 Z982 20)⟩,(R (R Z2316 u46 46) u61 61),Z3868,(R Z5372 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5572 u93 93) u114 114) u115 115),Z247,Z247⟩,(R u20 (R u12 Z1414 12) 20),(R u120 Z2853 120),Z4560⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5858 u114 114) u124 124),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,(R u100 Z1857 100),Z3386,(R (R Z4951 u78 78) u90 90)⟩,⟨⟨(R u71 Z740 71),Z7048,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u120 Z2070 120),Z3713,(R (R Z5234 u86 86) u93 93)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7594,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2413,(R Z4120 u78 78),(R Z5390 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5421 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1174 71),Z2487,(R Z4286 u90 90)⟩,⟨⟨(R u71 Z327 71),(R Z5760 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u96 (R u94 Z1634 94) 96),(R u121 Z2956 121),(R Z4642 u124 124)⟩,⟨⟨(R u12 Z555 12),Z6783,(R u12 Z555 12),(R u12 Z555 12)⟩,Z1921,Z3528,(R (R (R Z5023 u78 78) u107 107) u114 114)⟩,⟨⟨(R u65 Z851 65),Z7158,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2159 u46 46) u58 58),Z3782,(R Z5297 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5486 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1314 u30 30) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4347 u114 114)⟩,⟨⟨(R u7 Z344 7),(R (R Z5800 u107 107) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1694 65),(R (R Z3095 u52 52) u58 58),(R Z4690 u114 114)⟩,⟨⟨Z621,Z6889,Z621,Z621⟩,(R u7 Z1987 7),Z3596,(R (R Z5052 u78 78) u124 124)⟩,⟨⟨Z943,Z7400,Z943,Z943⟩,(R u12 Z2246 12),Z3837,(R Z5326 u90 90)⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R (R Z5545 u93 93) u114 114),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,Z1391,Z2758,(R Z4419 u93 93)⟩,⟨⟨(R u65 Z421 65),(R Z5833 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1790 u36 36),Z3318,(R (R (R Z4935 u78 78) u86 86) u124 124)⟩,⟨⟨(R u7 Z710 7),Z6923,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2023 71),Z3665,(R Z5212 u86 86)⟩,⟨⟨Z1032,Z7524,Z1032,Z1032⟩,(R Z2321 u61 61),(R Z4064 u78 78),(R (R Z5376 u90 90) u114 114)⟩⟩,⟨⟨⟨Z286,(R (R Z5582 u93 93) u124 124),Z286,Z286⟩,(R (R Z1470 u30 30) u61 61),(R u120 Z2860 120),(R Z4582 u124 124)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z5868 u115 115) u124 124),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,(R u116 (R u100 Z1861 100) 116),Z3427,(R Z4959 u78 78)⟩,⟨⟨(R u71 Z748 71),Z7072,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u120 (R u100 Z2075 100) 120),Z3719,(R Z5270 u86 86)⟩,⟨(R u7 Z1137 7),Z2430,(R (R Z4200 u86 86) u93 93),(R Z5396 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5402 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u7 Z1146 7),(R Z2449 u107 107),(R Z4226 u86 86)⟩,⟨⟨(R u7 Z304 7),(R Z5732 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1574 u32 32),(R u120 Z2914 120),(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z6734,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,Z1871,Z3447,(R (R (R Z4977 u78 78) u93 93) u124 124)⟩,⟨⟨Z773,Z7085,Z773,Z773⟩,(R u57 Z2095 57),Z3738,(R (R Z5278 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5464 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 (R u96 Z1217 96) 120),(R Z2505 u128 128),(R Z4300 u90 90)⟩,⟨⟨(R u71 Z333 71),(R (R Z5777 u114 114) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u96 (R u94 Z1643 94) 96),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4654 u115 115)⟩,⟨⟨(R u12 Z560 12),Z6801,(R u12 Z560 12),(R u12 Z560 12)⟩,Z1931,Z3566,(R Z5032 u78 78)⟩,⟨⟨(R u20 Z875 20),Z7217,(R u20 Z875 20),(R u20 Z875 20)⟩,(R (R Z2185 u110 110) u122 122),Z3805,(R (R Z5306 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5494 u114 114) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1363,Z2632,Z4368⟩,⟨⟨(R u71 Z365 71),(R (R Z5806 u107 107) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1729,Z3254,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R Z651 u93 93),Z6894,(R Z651 u93 93),(R Z651 u93 93)⟩,(R u7 Z1996 7),Z3632,(R (R Z5197 u86 86) u90 90)⟩,⟨⟨(R u20 Z971 20),Z7407,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u12 Z2255 12),Z3858,(R (R Z5333 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5557 u93 93) u107 107) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u12 Z1397 12),(R (R Z2770 u118 118) u125 125),(R Z4535 u115 115)⟩,⟨⟨(R u65 Z430 65),(R Z5842 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u100 Z1848 100),Z3372,(R (R (R Z4943 u78 78) u90 90) u107 107)⟩,⟨⟨(R u7 Z720 7),Z6961,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2056 u36 36) u56 56),Z3689,(R (R Z5224 u86 86) u93 93)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),Z7578,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R (R Z2345 u110 110) u125 125),(R Z4096 u78 78),(R (R Z5382 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5407 u90 90) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1161 71),(R Z2453 u107 107),(R (R Z4247 u86 86) u124 124)⟩,⟨⟨(R u71 Z319 71),(R Z5742 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u96 Z1586 96),(R u57 Z2940 57),(R Z4619 u107 107)⟩,⟨⟨(R u12 Z548 12),Z6743,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1897,Z3458,(R (R Z5015 u78 78) u114 114)⟩,⟨⟨Z811,Z7090,Z811,Z811⟩,(R u121 Z2119 121),Z3756,(R (R Z5284 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5471 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1242 57),(R u57 Z2512 57),(R Z4310 u90 90)⟩,⟨⟨(R u7 Z337 7),(R Z5788 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u96 Z1657 96) u128 128),(R u57 Z3021 57),Z4670⟩,⟨⟨(R u12 Z564 12),Z6829,(R u12 Z564 12),(R u12 Z564 12)⟩,(R (R Z1974 u110 110) u118 118),Z3572,(R (R Z5037 u78 78) u115 115)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z7308,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,Z2196,Z3822,(R (R Z5313 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5504 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1375,Z2735,(R (R Z4403 u93 93) u115 115)⟩,⟨⟨(R u71 Z369 71),(R (R Z5816 u107 107) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1743,(R (R Z3259 u125 125) u128 128),(R Z4716 u124 124)⟩,⟨⟨Z663,Z6898,Z663,Z663⟩,(R u71 Z2012 71),Z3644,(R (R Z5201 u86 86) u90 90)⟩,⟨⟨(R u20 Z976 20),Z7491,(R u20 Z976 20),(R u20 Z976 20)⟩,(R (R (R Z2291 u76 76) u107 107) u124 124),Z3863,(R (R Z5367 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5567 u93 93) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u12 Z1404 12),(R Z2848 u56 56),Z4552⟩,⟨⟨(R u12 Z453 12),(R Z5848 u124 124),(R u12 Z453 12),(R u12 Z453 12)⟩,(R u100 Z1853 100),Z3382,(R (R (R Z4947 u78 78) u90 90) u115 115)⟩,⟨⟨(R u71 Z733 71),Z7017,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u120 Z2064 120),Z3696,(R (R (R Z5229 u86 86) u93 93) u114 114)⟩,⟨⟨Z1088,Z7591,Z1088,Z1088⟩,Z2404,(R Z4108 u78 78),(R (R Z5386 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5413 u90 90) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1169 71),Z2463,(R Z4256 u90 90)⟩,⟨⟨(R u71 Z324 71),(R (R Z5756 u107 107) u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1598,(R u57 Z2947 57),(R Z4628 u114 114)⟩,⟨⟨(R u12 Z552 12),Z6759,(R u12 Z552 12),(R u12 Z552 12)⟩,Z1905,Z3505,(R Z5020 u78 78)⟩,⟨⟨(R u65 Z840 65),Z7097,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2136,Z3776,(R (R Z5293 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5477 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1310 u30 30) u58 58),(R u121 Z2550 121),Z4340⟩,⟨⟨(R u7 Z341 7),(R (R Z5796 u107 107) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1672 1),(R u57 Z3033 57),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z599,Z6886,Z599,Z599⟩,(R u7 Z1981 7),Z3593,(R (R Z5046 u78 78) u114 114)⟩,⟨⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),Z7356,(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,Z2212,Z3830,(R (R Z5321 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5540 u93 93) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1388,(R (R Z2744 u54 54) u61 61),(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z5828 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1779,(R u64 (R u62 Z3267 62) 64),(R (R Z4927 u78 78) u86 86)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6919,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u71 Z2019 71),Z3651,(R (R (R Z5206 u86 86) u90 90) u124 124)⟩,⟨⟨(R u20 Z984 20),Z7512,(R u20 Z984 20),(R u20 Z984 20)⟩,(R (R Z2318 u46 46) u61 61),Z3875,(R (R Z5373 u90 90) u107 107)⟩⟩,⟨⟨⟨Z267,(R (R Z5573 u93 93) u114 114),Z267,Z267⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R u120 Z2854 120),Z4564⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z5862 u114 114) u124 124),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,(R u116 (R u100 Z1858 100) 116),Z3388,(R (R Z4952 u78 78) u93 93)⟩,⟨⟨(R u71 Z742 71),Z7049,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u120 Z2072 120),Z3715,(R (R Z5266 u86 86) u124 124)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z7596,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2423,(R (R Z4191 u86 86) u90 90),(R (R Z5391 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5424 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u71 Z1175 71),Z2489,(R Z4288 u90 90)⟩,⟨⟨(R u71 Z329 71),Z5767,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u96 (R u94 Z1635 94) 96),(R u121 Z2957 121),(R Z4644 u124 124)⟩,⟨⟨(R u12 Z556 12),Z6789,(R u12 Z556 12),(R u12 Z556 12)⟩,Z1923,Z3531,(R (R Z5025 u78 78) u107 107)⟩,⟨⟨(R u65 Z853 65),Z7192,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2166,Z3783,(R (R (R Z5301 u86 86) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5488 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1341,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4354⟩,⟨⟨(R u71 Z361 71),(R Z5801 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1698 65),Z3211,(R Z4691 u114 114)⟩,⟨⟨Z625,Z6890,Z625,Z625⟩,(R u7 Z1990 7),Z3610,(R Z5053 u78 78)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z7401,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,Z2248,Z3839,(R (R Z5329 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z5550 u93 93),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,Z1392,Z2761,Z4514⟩,⟨⟨(R u65 Z422 65),(R Z5837 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1791,Z3319,(R (R Z4936 u78 78) u86 86)⟩,⟨⟨(R u7 Z713 7),Z6932,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2030,Z3666,(R Z5214 u86 86)⟩,⟨⟨Z1046,Z7526,Z1046,Z1046⟩,Z2332,(R Z4078 u78 78),(R (R Z5377 u90 90) u115 115)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5586 u93 93) u124 124),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R (R Z1471 u30 30) u61 61),Z2866,(R Z4584 u124 124)⟩,⟨⟨(R u12 Z503 12),(R Z5871 u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,(R u100 Z1862 100),Z3428,(R (R Z4960 u78 78) u114 114)⟩,⟨⟨(R u71 Z749 71),Z7078,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u120 Z2076 120),Z3722,(R (R Z5271 u86 86) u114 114)⟩,⟨(R u7 Z1139 7),Z2431,(R Z4212 u86 86),(R (R Z5397 u90 90) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5403 u90 90) u114 114) u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u7 Z1148 7),(R Z2450 u107 107),(R Z4228 u86 86)⟩,⟨⟨(R u7 Z306 7),(R Z5733 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1577 u32 32),(R u120 (R u116 Z2923 116) 120),(R (R Z4603 u107 107) u115 115)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z6735,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,Z1879,Z3449,(R (R Z4978 u78 78) u93 93)⟩,⟨⟨(R u96 Z794 96),Z7086,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u57 Z2097 57),Z3739,(R (R (R Z5279 u86 86) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5466,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 (R u96 Z1228 96) 120),(R (R Z2506 u110 110) u128 128),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨Z334,(R Z5778 u114 114),Z334,Z334⟩,(R u96 (R u94 Z1644 94) 96),Z3018,(R Z4655 u115 115)⟩,⟨⟨(R u12 Z561 12),Z6803,(R u12 Z561 12),(R u12 Z561 12)⟩,Z1937,Z3568,(R (R Z5034 u78 78) u124 124)⟩,⟨⟨(R u20 Z877 20),Z7223,(R u20 Z877 20),(R u20 Z877 20)⟩,(R (R Z2187 u110 110) u122 122),Z3806,(R (R Z5308 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5497 u114 114) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1364,(R Z2635 u52 52),(R (R Z4388 u93 93) u107 107)⟩,⟨⟨(R u71 Z366 71),(R (R Z5807 u107 107) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1734 u36 36),Z3255,(R Z4706 u115 115)⟩,⟨⟨Z653,Z6895,Z653,Z653⟩,(R u7 Z1997 7),Z3633,(R (R Z5198 u86 86) u90 90)⟩,⟨⟨(R u20 Z972 20),Z7408,(R u20 Z972 20),(R u20 Z972 20)⟩,(R u12 Z2258 12),Z3859,(R (R (R Z5334 u90 90) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5560 u93 93) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1398,Z2825,Z4540⟩,⟨⟨(R u65 Z431 65),(R Z5843 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u100 Z1849 100),Z3373,(R (R Z4944 u78 78) u90 90)⟩,⟨⟨(R u7 Z722 7),Z6972,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u120 Z2059 120),Z3690,(R (R Z5225 u86 86) u93 93)⟩,⟨⟨Z1077,Z7588,Z1077,Z1077⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4098 u78 78) u114 114),(R (R Z5383 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5408 u90 90) u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1163 71),Z2454,(R (R Z4248 u86 86) u124 124)⟩,⟨⟨(R u71 Z320 71),(R (R Z5745 u115 115) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1588 96),(R u57 Z2941 57),(R Z4620 u107 107)⟩,⟨⟨(R u12 Z549 12),Z6744,(R u12 Z549 12),(R u12 Z549 12)⟩,Z1898,Z3500,(R (R Z5016 u78 78) u115 115)⟩,⟨⟨(R u1 Z814 1),Z7091,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2126 121),Z3757,(R (R Z5290 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5472,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u57 Z1248 57),(R u57 Z2518 57),(R Z4311 u90 90)⟩,⟨⟨(R u7 Z338 7),(R (R Z5790 u107 107) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1659,(R u57 Z3022 57),Z4672⟩,⟨⟨(R u12 Z565 12),Z6844,(R u12 Z565 12),(R u12 Z565 12)⟩,(R (R Z1975 u110 110) u118 118),Z3574,(R (R Z5040 u78 78) u124 124)⟩,⟨⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),Z7309,(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,Z2198,Z3823,(R Z5317 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1376,(R (R Z2740 u54 54) u61 61),(R (R Z4404 u93 93) u115 115)⟩,⟨⟨(R u71 Z370 71),(R Z5821 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u100 Z1749 100),(R (R Z3260 u125 125) u128 128),(R Z4730 u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6900,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u71 Z2013 71),Z3645,(R (R (R Z5202 u86 86) u90 90) u114 114)⟩,⟨⟨(R u20 Z978 20),Z7493,(R u20 Z978 20),(R u20 Z978 20)⟩,Z2295,Z3864,(R Z5369 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5570 u93 93) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u20 (R u12 Z1408 12) 20),(R Z2849 u56 56),(R Z4554 u107 107)⟩,⟨⟨(R u12 Z456 12),(R Z5852 u124 124),(R u12 Z456 12),(R u12 Z456 12)⟩,(R u116 (R u100 Z1854 100) 116),Z3384,(R (R Z4948 u78 78) u90 90)⟩,⟨⟨(R u71 Z736 71),Z7038,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u100 Z2067 100),Z3707,(R (R Z5231 u86 86) u93 93)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7592,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2407,(R (R Z4114 u78 78) u124 124),(R (R (R Z5388 u90 90) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5414 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1171 71),Z2472,(R Z4272 u90 90)⟩,⟨⟨(R u71 Z325 71),(R Z5757 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1605 u93 93),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4631 u115 115)⟩,⟨⟨(R u12 Z553 12),Z6760,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1919,Z3519,(R (R Z5021 u78 78) u107 107)⟩,⟨⟨(R u65 Z843 65),Z7108,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2151,Z3778,(R Z5294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5479 u107 107) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1311 u30 30) u58 58),(R u121 Z2551 121),Z4342⟩,⟨⟨(R u7 Z342 7),(R (R Z5797 u107 107) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1689 65),(R u57 Z3034 57),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨Z602,Z6887,Z602,Z602⟩,(R u7 Z1984 7),Z3594,(R (R Z5047 u78 78) u115 115)⟩,⟨⟨(R u20 Z921 20),Z7357,(R u20 Z921 20),(R u20 Z921 20)⟩,Z2242,Z3833,(R Z5323 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5542 u93 93) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1389,(R Z2745 u61 61),(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u65 Z415 65),(R (R Z5830 u115 115) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1787 u36 36),(R u64 (R u62 Z3276 62) 64),(R (R Z4930 u78 78) u86 86)⟩,⟨⟨Z705,Z6920,Z705,Z705⟩,(R u71 Z2021 71),Z3661,(R (R Z5207 u86 86) u90 90)⟩,⟨⟨(R u20 Z987 20),Z7513,(R u20 Z987 20),(R u20 Z987 20)⟩,(R (R Z2319 u46 46) u61 61),Z3881,(R Z5374 u90 90)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5575 u93 93) u114 114) u124 124),Z269,Z269⟩,Z1461,(R u120 Z2855 120),(R Z4566 u114 114)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5864 u115 115) u124 124),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,(R u100 Z1859 100),Z3390,(R Z4956 u78 78)⟩,⟨⟨(R u71 Z745 71),Z7054,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u120 (R u100 Z2073 100) 120),Z3716,(R (R Z5268 u86 86) u107 107)⟩,⟨⟨Z1129,Z7646,Z1129,Z1129⟩,Z2425,(R Z4196 u86 86),(R Z5393 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5425 u93 93) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1182,(R (R Z2501 u110 110) u128 128),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u71 Z330 71),(R Z5769 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u96 Z1637 96),(R u121 Z2961 121),Z4648⟩,⟨⟨(R u12 Z557 12),Z6793,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1924,Z3534,(R (R (R Z5027 u78 78) u107 107) u124 124)⟩,⟨⟨(R u65 Z856 65),Z7198,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2171,Z3784,(R (R Z5302 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5490,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1347,(R (R Z2585 u54 54) u58 58),Z4356⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1703 65),(R u64 Z3220 64),(R Z4695 u115 115)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z6891,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,(R u7 Z1992 7),Z3611,(R (R Z5056 u78 78) u124 124)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z7403,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u12 Z2249 12),Z3840,(R (R Z5330 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5552 u93 93) u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1393,(R (R Z2766 u118 118) u125 125),Z4516⟩,⟨⟨(R u65 Z424 65),(R (R Z5838 u114 114) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1817 u107 107) u115 115),Z3322,(R (R Z4937 u78 78) u90 90)⟩,⟨⟨(R u7 Z714 7),Z6946,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2052 u36 36),Z3670,(R Z5215 u86 86)⟩,⟨⟨Z1049,Z7528,Z1049,Z1049⟩,Z2336,(R Z4080 u78 78),(R Z5378 u90 90)⟩⟩,⟨⟨⟨(R Z295 u78 78),Z5716,(R Z295 u78 78),(R Z295 u78 78)⟩,(R (R Z1472 u30 30) u61 61),(R Z2877 u115 115),Z4586⟩,⟨⟨Z519,Z6713,Z519,Z519⟩,(R u116 (R u100 Z1863 100) 116),Z3433,(R Z4962 u78 78)⟩,⟨⟨(R u71 Z751 71),Z7082,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2083,Z3733,(R (R Z5272 u86 86) u115 115)⟩,⟨(R u7 Z1141 7),Z2435,(R Z4214 u86 86),(R (R Z5398 u90 90) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15765 ok15765)
