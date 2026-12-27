import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s19359 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 675621314274443284) (lf 155653) (lf 155653)) (lf 7449600047) (lf 876643) (lf 3219847)) (node (node (lf 14026940553) (lf 8781541988576371720240) (lf 14026940553) (lf 14026940553)) (lf 17114325167) (lf 7315742821) (lf 8855355982071061905448)) (node (lf 972865490711117960) (lf 44535388921925) (lf 139654621749430) (lf 125358956118106)) (node (lf 100616656707747) (lf 12544308436063486509076) (lf 3350935) (lf 6051198663690790535176))) (node (node (node (lf 11074084997) (lf 8781442893991406600212) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 128108474425541) (lf 8264898033328603856920)) (node (lf 14161240211) (lf 14161584323) (lf 140203907735787) (lf 1966192)) (node (lf 4228128799) (lf 5436465223) (lf 140204243271870) (lf 139654083887216)) (node (lf 57727112241161) (lf 1777753) (lf 3424597) (lf 6494001586253917896712))) (node (node (node (lf 83572548509828) (lf 7305631313796454940698) (lf 83572548509828) (lf 83572548509828)) (lf 11437260579116744491030) (lf 1908841) (lf 128653061865496)) (node (lf 100615582834835) (lf 125907840311429) (lf 62129722695761) (lf 131956025983066)) (node (lf 10625756950164884619280) (lf 1712209) (lf 3326223) (lf 9150593986731289870426)) (node (lf 97318121808009) (lf 1117015867454554264) (lf 3375461) (lf 5903624713299868942348))) (node (node (node (lf 1695903) (lf 7969786163542802956324) (lf 1695903) (lf 1695903)) (lf 8120508441) (lf 136355549880488) (lf 112161460944936)) (node (lf 5972893717) (lf 12175328513094859710530) (lf 811091) (lf 128655075131446)) (node (lf 12013854883) (lf 1080978823360118928) (lf 3457325) (lf 9150666053121420951658)) (node (lf 3288686629) (lf 105785658228184424664121374) (lf 3408241) (lf 6125012663782550487052)))) (node (node (node (node (lf 1335429) (lf 7305604288900155785236) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 15772442819) (lf 3441021)) (node (node (lf 7674638256168252833928) (lf 972881979425620030) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1144019320927797406) (lf 7584194637) (lf 8855491090059883266088)) (node (lf 120407194820755) (lf 44535388872717) (lf 136905708339416) (lf 139652607492186)) (node (lf 100066833784994) (lf 118761551708356) (lf 3162443) (lf 7969669054559328321544))) (node (node (node (lf 13221601413) (lf 936830092662407188) (lf 13221601413) (lf 13221601413)) (lf 16174686353) (lf 127558718603460) (lf 1245208)) (node (lf 117108257235091) (lf 15235342531) (lf 140203907735727) (lf 125358016593996)) (node (lf 6375596059) (lf 6375989323) (lf 3252619) (lf 8634103159368411021388)) (node (lf 7046766629) (lf 8120967257) (lf 3490135) (lf 6494019600652427411464))) (node (node (node (lf 630797) (lf 972862188216320026) (lf 630797) (lf 630797)) (lf 105015642742935) (lf 8121098345) (lf 8412634115505134338072)) (node (lf 86871620378770) (lf 1026932878448541828) (lf 13577312605488510795824) (lf 131956697071716)) (node (lf 10805780625) (lf 12396716465226540220432) (lf 3293463) (lf 8855464099248444571744)) (node (lf 792726454291169416) (lf 1558297154224275482) (lf 3359079) (lf 6493920523659648335884))) (node (node (node (lf 2214731785) (lf 972867685774458916) (lf 2214731785) (lf 2214731785)) (lf 4228276251) (lf 58830516477995) (lf 136350717116456)) (node (lf 88520954929301) (lf 129206509478091) (lf 2023635) (lf 119860458373196)) (node (lf 1351717) (lf 696403) (lf 3326257) (lf 666609718516678668)) (node (lf 3288637453) (lf 53332287299617) (lf 3359091) (lf 6051252709085342334988)))) (node (node (node (node (lf 1597603) (lf 7231844334202947633172) (lf 1597603) (lf 1597603)) (lf 12819226791) (lf 59930430972003) (lf 3359103)) (node (lf 10134659219) (lf 1450145) (lf 893005) (lf 131953610063926)) (node (lf 119857371898002) (lf 114912724082885) (lf 25502318700) (lf 128658162139236)) (node (lf 26940786663461) (lf 118761551593620) (lf 3457357) (lf 7969714090555602108424))) (node (node (node (lf 9740061028098951421956) (lf 747680007824130070) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 12282388627) (lf 7047241799) (lf 125354526933016)) (node (lf 116558434312338) (lf 1613893) (lf 1144046262788374702) (lf 123159530176596)) (node (lf 10805829787) (lf 7449862223) (lf 3227913) (lf 8265123246295321624660)) (node (lf 57727649128457) (lf 136904298930389) (lf 3473755) (lf 8560081958509419560968))) (node (node (node (lf 13691363460) (lf 855771896439357472) (lf 13691363460) (lf 13691363460)) (lf 855784546461073558) (lf 13282196226605860028456) (lf 8412697165899917639704)) (node (lf 1253401) (lf 13826056386) (lf 132507192074417) (lf 139653681234026)) (node (lf 1008894837821472912) (lf 132505178595533) (lf 3277089) (lf 9371999954911015813216)) (node (lf 1044931881915957384) (lf 14698496154) (lf 3228009) (lf 7453151215494289850380))) (node (node (node (lf 5436088337) (lf 792724800190939174) (lf 5436088337) (lf 5436088337)) (lf 172627486720026) (lf 131407411962059) (lf 112161460944936)) (node (lf 119307280507017) (lf 129207314800843) (lf 1728691) (lf 136353133035596)) (node (lf 92370051022980) (lf 14295916739) (lf 3277113) (lf 5682227753418909384712)) (node (lf 3288719399) (lf 15101264080) (lf 3506547) (lf 7969714092754625363980)))) (node (node (node (node (lf 4630585349) (lf 6272631656766815633428) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 57731139018789) (lf 3506559)) (node (lf 10403111059) (lf 5033730115) (lf 8523751535) (lf 1785946)) (node (lf 2214764557) (lf 112713499443340) (lf 210015244632126) (lf 131957099724906)) (node (lf 26940786663433) (lf 6376022087) (lf 3293521) (lf 6493992579054663139336))) (node (node (node (lf 1188972293469110281) (lf 1071939182069006358) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 4228309031) (lf 6644359207) (lf 112160387203096)) (node (lf 1237015) (lf 125907840311491) (lf 1974385) (lf 136353669906516)) (node (lf 12819095707) (lf 13893198023) (lf 3162383) (lf 9371999948313946046548)) (node (lf 128104447402149) (lf 136354476007636) (lf 3375457) (lf 1044909887320735752))) (node (node (node (lf 1302673) (lf 747687704405524516) (lf 1302673) (lf 1302673)) (lf 1107989974220062870) (lf 136905372803241) (lf 9150638986443679940632)) (node (lf 1677910025) (lf 13826056386) (lf 132507124957360) (lf 116560447045686)) (node (lf 11476967587) (lf 132505178579089) (lf 3227943) (lf 9150639028225121796196)) (node (lf 11678343330) (lf 69825498701915) (lf 3457387) (lf 8559955859918876213260))) (node (node (node (lf 11879456909) (lf 972868785286086694) (lf 11879456909) (lf 11879456909)) (lf 11732696719070564040734) (lf 130857656139946) (lf 125355600674856)) (node (lf 720660063086346376) (lf 1053962173398221003) (lf 958549) (lf 128657088397396)) (node (lf 125355601207428) (lf 981901281160872082) (lf 3473723) (lf 6493884492663606050824)) (node (lf 4228243499) (lf 123709555343520) (lf 3424633) (lf 936825694615896076))))) (node (node (node (node (node (lf 286725) (lf 6051225691885624573972) (lf 286725) (lf 286725)) (lf 11879702699) (lf 15772459235) (lf 3375485)) (node (node (lf 11879587985) (lf 972874282844225584) (lf 11879587985) (lf 11879587985)) (lf 17114325151) (lf 7315742797) (lf 9150503887250951602216)) (node (lf 1269787) (lf 59928820162635) (lf 2039929) (lf 128657491050586)) (node (lf 100617059377319) (lf 119311307530437) (lf 3547567) (lf 6493920521460625080328))) (node (node (node (lf 13221568645) (lf 7453367392674450538516) (lf 13221568645) (lf 13221568645)) (lf 16174686383) (lf 128108474425509) (lf 8412471985918548705304)) (node (lf 7748434236364146507923) (lf 15235326147) (lf 132507192090831) (lf 2031736)) (node (lf 6375612447) (lf 6376005711) (lf 17114775742) (lf 139654620758136)) (node (lf 3288670245) (lf 6510288981) (lf 3473749) (lf 7969741112153366380552))) (node (node (node (lf 92368641532036) (lf 7969714100451206758426) (lf 92368641532036) (lf 92368641532036)) (lf 105015642841255) (lf 7584161893) (lf 131951596797976)) (node (lf 100615985504407) (lf 125908377182341) (lf 62129454063665) (lf 139652607492186)) (node (lf 10805829785) (lf 62128917192783) (lf 3162391) (lf 9371999951612480929882)) (node (lf 128104984289445) (lf 1794139) (lf 3424613) (lf 6051198665889813790732))) (node (node (node (lf 1695919) (lf 792723700679311396) (lf 1695919) (lf 1695919)) (lf 171531867439144) (lf 1925227) (lf 116559507521576)) (node (lf 2214797321) (lf 12175328519692063703115) (lf 679987) (lf 136351656640566)) (node (lf 15235080355) (lf 1080987069898670224) (lf 3178801) (lf 9372026982006338224234)) (node (lf 3288686605) (lf 1843297) (lf 3441009) (lf 7231817308207136849932)))) (node (node (node (node (lf 1597573) (lf 7969687075554907602964) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 15772442787) (lf 3473789)) (node (node (lf 1204243) (lf 972886377472131142) (lf 1204243) (lf 1204243)) (lf 1564849) (lf 925805) (lf 1490998)) (node (lf 10604470418) (lf 12249124497688531386436) (lf 16712122600) (lf 125359358771296)) (node (lf 100067236446375) (lf 118761551708308) (lf 3195211) (lf 675614717204676616))) (node (node (node (lf 11074183301) (lf 7969714098252183502870) (lf 11074183301) (lf 11074183301)) (lf 1080961229026295952) (lf 127558718603428) (lf 112160387203096)) (node (lf 117108257235077) (lf 14161633475) (lf 140203773485263) (lf 128656551526476)) (node (lf 4228112407) (lf 7449731147) (lf 3318163) (lf 8855464088253328293964)) (node (lf 57727112224777) (lf 6510288921) (lf 3359067) (lf 765686709752250376))) (node (node (node (lf 9664831620) (lf 1071941381092261914) (lf 9664831620) (lf 9664831620)) (lf 135802505322663) (lf 7584161833) (lf 8855392002071987912728)) (node (lf 100065759912082) (lf 1026937276495052932) (lf 13577312605488242360368) (lf 136354743648356)) (node (lf 123705863905425) (lf 101553901350691461298487312) (lf 3522845) (lf 9371972933313251541088)) (node (lf 1044931881915957412) (lf 1558295504352788506) (lf 3408231) (lf 7010429357724455305228))) (node (node (node (lf 3288473609) (lf 1044925280483524644) (lf 3288473609) (lf 3288473609)) (lf 4228210715) (lf 13355938164705535475786) (lf 139649252048936)) (node (lf 119307280507029) (lf 120410282221763) (lf 2023603) (lf 123158993305676)) (node (lf 6778331173) (lf 6107603027) (lf 3359031) (lf 792723702222815268)) (node (lf 1351139265060569100) (lf 1585320401457315920) (lf 3391859) (lf 6125039685380314759180)))) (node (node (node (node (lf 106663500726404) (lf 7305631310497920057364) (lf 106663500726404) (lf 106663500726404)) (lf 16040452263) (lf 57731139264581) (lf 3383707)) (node (lf 10403094675) (lf 12752126112) (lf 1957999) (lf 136351656640566)) (node (lf 2214813717) (lf 114362968260804) (lf 2089087) (lf 131956697071716)) (node (lf 2751782949) (lf 6376071239) (lf 3178833) (lf 720650713478463496))) (node (node (node (lf 1188963496839159812) (lf 8781442895090918227990) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 100067571941522) (lf 7449944135) (lf 131951596797976)) (node (lf 954846693886673028) (lf 55531042086981) (lf 1080995317913600174) (lf 125358553464916)) (node (lf 10805829783) (lf 14027448523) (lf 3260681) (lf 8855446078252865290324)) (node (lf 7046766601) (lf 123709622493337) (lf 3490139) (lf 855758702299824136))) (node (node (node (lf 385041) (lf 936836689732173856) (lf 385041) (lf 385041)) (lf 1107989974220161190) (lf 136905372803301) (lf 9371927857734559154200)) (node (lf 1677910037) (lf 13826056386) (lf 132507191877809) (lf 136355548954736)) (node (lf 2617548835) (lf 132506252353743) (lf 3293473) (lf 9372026976508780085344)) (node (lf 1044931881915941000) (lf 120410617757850) (lf 3359083) (lf 7674512144379207122956))) (node (node (node (lf 5436219409) (lf 8560081975002093977638) (lf 5436219409) (lf 5436219409)) (lf 172626681348122) (lf 131407411962027) (lf 116559507521576)) (node (lf 88520954912905) (lf 129207314768067) (lf 135255098540210) (lf 119860995244116)) (node (lf 125355601207458) (lf 14295916691) (lf 3359035) (lf 5903588682303826657288)) (node (lf 4228259887) (lf 15101264032) (lf 3252619) (lf 7231862344203410636812)))) (node (node (node (node (lf 4630814725) (lf 6493992585651732906004) (lf 4630814725) (lf 4630814725)) (lf 7583703081) (lf 107598678076773038304280644) (lf 92369177608216)) (node (lf 12013723795) (lf 5033746499) (lf 69826572574799) (lf 1835104)) (node (lf 156132798791692) (lf 114362968211596) (lf 210015244501054) (lf 136355146301546)) (node (lf 57727649128487) (lf 6375923735) (lf 3342673) (lf 7969732104954111623176))) (node (node (node (lf 84122371432581) (lf 6051252716781923729434) (lf 84122371432581) (lf 84122371432581)) (lf 4228309015) (lf 7449665575) (lf 116558433779736)) (node (lf 2080579607) (lf 125908377182403) (lf 62129856913489) (lf 139652204838996)) (node (lf 12819095703) (lf 16040714443) (lf 3244303) (lf 9372026969911710318676)) (node (lf 97318121824393) (lf 123159866671256) (lf 3440993) (lf 1071931485487611912))) (node (node (node (lf 1433745) (lf 8560036937906308562980) (lf 1433745) (lf 1433745)) (lf 3691323417) (lf 136355549880548) (lf 9372062965723380514840)) (node (lf 5972893719) (lf 1663051) (lf 1085498367650955440) (lf 119858981978166)) (node (lf 12013838499) (lf 132506252353681) (lf 3260711) (lf 9150666049822886068324)) (node (lf 128654538793122) (lf 53332690034719) (lf 3285391) (lf 8781316788803793485836))) (node (node (node (lf 14026940557) (lf 8781623047872106397734) (lf 14026940557) (lf 14026940557)) (lf 12819292335) (lf 130857655943338) (lf 128654135607336)) (node (lf 972865490711134356) (lf 1053962173263995074) (lf 17114800375) (lf 131955623329876)) (node (lf 1368103) (lf 1744981) (lf 3162431) (lf 5534689829625983565832)) (node (lf 7449468971) (lf 1859683) (lf 3449251) (lf 972854491634925580))))) (node (node (node (node (node (lf 286739) (lf 6125012668180596998164) (lf 286739) (lf 286739)) (lf 11879702695) (lf 15369789635) (lf 3391869)) (node (node (lf 14027071633) (lf 1044931877553291312) (lf 14027071633) (lf 14027071633)) (lf 140200551833775) (lf 893035) (lf 8043735271623384268840)) (node (lf 745499) (lf 44535388921869) (lf 8121032793) (lf 131956025983066)) (node (lf 819750800968704162) (lf 117112149942421) (lf 3195205) (lf 7969660047360073564168))) (node (node (node (lf 10000375941) (lf 7674728321559367811092) (lf 10000375941) (lf 10000375941)) (lf 11879653521) (lf 125909316706469) (lf 9371702677753190219800)) (node (lf 1220629) (lf 13624729795) (lf 132507192090799) (lf 2080894)) (node (lf 2080595991) (lf 7449747535) (lf 17114710206) (lf 8855392030659290234956)) (node (lf 26940786647049) (lf 8120901717) (lf 3490133) (lf 747672311242735624))) (node (node (node (lf 92369178402948) (lf 720660609083113498) (lf 92369178402948) (lf 92369178402948)) (lf 105015642841239) (lf 8121032805) (lf 136349643374616)) (node (lf 100615985488019) (lf 1026937276964839618) (lf 13577312605488510992464) (lf 139653010145376)) (node (lf 123705863954585) (lf 62128917192781) (lf 3227927) (lf 9372026973210245202010)) (node (lf 128104447385737) (lf 52232909840411) (lf 3457381) (lf 6124985642184786214924))) (node (node (node (lf 113261375897744) (lf 8560081973902582349860) (lf 113261375897744) (lf 113261375897744)) (lf 1405189058061467672) (lf 59930564976683) (lf 125355600674856)) (node (lf 5972959257) (lf 12175328519692063694914) (lf 1666395640378834994) (lf 8855355989767643299894)) (node (lf 12013887651) (lf 1080987069898653840) (lf 3244337) (lf 9372063010803357253738)) (node (lf 7315267627) (lf 53332690018385) (lf 3457393) (lf 7305604284502109274124)))) (node (node (node (node (lf 1335443) (lf 6051252713483388846100) (lf 1335443) (lf 1335443)) (lf 12819226795) (lf 1053967672365564066) (lf 3506557)) (node (node (lf 1543675923) (lf 1044953867785846872) (lf 1543675923) (lf 1543675923)) (lf 1564833) (lf 7315693645) (lf 112162400469046)) (node (lf 14631026843) (lf 12249124497688531386380) (lf 16712122584) (lf 136354475212896)) (node (lf 100067236438178) (lf 972894631594852500) (lf 3244363) (lf 5903651732698609958920))) (node (node (node (lf 13221666949) (lf 720658410059857942) (lf 13221666949) (lf 13221666949)) (lf 450611) (lf 125909249589412) (lf 116558433779736)) (node (lf 83572884127876) (lf 15235375299) (lf 140203773485231) (lf 131955086458956)) (node (lf 6375596055) (lf 6375989319) (lf 3482023) (lf 9150611993433217990732)) (node (lf 3288670217) (lf 8120901657) (lf 3391835) (lf 7969786148149640167432))) (node (node (node (lf 112159850864772) (lf 8560036935707285307424) (lf 112159850864772) (lf 112159850864772)) (lf 135802505322647) (lf 8121032745) (lf 9371900836136794882072)) (node (lf 100066162573463) (lf 1026937276964839556) (lf 13577312604388730732592) (lf 139653278580836)) (node (lf 15100813465) (lf 12396716473473078771728) (lf 3178785) (lf 8855491120846208843872)) (node (lf 8560081976655523119240) (lf 14698561738) (lf 3424615) (lf 7231790286609372577804))) (node (node (node (lf 5435957257) (lf 1071946878650400804) (lf 5435957257) (lf 5435957257)) (lf 3422904347) (lf 13355938164705535475754) (lf 100066832859176)) (node (lf 88520954929289) (lf 129206375243971) (lf 1859795) (lf 125358016593996)) (node (lf 125905424130211) (lf 745555) (lf 3178809) (lf 130849736343646)) (node (lf 1433647) (lf 1585320401457315872) (lf 3424627) (lf 7231844329804901122060)))) (node (node (node (node (lf 1089541) (lf 7969714097152671875092) (lf 1089541) (lf 1089541)) (lf 16040583343) (lf 59930162520133) (lf 3408255)) (node (lf 12013707411) (lf 1597507) (lf 7584211051) (lf 1671244)) (node (lf 2214813709) (lf 936861435992506508) (lf 69826438225983) (lf 136354743648356)) (node (lf 22542605918217) (lf 6376071191) (lf 3211601) (lf 6125057697579801018376))) (node (node (node (lf 1188972292932182020) (lf 7969849206241004863510) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 1499191) (lf 7449944103) (lf 136349643374616)) (node (lf 116558232961156) (lf 11953940561512599404548) (lf 1144046262788145326) (lf 128657088397396)) (node (lf 12819112095) (lf 14027448519) (lf 3293449) (lf 9371954912317672259668)) (node (lf 97318121824421) (lf 136903762026649) (lf 3277151) (lf 936823495592640520))) (node (node (node (lf 385055) (lf 6494001601647080685604) (lf 385055) (lf 385055)) (lf 1107989974220161174) (lf 132506789388457) (lf 9371954879332323426328)) (node (lf 18143619768329) (lf 1630402) (lf 132506789224625) (lf 139654620758136)) (node (lf 2886000675) (lf 132506252353741) (lf 3162407) (lf 9372063005305799114848)) (node (lf 1400875) (lf 120410617757850) (lf 3391851) (lf 7969660049559096819724))) (node (node (node (lf 9731940489) (lf 7969849215037097885734) (lf 9731940489) (lf 9731940489)) (lf 1564735) (lf 131407411765419) (lf 119858042454056)) (node (lf 119307280490633) (lf 981897982156300482) (lf 991349) (lf 123159530176596)) (node (lf 1026913085091496068) (lf 14698569923) (lf 3391803) (lf 6051162634893771505672)) (node (lf 7449485359) (lf 15101198496) (lf 3375481) (lf 8560036924712169029644)))) (node (node (node (node (lf 9463472261) (lf 8560036929110215540756) (lf 9463472261) (lf 9463472261)) (lf 11216124826914795094032) (lf 107598678076773038304280612) (lf 6715371531134182948888)) (node (lf 14161207443) (lf 13356277955) (lf 8523735147) (lf 1867876)) (node (lf 1302559) (lf 1695823) (lf 140204310388927) (lf 139653681234026)) (node (lf 2751782921) (lf 1540282755513466902) (lf 3375445) (lf 738665111987978248))) (node (node (node (lf 92919001391241) (lf 6125039693076896153626) (lf 92919001391241) (lf 92919001391241)) (lf 3691307031) (lf 1612349146718289958) (lf 123155503644696)) (node (lf 3691192343) (lf 125908377247941) (lf 62129856913457) (lf 123159932829786)) (node (lf 1318945) (lf 16040714439) (lf 3260687) (lf 8412724223781565628506)) (node (lf 128104984289447) (lf 136354006204568) (lf 3490145) (lf 5534689831825006821388))) (node (node (node (lf 1695889) (lf 7231889378995314442276) (lf 1695889) (lf 1695889)) (lf 8120623145) (lf 131957033566376) (lf 100066832859176)) (node (lf 2214797333) (lf 58829979623499) (lf 132507124760752) (lf 123157516910646)) (node (lf 15235063971) (lf 1080987069898670284) (lf 3309863) (lf 9372026978707803340900)) (node (lf 15704899755) (lf 8523620447) (lf 3342703) (lf 8559964867118130970636))) (node (node (node (lf 10805715081) (lf 1044926379995152422) (lf 10805715081) (lf 10805715081)) (lf 12819292319) (lf 129207784521898) (lf 136350717116456)) (node (lf 972861642219094152) (lf 1053962173398212802) (lf 16712130743) (lf 136353669906516)) (node (lf 3691323431) (lf 12544308436063486623812) (lf 3244351) (lf 5682263782215928414216)) (node (lf 4228243495) (lf 827491) (lf 3473785) (lf 5903633724897170210836))))) (node (node (node (node (node (lf 1204357) (lf 7231817312605183361044) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 15369789603) (lf 3416479)) (node (node (lf 14027202705) (lf 1071953475720167472) (lf 14027202705) (lf 14027202705)) (lf 140200551833759) (lf 7584194661) (lf 9371900844932887904296)) (node (lf 6107160603) (lf 42336231399437) (lf 1693419988130267224) (lf 136354072559706)) (node (lf 95668787273890) (lf 119311307415701) (lf 3227973) (lf 5903633718300100444168))) (node (node (node (lf 11074117765) (lf 7674755343157132083220) (lf 11074117765) (lf 11074117765)) (lf 16174686377) (lf 128108474179749) (lf 100065759117336)) (node (lf 5704458261) (lf 14161600707) (lf 140203907735759) (lf 116561923440716)) (node (lf 4228112411) (lf 5302214727) (lf 3187075) (lf 9371900864724097204300)) (node (lf 2751766537) (lf 5973385241) (lf 3359063) (lf 8560036922513145774088))) (node (node (node (lf 92369178460297) (lf 936833391197290522) (lf 92369178460297) (lf 92369178460297)) (lf 100617327796375) (lf 7047258153) (lf 139648178307096)) (node (lf 819742003801809042) (lf 954875284410613892) (lf 13577312605488510992432) (lf 128658162139236)) (node (lf 15100813471) (lf 12396644407632502292496) (lf 3277079) (lf 9372063002007264231514)) (node (lf 128104984289417) (lf 1558297154224275530) (lf 3506533) (lf 6272559594774731063308))) (node (node (node (lf 1187857) (lf 936838888755429412) (lf 1187857) (lf 1187857)) (lf 171531867324440) (lf 61030076604459) (lf 131952670539816)) (node (lf 5972893705) (lf 120410416455883) (lf 2023651) (lf 116561923440716)) (node (lf 15235113123) (lf 1728595) (lf 3309873) (lf 9372063014101892137072)) (node (lf 2885984269) (lf 53332689952801) (lf 3482023) (lf 7969687071156861091852)))) (node (node (node (node (lf 1597587) (lf 6125039689778361270292) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 1876069) (lf 3539325)) (node (lf 1812127763) (lf 12819243169) (lf 893029) (lf 125356540198966)) (node (lf 14631002258) (lf 12249124497688531337228) (lf 16712007896) (lf 139653010145376)) (node (lf 1384489) (lf 117112082825364) (lf 3342667) (lf 693629115714191368))) (node (node (node (lf 13221798021) (lf 7969741119849947774998) (lf 13221798021) (lf 13221798021)) (lf 12282388643) (lf 127558718357668) (lf 119856968712216)) (node (lf 954846693886673028) (lf 8338874188302428700867) (lf 1144046262788374734) (lf 119860995244116)) (node (lf 6375858207) (lf 7449731143) (lf 3178761) (lf 8855491109851092566092)) (node (lf 7046832169) (lf 66526426865689) (lf 3440987) (lf 792708307516522504))) (node (node (node (lf 13691388045) (lf 765699903891783712) (lf 13691388045) (lf 13691388045)) (lf 135801968320663) (lf 66528037642341) (lf 8265123213309972791320)) (node (lf 100066162565266) (lf 1630279) (lf 132507192074449) (lf 131957099724906)) (node (lf 15100813457) (lf 123709085573325) (lf 3244321) (lf 9150639026026098540640)) (node (lf 1044928033423917192) (lf 14698561690) (lf 3457383) (lf 7305577262904345001996))) (node (node (node (lf 3288604689) (lf 7969786164642314584102) (lf 3288604689) (lf 3288604689)) (lf 172627486720042) (lf 13355929156955920744490) (lf 9150404808059149271080)) (node (lf 119307817394327) (lf 129207314784459) (lf 1859763) (lf 131955086458956)) (node (lf 125905424130181) (lf 14698586323) (lf 3227961) (lf 5460866824533992112136)) (node (lf 3288719403) (lf 123709622460577) (lf 3473779) (lf 7305631306099873546252)))) (node (node (node (node (lf 2483101701) (lf 720657310548230164) (lf 2483101701) (lf 2483101701)) (lf 8781505959783715651750) (lf 59930430971973) (lf 3473791)) (node (lf 14161191059) (lf 4765294659) (lf 69826572574827) (lf 1736788)) (node (lf 1812111373) (lf 114362968260748) (lf 210015244632158) (lf 139653278580836)) (node (lf 3288670247) (lf 5973270551) (lf 3244369) (lf 6272631650169745866760))) (node (node (node (lf 1188972293469052932) (lf 855766398881218582) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 3691405335) (lf 7047012391) (lf 139648178307096)) (node (lf 116558434312324) (lf 117111747289283) (lf 1144045712696787118) (lf 131955623329876)) (node (lf 10671579287) (lf 16040730831) (lf 3326217) (lf 8855491114249139077204)) (node (lf 92919941079177) (lf 136904298930329) (lf 3318163) (lf 972852292611670024))) (node (node (node (lf 1216014783430770704) (lf 7969741127546529169444) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1107986125593821334) (lf 136904835899561) (lf 8855464059666025971736)) (node (lf 2214797335) (lf 1687751) (lf 132507124957392) (lf 112162400469046)) (node (lf 11208532131) (lf 123709085556881) (lf 3211559) (lf 8855491123045232099428)) (node (lf 876587) (lf 6510338139) (lf 3441003) (lf 666609716973174796))) (node (node (node (lf 10805715085) (lf 855775194974240806) (lf 10805715085) (lf 10805715085)) (lf 8523341879) (lf 130857656139978) (lf 123156577386536)) (node (lf 119307817394313) (lf 1053955576194228418) (lf 958565) (lf 125358553464916)) (node (lf 125355399856260) (lf 14698569875) (lf 3440955) (lf 6272523563778688778248)) (node (lf 3154468903) (lf 123709555343520) (lf 3408249) (lf 7969876222341210996748)))) (node (node (node (node (lf 10000343173) (lf 6494019607249497178132) (lf 10000343173) (lf 10000343173)) (lf 11879702697) (lf 107598678076773038304034852) (lf 92369177608216)) (node (lf 12013756563) (lf 13624713411) (lf 110621361578709332567638062) (lf 1917034)) (node (lf 2214846487) (lf 5436465227) (lf 17114775790) (lf 136355548954736)) (node (lf 7046766631) (lf 1540279456575832086) (lf 3391829) (lf 8560027915313891016712))) (node (node (node (lf 756688309946753156) (lf 7231844337501482516506) (lf 756688309946753156) (lf 756688309946753156)) (lf 34638307581975) (lf 1612349146718060582) (lf 125354526933016)) (node (lf 10256632915856673923090) (lf 117111747289221) (lf 62129856716849) (lf 128657491050586)) (node (lf 6509830169) (lf 1071971074416656582) (lf 3293455) (lf 8855446081551400173658)) (node (lf 128104447402121) (lf 136354476007576) (lf 3514795) (lf 5682263784414951669772))) (node (node (node (lf 1433759) (lf 7231916400593078714404) (lf 1433759) (lf 1433759)) (lf 8120623129) (lf 136355080077480) (lf 1376296)) (node (lf 1677893641) (lf 12175256455500821782594) (lf 132506722107568) (lf 125356540198966)) (node (lf 11476983971) (lf 1008921229322190992) (lf 3326247) (lf 9372063007504822370404)) (node (lf 15704875170) (lf 8523604059) (lf 3375473) (lf 6051225687487578062860))) (node (node (node (lf 11879456905) (lf 972870984309342250) (lf 11879456905) (lf 11879456905)) (lf 17114325175) (lf 7584194667) (lf 139649252048936)) (node (lf 972865490711134344) (lf 1679437) (lf 17114783927) (lf 123159932829786)) (node (lf 10846928735012546469922) (lf 12544308436063486623764) (lf 3309887) (lf 5903624711100845686792)) (node (lf 7449468967) (lf 7181475939) (lf 3187075) (lf 7969669061156398088212))))))
set_option maxRecDepth 524288 in
private def p19359 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1324dec2f905fa0a7c18d49bb803201ac0d88034937304dc04c810a936f070c4a149b5847602fa4d9c07f004614ea4d8c09312d704c408540a18216043405083cc927307f409389008553102c4b542a785520a9c2794547847e24e42a3817e935f067447d49ad920e0b1a4d5c4a70a3d15560a989490aaa05fa4d4c33d05b1269e03c88f2934b14dc2cd834c934712ac28f49a1847a02fa4cfc4030851267610484d10455266e031835e9333128c0324997805e0b1a4b6c13b12d9265616980c8932700840214991827603224c7c007008126164c2826e848b093412284f2931b100c23e498b8ae2156a4c4c23d121d261e25c845c930b15cc301498380220b224c0c97d0a69254e2c4895292ff085425a497d8a5608724bdc235019d25e610a8977867a01924a5c23d11f6151c487407580ea010a4a3c5310071241e15182a109e524160188907121d230648e851687d716f41f54613810a0d7a307c0910191183601080408c0f156447d460581aa243a300c07b00950966013896884a3094427582588bff141413245fb803e01022f9c1f1118117b608f89048abb0c8c2ae45e983e608722f3c11f128d0e0627c838086ff13e41bf437d89f20df220fc4f7083d106e27b841a883b13dc20e45dd8bf617b22e6c5fb0b99170e2fd85c28ba3181c30245bf8be617422b7c5f30add16262ff894a8b0717fc2c4454b8b06152a2dec5bf0b7916ce2df85b28b4b16fc2d245d98bce17622e7c5e70b9d16462f385908b8b179c2e245db8c2617a22e9c6130ba5172630985c88b0316042ee459b8b02166a2dac5db0b6915c62ed85708aa3176c2a845858c021612288c60f0a21182e30685108c0b181428846038c061442304c60b0a2117c6304851089cb17c427245ef8bde13922f4c5e909c9243e047890e92eb0cd416b48c580562312168c2a505a125ce04088b092e3008c45b496f803a01d4020496d842a24924b5c409002525a603b804a92cf04cc07680c69273049c11f893885a7003c16945b7894214922bfc5b70afd001611e80048b1f16042c749658126004a0e0c0210381258e099806482eb055c0ba49618046229229ec07d0081015e29e805692bf021c2a2c33500c914ee0e380428a73015c29c853b0bfe17cc2978545006202fc0c78235030924ce4998140929b0a6c4a648fb83ee23ea4aec08712b9162e300858a92bb080c032495b80f22566102806492af08fc0024955892a1c72460c199043a230447d495192a2015a4a9c59306912406480805692a314ec4a7c531006915062a08056929b119c17248af87ce22ba4a5c53900ad248e02b85390bfe248a2f5c6070bd613924a4c195002e00c24a3c0d500d206640f88004928b0064019455d87ce0d32002c9150b6e15740bf80050006242248ac5350a9224524a1c4d50455250610484b68b0f17cc2c3493f82b205c2457c057069a22bc29c493d8412135a49dc15702e124e604780be926f0db41eb83c8926b18542bac6070ae924ce488854e92630e841f9491b80f2246a497c14d07f124b628885f70c0e1812477c20511dd16b630385ac8bf317ec2fc453f8a7e015a2d4c5a90b7e18622cfc6070b3d24ae1ee851a925301dc47946118c26184428d492781da0112492c33700c9246603a89188ab317cc2ac45318be614c2491c563043915ce309857292430184144489f89ca144444f85e8923f146c48ec511113e1842481c4e51206170248dc0270095246600e804a922f14ec02b452981b223d2079c01f01e5149e03581ad01b2015c29c853b0a4e14a42978545122b00c400080be916300844584913866601922b3c56700ad24462f985448acf14f445e80be8a5714ac2b345438bfe150a482c01700d2035447ac03100ae23d42974555920a1552487c125017d24362ff85549203240429f490b80ae23d42a645478a8e176c2ad4909817e00c4483c543120b17fc29749038c2617a2480c17f11ff14ac2ae48fd8c2a175630385d482f308340ee417382e600240bc48fb82aa05fa47cc099022123de02b856311eb17fc29c48f3804a012a478c05900b60a22477c157030923b610888eb82ae061a2f2c4c70a5b14b42f248e98a32226644c850691cf002c008817091cb008c453416386820c4a0b0c16102c613ca471c03d01fd238609f83ec91bf13f428648dd9172004a2b5c6130ad517b62f684e491b70d6426e45a18bf6168246cc4fb0a4116ae30985aa8b5f0f2427285af0bf617b22d3c6130b4d235e46984f291ab08a4111806491a70034007840c91a308340ec48cf8416076a466c2bd0625232e17783128b770fac1b2c5f90bf616ea1aec35d00ba0d92464c007001e0b1a463c15903b1231604a80ac918703a404880ac918315542ff85628af717fc2bd48bf80ba01840a840f380fa03cc02048bd8bb6151a45dc5110b8617ec30448b982b6057427942d186720b4245ac08511690d2e18f834a916f01f445ac0f7008122ce27d850c838301fc0e080429163071402148af8bfe164a456c2090969228e14f88a291570cd4454c29d05a5229e0408042914b020402048a386220ccc17a48a1866a0b4244fc6130c05227610781dc9137057c0ec45618a2215842f3860a87970b741e548998bea225e3098610912b0edc286489386e20dcc0094891890a1b3a447c15f04160632283c4f50a0d) (ReplayFast.packedGroup 6 0x135a579c2190682137a394c48f09221ca2578c2ad053e10b4214845502e12bbe163842c95db11142834aeb86660fd21c0c5a507012ba61a083f095cf0bdc55ec33315792b9619982f695c70acc3d64ae187ba286a56fc33b096d22ee1ff8481083b22ec20e4a5f87fe120452f4add86660d8a56dc33307e1270e52a89c315992aae17e833306350fb600980ad15550d961f683650a0d25961c4838b053e25924d8c9b107e502ce007800b01652b66130863695af00340884ad586820fd2569c5a50b8d2b3e19d820f159d2b46156829f08512b3e0ed801105f90f1e35783c70d692b3622485069597126422488e891f304dc47c4ac9810a0d8a563c44f098d0f1e1e386ba958b0ff42218487147d2b0e24c8516878f1adc1e386b08e6f126439b4ac180e6254a55fc351157b0cec26e4abb88a610aa55cc34106351c6624c8718817302e41ce4ab78bba175a55ac14d07792ace24c851895630b2c18d4935886e22623acc47f0eb5189e12e86268d9f24d428c46c98ec2121c3ac46c78d9e1b1c23f86c88d9f121c24086ce800b06740024a6983e629a2507c073141d151e0fe8546955f02042fd45f380d617ca1e3c497078d28960438a24936f021c4db455d80e215722f4c06f0bd12536193894c927706dc49d42df863e0b7a547c0f7151d03a609980e894ab11fc52a453b8426063203ac07f0a75007600e80749137082c44d4aad804e05da17cc2f905ee0dbc555c29f071d2aa613f8a6a954f17842634aa5888e05ac2478a06954708140c54aa182ae062254fc4f104ad24ee010893a91df06d44774a9d80f6013a54dc33b041e11d42594a9982a6064c0bf4843805602d23abc8430eae122424387288eaf210c3ab848d0e5d210e23f848309021caa3f8c48b0e6d1f9e3f387f110851dee070877a92ab12644aa4a97856619c254aca210e292a4e0a981fd02fd2a461b783ce9133226428b42df85320c0416f48cf82be233a547c07d008d2a3607180690061006e00d841905692a2e20482ed08ed12c60ab818c895f12bc03184b09513139c27681bd02c22a1e10281868fff00a402547858f0a03643ff4a858046010253ac07f14e92a0e00582d89503123420d495786d60df21bcc37909e51f9e08c81130fcd2106274838a8fdf10a43f2c4ed071d15560ca85548a1313ec284478d87fa106a3bfc1fd12ad1df63be8841022e1fba3bec11902261f923b9c2ef08ed1dc63b8877f0ede04543be47718ee21dcc08b878c8ee30464089877094ff13ec2854a7d890e286a3d6c36906f906460c881950f591e1e06d878694f7035c3bd4a798f0e034c3bf47fd81c6037c06c87fc87d7146c1f5861894ef13f42854a75838e011a539c0090309001606c800494e303c4064494f929e165a537c023008916362c3858c94db0a7c17a4a6b89fe1482534c1af043926d6096853e811b04ac04680d31369299e15684f281d303a40644a65805a0b22531c2c3005610b252dc14f14b5298619d8471055a0bda52fc6090bb211aa2d8c5d90b6129764de831694b70d5c1fa4a598c62029c35945af845a04142d74a5787fe106a47ec4ff04fe148a2d9c36f07de0f3c4d889f689c304d410643c788fe0f641e384e108d623f428b43c787b216cc1e349ff880626344ff847693fb10ac214802f13f90c3e24880490c12164418743c787b20f1a52ac495080211aa529c02900a129461da850c949f13ec2914a43814e290a237c48308dd21de1fe84f7113d20de41b823d10ed286e50d83ec949b225c28c44e589ca16941be4a4b820a24da524c2c9071d291e2498518948b203408a87c294870da41d3837e88df0ffc0eb82dd08dd2906304852d098915e624281d704e611b42ec85788bcb17943044a3f8c1228f62e2841a939f273c23644c98432132251dc52d0c11278e4f1837c9473128426e492d89ea24b23f8c1170fe128de105815f030d28d61028157036a061a519c5d10c2a14624c2c48503ae2612518c16502ce13ca517c1570372061a516c3290b1128ae0fe812f122d28a609a8064944f0cf416b4a2589aa0cd41b04a238406231a3d8ca230f6206744394a23835e065c0d687a69443112422287128c2318442fa4305860a0c043e64a1f810a01dc3e94a1d805602ca50dc5bd0c152866233849e841b08340324a17811a023c3df4a15805e004a509c06300ba28460c380090085283e25f821c941b04dc04c80ce8b6716cc30c84970a2d013603c804c94170d841fa4a09876e143a417c23b105d281e1fe841c940b0da41d1837e8b9317242e049cb89fa272a05bc093021502c605b80070161280e276842894030dbc1c449ff841e231a166c5c30bad0b16162800b05991336304852d099927f614f82c693f7114c4e249f988a6143a4fbc36f071527d61b7838e93e70dbc15e838e93e30f7428b49ef8396100c10984b693db089c26c42a189da10ac214802f05420b1a4f5c22709bd27a617783d293cf0af421649e586fe278e2d2860a8aef16842bb49e1880611da4efc2ef07992776203801293b7121423745858b0a16524ecc407080a004a4ebc36f0799275609c810a93a70d6c1fa49d1895201924e7c5d90c11273604f810a9397114c28549c9841a231a4e3c455138b100c215492d925a141a4e1c5f90bad270603b80648bdf001c0b845cf887a173c2f749bf8052)) (q (ReplayFast.packedGroup 6 0x20243e74805900a1f12405c1bb18411d4604088a100160194021827b0ea104563ea880b022a2052403c807022a2042404c813022a2022402c805022a203a61cc7c5186f10ec3e74c29802e30a261ac1b100711e2606b80e301ca1e22619c00d11a130c61c380fe985f03440644c2d94620762151c2a3059130ae51888d09853069401843d394ca0f4a613c05900c20d8259bc333166d30960858c17800e305a611c22d04e129ee06e813d0ffa29ea610c2490525307e2128c0491ef07d447b8a0e983b1f2460dc7c3183307843e34c17801e0b22499c26b0f8d02fe08f80d7126602fa60ac3b307e5304e0f7821c982302040234c0f800e249a606c15f041606125d5c0991755032e06680cb00b2263a605ca89146a10b2604c21303152b6e56d83cc980f0c7c1a44c05805e05da4c5c4ed079d098e11c8bdb1316098a601c429171a0c4456b4c0191260e225ffc49311d12ff655e84a308ed2fee251847897f3050c4e1c27d0525058e0b189c297ef089c22a84d897eb0bcc1e649ef844e115426f84d908560cdc4f74bf3805e2ea25f8c131010a244a00dc301003526be11e89ae97df082c032416783ba07640b3847697db100c23c4beb851e03e25f4c3b511652f9e0358034926b10ec49a4831847608e44184be589de139c12b4be3894227825f0c59f0f592f7e3f2842c941f07d45074b7389022dca567c475159d295e2408a5681d302440744bdd89fa225253ec4f714f92f6e11c8a9294d307cc29f852b14d12f6601088dc963313dc58c40af919202ba5ebc35b17912f561d6850697a700b41634bd189f622525e7c08512492f360a78bc89797115421549d187660e2a253c4a713a12cce2248b3297930a0c1408064978f0ecc5334751843e0a4a308c6110a0d18b631682610cc51d0e3a883d70e852f1606082569787084c26c4bc1857a10a25dfc2c116a12ef620282bb08512eee217842b080a0b1a5dcc4ef09ce095256bc40313fa2b5a3a0c3df07ba1d025d0c40717412ede2528bb109b92e8e15d8371071d2b5e0ac8ba293b72b5c0ec46d18da210040eb89da976b080c0ee4bb395e20bda5d8c203041211e25d7c20303b12d8602c8b60975b2e1c5c24bab826e03225c5c40308562e2c5b2c02f0851056e277815b16c91a4e12d86928f0b1e1406f80d30f1117be00685ee97530a7c0094ba7853e2af417a4ba585f6101414f842c974727842018b8d174300240088aee973f02740674b9d871e0e4427484f106e6224c1d981571323095c4c88252973703e41df4b998422061a5cbc215096d056620189e108fa05645c64b9585e627825c2c4df170a136233fc44d0cfd2e4e0ef8b8d13c12e4612b8b8f813a13ca5c6c47d094a07625c5c40308fa24fc2154b83845e2e0a5c4c4dd170f016c02e84b6970b0cdc1af4b838462004a5c0c213030d1cc61ee873096ff13c4129473187be1cc2327c3dd07be193a329c3d70ca52df628084f28f631ec40d981af033e1e825bdc4fd16f5025604a809709e52dee11882529667122449646e996661ba25bcc37505ed192e1d6864a96ef1bf41d386448c831be41d7864096eb0a7416a4b7387fe11aa5b8c1d10c1a072a523c5f70c2a291c2834b6f85661bc25afcb5f0c052c561de83f289c7138c28b4ad985661ba22d8c443092a11b21abc357069e01921e5c5b107951a3e58a868e9177097c31445a9856e0e3a271c5a907390f2627183c88ba72b64335446d891e13dc2e88603117617842e984c703c211b2526ca4d0bbd2db624e84950ea514262208508926f24dc3a2446d87fe11b25b5c401092a2da60be843c96cf0b9c1e84729890a1ca22e0c5ab0b81255e15382d8883f0acc4ab8ad3083d2d962148b63805e05c25b0c06106bd1ad6107852482c70b6c0b146a78436131a1e3c6a70d5e1ad416e83c696bf16ac1e44b5d87ba2b0a5adc3450df52d6613a8a4e96af11ac5aac49315f9295616e8a548d5712143554b53801200441634b5188aa05bc21747f1890a1fc25a7c48b12592d36203816d08592d2e1b489e287472d2c1d183a90df92d2e37a83a50e192d261ac8316968f03241284b45868a1a525a1c33b15f92d061d586288d870f741eb86c2967f09d41494b3b87522cea59ec21905251aae24886aa96770eb431e4aab95560c6259cc31900f60d8a59bc29f05ed2cd61da850e8ec712143b1472f890a1cba599c3450e092cc61ee83a911310c361a2804906190ab615684288ec7122c3b14b2f88ae29fa596c3dd11c11cbe24584910e5d2cae14f82fa9283250426b4b2980f21372490c06312412c9e1d0892c964b0184088491992320c6a532c36f14c92c8e22a842e9643101c0b6842a963f24a418d4a65871227dc14f8a64963b0dbc0178b1b80560e3a2ddc5bb0a0d2c6624785d0962f110453f4b1584be18c2209c413113d2c4e24e851696230dac4f14b0f8cca09743474adf814e18da49ec93d15bd171e1cd87d687030e042e34b0d89fa094a284c3a10a112776217842b0582277249ec93d09bd2c2e22a84de9283250426f4b09830609424f1c4f913c52c1e11384dc960b0d541fa4b0389fa2bda580c35507e12bfe1aa84d695fb13ec28f4afb8926135a57cc02700a1299e0a683f285570aac5334af58c12176457a4af788b2142a578c01100162bc257ac401093a11aa523c441148e) (q (ReplayFast.packedGroup 6 0x1f0c005801b0afa31d200dc18f0ab2161c54987c505a222840df87d10fa61f6414c801a98eb07cc13c8515187326a43ed4a13867a01f410789630f7a24e43eb4979918e1f0a49cc3950faa157e45b83db801626a201fc7cf12721f6c63a803e869701f427087c711621f0c1a581c703c21f221a5c07d026a05ec021800b00ca08543ed82d918710b7e16f87c5037e284a16fc3390fa20cd43e9831d00fa04d44bc87db05be1f2403a89b3038e209464f42df83fe01f445887c302a605ec3e887d70fa6065c03984bf195a1f341828cab02fe155c2af85590b16166c48b82df07b60d2a656c7c302a605ec03e8a8501da32ac3de817f11fe26d2655c23500fa1f1411e898f8f7a259c076898e958312fc5604ca9823e04845c7c7bd04921f2a2f6c09b171d07e604387d3192a019c03f876f01061f0465487c500ba016c2e387cf18fe061c0c6818f0bda07e43e589578486092c4ab4ca9823e07dc0024c8187363202457c323115d329e23181da993f0c541828670904b00844124c69831e22c402187c3001625740c987c492bb284c16c494780fe0192467c235049231a43de454f8fae0e4c3ea80ef0f82048c64780d100ce153c3e582490f8a067401c85370b361624033805d00b21da40f8895d03fe1f4c1f3855d068e12242e885e1086e131a2a7c123191e03440338c9f0b121f240fe8201010e1f143ed87d3119e0f9c3e88141194a153c4a3818f0366069c3ec87c302eb00bc2138174994b021c3e980830f82019c3e68305128a14dc2cd834719470f9c3eb4ca192ea1f3a64fc12103e61622467c2490f9603040618c9d119e1f1a64ec26b1937042c3df4c99899e022264bc1f9122d323e64b8975191d32460788c9099270cb41948c9292bb07c40fb87c912ba1f1a648c0ed192a32443e94c978fa63256190831f192731943e74c918202030c18e8751191f31d43e74a15920e2852646cc2900621f0c00a81570032004c48387cc990f323464387c8991b0d0416d89b3062a0c1403f81c71162010c33887c30012064c54387c4990f0c7c0388c8b0fae048c1f3839b0726162402b87bd0faa164c2da80f10aba321c5d584b9097e016c02e87bf0fb612d41e2851307c1322e0f681ef03e21f1c3e2815f037e061a607c1f1064201cc02e833b0fae1f4460787c102460f9c2c48593190d32260688140990f0c841a3830507360e4c5428c858f7a03c43ea4c0f981e320e21b87d898c71f2403981a5002e00d4297890d18c61f140f88153087605fc3ed823506761f5c3e88a2d025a04a43de8a0d0f7d318e3e48073034a005c18e87d707360e4c3de87d501de31245d582490f7e1f2c0938c629903033c3de4c7f80ba301a63dc157036e061a63ac32d0fad303e193803f0fb624e621d87c5037e161654787d5072e1ef4066c13301da303c064403f8b0a171c3de813300fa03b40648bab019a019400387bf046a082410a820f0426229401f87c90f961f1c3e287d3031e01cc0aa89388b0b01843eb839307361f543de80f70192001c45b4297852e31e463d87c900e6130c21b87c5042631d419d87d114be161400d4c7580fa31d263ec06d006931ee63c8c6d0faa03dc03e84370f8a06ec01f8009170131e621987da98ef0e5c3de4c7592c631ce3eb839b0f7931c614787ca98df01cc261834c98db0e4c3eb4c6b8faa25c43e648cf88ea233a539ca73008531a606b890e966f0c4459b4c6786621f5a632c2d10fa126960f0889b0f8d20ae3e4882b130310cc3ec482b83ea01cc0c7843b0f8a12fc0dc87c3002e260401a482788761f12412c1930f851e46192806d035a12fc4d2803886130c240c547878f0e1e4406c882a8f0f039c3c343098962074a183c30510490c061808827060e1f4a180c30906021f42631c1f312a1253e036894f14bd318622f84d6980f004416c4a7b86420fa41a64a79866216222cac30114be119c2ca858b05c102d601680b494bf0c046034a458272028a50cc0230085216e19885ec906f07ec50c47a78f4e216c0d987948f4f069c0d487a6906320c441b483b9762129426c47fd8ffa29ec53c480d93fa0b12404c3b10a1d200e14883f4839b06340e647eb829a0a4a3f4c369074a0dfa3f3c36b014e0dfa08ac7e702291ea614884de83cf079c0f1881a8f2f13dc52f477d948a200a08bc7e91076045c4064779822e1faa3bbc77d10111dd63bb87970eea07843bc479783c6079c3cc44198f8610643e647778eee1e5c0f487a898bf004400782328fcb0af43f289e698bb0dd41e64c5b874222ca62cca37151211e2563c487158d315e1f381230281315619d897e98a70cf44b14c5181be069c30d4c4f875e18a2626c9030835312e1fe8a3e9893031c623c00d0319195625484d88ca708840c181d08c9f193c329865491ef01cc47b4c4589422bf2621cc0915461362620c095002530fe129825702762e4406449838012260a61ec02500a130ee15e83888b1b2fe413f8a6b0526052425342b585320b842c682b496ff00b41c4487384ee08b413740978126025c1e747e18232044c3f0486589d22dfa341c3a1088214142878682907f148c2574815841e076a409c813035e06a40cf88549027204c0c981a310e5204e432819710b520465e48522901f116428747ed87e202141f947e38fc6045c08987ec8fc71f8c08c883e9013) (ReplayFast.packedGroup 6 0xda2bfc06b186915ee25f88250ede15ec0da81b90f921f64035857f0a5e30d22bfc4bf0af606d411a854310b6270a2bdc8250ede08d416f87c3002e00dc29785430b0e209425f87c3134a1f240de87d90ede005c11a82df023a150c42d87c100d215fc54687bd0a66030c2a88571028217fc13283e30af5216e09981310f7a243c3df4587826a04ec09c87c10b0e1ef2412c4bf003606ec4e1457d85ae1f3a2bdc503077e1f5225fc4bf0afa1dbc2bd80c300b2011a2bec4bf02661f04071857d097e04cc3e080690fae04ec3e582df023a016402f80310a6614c42a88571104a061460681570f8e1f0c0f08c970f920cc4191822b0fb6134c3e94825897e04cc3e087d705be047411a80c304ca05041ee88fd0ba515f602f801711d61f0a25fc57d097d1a0e06c876e8afb016400480430d0615f43de4683897e1f0409a87cb02621efc0af89328afb15f43ed8431097d15f63b780d500d2047463386830afa000400b85670f8607d40fd87c914461f1a2bec4bd05be04740348683120a23d43df820102721f2a2bdc05900be29ca16fc2df031e016402f8a1085bf017c3b7857b0fb228bc16f457b83661dba25fc05f030d12f607187c1026609e606c87bc84771ef409980e30f81023e0c7808f026a1f043eb84bf01aa14e43b7408f831e04743e58201011e006c0df81bb0f821f643e484bd00de08ec10e85630af609e428a87d6811f1dbc06c876f0f9608042be87c102621efc3eb8331104a005c3e181b5011e01ac3e448258fae0cc409887bf0402063c08e88f500d61f2413587c702be2eba2bec13d0afe1f64260c1bd052512fe3eb85390ede033426084bf0af914e619881bf03761f643e481f5097a01bc4be89b489831f5c1988139142e0474030805f0ede01a4066839b09821f3a066c1f50a720332341c23500be062a2bfc57f0fb61f5c1cd866f944e1f3a2c3c6050f7d15fe3b7853903661f2c11d87cb0fae1454034811d122a15fc13c457d82ae1f0a29ec4bd0439023e047811d0476159a29cc06100b2017c3b7805303f608040fa87c70f961f240af84e1027604e43e087bd0f7e035451187c3002e06ac48282350319130629c8019093512fe09a87c110b61f5a218c01113520e5220cc1ef03f21f221cbc13b019d0d360f6808712b2257c19b8c790f9d0d260dd8a86860728d416fc1a70f8509a663c80610642005c63e85370b3601b4102833b0fa21f5c1c9839b073210c43ea87bd05be0d242ae83030f8203bc13442df80c2005c63e85330aa20814260826901de0a5c3e042698ed231245d582490f7e1f2c134889e852f01b40718c5682a712ec25f80cd8fb206f43e440738476054c0c981fd120100fe2ac8916803700fc3ec82df00e61f2c00d87cf019a06dc3e182970fa60d3429e8419072e1f5445a8007085e259c36f855f84761ef21cbc01b0f9e0d3403e8397131d14f600d87cf12e214f42be87d4869b0b7c066818300361f3c01f87d9036e1f0c14b87d30abe1ef4099834c8abf006c1cac5c70f9d033601f87d9151e1f5400d87cf05be0e5c3de892700122e0463c401b8036063c01f87d900fa06a44c987c280370b7c01f87d900fa006c09980ed0a7a1f3406687c9037608144ac8a8f12be0ce43ea831506021a0a066c07d05be006c1ca80ed0a7a01cc3e585870abe03322c3c7db03e61f3418e833506721f5c3e98301025e2b022afc2df036e1f0c099807d17de30621cac21318a50336066801b8fae0b7c03987cb0f7a04ac49c87db040214541ca801b0ada08ec2bd8278872b1ef454783950fa90d2e1a588a080370b7c03987cb007e1f640dd87c90476006c3ea80db0bfd0b7e33782df0faa161c2af87ce8b0f1f1401f8c8285bf1f1401f87d905be0f6e21b87ce85bf19bc19e82df007e01f41ed87bd01da258c306820903950f6e337807d0b0e0f6c02045878f8a19bc50987c7067a0b7c0c780d10b0e1f244a582090f7e04c44a3453d804614f2337c03f0fb21f1421a87da8b7f140c1df42df8f8a0b7c3ed803f0b0b10d43ec42df8f8a01f416f87c9151e1f542c287cf14261f1c023858782aa07c401f87d90336034407687bd047a05fc2ad85710bfd15f60768c7685bf01f416f80f7008d0b7e3e282df051e15f216fc03f0faa1f64287828f0f9608e40cf85050cdd00fe16f803e8afb033412842df80fa0b7c3e281bf09b725741a5c00b00850b7e03e82df0fb626a40058041116e03b43ea84db0f790b7e1a582df0f96071c3e482390afa1ef400d84db0fa915f603e88b10f860d2c0c782df0f962f6c2ac8565038e1f2450787d3066a04cc076899489b70e543eb434b85be1f2c0bd807d008e010c07688250f7a094411f866c80e701f41a58043042204d403e81b7037e1f0c3ec807300ca1f3c63c83370fa60a5e14b8c6d18d511463eb83930fa90d2e10881350042008c3e187cd069606fc3ec80730f9e0a5c3e9834d979e31e21a5c009173101ce03e81350422019419a87d3067a1f6c25d83390fa21f5c18e8441051e1f2426d81af00e60d2c3ea8971062a0c14377434b8a0a0f941a685970b7e114463d8b7508310b7e16f834a89370b6414e87cc803704ac0f9801b0ede01ac00280d9035a1f1448a857f0a5609e410e85130972149c18e849b0fb6084c25a401b825601f407b89710c1a010402387d70f9a)))) (q (q (ReplayFast.packedGroup 6 0xdc3e281f70b0e1f6409387cb04da1f1c0ed84b5096e134426784750f921f4c3e881990ede006c64387c083b7026c04e800d0a8e076a136c00f0132026c04e81f7000a01941968067024e1f2c3df8053053613cc3eb81290a82163c13687d1059311c42bf429b8a3a0934144426d8ed20a6c1e282e504da11a417141fb833a1dba0fbc2c903ee1f1c04c87bf013a0bfc3e78339067a1f5c1ea87d10fb604a41e2846703f61afa17fc0370f8a0b240fb87c7063a02643df80530ed210ec3ed833b0fae1f4409483c5053615042c7843905ca09b4171c39908ca227a164c0370a921f6c3e28057069907de04c87bf03ee04a43eb41f7863a00dc3e280990f7e014c2a0858f03ee1f6c1648339186d0b2604c87bf00a60c742a0858f03ee00340ed81fb8fa20c7402985410b1e118c4f081fb078a1f5a0fdc31d001e001c17282e305320bfc16487cc83ef0c74006833d06761f3c3eb87d1078a0a6c0fb412781321efc029800d024e07ec2a4857d063a0cf419d85410f9e1f5c3e8858f078a0a6c135834905c9161e002819b03421f244a3876e8afb07ec2a480990f7e014c093800f013a0cb42a0858f001a1f5c2be87d1078a09ac3e381db0abf118c172829b0abd15f63df857d0aff0f3c17e457d88ea24ca196c7d7065a157e4d487ce8a930014033805700ca0cdc3e9434d8fa60cd461b434988c6076c3e341fb8fb600dc3e2800f08760b543e7403781321efc62382490f960034135803683ef329c1724053801a07b40fb818d03f61f6c02987cf03ee07b4006818706921f240f987cb049231ca1a4c005146a06ec0de87c30ede1f641a3834d0fa507ee02987cf03ee07b400681f50f92061c0de898080ab005c06c890480a707dc02a805303da022c0068549046a157c3e582490f7a15f43ed81fb03ea1f1c3e48a230f86061c1a4818f0ede036400b89088afb003c4d4455f801e080461c454983ee07b462341f78f8a07f43e581f718661f1a2a3c51d08e613ca289c01105a912fe00280ce897b0c9419787d308a3257c3e74431917a14cc01c43e1945e1f621a3c18f000a06f43ec8347044a25621a3c33d04d21f3a181c19917cd0b5e0de8a3684f3006c3e087d507d20d041fb82d106820cf43e882d9053a0c5418286ea84770cf400281b78412251a08ec7cf019b1f5c1c9839b1909032e1048924811f325c3e34073865e07ec039812f00da1f2a039c057065e07ec2c4852f08761f1451a87c3002e0c0c01a406d80ae0a3c3e0812312160a5a034c2110525015e03680710861001600287cf00c20b5a002c08f0f8a10ec3ed80050fa6171c3de81330f8201c419081370f7e047404787c502761f2c0fe85890b261f5c1f380690ede0d1c17f88af0972015c2da806100be10dc25a87d90a26293c1f0846107860f140c787d112a229b400c87cc80d3023c3e280050fa6171c3de81330f8201c4190811d02761f2c0fe89170ab211440788069046a032a034c08f0f8a016430680470f86063c5494005800a1f6404787c500c210dc2be403783b21f1a002c0050ede006c3e0808f0f8a01a43e481f100de00da034c05900be071c4a14037800a1dbc4b987c300361f0404787c5006e035c3de813b00d21f2c3eb8559192628aa01bc7d7192600143b789730f86047402b853f117a23fc03480370f7901a604787c502761f2c11c8a98806f00143b789730f86023c3e2811d006e285c09c80730f9500de04787c5023a2682002c08f0f8a00143e5813b027209e43de87bf006e22f44c44037806e1f6400287cb0fae09e409a87c100d208ec3e780cd011e1f1408e853312921f0c0db805685bf151c3e841b7811e1f1402f81f1036d08ee16f8005806e1f6404787c5023a018402c81fd000a1ef409987d70f8201a411d84bf0f92135425e854d02820f8c1b144bd823a12f22a3c2a5135112fe11d80050f7a04cc3e080690fae00dc3ec808f0f8a04740308059033212fc0a083e306c6023c3e281fd023a12e426785e90fb629e42b144bf800a1ef409987c100d21f5c04787c503fa04742a684bd9926162211dc23b000b12f404787c5047e07f408e84bf10b61f040348004897f023c3e2854911fe067404787c5047e00dc3ec811d00be1dfc549806b0f8606de4db87c8806f023c3e281a1036e01a43e08133026204d43de87bf0f9608fc25e885b0a8e22f40018533006d06de04787c5036e0f6a16fc5ff0f9506de25e81b684f304d409d87c101aa1ef20dbc7d7191e06dc4a288ab0f9906de04787c50a5e14c42a18a2b0f9604ec09c87bd13121efa066c32918c9023e04780cd0f82006c09982790edd033604784bf027a03343b781bb01ae1ef409d8292819b038c047c4bf023a06dc2a182df0f9206ec3b7808f0afe1f2c3eb85330a6215442af87c100d2050414b83e30fa615ec26987db019a0cc448b457b80c201641b1455f8266157c42d42df85be14ee037806b08631f0400d876e811f15ec25f813b0f7a023c3ed84310a750b7e16f85650a6215fc3b788250b0e1f3a412c01b043217fc14945878af6018402f8c0703190b7e2bd84bf05be161c0ab81b90a761f6429e87da8bff04ec63941b78af612fc297857f0ede06ec0db87c90b0f1f0c4478c188a7b07d429e457f897e15fc3ec81bd03721f243e1806b185115fe25f82df0afe1f240da87c3002e) (ReplayFast.packedGroup 6 0x1f3452f87d0803704743ed833d000a019400d87c1023a1f6c10a87cb024208ec3e4803f0fb2084c3e2819b03da14ec034832d0fa6130c2f485630b120c7c16f411d807e1f6421987cf086a1f14034811d00b631fc0c3411d807e1f6403484330f9e10d426d87c480eb1f3c00280370fae0e6c3de811d019101a601f87d900d21f240dd87c500ea1f6c11d83da80eb00fc3ec80690f9206ec21a87c480d305043ed80750fa60204002811f066a019410c801b036e01a43e241b7807e16120a0c0750fa60204002811f066a019410a87cb041e1f1c01b8c9c823f01d43e987cf010200fc3ec8005086e10cc3e287db0426249203ac18f00361f0403a87c5036e1ef408f80d7007e1f64261853b00361f0416981410aa614ac60985e905ca1f1a0dbc28900361f0401f87d9098614ec0c780d101e21f5428281b70f9e29ec2cb856f04cd06de00d87c10fae0c8c0918279024f23dc3ed4075807e1f64261818f006e00140f880750f7a0b4c06685690b3631bc0678c910191033629d821c80eb00fc3ec83db00361f0408f81f1007e1f64261853b031e248c18f8c64807f006c3e0826d0f7a047c03a87d300ae00fc0c781c7037e07143e487c50f86035c645823d1532156c2ac88ff0aa21594182821d068614fa01fc0750fa6015c00d87c104da1ef408f803f0f92322c06687db024e1f3c4d482d100161f4402287d7145a0f9c2a68c88824f09b463940cd80ea1f4c192803f0f92322c02b801b0f8209b43de811f01ae1f5c1f3890b060900fe00d87c100ea1f4c02b826d0f7a047c03f81270fb60c940e08043008e1f0c00580cd0f9e25743e2823d03fe00fa093c0750fa6006c3e08005047606dc3e78c870fa101d613687bd0fae0b243e48075024d0b2622081e50fb609b43de801b0f821f5c19889730f86047c29d8c8b05920cb40df87c5047a00fe01f8a98865b02041a542c984da0b2203ac335150601d2182c53b028106de19d81b684db00dc00280c901e21f541368c6d0f9d09b601b8005019e006c3e082d10fae048c13687d3066a1d42136c7d1068209b43e481c7136601fc18a830518d219c2136c2d31916006c3e0805704da1f3c14480d102821f5c2a682d1145a1f42169c01b19461f02136c037000a29c400d87c10642322c02b87d507d203944858140806b1f3c3e280350f860cb4136403583e2015c18e805d006e00143eb82d30a7e162421b88ff0a5e1f646408235006a22c43b742d3824604b43e082d30f790cb60f882190fae015c18e8063000a303c3b7801718c6254409187c0802b1f2400a815f82ae057c60d401586721f443eb833d0fb614ec01b818d030e063c19480150ede006c3e0853910161ef2194c12d025e2e3a00ac1f5063a2b044a88305002a0a74009429b946a1f0c00b8303067a0ce43ed87d105361f640d584bb129e2dd43e64303800a00c44ac41f9946a1f0a0a9c52f0a86243c0fb403181061f040718a350f86005c04187c1010e1f4c03381f91546063c1a380310fb614dc0a9859b0aba1f5a0fcca350f86005c04187c1010e1f4c0338ca90606069c3ec8031037a14c451b8c950f8e325c0fc8b8e8607021c3e980830f8228d43e18067035600e42998551052e1f5a172c15f11a21f2a16bc4030859079616b87c90fb20d04172805b143e02043e0876f06061f140f287c7065207c4071853b046a15544bc43298f921f043b787c506521ef401b84be83cb0b5c3e483410fb20b9450f87c101021dbc18187c506521ef401b800512f60b5c3e4849306821da42f981e514810ca611e85e686071f2402d82ff945e26943e142e58f920cdc00282e50faa019429d8215041e084c3e587c70f8a08e40cb88fb121a14bc0f087c312e61dbc073803885cb133c19b83630f9214ec00283ef0fae1f04649812305ca1f140cb8065042a083c3e587c70472181c64b42e5800a084c03242e38372307216bc00501950b4e01b80050726032407787d4859331cc3e74289806e0014064411184220a243e381110f9e28bc3e181e10f920a6e0de8513030d0a26195828905ae1f22144c0370a76223c12487bd0b1204940fbc9d50f7d0446108811103c2076e51787c28223160c4a683c30f9206f42a18037000a2a8c088828f0f7e233c3e041b1800a14d4295806512b2084c3e487db0a7606c429e40cb810e032a094cc710f81049e1cd87ce80a711d440a4037806e1ef40298394820f0cd43e9409b833a1f12029c00f05b2014c11a80370f7a0034031818d047a1f12029c2d30fae00dc3de831d025a0cd43e980570116014c2b380d100ba001c0208682806b026c01a409d83320c0c04dc00302fd00de01b809b0fb602643df82150f96083c499409b81321efc01b809b0f8a08443e5820b1265026e01b8063001e10ec1714037806e1f3c0fb82d2806f026c3ed8037104d026e0ed800503ee019403381270f9600dc3e280990f7e027404d8053001e04a416482e50fa20a6c19684f308e60a243e3823511f6155c2ac858b122e041c2af429b800a049c14d87ca85cb11c414d84f2859304a40fb8127172e1f2a094c1db000a07dc0328067024e1f2c04c87bf013a026c029800f0a3a13cc3eb812905921f441948a2d078a15042b1858f0abe12cc25c88d5043a1f220edc1f7001e076c171c2d90f9d076e01b87c503b609b621d87da83b7)) (q (ReplayFast.packedGroup 6 0x1dba01ac003010600ce3e480150f7a0e5400081f30f9607bc3e381f10f8a000c02e8957111d0006647801b0ede00cc3e28001000b063c0d681a70f921f0c0ab8a86800300543de801b0ede036400280150f7a04943df8001006e2752019c01b0ede00543de80d900660054063403380d20016001806700361dbc2c4852f0071000600a87bd0006019c00d876f0f9604ac00287c901061f0406a80330f8a08fc0004033800a00c43e44005800a006c3b78035034a066401987c302ae1f1201ac00300ce006c3b780150f7a1f2c09589170ab2162429780350f8a08fc04e4035800a006c3b78035002e1f0c0ab800300b6063201ac0150f7a1f2c095801b0ede000c03385288067000c02d801b0ede063c0cc81850f8900163e580150f7a04ac00d876f046a001429387c8800b000c033801b0ede00543de812b122e244411a8037000a020c3e08605193500062c485670a5e000401940158006019c02d801b0ede00dc00280cf019208d406880350f9200543e28249049e091c3e581f3035a323429985350ae214ac132821d134a1f0c22483e0802b00d43e480150f9e00dc00280cf01920344001806700361dbc0cc803e806b00543e78037000a033c06480d10006019c00d876f006a1f2c12487c5033a00fe01c854f0a5d00d600180830f8200543e78037000a033c0648c8f01a208d4033801b0ede048401887c503fa15543e1843b086e1f6c3ec84d1038600d43e68ca5128a1f442988a9b011d00d6213845c8063000c00d80310edd005601b80050192323c068800300ba006c3b7801500e622a44ba8089194a319200ac037000a0324001801b002a287c0804015806e00140648003003600d400a87c8806b006c1a08037000a032400182190292022200ac0830201000e00d876f006e001401f80350f9e03343e9811100060cf43eb87db024604b43e087bd002a01cc3ea83e50f21005603681108007006c3b780150f8a044400187bd02561f2c002820d0f8e041c297890d135d000e06687d3017600d43e7803f002a1f140f8801b0ede066401b8005019e08d4083852f121a23ec0bf87c700060b4445480650fa21f3410780570fb5041e06687d3006a1f3c00d876f007e00543e28199020e126a088c0cd0fa602ec01a87cf007e00543e281f100361dbc0cc853b122e14c408387cd053a26a40934107803231f2066c035194102ee63387db006a19ba036c0d1006e001405d80cc806b00543e2803500da1f4a063c7bd025a1f5a039c0ef019101b621d843703ca1f6a01ac2cf007e00543e2801b0ede0664002843b006a1f6c03687c7041e0192036c0150f8a006c3b7803f033210ec3ed82cf006a01b43e58215000a0192036c0150f8a0554190801b0ede00fc0f881990a7600dc002806d0b12245c2978559007205fc068823f019901b600d876f007e00543e281f1033214ec01b800502561ef4036817f121a14bc617803880db005411c87c4802b006c3b7803f002a084c3ed820b0f8e01cc3e9806d0f9e07843e184330fb2086441581750f9a00640d6801b018e1dba036c0730fa6005410587c704261f6c031803f0a76006c3b7811111521f3416887d1020e01b2088c015007e082c3e387d903c204443e140c798fa14d42958a0e80e7005410587c7007e031c03987d90223055c01f801b0ede005410987db00c600dc0d889bb0f9a00bc009829d08661f3a039cca1002a082c01f821905c600541058073007e08640ba8c1c80e7005410587c7007e01cc083c1b9018d01ce00a820b0f8e00fc0398aa1018f07843e1407380361dbc3e68019002a084c3ed832f03da00fc0d6853b00361dbc4a883290fad005601f801b0ede001400a87d312261f4406387cf035a01ca063c0150fa600142a240738fae0c9c00a87d3007e14ec00d876f00e61f640f287db03ea031c4a8801703b5031e00d876f006e0014194812f025a1f2c3de8111018e14bc068803880e70014032833718f1005601f853b0432001403987d90986019418e80150f9e057c0c687d706520e6c3de824914d21f2a039c2ff007f00fc3e44069803607ea02bc3410602253c14c8c7d092a14bc2c182e0807f00fc03487c500ae087c03987d300361dbc3ec81c30f86005c0c78c7d0fae14bc299890d0aa22f6c14b8128819b03243de406d88ce0d04195801906020a6415a8595081e261a02bc0690f8a00fc3ec80cd0972134426a82230fb61f4c0ff843b0f9e015c00284bd00361dbc16887d10fae01b43e58515025e15042c0849f106e118c5da87c6819b01a43e2803f0fb2267411587db00c6081c101843b0f8e1f3c45487cd08c2117416c82d111b2263414a87d1019a1f4c18c8a24819b0cac02b89550b2901ce00281e50fb610ec2284069807e1f640de820500d2250c3e94069807e1f640de8a370f8e001403487db040a019408387cf00361dbc03987d680d306f44ce403f80361dbc002803f019a1f141818a350f86041c3e784330fb6032c0344107840a006c3b7829b020d03360028435086e1f6c3e7820912ed01d60b0818680d309a43e9403f80361dbc0d081ab03f21f1200dc075023a1f6c034801b007e1f1463f8b80807f00fc3ec811d0fb608ec3e4801b01021f4c26181f10336047c2cc852b0199047e01f87d9023a1f6c11d87c9003602043e984c30a760cf416c829d054a) (q (ReplayFast.packedGroup 6 0xe9c18f44138dba292c2e08aa4881713442c683ba87ff0ff4116817d088e2d542e7408381060b341fcc3ff07460e841aa83f9029a08ea1ffc6a303761a7424783e687d30ef41fc43e78be217e457642cd8d2e1a8405d81bb07ce23f434c848b09f622541b582cc848f1a2c116824687cf1a641f380ba848f091c34f43e791660e8431488fd063f1a2c5ac81050fce15dc61142cd859a07e41eb86dc859b0414301857316b2308a05dc697000a02ec351424787fe121c44f40bb81760fa435041f1892611b205dc7150e26122c1f340838d2a07c418f8c450376020c37986f70df223f436c836d05ba1234209408383e20c7c62281bb0832091c38183ff059a29dc46f8aa908820e8426880bb0b1a020a166c2470566123436d83690815091e159848d09f62bdc166867b08361b8453b88df08820e840b5824688370dac20544198e021c441b5848305ba23f436f8413880208b42ee85d716ad102e1fe822d04ce142462641f18d2a0c7c34e848d08161bcc3838ad903e1102e34e81bb0832104c37c840b15521b64116836d07fe107a205c6f907fe0b742498b730bae0db4205441386d6104c38d83ff0836124c55486e3045a107e55b846e88370ffc16e8b730bae23f4371822d0bb910660dd86970252128424682b306d6104c37183fd045a313422089ed0671104e159848d03e1102e2ee822d11fa1b62166cb1705660b745aa82cc87cb0e84571431f8d2a0f94002831f0de21bbc37383e90dd90c7e34b800507c206ec18f82b318950fa624383e7874a24b21f2c3e50d3a1a5c1f082b318b62c4218fc6f70e2a0c7c38943e58e021bcc3828ad906790f86244848d0e250f6e1618a63071d0f660288a53004e0b5a1eac6fd16de1c521e5c32717ea004a1e4c4fb06de2bf45278a9113ae11c414484f2878b13ec1d881f783ee147a1e1c2f103c10e662508bf6872b0adc1c4438d8bda03220fdc36903f50e0643487b7032a21e21bac4470f190d8e1d387ac869b104c4f1434b87fa28f21a4c1970f310d1e23f849509890d0e3b984ed13bd06960d287a2867b13dc56243398cfa111c38a433588ee11f41078c2c86630af43f7432f880e055c21542cd94ae0b345b941178efa045c08c81130fbd0bae36182eb0d7902fe024800080df01bc05f432d91260e3a195c27107190ca6279832786ee0dd40094323834e2a320fbc52307e607dc1f8432189fa294218fc3a516650c7622b8a76862f018417a431386b61372182cb6d0e990c0e1d2864a85ff021c4ce42eb87be1b12172c3df0e950b8e00f8c4085c30e9435d408f811e18ca0f3c1e700010b7e3b384430ebd0b66043836283cb2cec38683ab0c89048e0f2812285a70d5426f831700f20b3a05dc2b3070202ea167c3170ffe0c4a165c48f09221cb2164c4d117d90ad661d84ed13cd0a9e23089c4854b01f44c9415f87b2057a151c47f0d3d0a7656f86ba82bf04140af40b5919202d2041c0830c5d0a6e4e688d702150a6627c8662852f0d5426f4295911e06341098bec851304e44e64281813e043a13cc7410e8d09c605480ab002507de04281f684db0bac62e4073826601ca134c15d183d099e27c84e4849f08c45c84247891a107a11fc2810d6908ee0d08b7684431c241ee86fe843b00ac46e4211815a02c40168a00841b050c149420b8056004c50e8177040f0aec6004203827208320ffc4e9153d047e27384ef023d062e108818a83e30ff422283a503e1034e069882c83fb061c51a8407085506ae24c81aa83e307c43d640b986ce02e402b40d9891203620fdc4f913c9033e0648bdd019d07e60828b5e83ef0cdc00a41f5805225a20f9c29109b907c6569841a83df0dc400785a883db1fb41b083f083d704143a241e5893212743b041238ece12543b241218246048430841e181420f420edc9a310210716024856103d506ee27b81b789f21bda0d8c47d08ee083c25a41ab949a13120d0c3ad074a18ea059c3870165066e2f78842830b112c5b540af805a0e1c057407584aa095c108807482ff0b741e5846a822308b42f54035806a13b44f441078222041a0bac36f13bd057e28d86150aea16b41e4827082ab0f3408740b3805a02cc1654153801a00445a989dd0595050634a82b30d2d04b60968678825f07a40f1885c825b2a5c339412b80ee013a094c4a1155103b60768250824f052447141258852267c2028aaa823f0a9c16a411d8e821d52088c19f0f4d041e3d3819d03261e7a07ac40b0069039e07a8aae81b7008402240d9868a131206ac45313f600bc4cf40cd84421952063c4a5133102ee1598a80813b0afc1c7409b8056008407e400f801e002c056408f814e1ada041c0a70d5d01b639f83dd0e8901a645183f080cf019c41680d90f25019e07180d70f15015e27484f104a900fe4f082a308ed00e63c48786806f075c439403585de11f2019c7410a2d00c627784e704a5006e3c280db01ce1dea00ac2151451001654a844508861c7a001c4af096a0cec23e4001803608d400287c5002a1ef40008003006623bc3e184190f8e0894606401b802a1ef400d876f006a1f0406a80010006019c01b80310f9202240fa81f30fb61f2c0f28153186900c600280310f890016000803703fa1f2c0fb80150f7a000c002801b0ede00d43e080d500ce10c44c4400580361dbc04d801b000a) (ReplayFast.packedGroup 6 0x187a062c4410862008407d844f022a118c33f80c5084a2cec15c82c117062eac197893f187e13a41268451079e0baa062c4310882118c15c82c1170629bc158844f167610ac4ee815309ce0314233827504f6092421b8107148e19cc30f859f06c5119e1298465830e2e0411184d888c710bc2148407089600c413e85ef0191113e15e8a03187504560108b3b01f60454218432f865e05c208ac4410162113c15c82c1170604d4273842b0bde05c4197825104f609f421b810b09be246c1478114889f10bc214815b0873139c09a41278026276415c842881f716fc010c503086210e41dc80210882089c0938bf6804310c401082b905822e0c07d84410856277427684e7089d03ee010844101f60a9647281c109bd03ee281843100420b0415c893f08720ee40cd80fb137211040b8832f0cfe2e0c1d18101054a13a4126845101360882228c849111209ac43f42a5851a094a07dc0fd054a03ea09ac25704aa0cbc5cc40218a0610c421c83b9088210bc21484ef09ce00845a889d9046203040c1893b01fe095407e8929026a10dc18d40218862110421484e709de13b401089d9089f030403a40218862140c21c83b90041026e4dc83ce804311042178021005610a4203809b0202030c225803104f60a3c21b84de88972e0451a84d8887311045de82bd066210a42038270886f0d641a88064850f13fc143443586b6137a219c0490c910b7624182dd15e90b4e57f8355127a0b4a143c2870a45084610889f687ab089c22084df13da0cdc1ea40858882089c26c84df05261fac19b8085028e01941098b708863111434e41278862137c13d8bf908820cdc0328127010209240e84431844e2fe422082930862194c10980ec8863110426f8bcf0525107e48f841f05cb0b9439e441f87ba247a20dc445089a19e20b3c16708f5106607d80ff003e229a20bc35f0c26021c1494415876624ba209c9f5184a2a42208c4f50ba2185457d8516881718c4130866487ff0dbc27943f997c218521f3c0c304a10f0e1e1896487c3030c07789d300c90f561ad806487a70e9437b43c9890a1a7a1e2c14501fd0f0e5bf838a843b08741c743a7874a0eb432641c5892207121cfc225052508c61188bc482bf2e0c27941118d46040e01a84f50d160e7c352869d0d3609dc0af869902060e8c08841038206123c301439f8d16097c1cf83a114ce18a21cfc25f0d3a04445e38628822313d40888696863f0bcc23b422187be0882081c2770ae6308c0818a90848300d43524083891e122c389403591fa00d4120808309f62bdc5f4831e86ff13dc51f437782722a42133c22911b50906351869d091e099c34e84450481099e47e868b01062f1c45d41f197920a4a09fc3bf13ed00d63508083006a2fa43148083006a2fa41bb869d0d362d0409f8267149e13ec1e481f115210dde04183c500690836112821f00c9032e0658292806b1a84351808306ee1a7424784f70c1214b43018573089e0dfc49683a1006a09d4106852109d20e24158833c841b113c2498ac708da086434f820d052609be25684ab0292019201ac22d184609bc4c28103020a075434f869906de00d41e9437f91fa1a2a1bbc6a10d3a122c35184f70ba217dc2278bd50c510dae41f8520869b0dbc4fb89b1079d0d2e04b82108147028c04e8012863f197c314830b84b61a2a166c6a305670eb431442678d361a641eb8a7c84831a8c0fbc92d017b0ea434d40bb827e29f2053c14f00c901e603c804e8143029c31440838d2e1a7405080bb09f62bdc04181bb017a07dc1b4865f07fa1a2c552822d120507de53b88df08162aa205ecafd094213ec4d582cd0a4602f40f8c13902160ddc14d40bd879e2de41e840bb81420fe40508083037602ec37b86e7091a02f42e885f70dfa0e8c57640bd91fa07dc36c835b06a60ff41168bc91022090429284e90df2124c1e781030af102ee0f880bd03760e8c394869d07ce0f5405d41f18142020c0fb835b06a62f24408852509d212a426983cf079a2fc414940bd858a028404184a1017a09041d183b90d3a123c12381f10de20f5402487f6848f2a74594804e848316dc5eb81f683e3111449640bd80c20f0a05dc48f1695028604180bb017a07c437d86f7059a02842d886f881431bec177833d0562232c120857b01422d9a0f8c6a1010602ec05e82cd09f606ec24588b314fe0e84220869d0be216841338369048e1a7c0f88aa884cf268c12082b10f5909061778b39119502f613386fb017a1bd43738b5b0dee121c05d81bb0481099e13380bb09f614341d08a7f08821a541f082b315c60d2c2d14267817602f40dd87130dda1c2c1f083450e26090657e849314fe110452040bd8176020c0dd869709f6148c13a81ed074223f444a80bd0d2a0f8415984fb0a460a0c57185a30b22078427d852305b62d0c1858bcd15a902f631f86df017a0da411680a706fe16742b585a70bb6090421c839e82230da41168111069a104420b826682230da449685070bee167c08884150f5907de1fa8ab507e107b60fb81ed09d22b6a166c4fb149e296c141881116860782041c1bb059a020c27d8af711fa0c7c37986f70ce61b641b683fe863f0b3404188fd03761a7434c831f074e104c1b583fe88270dac27d8af70cee0ff41eb85ae874f13ec57b84130cd90c7e27d88950c52))))) (q (q (q (ReplayFast.packedGroup 6 0x27cc02544bf8916124434044bd80be076211fc23f118d1236247848c89770eec46f44818d9212043ac44b986f210b2226c44d08d512ce2318063060d12a60c0818308c51296276840914910b4e169829f1319128e3f188070001127e1d588e088eb002c00484ad0956076417a847c82730dbc1e683cf08ea042c09c85248937079c40c4379920e0de2234c46905e912560638478836b06d40dc84d8863f26e45484317862e11aa154c2a9063e004a0b1c163068d10f61fe843c891b122c3a44485892224b223fca6513ad11ee5c3831288ef13dc62542f985f20f3221ac60d038210d218cc31b063215ec040891287c32b7418c42f996560f8417c41cb926e1d4a0c6c18d039511c6036849515661d0a19cc339093a1cda237c05b00ba12d219cc73b092a1ce2198c4910dd9073e0e98339039d0bce179832707990b7e19882de88db0ff420ec4f7083911ae5c68476807f2ea45c6803e88d312ac292446787ba1d3a198c4490661118e0ec800287bf087c1ef444f8916123c248872a87af000c36342798916123c3ad411d823a0f5c13c43598916123c32b4351884e117a16cc34505b10cfe19f8064833b1dc40ce82a4868b018c02e822a822f045c3b8421589be13641ac8351042a25b45228064860f29b40d8430186020c1c41141958c8618e41a2863c822f045c0ca82a485a30b4451389e0889b2fec17a444b981a30245f643df888a0a4a03dc3df00f5083e16b8ba9131906963dc819d10f9000e00184788333083c0ec4191834a06443cd819910c1069643781a510ad08f6225823d047220d2225c82f10e90abe51382ae888b016c02f8150887306b40d3819d10a90f7e4aa83de80db10e403643df893a1c82036c75307be01b221cc3d700d901ee38c871c80971f9415e8ba31556009c025805d00f60bf44664431875224b21a6c3b3069902a63f289e7015202ac4ec441b84ee2aca200c401093a2da220cc3a50d2d0ce6102818c8647106c19c428989d60a2200bc0170645104e01a871688230dc42d441cd88aa07320bfc48302fd0f9e0de8c5884c7064c131430d89220c32012c02515550bde4eb82f700c202dc548428989e20a241e743e180c2104a1c2c4f3120e0e145e943d586ae0fd21b9c50307420e2c11d436384ea2cf2198c4450eb907e61b683df03f10b961ee82e486130c240e842a5900a1f843bc883c851f089c0e981d1178612c20ebcbc9172d040e00d850302060a9427a869f051e100424281d7139e124c5fb42898512148a197c65d04be186a195c48b11210b76281811085a72fb44c684ab05e9006e47e801a854b113432f407589de01d2142c285095229aa00dc01b051f1124350424986e60922126c91d13e109260b7816d002500e64498038848709ec128422188520314198413b80be016411540c589ce13bc27680750122032402f813b0189087624286888413098433041fd93c61aea01cc27113a1006e00d80390882056e40184de810b051c1fa40398862006c042801b06aa10c41a08441007207f4158842f0bde056a0fec4f5061e1134338415b88822ef421484ed09ce087201cc4310036021401c41538ca60192042cbf7010a085413e83d481d7051407c4039886211040ad81530862006c0ad8441007213bc273840708ca03ac0fe84df09b20d6c4b6825283fb10c40ad84410072101c232828b0061056e218801b0a06110457f8b01052e0b4c1de8209138a128c0fe81c107c2066c5f5825082a700440058171177504d61288115946e2e0423c40fb894629b2062c407030e00c2010c27d07cd006e2188021003611041138bf713de137c5c283370c2602041cf8b8703a2100c4cf89ff15ae090c12583ff14d900e621489970855006e2188021018a0454110801b0072110409a84ed01f602441c540fb8862101c27384ef09da03ec50a815a826b10a421582c30bde02b44fb80c900c204d45368b8a807311040a98039117e184c3d4413580c22d844a0401b804209345a98b63004209345a984410862031408a82210036054c33f84f50856271427784e708ce092408389b9131604d2126c4410862008406281150442006c0a98429133e10bc27784e7080e119c22589b90cfe13d4220898b05161ec409a401b82a602c400d4221818a16fa0adc43108822ef410e80fa818b141412680c5088210c401082dd0182056c07d832b054a04040a48b85051e27dc017893f137219fc1108450849b10c401080c505ba03040ad80fb065600bc4dc842501860e14461824c865711045de842909da101c195415b81821104150836311ce066c0ad832f132e10a2197c44109ce101c5ec832e86c710bc2158bbb174202d427784e700460cbe233810102920a3c5c242dd888203ac214842b005e0cbc128828d0516106426f40eb89de10e2062c4410862008428183b9018a030406180ef137203ec0758383084a0936122867f08820a4c1118229049a135c0638a9104421aac208424d89ea11044898a911716113409ac6710cf60b7433a40eb8a06110421883b9018a03ac3f740fb888210bc21582c313b10316062815b026a139c2148387005e0cbc128828d051603e447284de818b10bc215838309de139c03a402188621104062802101f6113c5df84411642089c5fb84df066e0d640208653096e100c601415381b629bc2174115889a) (ReplayFast.packedGroup 6 0x28e20880a285530d2c4fb42a782622a42144c48f14b1032e1b780cb05f203b2123cc5f055508f617889d684671eb439d420f940227d413883be83d70eb432340fb880611f407d8bec839707ac0e5407589da01d20f6c72f0ba101a603488fd007d02ae4eb89f714020a7c17b403f815600fc15941db828e270a01fc0ab007e2f1c05e419987521c3a0c6c36f02860ffa01fc03f01561aac281818d074627bc05583a1007e141427a8a670c820e9c181849715d229020c6c50301560e8c05583a114ce03ca09fc42d085e302c018410f82660942076c0cb13e90316128822f030d02d621680c517bd02ae01f850509ea141c2fb86ab0ba1029e13f836a807f029c05e803e812f03b4149403f8a0a00fc4e3804d83da24b201fc0ab138a140c16b803f08c202d414883870a0a100c15d82c30a0e17dc04b89b309a201341f3810f09ea06740c640b58a0a029c03489c50a060b5c23081290a0e025c05589b309a20f9c2fb84f505d60e040c640ab88060b5c4e28503007e118404b8ba708fa28dc18b84dd17fa01a415d82c31706029c5c6800d015602d461f83bf015a210205acbf9047902ae03489c50a060b5c2308129012e0c5c26e84930a0a0a4c13a8198812f140c03489c505ae100c053803f05860aec5c18097138e0ffc27f836f016a2ec40de80030156008409f40b589fe12a40e480ab00b22fe454240ab879e26e40858251001a09ec05a4097807e01a44e2850308c2025c14584d107ce08ca04bc50305ae00fc16180a7012e100c4e2850305ae00fc15d806905862e0c2308bfd07fe13fc053850517f208f414980ab04ea1374249819991d21a9201fc2d7007e2d4c4e38069041e0664112824709fe076a123c4031762118a107c9c705ae2d4c20184750965066616b88c916a6091c011820f03320aa2123c03f00d20b5c20189c716a607240c188fd08c500fe28180a7074600fa05ac32909fe118a01fc2d7016a029c4648b530806271403485050a06118408a803f0592008c5fe824707820644237892c848f008411e83b9020108f63098149047904e61d6863881e7313c31640a788060b5c034813905760b0c5c180a7138e0a241b783ff09fe12a40798247138e100c03482d705860aec5c183ff09fe270c149827b08c600340858a908513271c16b82bb08060a9c254830709660a24030800d05162f1c5a342a784fe11a2144c4a9060e072402e8bc71509091e1458233863e0942053c13905ae2714034850308c20f642018247062e2edc4018bfd0466051c0534247848e09be26a8802848f2ff411981470b66053c11ec0c709b908ce4e1829304f601941ad841514de022209cc40305ae01a411989c7027108ce0348503054e0f6420182d7138a2e8408a88c908d60b2401f8abd004607c413d828d11a209f45f68c9900c907c61498251029a051c064413991fa2d4c2548139096507b624584910d5901a6034868a83ab097432f406984ba01a432f41cd89221a520c6c46f0ba105862508bec8297097434640ff968a1a6a055cb6108060b5c4e28bfd062e133c1af8a9117da016c085800d03b101fe03f80471432010c1d980ab072103360a780c680d301a407f8b2308aa2f2c5d089ef044e033420281cd00460b1a07fc0ff083201a6034845513de089c0668b21031901a6350869501fe0e84034872f029627dc50082bb05ed052e34f84f50c12176452a869881ff01a4282872f1259032e00782f680d3100c16b89c70a0a140c065850100d203fc0a583a30a0e17dc2fc859f11922d4c15884f5046613cc1b3837d098617c20a5c40306de0ffc0a1805f185a000a0a1c9cd079d03fe4e380cb00d2100c16b850501fe2d4c25940ff880602f4281830700c6000c44780610a0224846168383173e08f4496848b06d901a606589c705ae100c0348b53052a03fc09cc46305e6087c01181c881ff0b5c0348b530196271c20184b280d3140c0658501138e0b5c201806906de0cd417880ff01e604145f68c55115a0a4a082ca3118562ebc14940ff82c20a52034c403060e0bbc13980ff00d2278207fc33707e1032e4e3850301960e8407f83a303da11d207fc0cb017a0b5c1d089c703da0b4c44784aa8197271c16b80cb0562141428385f70b3e24b43d684c2819704144e289c705ae140c161836f13ae0bc4065814317da223c09f80ff01e70a4409c81c901e60e2a09fc13f015a00340ec88d107bd050e4eb82f10586025c07f814304dd04e61488971039103fe09c814b06de0e1c04d80fe8273071c01e81f0812f04fc04b80ac81970dbc201828909e604e4256851d07ea309c065413997da14946198138820b0b5c4e3850505a60754283892d0bee15d42458247020a1b02255c2d705860aec4e3846905160a340e483f5178e2292234c46913c212ac2568293044a282a256c147029e1312179cb5305e60b1a0a5c31f01f105160a2814b018d11be248866085df0c1c259806302ca000a0d8c2ef0ee606c42378337059d11d616b840316a6232426d84ad08ea0764107427387062df2123c273045a1a4201fcb53007d013e0278b87048d0c5e26788a313c1043e087810d001a0c5a282c441138a040a272c3ab16590b265d782c889b72fb44f081d900c629b2269c5e10d4d131625684ab00c9130e24584910e490db624886e482ff04141b6817e8097)) (q (ReplayFast.packedGroup 6 0x234c0124067881e0234581827f04fa0d743ab84af04f613f404a8067187a003c04482d505f60cfa04ac38d11a6032202cc28d002d004e00b827d000a004427e840f002601561b7829b1521004e00880050026005a012c38d00b1004e207808d1606237c27e818104fa043402a81ef081a09fc13d8a77071a1b1c0098067070e025401280ac80cf023427b8058802713f4581896f037e0c64011824f002501663fe80b680ab07bc13e827b117e2b244e082fd062a019c15f838301662e0c05140178022001427e8b0306d602340028011081e016406580051606103c046801100b213f40c081df14ee063c072823500aa0a4c0de81c3038e2c3414082eb002e01b407187b30f5609ac3c7406d90a22114135884e802f0d7400b4055960629dc0c7823500da04cc0988251037206fc0de805480db023427e88bf1606237c53b818f081e08d424b810d041a06e40df806700ab12bc175807b00a9019e03988d30719016627e818114ee07bc2068059073a063412882a70981016653b8b0300b20a4c1cf81bd161a125c23382810af601842bf82ce80b3111445f8ac905fa019c02c82ce80cf270452e401191fa001427e808d030229dc5818011090a11ac0ba806d04f609f4146846307f6029c3078be5037e0bac27b840f00ce0d6405bc3d50c6d029e0028a7708820e3c158848f06fd01b60468181088213dc149844508c62ee4074838f0562123c6254033867a01b2008c00509fa0234581840f006609f405b80a7117e09ec00840a7811a00cc13e840f09fa02dc086827b0302237c53b8b03031e039411a84ad08d6118c02e84ef014e0e3c3078257037206fc05740a7950a029a05bc18d152202dc0858007094902be1ae82eb00ce005e13281950ae2214c43387b50a66005a053c35d182e02bc06487fd032a193c4298847022620a2019ca77160600cc0c181bd052622fc24e801080672c0c24b8251073a1022002c005011a03942078033014e23f4113811d04f609f417b411d83ca0efc149844505ee07741548131023a114205dc227175a27b2053c8fd081e11fc1ec4033800a023407280a7081e120427b81230c1617442de861500660dbc1e682db0f2e1d3c32c81a1093d00ce09180330da9001604680e5095605d405d827d000a089c09489c3026604c4128889b023a0efc0f28450800b05d447e840f023a001422d83bf03ca223205dc1750176089c094815104f610dc26e8493023a123c27b88c10e4505460948293088a22fc0a889c104ce2d24567811d077e079443f888303c61fea05dc17505be09d413f84f7081e09e42e88615023a146c3aa865b0ece0eac05d42df91fa05d4208840f04f2047416f4411881e09e415884108813018402f8011896a059c17a80110812118a261c065018e2af40b344ab81ca12ac47e83d9881e07ac1ec44ad92fe059c17a829f0022002c007832c85bf0b7c254886504a2183c1c742df89ee174430a840f09da2ee4307838f056211dc16f8ac30da512ae046840f08fd12761ce849d04a111fe1df847e893b2ee4254449796f62d1a19ac1471629026e19a806b00ca060c1288865013501ae17381e080ab1eec43688391096221c0358054878301041e0434f80ba0ba41a782ce88df032452d846f00c9121610f828b037a00c423144758762237a1d3c29313860e9a237c27b161108960bb8225001a02b44fa446b960613b4254846688d301cc12a446789fa13b42788c3e873b2eac548408d811a2f741ef4321829a08341d387ea849b2bac1e8408d81ca0c841268b03044e163435c83a301a2063c11a82650ada150c24784f70c0617c444b85a70b420232126c69b049a1a82046c70d0e4624ac502836907ba02341ce43f987f227c2126c40f006a121c27b824d0d490f1624c8a40849b126412642338466093439940c381860f12208c00508ed006600c8a8c85ef10dc2088b8705ed104621b8065157e0b3a190c32107bf039435143d989ee1c8c0fc87068597110423641eb889e2c0c16541a188ce1d92053c4ff014d039624781eb070203940d041eb87020eb407288fd07020e8415484f703d60f560fc862e8783060c0e440e5891e03921dcc14d0fd62fe41d3c27b07a90396072814d12620e02072c48f01c90e5602f802104fa030c5fc889b1772089c1eb422b810e01941a9822a87230ba40b3438b893a1a7a130c63304c2199a104c2090c550e0600d892c85db0bac445893510f10ade06180ea855f0adc54582ed055d0606006822f030226421b8c49306822c1a1b6c22706aa13741f88493019a0e8459f88e886c30d540a683f485ef2c1c63042f3881e0b72066c147019908964c18c0483ef089403482f705e61aa424880e5803607da01ec0e500d22884072801b044a01a4179803d0d1d0396072806905e61aa2072c22500d20bcc24283a90e15038607280e102350bce179822501790bce179801b05ed00f61138441007a2e121a5c4191259089611282f7003601a45e3869d08320bca19ac14f073d0b360fc8650844b0bdc00d8069044a0cc431883ad125908962478503059a24b20a5c14b0cc10216112821f00ca0d84042432f889e24b218fc009116d00f601e822503a50c1e00681de8607064c09642f9865e098431342f780d20b72179c48f12590bbe1b78bf485a70dc41ca42ab899e300a110c2bd0441) (q (ReplayFast.packedGroup 6 0xc02a407180e20472090c5070bfa14b40b14071803601c40cc8b4f0e4101c600d83a907ba10c4308889906ca16ec245849104020484038832512a5020e08e801b000a104c04183a907ba16ec1b888988107047400d80830861047600186a281a712a4121846280ab23f402a40bb88aa2c845df8126816f174c1df82ec80ab1154590822717ee2c2c19b805501de12dc5c38b970306194c04b8b7080ab27bc0b782271616180402a8455177a2fdc590805301a602ec201844c80ab02dc02a40578806239c0ac805705ea0084031805d020b231c24a40ef88060aaa029c89d08e6014c5c9405588aa089c5fb80bb16162e1419b8055082e020412581d081a70af409240a988060af40548b4d02de224c19682af04e102de15e8b4d04da083a057c5070bfa14b40578aca816b100c0d840af893209d459e84ca80db0b4c15a82491875019e2458a3b0d4d015e0ab811480ab0dbc20183ff05de0f6c5c140198916023a00bc28b0276125a001c01700062c0c4e58172800723f400b805514ee019c0b9842309fa294400c827b118e000c195813304ea01ec51986a48033015c0338a7702e6109c06985ef09fa29440688503046a0a4c0858a351446070448d8843161a04b40ce826505d615c403685330031015e03388df09fa03bc02b8aa904fe00c45c0825080af237c27e80670bde25ac53b80ef029204f40b9842714a20e841468259020a015c05380b7079e018c52e869b0e5e04cc1758a1a80cf237c27e8a51074229dc2818005063a06e40e181b7004208c408580b50526272413a827f04f602bc1eb8413036e174430a892b00cd00663b88019094502be276815d04d20f3c5568413015e0b9424681eb15720faa05ac8df09fa0e84002813d01de2f9412881ff04ea09fc13d8c2b07ae02d202ac05514ee005c08e8173084e108c46f83bb09fa048c4768c3f08ce23141c74123852604ec51a849680ab015408eca77002e0c740dc84bb09fa06042338177180a2c6a089c2f102cd03c60ce867881cb2d4c231408d811a069c0d187ae816b180c44b806715c2104a057c1b7083e1b32033c74b15661d2200bc017015d016602c8066802f272c071400f94ee13f426883e7002e003a057c8fd11be29dc27e80e5016a294422e811d024609d414580af085a13b42038075173226e407883cf004a0a64089866b0c06247c519889708e102be07280b5024609ec08e827514ee237c22e80d309fa29441d0844105621084057810b02520f3c1b3812f0ec604cc4f185d10d0e0ce4269873a825f0ac4099812f0fe20df42ce88970a322acc28d83dd060904ce27c8696825f278c19c8a32825329dc46f845d08420ac427e8a51074211041bc810f025d048e08e8a7711be117406984fd024604b412a8253025203bc6058c20825b13c40a1412994ee237c22e8421056213f452883a10882095412984f301de30841b3821902521d8c0fe4129825a0cac094412d895e13e419c86b107ba1db2094c12913c6182c19c85a5046504a64f185d106722a9a091c11d14ee237c22e80d309fa29441d0844102660a4c10c813f068a0b6415881350e5e04a409181ed0c0617842d581cb025a133458886e90e1d04d60878a5d12b6094a099c4fd14a2237c08e8a7708ba0e8422080ef00ea0954216810f056204be3978129024607b430185e10b56072c5a5812d86721c9c06c8734825313e41e341238c1616943d683390e62230208eca7708ba13f452882d70806041413d8463015e08bc5a981b10971041653b88df08ba100c27e810501de00c409a40b581ca02d4051411389160872087c2b905822e0a05ac8df077602d446f8a77084203a2082ca7709fa0a4c1a288ad07ce003c432810481d313f416183830576057a02ac05511bd039618e80e3800a1a72005c00b14b903760cb888481a704ec5fc40b3818e135a002c0050166034c059800501ca19a406bc16b091e11b2069c40f0645032e27e8bdd050e0a1413f8129012a029a064c68503f21a1a062c99111da23ac12a805f019102de1f0835c81670014059848f059629da059c16b0cbd02be27e800d030e093a053c4fd018a0952023c04718222e22051c45d14ed023643181ad0f390226162812d10be04bc3f940778162004400081e703d2207a033c81b035a1e02005c969025601dc00582fd059d01660d181a70f050156222828d006713f40188187021e125a018c00d045e11a2012c02508720d243ca40258346064c0d387a0802f119c0824013858a128c18182a4802331443ba400f851611e41f38030800b0014072800e800b0f7c00288df076229dc220808d11fa039427b840f00220a740478289163212642f885cb1466170c009401191be0ec41d0840f002e1b1c0fd8010802f237c1d0840f004a005c0f581fa802f13f40c08a7711fa121400b402591be0ec434b401783b613f40c0834f08de296c003806502ee0f02009ca0704c610f2008c69f0b621ada007cb030d450016002808d09760f7a002c40f000a13f4008801704fa01540098011000a2c0c00b827f011a09f427e818114ee103c02c802512de06fc04a846717ca00cc00782e280670e3c158803300ce022406e80d28113200406b881680cf0d740ca87f910520464429402584fa0234581840f0eae09fc27e8a77031e039427b823500ce070c05780c90c1e) (ReplayFast.packedGroup 6 0x2e001800111fa003c0028bc7029a13d4005806900220e8417086a10916004c03d805e802705b420180d308c612a4060827b043e025c42181008023006c026400b800600040a6893100060004002802111fa003c0a6801b07021d8c4488ad5015d0016001800111fa003c00d8005178e0f4c00582270fd609d400b8313092623a4366400b800a003c0018001178e006c1e9832f001e000c0008005178e23f400d800b0d8e0e541a7832080170f4c496400191fa00440078001001607dc2f7801b00260062008c00f0002002c0084019925a124410440118ba6006c27a80110272124402485110a9603841ea4011839a24b2005c005001e0004205800b0006140c00883bd1601004600889d300620e9a009c3a1042203ca005c001001e002c130848b003624b424584f50a22152c09c804901c218a2005c005001e000420582610916006c281801301e624b2000c003001e006411381db001600f40008455161610d41ad80b8800300f457c801b000a1b341988001000a0cc400d803e8017000c00c822703b6003c00d8503000a0d5458586cd06da0bdc031827b0136002c1494019801e00640278003001e00640258051007a006c02a80ab0e5e2c9a02ac16f02da0c9c201823d13ae12a423180d3010a0fb402d809116e2109c5ce4051807a2be400d8005089e000602886b301622964000892d075e10ca028cb1d0449012e00780190096013e00d850304760132025c003001e006401e804b02da05bc57c8169003613d41f182351126013c397892d07420dcc09c83890a22029410581c50092109c2a5808b01221f74037811a809f100c20484b301060e3a025c01b000a1b34227803f925a13d400283ad05990066001800f0a060064071803f066a01ac10680b5095e012c149827b06ae0fa2025c20d029e0a34032818303e20c1c10b403f8006003c00c80e3003601b415e817513ea01c44eb82db0d420a8c1d085070bee175436885070bfa14b44aa84c706c623a200cc03f001e0dec00d83a50a0e24b42fb80190b3e1fa201fc0e30006012c01f86b68097000c071800f0036140c01f823b169d011e2fb848b0ba100fe15e803f03de2aac02589a712520e9a022c415076601fc061822a802f05340ed87eb04f6005a019c2450fd500c61aa82bd0636246c47987e4802f01941a983f4802711841104011829e0d5415e831b024a23cc025400f8d4623f40018bdd08ea02c400789cb00aa004c00b80310022048c2f780db15f209f4476810b033900465ee8475139600cc5ee847514ee11044e581db05260114012801117320024028404597ba13f45378045085a001c06780748063005c0018bdd08ea02c400789cb00aa00c409185ef01b609f406787fd0c3500c6009800317ba11d400789cb00aa00c4019c13b051604fc24b8b53150d00c60098055001e272c25f801700062f7423a80b114ee1104149827504f60fd41a08c11153a00c40bc80770936023c0d5829c8063100c07282d6802f004c0018bdd11be29dc220800f139611d427e8055028e2a3c09583ef0522005c00888e70bde108c213803105aa01cc4b5828d09e208bc0538497079e04545c08063137a00cc047829d0436126441988810736221a019c0b106021ab410d895510410046058802500b228dc0478019053a004410d84990ed6179200bc8df07de04ac53b814717ba11d405889cb09fa0a6425f80170bde108c213803100e625ac14684f1045e029c24b83cf022a018c4de803301420322019c3010ce1005e09588df151e0a3424b8a37008e1dd406f861e8027000c00789cb00aa004c00b83a6806317bc0624017827629dc5ee84fd0516005c1028a89071a029a009c8df09fa0fbc1468013006205c401782590635004e46f83ef028e29dc5ee84fd051a004c24b803300620c6c51b8b8100c60b04087842117da0ca452e404791be2a3c05884fd051a125c51b801303ce01dc40c401383ea25a4216800700e601d2007c00300aa001400786cb0196028a007c055023a001409386cb000611d453b8bdd09fa05cc0028a59016204a4007804f000210cc009826f03b5004e0098a75012a1ff2009c047012a04b2007c00317ba04a4009800f03b5004e0018bdd08ea0014058812914ee004c11188d509a229d41f38079022604340784013800611d45ee800514b202c409484fd02e60a4c13d84c30626022408580cf00ea04b4022801d0012079c08a88d100262062096c7fd00b2188a044c173001a001c5c088d1008a01440128077011104a646f8bdd028e0fbc401828d09ba125c1098032824f015408e80050d96000c58288df17ba13f41aa814710060a3426e849700622e02092c355019a07ca08ec00508ba29dc36540b986a6054a041c0ad0c1e003406940718b662c7a02fc14d0c1228cc296827507ea1fac1a084c8804323f4201834f09520084190405581c60c74351403f857a2d3447e840305ae118c069816f00be183c5ce400391fa015408e869b00360ea43528b3109260f7403880050d3a000c21880830b760d0426e84d7044604945f680b9118e00fa092c69b07162cc205cc22307ce0e4401088d4816f288c5f6408380360ea428385f50b4e225c2e983c916620f7449585bb08060b44249827506822fb405c8bb7146e231c05b89df00d101c647e807080ab1a6c47e808300e2)))) (q (q (ReplayFast.packedGroup 6 0x2e0048015002e2d44217802b004e00a4203800708ca047c00983fb002a00240ce8777054a10ec005402991f203e200bc01b076e004c0178069005210141d98bd3080e005400480f911f2012c232801680472d94215401b80120fca00ac0130012005400d802d085610bc27784e7004630544d6402d8036002400381c109b2137c1a9835b03ae0a4a00dc009003625cc1fa401b88a6004c03486a2802b002400a845518220fd200ac009086a016c2174013960a002600a8455029a004c0044015829a013a009c45300260fbc287401387e2114c1db804e8013017402b4007800e0d5400980090522004e582800780260fd4009806108060054003802f0852133c5f689c90525004e0038015080600bc214801b099e2fb44f089c90025006e0308009819a1372003c01501aa00240308403179601a4216811500460b0c00384dd0036051411d83bd008d006e1fa8007802a100c2168029005a008c06a806900122f2c08a842b000e133c5f6801b002e12f4085401b880610b400a802301aa01840048bcb022a05340128058802f045c33e4015802e005426780cd07e9005600b845500c2100c5fe89e109ba005418b82f511ce10b200acbed002e115449f801508062e5457783b315222eac5f6842d002e114c0308bfd13c20c4c00d85b708aa28dc03283cb013e018a032c403085a2fb451b816500c70944139401b840627242168ba7053e2a441634015880601845fe83f300361fb4270801517d9006e00b845507e2133c5f68a3713c20fcc00d8bed172a16cc1638403127e10b200bc9c513fe018426c84df06b6031c2018429002e20341bb8ba680c309bc030828b002d01864f0840309a22714511847c807f00fc5f6405d81a20172020c50b09ce013c0008227051e137c5fe808100820d7a02fc69b009f013c314405d80020be4349805980020be4334404f80021a2c027825f0d45013e4048059009d016e4b083f4809f02c40008003009e0c2c3368227051e0a5c4b780bf0dad016640480b10002096c001804f0cbe089c147829712de02fc34a405780020be431a404195ee203c22c828f09d20eec02085fb0139014e472805280ab12c410981b480a7137c0e0842a80a300041798b0e809f028434b404b8002073a023c1910cf9001600081108007012c35186a108920004345825f0c52097432f82dd09ea000c34a81f7091205bc0b68b330ba218242f08591008e001420c40478d2a1a6c07f830d01b20d1c16d849313c21a7a001c04b0d461a8422480010d16097c314825d0cbe0b7400180a9057a01b434f83a10241000e350804b0d46000416e868b04ba197c12f8629000613d41d180471599000e224800309160d2a025c0010d16015422086a10096197c22e830b0c52014434d8bd1029a0edc3528499009e12640be84410bc6177c2e68897030a10fc5598ac30d3e0e4c13a844b05260fdc17f887a80a3000435080550096197c1858629088201445f4813316aa019a028c6a10d4a12645ae86170a5a013a025c44108ae1a740258051090e126400080530d15015602a8a7f00021a8434586a500ae225c20d40578c5216e42ce8a7f0d4a1394521869b10121a5a02ac50b09ce143c1d08a7f00021a8459a8a0902661a2c35286970d3612641b483dd16ba0fe42718615056208dc2f5842907fa1a72029c5f11466173411c843c80a31a945978240809f122c353404d965e00d201bc03704ee1b3a025c4f70d39004e009804988a61154022c6a30cbe097401ec0010d15006e000801b00ba2bc417a401b8026006c211845511ce0bec17a806300c2041200dcba505ae00c4009845314da01744df8455143203ec2018069007a006c004800d02ca2e8402280ad0cd200941488116808b01142808384808b29b40308b7d07062e7c07e403d807a2e9416b8a6d01f6018c03089da807b115447385ef164a0bd2009c01315a200f417d82f500ba0184059403d8026137c009803d09ae29844fe403d808a2c7401e801309ae0cec530842903820a4446a89b90212012461880ac809303e43fe8628808b004c2158a6109ad00f64c58a9113f9005e0ad801380620ccc01c8403133e2714536801306b6203441d836f1522244c098803d07e60ec400b403f94461362009c039133e27141998a6d08062034309835f06de2a44040801302ae2fcc1e1809301320a540748b9a8027000401c899f0666100c4e28a6d101a0dbc548803d06be021c040861300222d840188a0d0a020c24009850f070e0ed401f4013952228340228387076a1ff43d880130c410116548836f07860034085403f90621ec43fe861c807b13cc45c809f17e500e65728b37055900c62db8bb306761492010c00105e5006e02984da802f0004280401387ba1892008c05b1335003e0c58c0911b1002e338867b02fe19d2002c3b3040e00e2001c3b300d900060028001001e000c071800b0022004c0108419000a003c03480030002004c0cd85ef029a006c496801703820adc46a810b049a015c355401780361fac00b827517fe0c4a010c8fd0d49006647e847b002d004e20a835b002e088c02240118006002c1b08000801723f40018001001e006c5e38419009a038c002800f0a0611840058005000600041dc8345115a122c44880b71389002e1c0800e800b000c00080050016089c585835b002d) (ReplayFast.packedGroup 5 0x4e22984d914ee302428584e70852014c3d8865e8023002c32f400d88060584009801117c6058415e803111a200344ea828b15222e9a008c16108060044009c23f0859004600384a115fa2f8c1cc801302c20d440088a3904520b245d082e9179200fa008c31100222d4c0ec400f84ee1a92005c0030002002c0c7803f050600f412d8629004605cc00f8041005e003c27d89ab051600e4012801d0102009c01d81e1048e2ac4573401f8046063c22f801e8017007c01e825b0c52008c0c7845f008206ec34e800b091e18242e283748017008c00f803d04b618a4017818f08be010434e82b1028200b434f800b0d4900b646584cf0685007e0c78001188600f412d862900460974351818f02e6204c08382290086007c00e803301ee05f401684470d3900b63fa881d02322132011c03d04b618a401e802308a6011a011c02f031e00b40208a7f004501161878af30389008e229850b09d2139c55d84290046239c0b8893f058e03d41e682e7166e2502020c3b5006500be0178033005900be022802f00810116016804108a6000a020c18f008a014435183b714fe0bac0c780010082062c550818915460a4c18f808c808b00043458045008f09743514045831e0edc53f804505d60106023819f03260104435404790fa06a40d981af10b21e940e08870808b142c2738001154210aa020c1a510fa070406e4039979200e2009c4a1002500fe5278044805b0004351825d0d15006600c8628804f020403e8a390059006601e825f0d46000c00c8af709f61a9401f83dd007a034412f86a300060064013869f162618642de84e48033006432f403f8032197c01e825f0d46034402f8459000500e625388d88067143c00184590cbe143c0018453005f110406b869c805b23c4149402b88861a82014c419017a2f1c159402788b2010200cc0010615005e22a89ea802700fc4e2400b888e2a942e484008013279c03440078012005c003800b002600641e6401b92c21834217400795a2001a00cc36f05410026005801300d2006c22a88e7000e00640cd850300120fd41f981e107a225cc1de813701d5001e0098009000e2b941fa401b800e002c009801b085213b400483cd00720fd200dc01300d2109421380190016232415089fd02aa0f3a00cc00b0026002400383f5069a275c59b80ec8017002c003869e8017002c009801908aa110400d80091261006e49684830002052a00cc00b002f114c351401588ca29dc02a400b809e004c00d83b305420054004800b085610a401188c9058e210c07c88e7044e1fac01983968017006c1d9801300162eec2038015000e05c41138019051d)) (q (ReplayFast.packedGroup 3 0x8640bd89190391003e0008a770d160da41168876801b00143528001088200ac53b89ed0d16124c0078518801300041f28032800f00040208018800b004402680008007000400380028003004c34e80050d46000c000800b001a197c5fb868b0d4a1a7c2498036800b0024002401380421a8a004c0010012012400140098d46000c004868b03aa100c215816d13da03bc00b4009880613d40048169009210a45e082b1008a1a52006c013001a00d2009c3c9020600a4496400d801a000a003c011044e114c00384df002627e400a808101ce006c5c2850b01ee13a427580bb042a0a4a00ac01308a62c840e8801503a5) (q (ReplayFast.packedGroup 1 0x4352800702661a5c001869d07fa123c005865f1632182c2e585e10c2a16940048695001a107423b81690562003c22c86a109320f14263843d0682) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19359 : (runProg 6 (evenMask 217) (s19359,get4 s19359 0) p19359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h36 h43 h46 h64 h94 h96 h100 h107 h111 h115
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u3 := (R (R (R (R Z4265 u26 26) u36 36) u90 90) u100 100)
  have u67 := (R (R (R (R Z4266 u26 26) u36 36) u90 90) u100 100)
  have u5 := (R (R (R (R Z4267 u26 26) u36 36) u90 90) u100 100)
  have u69 := (R (R (R (R Z4268 u26 26) u36 36) u90 90) u100 100)
  have u14 := (R (R (R (R (R Z4940 u26 26) u36 36) u78 78) u90 90) u100 100)
  have u22 := (R (R (R (R (R Z5196 u26 26) u36 36) u86 86) u90 90) u100 100)
  have u29 := (R (R (R (R (R Z5328 u26 26) u36 36) u90 90) u93 93) u100 100)
  have u51 := (R (R (R (R (R Z5358 u26 26) u36 36) u90 90) u100 100) u115 115)
  have u59 := (R u57 (R u51 (R u43 Z3032 43) 51) 57)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s19359 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7050 u111 111),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1149 7),(R u57 (R u51 Z2518 51) 57),Z3868⟩,⟨⟨(R u71 Z367 71),Z7717,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 Z1588 96),(R u62 Z2777 62),Z5145⟩,⟨(R Z598 u92 92),Z1925,(R (R Z3069 u107 107) u115 115),(R (R Z5681 u36 36) u100 100)⟩,⟨Z945,(R Z2162 u46 46),Z3613,Z6734⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7127,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,Z2589,Z4761⟩,⟨(R u65 Z431 65),(R u65 Z1694 65),Z2853,(R (R (R (R Z5360 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u7 Z713 7),(R u7 Z1984 7),(R (R Z3259 u125 125) u128 128),(R (R Z5706 u36 36) u100 100)⟩,⟨Z980,Z2242,Z3710,Z6807⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z7300,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R Z1367 u59 59),Z2666,(R (R Z4845 u36 36) u100 100)⟩,⟨Z522,Z1757,Z2890,(R (R Z5394 u26 26) u90 90)⟩,⟨(R Z783 u32 32),Z2030,Z3390,Z5821⟩,⟨Z1008,(R Z2294 u100 100),Z3775,Z6886⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7518,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1414 28),(R (R Z2717 u100 100) u115 115),(R (R Z5077 u26 26) u90 90)⟩,⟨(R u28 Z562 28),(R Z1894 u5 5),(R u57 Z2945 57),(R (R Z5450 u36 36) u100 100)⟩,⟨(R u65 Z851 65),(R Z2079 u100 100),Z3531,Z5869⟩,⟨(R u22 Z1077 22),Z2425,Z3827,Z6919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7061,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1165 71),(R u121 Z2550 121),Z3876⟩,⟨⟨Z386,(R Z7791 u111 111),Z386,Z386⟩,(R Z1605 u93 93),(R u62 Z2786 62),Z5187⟩,⟨Z638,Z1937,(R (R Z3118 u122 122) u128 128),(R (R Z5686 u36 36) u100 100)⟩,⟨(R (R Z967 u67 67) u115 115),(R (R Z2183 u110 110) u122 122),Z3661,Z6760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7164 u111 111),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1228 96),(R (R Z2607 u118 118) u122 122),(R (R (R (R Z4787 u26 26) u36 36) u90 90) u100 100)⟩,⟨Z470,(R u65 Z1701 65),Z2860,(R (R Z5367 u26 26) u90 90)⟩,⟨(R u7 Z720 7),(R u7 Z1992 7),Z3322,Z5739⟩,⟨(R u28 Z985 28),(R u43 Z2248 43),Z3722,Z6818⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),(R Z7392 u111 111),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,Z1384,(R u51 Z2671 51),Z4853⟩,⟨(R (R Z541 u67 67) u107 107),(R Z1761 u100 100),(R Z2902 u64 64),(R (R Z5405 u26 26) u90 90)⟩,⟨(R u96 Z801 96),(R Z2053 u36 36),Z3428,Z5840⟩,⟨(R Z1017 u92 92),(R (R Z2318 u46 46) u61 61),Z3784,Z6890⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7561 u111 111),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u29 Z1459 29),Z2738,(R (R Z5086 u26 26) u90 90)⟩,⟨Z573,Z1900,(R u121 Z2956 121),(R (R Z5655 u36 36) u100 100)⟩,⟨Z864,(R u57 (R u43 Z2086 43) 57),Z3551,Z6029⟩,⟨(R u22 Z1088 22),Z2472,Z3833,Z6932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7074,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1172 71),Z2561,Z3880⟩,⟨(R u65 Z415 65),(R u96 (R u94 Z1646 94) 96),(R u62 (R u22 Z2792 22) 62),(R (R Z5324 u26 26) u90 90)⟩,⟨(R (R Z651 u69 69) u93 93),Z1951,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z5694 u36 36) u100 100)⟩,⟨Z971,(R (R Z2188 u110 110) u122 122),Z3675,Z6789⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z7224 u111 111),(R Z162 u3 3),(R Z162 u3 3)⟩,(R u121 Z1277 121),(R u51 Z2616 51),(R (R Z4793 u26 26) u90 90)⟩,⟨(R (R Z489 u78 78) u90 90),Z1712,(R Z2873 u115 115),(R (R Z5375 u26 26) u90 90)⟩,⟨(R u71 Z733 71),(R u7 Z1997 7),Z3353,Z5761⟩,⟨Z989,Z2280,Z3738,Z6837⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R Z7458 u111 111),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R Z1388 u92 92),(R Z2692 u36 36),Z4877⟩,⟨Z546,(R (R (R Z1813 u67 67) u100 100) u107 107),Z2911,(R (R Z5414 u26 26) u90 90)⟩,⟨(R Z806 u78 78),Z2059,Z3472,Z5849⟩,⟨(R Z1021 u92 92),(R (R (R Z2345 u110 110) u111 111) u125 125),Z3795,Z6895⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7585 u111 111),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),Z2757,(R (R Z5127 u36 36) u100 100)⟩,⟨Z581,Z1911,(R u121 Z2963 121),(R (R Z5661 u36 36) u100 100)⟩,⟨(R (R Z911 u86 86) u90 90),(R u121 Z2117 121),Z3585,Z6715⟩,⟨(R u7 Z1135 7),(R (R (R Z2501 u110 110) u111 111) u128 128),Z3840,Z6942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7083,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,Z2576,Z3885⟩,⟨(R u65 Z424 65),(R u1 Z1666 1),(R u51 Z2830 51),(R (R (R (R Z5355 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u14 Z663 14),(R (R Z1975 u110 110) u118 118),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z5702 u36 36) u100 100)⟩,⟨Z976,(R u43 Z2200 43),Z3694,Z6795⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R Z7291 u111 111),(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,(R u28 Z1346 28),(R u51 Z2629 51),(R (R Z4838 u36 36) u100 100)⟩,⟨Z493,Z1744,Z2878,(R (R Z5380 u26 26) u90 90)⟩,⟨(R u71 Z745 71),(R u71 Z2016 71),Z3382,Z5785⟩,⟨Z1000,(R (R Z2289 u100 100) u107 107),Z3758,(R Z6881 u111 111)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7498 u111 111),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1392 u92 92),Z2710,Z4899⟩,⟨(R u28 Z554 28),(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R Z2926 u118 118) u128 128),(R (R Z5444 u36 36) u100 100)⟩,⟨(R u65 Z843 65),Z2072,Z3501,Z5858⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z2404,Z3806,Z6899⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7627 u111 111),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1578 u32 32),(R (R Z2767 u118 118) u125 125),(R (R Z5132 u36 36) u100 100)⟩,⟨(R Z593 u92 92),(R Z1921 u69 69),(R u62 (R u57 Z2971 57) 62),(R (R Z5668 u36 36) u100 100)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z2131 u107 107),Z3594,Z6720⟩,⟨(R u7 Z1143 7),(R (R Z2506 u110 110) u128 128),Z3860,(R Z7028 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7054,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1158 71),(R u121 Z2538 121),Z3873⟩,⟨⟨(R u71 Z368 71),(R Z7727 u111 111),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1589 96),(R u62 Z2780 62),Z5146⟩,⟨Z599,Z1927,Z3071,(R (R Z5683 u36 36) u100 100)⟩,⟨Z948,Z2164,Z3620,Z6737⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7146,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1217 96),Z2590,Z4762⟩,⟨Z436,(R u65 Z1695 65),Z2854,(R (R (R (R Z5361 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u7 Z714 7),(R u7 Z1986 7),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z5707 u36 36) u100 100)⟩,⟨(R u28 Z981 28),(R u43 Z2243 43),Z3712,Z6814⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z7303,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z1378,(R u51 Z2667 51),(R (R Z4846 u36 36) u100 100)⟩,⟨Z525,Z1758,Z2897,(R (R Z5396 u26 26) u90 90)⟩,⟨(R u96 Z790 96),Z2038,Z3422,Z5834⟩,⟨Z1009,Z2295,Z3778,Z6887⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7519 u111 111),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R u28 (R Z1416 u26 26) 28) u32 32),Z2719,(R (R Z5078 u26 26) u90 90)⟩,⟨(R u28 Z563 28),(R Z1895 u5 5),(R u57 Z2947 57),(R (R Z5452 u36 36) u100 100)⟩,⟨(R u65 Z853 65),(R Z2081 u100 100),Z3545,Z5870⟩,⟨(R u22 Z1079 22),Z2454,Z3828,Z6924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7064,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1167 71),(R u121 Z2551 121),Z3877⟩,⟨⟨Z387,(R Z7827 u111 111),Z387,Z387⟩,(R u96 (R u94 Z1634 94) 96),(R u62 (R u22 Z2787 22) 62),(R (R (R (R Z5315 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R Z1945 u46 46),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z5687 u36 36) u100 100)⟩,⟨(R (R Z968 u67 67) u115 115),(R (R Z2185 u110 110) u122 122),Z3663,(R Z6761 u111 111)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7198,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1231 u86 86),(R (R Z2608 u118 118) u122 122),(R (R Z4788 u26 26) u90 90)⟩,⟨Z481,(R u65 Z1703 65),Z2865,(R (R Z5369 u26 26) u90 90)⟩,⟨(R u7 Z722 7),(R u7 Z1993 7),Z3326,Z5740⟩,⟨Z986,(R u43 Z2249 43),Z3733,(R Z6826 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R Z7396 u111 111),(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,Z1385,(R u51 Z2673 51),Z4865⟩,⟨(R (R Z543 u67 67) u107 107),(R Z1762 u100 100),(R Z2903 u64 64),(R (R Z5406 u26 26) u90 90)⟩,⟨Z802,Z2054,Z3458,Z5842⟩,⟨(R Z1018 u92 92),(R (R Z2320 u46 46) u61 61),Z3786,Z6892⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7564 u111 111),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u29 Z1461 29),(R Z2740 u61 61),(R (R Z5087 u26 26) u90 90)⟩,⟨Z576,Z1902,(R u121 Z2957 121),(R (R Z5656 u36 36) u100 100)⟩,⟨(R u22 Z877 22),(R u57 Z2089 57),Z3572,Z6357⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R Z2475 u46 46) u64 64),Z3835,Z6933⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7075,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u71 Z1174 71),Z2563,Z3881⟩,⟨(R u65 Z418 65),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2825,(R (R Z5325 u26 26) u90 90)⟩,⟨(R u14 Z653 14),(R (R Z1971 u110 110) u118 118),Z3211,(R (R Z5695 u36 36) u100 100)⟩,⟨(R u28 Z972 28),(R u43 Z2194 43),Z3689,(R Z6790 u111 111)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z7247,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R (R Z1282 u90 90) u93 93),(R u51 Z2619 51),(R (R Z4796 u26 26) u90 90)⟩,⟨(R Z490 u90 90),Z1729,(R Z2874 u115 115),(R (R Z5376 u26 26) u90 90)⟩,⟨(R u71 Z736 71),(R u71 Z2007 71),Z3355,Z5771⟩,⟨(R u28 Z990 28),Z2281,Z3739,(R Z6853 u111 111)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z7480 u111 111),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1389 u92 92),Z2703,Z4882⟩,⟨(R u28 Z549 28),(R (R (R Z1814 u67 67) u100 100) u115 115),Z2914,(R (R Z5415 u26 26) u90 90)⟩,⟨(R u1 Z814 1),Z2064,Z3473,Z5851⟩,⟨(R Z1022 u92 92),(R (R Z2346 u110 110) u125 125),Z3801,Z6896⟩⟩,⟨⟨⟨(R u7 Z344 7),Z7586,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),Z2758,(R (R Z5128 u36 36) u100 100)⟩,⟨Z583,Z1914,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5664 u36 36) u100 100)⟩,⟨(R (R Z912 u86 86) u90 90),(R u121 Z2119 121),Z3589,Z6716⟩,⟨(R u7 Z1137 7),(R (R (R Z2503 u110 110) u111 111) u128 128),Z3854,Z6951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z7084,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u22 Z1195 22),Z2581,(R (R Z4752 u26 26) u90 90)⟩,⟨(R u65 Z427 65),(R u1 Z1672 1),Z2833,(R (R (R (R Z5356 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R (R Z1976 u110 110) u118 118),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z5703 u36 36) u100 100)⟩,⟨Z977,(R u43 Z2207 43),Z3696,Z6802⟩⟩,⟨⟨⟨Z178,Z7293,Z178,Z178⟩,(R u28 Z1347 28),(R u51 Z2632 51),(R (R Z4839 u36 36) u100 100)⟩,⟨(R u43 Z500 43),Z1746,Z2884,(R (R Z5381 u26 26) u90 90)⟩,⟨(R u71 Z748 71),(R u71 Z2019 71),Z3385,Z5787⟩,⟨Z1002,(R (R Z2290 u100 100) u107 107),Z3760,(R Z6882 u111 111)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7499,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u28 Z1402 28),(R (R Z2713 u100 100) u115 115),Z4903⟩,⟨(R u28 Z556 28),Z1871,(R Z2927 u118 118),(R (R Z5446 u36 36) u100 100)⟩,⟨(R u65 Z845 65),Z2076,Z3503,Z5860⟩,⟨(R (R Z1072 u69 69) u86 86),Z2405,Z3823,Z6900⟩⟩,⟨⟨⟨(R u71 Z364 71),Z7629,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1584 96),(R (R Z2769 u118 118) u125 125),(R (R Z5134 u36 36) u100 100)⟩,⟨(R Z595 u92 92),(R Z1922 u69 69),(R u121 Z3045 121),(R (R Z5669 u36 36) u100 100)⟩,⟨Z917,Z2136,Z3606,Z6731⟩,⟨(R u7 Z1145 7),Z2507,Z3861,(R Z7031 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7055,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1161 71),(R u121 Z2541 121),Z3874⟩,⟨⟨(R u71 Z369 71),(R Z7730 u111 111),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1597,(R u62 (R u22 Z2781 22) 62),Z5149⟩,⟨(R u29 (R u14 Z609 14) 29),Z1928,(R u28 Z3091 28),(R (R Z5684 u36 36) u100 100)⟩,⟨(R Z964 u67 67),Z2171,Z3633,Z6744⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7147,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1225 96),Z2596,Z4767⟩,⟨Z440,(R u65 Z1698 65),Z2855,(R (R (R (R Z5362 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u7 Z716 7),(R u7 Z1987 7),(R (R (R Z3261 u111 111) u125 125) u128 128),Z5714⟩,⟨Z982,(R u43 Z2245 43),Z3713,(R Z6815 u111 111)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z7304 u111 111),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z1379,(R u51 Z2668 51),(R (R Z4847 u36 36) u100 100)⟩,⟨Z531,(R Z1759 u100 100),(R Z2899 u64 64),(R (R Z5402 u26 26) u90 90)⟩,⟨Z791,Z2044,Z3425,Z5836⟩,⟨Z1012,Z2310,Z3780,Z6888⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z7520,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R u28 Z1419 28) u32 32),Z2729,(R (R Z5082 u26 26) u90 90)⟩,⟨(R u28 Z565 28),(R Z1897 u5 5),(R (R (R u57 Z2948 57) u59 59) u61 61),Z5461⟩,⟨(R u65 Z854 65),(R Z2082 u100 100),Z3547,Z5871⟩,⟨(R u22 Z1080 22),Z2459,Z3829,Z6925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7068,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1169 71),(R Z2556 u115 115),Z3878⟩,⟨⟨(R u1 Z389 1),(R Z7849 u111 111),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 (R u94 Z1635 94) 96),(R u62 Z2789 62),(R (R Z5316 u26 26) u90 90)⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R Z1948 u46 46),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5691 u36 36) u100 100)⟩,⟨(R (R Z969 u67 67) u115 115),(R Z2186 u122 122),Z3665,Z6764⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7199 u111 111),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 (R u29 Z1248 29) 57),(R (R Z2611 u118 118) u122 122),(R (R Z4789 u26 26) u90 90)⟩,⟨(R (R Z487 u78 78) u90 90),(R u65 Z1704 65),Z2866,(R (R Z5370 u26 26) u90 90)⟩,⟨(R u7 Z723 7),(R u7 Z1995 7),Z3335,Z5741⟩,⟨(R u28 Z987 28),(R u43 Z2252 43),Z3735,Z6835⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z7421,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1386,(R u51 Z2675 51),Z4867⟩,⟨(R (R Z544 u67 67) u107 107),(R Z1764 u100 100),(R Z2904 u64 64),(R (R Z5407 u26 26) u90 90)⟩,⟨(R u96 Z803 96),(R Z2055 u36 36),Z3469,Z5847⟩,⟨Z1019,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3787,Z6893⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z7565 u111 111),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u29 Z1464 29),(R Z2741 u61 61),(R (R Z5090 u36 36) u100 100)⟩,⟨Z577,Z1903,(R u121 Z2961 121),(R (R Z5657 u36 36) u100 100)⟩,⟨Z894,(R u57 (R u43 Z2095 43) 57),Z3581,(R Z6705 u111 111)⟩,⟨Z1129,(R (R Z2477 u46 46) u64 64),Z3837,Z6938⟩⟩⟩,⟨⟨⟨⟨Z35,Z7078,Z35,Z35⟩,(R u71 Z1175 71),Z2566,Z3882⟩,⟨(R u65 Z421 65),Z1659,(R u51 Z2826 51),(R (R (R (R Z5352 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u14 Z654 14),(R Z1973 u118 118),Z3231,(R (R Z5696 u36 36) u100 100)⟩,⟨Z973,(R u43 Z2196 43),Z3690,Z6793⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z7261,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z1341,(R u51 Z2620 51),(R (R Z4797 u26 26) u90 90)⟩,⟨(R (R Z491 u78 78) u90 90),(R Z1735 u36 36),(R Z2876 u115 115),(R (R Z5378 u26 26) u90 90)⟩,⟨(R u71 Z739 71),(R u71 Z2010 71),Z3357,Z5773⟩,⟨Z997,Z2284,Z3754,(R Z6875 u111 111)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z7490,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1390 u92 92),Z2705,Z4888⟩,⟨Z551,(R (R (R (R Z1815 u67 67) u100 100) u107 107) u115 115),Z2923,(R (R Z5417 u26 26) u90 90)⟩,⟨(R u1 Z823 1),Z2070,Z3498,Z5852⟩,⟨Z1023,(R (R Z2347 u111 111) u125 125),Z3803,Z6897⟩⟩,⟨⟨⟨(R u71 Z361 71),Z7601,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1553,Z2761,(R (R Z5130 u36 36) u100 100)⟩,⟨Z587,(R Z1919 u69 69),(R u62 (R u57 Z2966 57) 62),(R (R Z5665 u36 36) u100 100)⟩,⟨(R Z913 u86 86),(R u121 Z2126 121),Z3591,Z6717⟩,⟨(R u7 Z1139 7),(R (R (R Z2504 u110 110) u111 111) u128 128),Z3858,Z6969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7105,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1207 u32 32),Z2582,Z4753⟩,⟨(R u65 Z428 65),(R u65 Z1689 65),(R u51 Z2836 51),(R (R (R (R Z5357 u26 26) u36 36) u90 90) u100 100)⟩,⟨Z705,Z1977,Z3255,(R (R Z5704 u36 36) u100 100)⟩,⟨(R u28 Z978 28),(R (R u43 Z2212 43) u59 59),Z3707,(R Z6803 u111 111)⟩⟩,⟨⟨⟨Z184,Z7294,Z184,Z184⟩,(R u28 Z1349 28),(R (R u51 Z2635 51) u59 59),(R (R Z4842 u36 36) u100 100)⟩,⟨(R u43 Z503 43),Z1755,Z2885,(R (R Z5390 u26 26) u90 90)⟩,⟨Z758,(R u71 Z2022 71),Z3386,Z5817⟩,⟨Z1003,(R (R Z2292 u100 100) u107 107),Z3762,Z6884⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7504,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 Z1403 28),(R (R Z2715 u100 100) u115 115),(R (R Z5073 u26 26) u90 90)⟩,⟨(R u28 Z558 28),Z1879,(R (R Z2928 u118 118) u128 128),(R (R Z5447 u36 36) u100 100)⟩,⟨(R u65 Z847 65),(R Z2077 u100 100),Z3505,Z5861⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R u43 Z2407 43),Z3825,Z6915⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z7630 u111 111),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 Z1585 96),(R (R Z2770 u118 118) u125 125),(R (R Z5136 u36 36) u100 100)⟩,⟨(R Z596 u92 92),(R Z1923 u69 69),(R u121 Z3048 121),(R (R Z5670 u36 36) u100 100)⟩,⟨(R u51 Z926 51),(R Z2157 u46 46),Z3609,Z6732⟩,⟨(R u7 Z1146 7),(R u57 (R u51 Z2509 51) 57),Z3862,Z7038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7060,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1163 71),(R u121 Z2542 121),Z3875⟩,⟨⟨(R u71 Z370 71),(R Z7731 u111 111),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1598,(R u62 Z2783 62),Z5156⟩,⟨(R u29 Z615 29),Z1931,(R (R Z3092 u59 59) u64 64),(R (R Z5685 u36 36) u100 100)⟩,⟨(R (R Z966 u67 67) u115 115),Z2177,Z3635,Z6749⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7158,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1226 96),Z2602,(R (R Z4784 u26 26) u90 90)⟩,⟨(R u14 Z453 14),(R u65 Z1700 65),Z2859,(R (R Z5363 u26 26) u90 90)⟩,⟨(R u7 Z719 7),(R u7 Z1990 7),Z3318,Z5716⟩,⟨(R u28 Z984 28),(R u43 Z2246 43),Z3716,Z6816⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z7389 u111 111),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,Z1381,(R u51 Z2670 51),(R (R Z4848 u36 36) u100 100)⟩,⟨(R Z540 u67 67),(R Z1760 u100 100),(R Z2900 u64 64),(R (R Z5404 u26 26) u90 90)⟩,⟨(R u96 Z794 96),(R Z2052 u36 36),Z3427,Z5837⟩,⟨Z1015,(R (R Z2316 u46 46) u61 61),Z3782,Z6889⟩⟩,⟨⟨⟨Z334,(R Z7558 u111 111),Z334,Z334⟩,(R (R u28 (R Z1420 u26 26) 28) u32 32),Z2735,(R (R Z5085 u26 26) u90 90)⟩,⟨(R u28 Z566 28),Z1899,(R u121 Z2955 121),(R (R Z5653 u36 36) u100 100)⟩,⟨(R u65 Z856 65),Z2083,Z3550,Z5872⟩,⟨(R u22 Z1082 22),Z2463,Z3830,Z6928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7069,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1171 71),Z2560,Z3879⟩,⟨(R u1 Z398 1),(R u96 Z1640 96),(R u62 (R u22 Z2790 22) 62),(R (R Z5321 u26 26) u90 90)⟩,⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R Z1950 u46 46),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z5692 u36 36) u100 100)⟩,⟨Z970,(R (R Z2187 u110 110) u122 122),Z3670,(R Z6776 u111 111)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7223,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1276 121),(R (R Z2612 u118 118) u122 122),(R (R Z4791 u26 26) u90 90)⟩,⟨(R Z488 u78 78),Z1706,(R Z2872 u115 115),(R (R Z5374 u26 26) u90 90)⟩,⟨(R u7 Z725 7),(R u7 Z1996 7),Z3351,Z5747⟩,⟨(R u28 Z988 28),Z2258,Z3737,(R Z6836 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),(R Z7431 u111 111),(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,Z1387,Z2677,Z4876⟩,⟨(R (R Z545 u67 67) u107 107),Z1765,Z2910,(R (R Z5412 u26 26) u90 90)⟩,⟨(R u96 Z804 96),Z2058,Z3471,Z5848⟩,⟨(R Z1020 u92 92),(R (R (R Z2344 u110 110) u111 111) u125 125),Z3789,Z6894⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7584,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z2744 u61 61),Z5100⟩,⟨Z579,Z1905,(R u121 Z2962 121),(R (R Z5660 u36 36) u100 100)⟩,⟨Z906,(R u121 Z2115 121),Z3583,Z6713⟩,⟨(R u7 Z1132 7),Z2498,Z3839,Z6939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7079 u111 111),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1177,Z2572,Z3884⟩,⟨(R u65 Z422 65),(R u1 Z1663 1),Z2827,(R (R (R (R Z5353 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u14 Z657 14),(R (R Z1974 u110 110) u118 118),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z5697 u36 36) u100 100)⟩,⟨(R u28 Z975 28),(R u43 Z2198 43),Z3691,Z6794⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),(R Z7262 u111 111),(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,(R u28 Z1344 28),(R u51 Z2623 51),(R (R Z4798 u26 26) u90 90)⟩,⟨(R (R Z492 u78 78) u90 90),Z1743,(R Z2877 u115 115),(R (R Z5379 u26 26) u90 90)⟩,⟨(R u71 Z742 71),(R u71 Z2013 71),Z3359,Z5783⟩,⟨Z999,Z2287,Z3756,(R Z6878 u111 111)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7497,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1391 u92 92),Z2707,Z4891⟩,⟨(R u28 Z552 28),(R (R (R (R Z1816 u67 67) u100 100) u107 107) u115 115),(R (R Z2925 u118 118) u128 128),(R (R Z5443 u36 36) u100 100)⟩,⟨(R u65 Z840 65),Z2071,Z3500,Z5857⟩,⟨(R u29 (R u22 Z1032 22) 29),(R u43 Z2402 43),Z3805,(R Z6898 u111 111)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7602 u111 111),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u29 Z1566 29),(R (R Z2766 u118 118) u125 125),(R (R Z5131 u36 36) u100 100)⟩,⟨Z590,(R Z1920 u69 69),(R u62 (R u57 Z2970 57) 62),(R (R Z5666 u36 36) u100 100)⟩,⟨(R (R Z915 u86 86) u90 90),(R u121 Z2128 121),Z3593,Z6719⟩,⟨(R u7 Z1141 7),(R (R Z2505 u111 111) u128 128),Z3859,Z7012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7107,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1213 96),Z2586,(R (R Z4756 u36 36) u100 100)⟩,⟨(R u65 Z430 65),(R u65 Z1692 65),Z2849,(R (R (R (R Z5359 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u7 Z710 7),(R u7 Z1981 7),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z5705 u36 36) u100 100)⟩,⟨(R u28 Z979 28),(R (R u43 Z2213 43) u59 59),Z3708,Z6804⟩⟩,⟨⟨⟨(R Z188 u67 67),Z7299,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1358,(R (R u51 Z2638 51) u59 59),(R (R Z4843 u36 36) u100 100)⟩,⟨(R Z514 u3 3),Z1756,Z2888,(R (R Z5393 u26 26) u90 90)⟩,⟨(R u14 Z771 14),(R Z2024 u111 111),Z3388,Z5820⟩,⟨Z1006,(R (R Z2293 u100 100) u107 107),Z3763,Z6885⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7514,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u28 Z1404 28),(R (R Z2716 u100 100) u115 115),(R (R (R (R Z5076 u26 26) u36 36) u90 90) u100 100)⟩,⟨(R u28 Z560 28),(R Z1893 u5 5),(R (R Z2930 u118 118) u128 128),(R (R Z5448 u36 36) u100 100)⟩,⟨(R u65 Z849 65),(R Z2078 u100 100),Z3506,Z5862⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),(R u43 Z2413 43),Z3826,Z6918⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z7682 u111 111),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1586 96),(R u62 Z2774 62),(R (R Z5137 u36 36) u100 100)⟩,⟨(R Z597 u92 92),Z1924,(R u121 Z3057 121),(R (R Z5680 u36 36) u100 100)⟩,⟨(R Z938 u3 3),(R Z2159 u46 46),Z3611,Z6733⟩,⟨(R u7 Z1148 7),(R u57 Z2512 57),Z3866,Z7049⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19359 ok19359)
