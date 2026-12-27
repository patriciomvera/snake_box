import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s36472 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 7010591501604692099110) (lf 90117)) (node (lf 1026919682161262724) (lf 102266661453876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 869299194036617376) (lf 8265042159511796252716) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181475939) (lf 6789194529629104635916) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552868493) (lf 3482023) (lf 909828284765225016) (lf 112711552868493)) (node (lf 3154468903) (lf 13691125836) (lf 3154468903) (lf 3154468903)) (node (lf 118761216090308) (lf 8265060179407863906358) (lf 118761216090308) (lf 118761216090308)) (node (lf 62129856929895) (lf 6789149498030877360148) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1220629) (lf 1138800) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 9150395794262824747036) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 1053947873438023744) (lf 123709085556881) (lf 123709085556881)) (node (lf 8120901689) (lf 792716004097916950) (lf 8120901689) (lf 8120901689))) (node (node (lf 4228128799) (lf 123154631360608) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 963875879145439272) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882121) (lf 1026943867859796064) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375389) (lf 7969786161343779700768) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3211601) (lf 936839987327451174) (lf 1204359)) (node (lf 1035923583015338118) (lf 109963377180726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734412161093) (lf 9371954890327439704108) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 972854491634925580) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187979) (lf 9060024331) (lf 7969903271426765963326) (lf 1187979)) (node (lf 1450033) (lf 14362214486) (lf 1450033) (lf 1450033)) (node (lf 8634058124478159274122) (lf 9150449853951027707962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485263) (lf 792714904586289172) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1252047977422446610) (lf 100064618266664) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 105015777091735) (lf 8265060165114212745244) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698586323) (lf 1008916275210747976) (lf 14698586323) (lf 14698586323)) (node (lf 1040481) (lf 7969930271034297679894) (lf 1040481) (lf 1040481))) (node (node (lf 53328528777233) (lf 102265050841116) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356244535) (lf 954875276826345512) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622493385) (lf 5682263784414951669772) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260711) (lf 6789149506826970382372) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 8781587021274110623786) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 125356808634426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125907840311429) (lf 864790092018352180) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 6272586620770541846548) (lf 16040911015) (lf 16040911015))) (node (node (lf 139277) (lf 12214255627) (lf 139277) (lf 139277)) (node (lf 97318457409680) (lf 136354743648356) (lf 97318457409680) (lf 97318457409680)) (node (lf 114362968260748) (lf 1026922977138868282) (lf 114362968260748) (lf 114362968260748)) (node (lf 974931) (lf 936830091722801172) (lf 974931) (lf 974931))) (node (node (lf 85232590957989897410068490) (lf 1116991671687872523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 9371981903129110954012) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 1008918474234003532) (lf 119311307530437) (lf 119311307530437)) (node (lf 3547567) (lf 6272640667264605274138) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 12214255656) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691372719) (lf 1144039658134208552) (lf 106115691372719) (lf 106115691372719)) (node (lf 14698496154) (lf 5903633720499123699724) (lf 14698496154) (lf 14698496154)) (node (lf 3244337) (lf 7969786163542802956324) (lf 3244337) (lf 3244337)))) (node (node (node (lf 145140367032324) (lf 3359079) (lf 972874282441424944) (lf 145140367032324)) (node (lf 97318390292645) (lf 139650862661696) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736550504854511682) (lf 1026919678603984948) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61030076604459) (lf 720657308937617428) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 936845490254913676) (lf 14362001419) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550824083) (lf 1026906483658653724) (lf 12550824083) (lf 12550824083)) (node (lf 16040714443) (lf 8043735284817523802176) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 6789122477532624715798) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305635348) (lf 112159515082828) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136902151184565) (lf 819754091852234792) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232641372183) (lf 1117009263874408532) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 855768597904474138) (lf 3293455) (lf 3293455))) (node (node (lf 8338730055520019054755) (lf 100067101294636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9371806279240076607646) (lf 8264961094718503436332) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690018385) (lf 7010483400919983849484) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 972867685371658276) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3424585) (lf 7674674288259443916838) (lf 155659)) (node (lf 30239724216359) (lf 116560312827956) (lf 30239724216359) (lf 30239724216359)) (node (lf 5033746499) (lf 9150503889449974857772) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 7231952416195958210572) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7674755362948341383224) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 123159530176596) (lf 7449468967) (lf 7449468967)) (node (lf 99740291179273090748661770) (lf 963870383332311094) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856897103) (lf 7969741118750436147220) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10182981059645083369476) (lf 17046757502) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638441930791) (lf 9150422815860589019164) (lf 34638441930791) (lf 34638441930791)) (node (lf 941365585509941392) (lf 918844282663174216) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16711884985) (lf 7674674279463350894614) (lf 16711884985) (lf 16711884985))) (node (node (lf 6375596059) (lf 1117021358502264843) (lf 6375596059) (lf 6375596059)) (node (lf 1581243) (lf 105560632983592) (lf 1581243) (lf 1581243)) (node (lf 66526963769417) (lf 9371981940512506298464) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 855771894828744736) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3342673) (lf 936839988267057190) (lf 1335435)) (node (lf 26940786663461) (lf 119858981978166) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926090784102505085681668) (lf 1053936878321745964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 6051207677487115059220) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695889) (lf 10470088732) (lf 8781623061066245931070) (lf 1695889)) (node (lf 62126769446959) (lf 125358956118106) (lf 62126769446959) (lf 62126769446959)) (node (lf 42336231399437) (lf 8265042167208377647162) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983758) (lf 7453313349478921994260) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 118209782145171) (lf 117656804573224) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 9150539909450900865052) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134467) (lf 8634112164368642523208) (lf 14430134467) (lf 14430134467)) (node (lf 991297) (lf 6272613645666841002010) (lf 991297) (lf 991297))) (node (node (lf 87046201075363972919820304) (lf 116558702215196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823350956079) (lf 1026937269984591912) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008925627905638600) (lf 6272559594774731063308) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3522857) (lf 7969741127546529169444) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074117765) (lf 3211615) (lf 7453313364872084783152) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 139650460008506) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 8265042163909842763828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 7231817312605183361044) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 270353) (lf 12886007872) (lf 270353) (lf 270353)) (node (lf 1466419) (lf 139653412798566) (lf 1466419) (lf 1466419)) (node (lf 5436465227) (lf 7527172407557188288576) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 909808494898135060) (lf 679987) (lf 679987))) (node (node (lf 120409073901723) (lf 100064887177270) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558569) (lf 9372062967922403770396) (lf 35737953558569) (lf 35737953558569)) (node (lf 118761551708356) (lf 1144026463994773580) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260681) (lf 7969741122048971030554) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 13690830888) (lf 2886000675) (lf 2886000675)) (node (lf 140200686117023) (lf 139646433361960) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701915) (lf 6125012663782550487052) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 828752496087728164) (lf 3375413) (lf 3375413)))) (node (node (node (lf 221195) (lf 3359083) (lf 8781587024572645507120) (lf 221195)) (node (lf 95119232770189) (lf 119860189937736) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528773) (lf 9372062981116543303732) (lf 4899528773) (lf 4899528773)) (node (lf 1630363545428901930) (lf 6125057704176870785044) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812127763) (lf 14630871130) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 7379472334386467536924) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 8043744292016778559552) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 6272631657866327261206) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805813403) (lf 116555749425163) (lf 10805813403) (lf 10805813403)) (node (lf 136351858475188) (lf 98963563118632) (lf 136351858475188) (lf 136351858475188)) (node (lf 135254427492562) (lf 981902374027870294) (lf 135254427492562) (lf 135254427492562)) (node (lf 3227925) (lf 1071941381092065306) (lf 3227925) (lf 3227925))) (node (node (lf 55528357437477) (lf 112161729380396) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356162593) (lf 7084387488397454164012) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338081) (lf 7969714092754625363980) (lf 6510338081) (lf 6510338081)) (node (lf 3162431) (lf 936838888755429412) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 855775193363628070) (lf 548883)) (node (lf 10847144907794660253730) (lf 125356405981236) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14161584323) (lf 954857686519414828) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7969822179145682452492) (lf 15504007331) (lf 15504007331))) (node (node (lf 385041) (lf 3473785) (lf 8781623057767711047736) (lf 385041)) (node (lf 12819243183) (lf 14227996756) (lf 12819243183) (lf 12819243183)) (node (lf 129206375243971) (lf 1026920778115612726) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076833839) (lf 7453250299084138692628) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 810733704834072708) (lf 837755296490422283) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307581975) (lf 9150449837458353291292) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 963880278936961096) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 855766397270605846) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829787) (lf 136347495825419) (lf 10805829787) (lf 10805829787)) (node (lf 1581237) (lf 954873077803057192) (lf 1581237) (lf 1581237)) (node (lf 12691900407449987498056) (lf 1144037459111051360) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3277089) (lf 882793494203629600) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3473749) (lf 6789194546121779052586) (lf 1597603)) (node (lf 3825541159) (lf 12214730806) (lf 3825541159) (lf 3825541159)) (node (lf 125907840311491) (lf 8412535051706494795828) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 6789077440436839301140) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302663) (lf 327691) (lf 7969930296323065118788) (lf 1302663)) (node (lf 62126769446953) (lf 139652607492186) (lf 62126769446953) (lf 62126769446953)) (node (lf 1495237412451287052) (lf 900822187572265018) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144045712428351662) (lf 855765297758978068) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 963870385950048390) (lf 9329049640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 8412724189696705167388) (lf 135802505322663) (lf 135802505322663)) (node (lf 8043744303020015894674) (lf 1053952271484534856) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162371) (lf 720660607472500762) (lf 3162371) (lf 3162371))) (node (node (lf 106113677893777) (lf 125354795368476) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216705583) (lf 1008923970718318632) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117015867454554312) (lf 7231790286609372577804) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260715) (lf 765702101304426532) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3342687) (lf 855780690921766960) (lf 13221798021)) (node (lf 1417261) (lf 117660629778496) (lf 1417261) (lf 1417261)) (node (lf 47833655337027) (lf 9150503893848021368884) (lf 47833655337027) (lf 47833655337027)) (node (lf 16711983305) (lf 7969687075554907602964) (lf 16711983305) (lf 16711983305))) (node (node (lf 5436088337) (lf 13422362635) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 16643981424) (lf 12282405043) (lf 12282405043)) (node (lf 5302214727) (lf 8412616123096857378880) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 5903651740395191353366) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539944263818) (lf 1116994970222805003) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 66524816023605) (lf 900814488306286632) (lf 66524816023605) (lf 66524816023605)) (node (lf 118761551593620) (lf 9150593983432754987092) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195149) (lf 765696603746287642) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 15033172008) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866527) (lf 7084360466799689891884) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909938767) (lf 7231817308207136849932) (lf 52232909938767) (lf 52232909938767)) (node (lf 3506485) (lf 855774093852000292) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1269899) (lf 3539307) (lf 855785088968278072) (lf 1269899)) (node (lf 11879686285) (lf 128656283091016) (lf 11879686285) (lf 11879686285)) (node (lf 5436416069) (lf 7379562420672666271798) (lf 5436416069) (lf 5436416069)) (node (lf 131407411765419) (lf 7010501419716539875348) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 8633850931400998748188) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553901283135817486237712) (lf 981890279399964736) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 738672808569372694) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223348365) (lf 117656804786262) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576115755) (lf 100063074762792) (lf 34638576115755) (lf 34638576115755)) (node (lf 135254427492502) (lf 8634112172065223917654) (lf 135254427492502) (lf 135254427492502)) (node (lf 3227927) (lf 738678304516898848) (lf 3227927) (lf 3227927))) (node (node (lf 88255274378863047984037892) (lf 123156845821996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575585) (lf 7822284272944942678060) (lf 12953575585) (lf 12953575585)) (node (lf 123709622460577) (lf 7453223273088327909388) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 6494019617145101828134) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 7674728331454972461094) (lf 1138821)) (node (lf 127005338427555) (lf 136351522422836) (lf 127005338427555) (lf 127005338427555)) (node (lf 1017928978064244931) (lf 8412724198492798189612) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1876069) (lf 936825693676290060) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 3219847) (lf 8781532989073698357310) (lf 385055)) (node (lf 16040452267) (lf 123159664394326) (lf 16040452267) (lf 16040452267)) (node (lf 8043708269824413548682) (lf 7379562422871689527354) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110621361574202983892762670) (lf 792714902975676436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230220957683957892) (lf 1116978477548142603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091763) (lf 8265042150715703230492) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107619411) (lf 981894677446475848) (lf 6107619411) (lf 6107619411)) (node (lf 17114775742) (lf 882787996645490710) (lf 17114775742) (lf 17114775742))) (node (node (lf 12819095707) (lf 10469310492) (lf 12819095707) (lf 12819095707)) (node (lf 1482909) (lf 1053952271081603112) (lf 1482909) (lf 1482909)) (node (lf 136903762043093) (lf 1144040757645934694) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309861) (lf 7969930276531855818784) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3178841) (lf 828755794622611498) (lf 172037)) (node (lf 10920724719606218145828) (lf 109963645616186) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 112713432342661) (lf 837768494254080052) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012120989734) (lf 675621314274443284) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1695903) (lf 11543863340) (lf 1071971067906097222) (lf 1695903)) (node (lf 91882494649641645491159056) (lf 15033303136) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 112713566560397) (lf 954865383100809274) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 7674728321559367811092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738724379) (lf 1116987274916986924) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 1026906484464451612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531272257522515988) (lf 1144024264971518024) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3252619) (lf 6493992588950267789338) (lf 3252619) (lf 3252619))) (node (node (lf 864779649745649808) (lf 136349911810076) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 96114251527134608588390430) (lf 1053965465221333032) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1558295504352788506) (lf 7969660049559096819724) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 7010555471708161441828) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899282961) (lf 3424613) (lf 7674728336952530599984) (lf 4899282961)) (node (lf 26941055082509) (lf 126456722931776) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027664488512367419458) (lf 981883682330198068) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136354878750920) (lf 6272613642368306118676) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 14026940557) (lf 14228185172) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 810733698323644444) (lf 12550856883) (lf 12550856883)) (node (lf 7449731143) (lf 9150485886046581620800) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 6789095455934860443670) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888236565) (lf 109960223391816) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308769138242404392) (lf 1053936877918584872) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 48934106488855) (lf 8634112170965712289876) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 828746998529589274) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 917544) (lf 12013854883) (lf 12013854883)) (node (lf 9371810785588751548590) (lf 9371756731943835041836) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 105785658228184424664121374) (lf 6051252709085342334988) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522871) (lf 882795691616272420) (lf 3522871) (lf 3522871)))) (node (node (node (lf 42334217805837) (lf 3285391) (lf 7453367412465659838520) (lf 42334217805837)) (node (lf 3288719403) (lf 116561923440716) (lf 3288719403) (lf 3288719403)) (node (lf 119311039013061) (lf 8265042165009354391606) (lf 119311039013061) (lf 119311039013061)) (node (lf 130857655943338) (lf 7969732111551181389844) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161207443) (lf 15436177510) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 7084360458003596869660) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573325) (lf 1008911877164236864) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781975) (lf 7969741119849947774998) (lf 16577781975) (lf 16577781975))) (node (node (lf 720662262378037388) (lf 119856096477274) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1414162721943142426) (lf 102262098051112) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106603593) (lf 1008926170815397978) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 7969741125347505913888) (lf 3162395) (lf 3162395))) (node (node (lf 125906229436549) (lf 11543642156) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953526449) (lf 9150449846254446313516) (lf 12953526449) (lf 12953526449)) (node (lf 123709555343520) (lf 7969741114352389636108) (lf 123709555343520) (lf 123709555343520)) (node (lf 3342661) (lf 792724798580326438) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 7231952430489609371686) (lf 155653)) (node (lf 8412526040113556504708) (lf 105565196386356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 8486403088396713525292) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 792710504929165324) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552835717) (lf 3359091) (lf 936849882932101176) (lf 112711552835717)) (node (lf 4228243499) (lf 136353133035596) (lf 4228243499) (lf 4228243499)) (node (lf 1663051) (lf 918834387058524214) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 7010510426915794632724) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801187861) (lf 16644104312) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148056213) (lf 8264961085922410414108) (lf 12148056213) (lf 12148056213)) (node (lf 123709085524113) (lf 1116998268758130752) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264353848) (lf 8781442895090918227990) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 6375612447) (lf 125351842578443) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 981890277923356712) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 9371972933313251541088) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440925) (lf 7231952427191074488352) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3244369) (lf 972868784883286054) (lf 1335431)) (node (lf 1035927981061849222) (lf 112162400469046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55530505183301) (lf 8634103141776224976940) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848296484) (lf 8781623033578455236620) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1187975) (lf 100064618266635) (lf 7969930293024530235454) (lf 1187975)) (node (lf 26941189365801) (lf 136353804124246) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679437) (lf 7527172404258653405242) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 8781442893991406600212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1252047979033116695) (lf 100059182333963) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 101717107859607) (lf 8412634117704157593628) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916739) (lf 9150593976835685220424) (lf 14295916739) (lf 14295916739)) (node (lf 1040449) (lf 936831192174034966) (lf 1040449) (lf 1040449))) (node (node (lf 53330676293661) (lf 105563585773596) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356244511) (lf 1008918473160097832) (lf 35738356244511) (lf 35738356244511)) (node (lf 136904298930389) (lf 5903624713299868942348) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 7010510435711887654948) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 7010591507102250238000) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 126456320278586) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125908377182341) (lf 9150449850652492824628) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 6493947549655459119124) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214731789) (lf 12214951990) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 139653278580836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 112713499443340) (lf 9371972912422530613306) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 972858889278636052) (lf 974899) (lf 974899))) (node (node (lf 120407194837147) (lf 837769590141796363) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558581) (lf 1053928082228723740) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307530389) (lf 1026932872743518284) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 6789149501329412243482) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 12482723880) (lf 1335331) (lf 1335331)) (node (lf 106115691372703) (lf 126451354222632) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410617757850) (lf 6789077436038792790028) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260721) (lf 792723700679311396) (lf 3260721) (lf 3260721)))) (node (node (node (lf 145140367032336) (lf 3408231) (lf 96763332050992) (lf 145140367032336)) (node (lf 11879686315) (lf 112163608428616) (lf 11879686315) (lf 11879686315)) (node (lf 1646665) (lf 9371972909123995729972) (lf 1646665) (lf 1646665)) (node (lf 58830516477995) (lf 7674566191972782178324) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1204243) (lf 14362435670) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 1053928081825529884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 954868681635692608) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 7010483406417541988374) (lf 8121147447) (lf 8121147447))) (node (node (lf 1279038238836817932) (lf 1117004865827602443) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565532897460) (lf 864790088797028392) (lf 105565532897460) (lf 105565532897460)) (node (lf 103367511432038939215151174) (lf 1144030862041284692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 882790194058133530) (lf 3326223) (lf 3326223))) (node (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8412535047308448284716) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 7231844329804901122060) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 90166262284324) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286731) (lf 3457353) (lf 7969822193439333613606) (lf 286731)) (node (lf 56628540153895) (lf 117659824472116) (lf 56628540153895) (lf 56628540153895)) (node (lf 5570617411) (lf 7896161321232462676012) (lf 5570617411) (lf 5570617411)) (node (lf 15369789603) (lf 828739301948194828) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980976582794) (lf 3375481) (lf 7969930289725995352120) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (node (lf 99740291233317385788735498) (lf 981884781841825846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897071) (lf 747678908312502292) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182981059645553156100) (lf 17046683659) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 34638441930775) (lf 9371783744745506291740) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008921229322190992) (lf 8265096218100487585864) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136905708208312) (lf 7969822184643240591382) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 4228112407) (lf 1117021359777448042) (lf 4228112407) (lf 4228112407)) (node (lf 1532085) (lf 1116998268757737512) (lf 1532085) (lf 1532085)) (node (lf 12691792317210438565960) (lf 1053965465624068192) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178785) (lf 7969849211738563002400) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3375445) (lf 8781587019075087368230) (lf 1597579)) (node (lf 2751782949) (lf 123157516910646) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 1116987273641852972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 6124994653782087483412) (lf 15369543845) (lf 15369543845))) (node (node (lf 1302667) (lf 10469212171) (lf 936856480001867844) (lf 1302667)) (node (lf 35737416605737) (lf 126458467762266) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535388872717) (lf 8412616119798322495546) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 7674674278363839266836) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782210711) (lf 123154362794024) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 8634040082585348653084) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134419) (lf 1035937872975020104) (lf 14430134419) (lf 14430134419)) (node (lf 925793) (lf 6789122479731647971354) (lf 925793) (lf 925793))) (node (node (lf 10625756967207516225552) (lf 117658213859356) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 34638576148527) (lf 116555749425192) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117015867454570708) (lf 6493920523659648335884) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162411) (lf 747687704405524516) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3244383) (lf 7674674293757002055728) (lf 13221601413)) (node (lf 8633913991695816810634) (lf 109964048269376) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8412670170696942895236) (lf 900818889037381684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999717) (lf 693635711173345300) (lf 16711999717) (lf 16711999717))) (node (node (lf 401425) (lf 12885426187) (lf 401425) (lf 401425)) (node (lf 3691421747) (lf 15704391786) (lf 3691421747) (lf 3691421747)) (node (lf 5436465223) (lf 7822320312737077985344) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 7969930269934786052116) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120409073868947) (lf 900822189384204346) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023607) (lf 810742494416699432) (lf 66524816023607) (lf 66524816023607)) (node (lf 118761551708308) (lf 963886876006727764) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293449) (lf 747682206847385626) (lf 3293449) (lf 3293449))) (node (node (lf 3422871587) (lf 14227767336) (lf 3422871587) (lf 3422871587)) (node (lf 105015911309471) (lf 1144050653250650152) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701911) (lf 6272586616372495335436) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 7674674287159932289060) (lf 3391797) (lf 3391797)))) (node (node (node (lf 352267) (lf 3391851) (lf 972874282844225584) (lf 352267)) (node (lf 11611234445) (lf 123158724870216) (lf 11611234445) (lf 11611234445)) (node (lf 48933703852103) (lf 7379535399074901999670) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630361895557480490) (lf 6272631656766815633428) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3422740499) (lf 15033491552) (lf 3422740499) (lf 3422740499)) (node (lf 1387139475112869924) (lf 7822194192156302082076) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 62128917192781) (lf 8634040102376557953088) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114800375) (lf 6493992586751244533782) (lf 17114800375) (lf 17114800375))) (node (node (lf 86322065875085) (lf 116557561593940) (lf 86322065875085) (lf 86322065875085)) (node (lf 136352328261814) (lf 1144013269854748712) (lf 136352328261814) (lf 136352328261814)) (node (lf 118761685926038) (lf 9371927891819419615318) (lf 118761685926038) (lf 118761685926038)) (node (lf 3277077) (lf 8781587012478017601562) (lf 3277077) (lf 3277077))) (node (node (lf 55528894308389) (lf 116559775957036) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737953509409) (lf 7822257251347178405932) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332287299617) (lf 720652912501719052) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 972867685774458916) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3260747) (lf 7969849215037097885734) (lf 548899)) (node (lf 10847144912193109426215) (lf 126455917625396) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15235326147) (lf 9371900847131911159852) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 8781478918390379118604) (lf 15772442819) (lf 15772442819))) (node (node (lf 647185) (lf 3506553) (lf 882809985267433534) (lf 647185)) (node (lf 16040468655) (lf 136353669906516) (lf 16040468655) (lf 16040468655)) (node (lf 129207314784459) (lf 1035927977370370102) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438291535) (lf 7674611227969055965204) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954848892909928580) (lf 963856091493089308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65425170161703) (lf 9371810766343270563868) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839167571) (lf 9150548940839411433544) (lf 5839167571) (lf 5839167571)) (node (lf 140204310388927) (lf 7969849206241004863510) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805829783) (lf 139647037456496) (lf 10805829783) (lf 10805829783)) (node (lf 1581229) (lf 963880277192015912) (lf 1581229) (lf 1581229)) (node (lf 12691900407449987481672) (lf 9372063005305799114848) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326241) (lf 909815090625691680) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 792726997603581994) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 136351656640566) (lf 3288670245) (lf 3288670245)) (node (lf 125908377182403) (lf 819754095744565300) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 675621312663830548) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433735) (lf 1138728) (lf 936856480941473860) (lf 1433735)) (node (lf 62125695639569) (lf 125359358771296) (lf 62125695639569) (lf 62125695639569)) (node (lf 1495239061920055308) (lf 9150485882748046737466) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372022478413690945710) (lf 8781505944386189901844) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 963870386419851398) (lf 136347495235595) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505322647) (lf 8486511165991677591580) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 9150639012831959007304) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7674566195271317061658) (lf 3187075) (lf 3187075))) (node (node (lf 123705863938193) (lf 126454307012636) (lf 123705863938193) (lf 123705863938193)) (node (lf 96111964126363120197550110) (lf 1144031961552699432) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1794139) (lf 666609715362562060) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 7453250307880231714852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882795696851353733) (lf 3514795) (lf 855780692532379696) (lf 882795696851353733)) (node (lf 26941055131685) (lf 119859653066816) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834058006599) (lf 954862084565925940) (lf 47834058006599) (lf 47834058006599)) (node (lf 136354878750920) (lf 693635712783958036) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 5436219409) (lf 13422911560) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 17046683760) (lf 12550840499) (lf 12550840499)) (node (lf 6375989323) (lf 8486403099391829803072) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 6051225692985136201750) (lf 1859795) (lf 1859795))) (node (node (lf 8043618171440365453450) (lf 105562176880704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279119913) (lf 954857684640038952) (lf 66524279119913) (lf 66524279119913)) (node (lf 1761367) (lf 9371954912317672259668) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 792718201510559770) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 15301640232) (lf 12013838499) (lf 12013838499)) (node (lf 140200551833775) (lf 8043591158634331406380) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 693631313126834188) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 7969849213937586257956) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1400971) (lf 3162479) (lf 7969849224932702535736) (lf 1400971)) (node (lf 11611185293) (lf 13422690376) (lf 11611185293) (lf 11611185293)) (node (lf 5973286981) (lf 8043645207327418089526) (lf 5973286981) (lf 5973286981)) (node (lf 129207851638955) (lf 738671707447132180) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161191059) (lf 15301640203) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112755220) (lf 774704905331245084) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 101553901350691461298487312) (lf 9150566950839874437184) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114783975) (lf 6494001593950499291158) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805813397) (lf 1117010364392734806) (lf 10805813397) (lf 10805813397)) (node (lf 34638576050203) (lf 864793387331960872) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254360342678) (lf 1035945569556414550) (lf 135254360342678) (lf 135254360342678)) (node (lf 3277079) (lf 6494001599448057430048) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414891845003001860) (lf 125355869110316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691389105) (lf 8043645201829859950636) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101264080) (lf 7969732107153134878732) (lf 15101264080) (lf 15101264080)) (node (lf 3547567) (lf 6789167522324991524902) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 7969876236634862157862) (lf 1204357)) (node (lf 127005875298467) (lf 139650057355316) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 8486511174787770613804) (lf 1613893) (lf 1613893)) (node (lf 195719848542276) (lf 972854491232124940) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 647199) (lf 3416479) (lf 936853181466984510) (lf 647199)) (node (lf 12819226791) (lf 125358687682646) (lf 12819226791) (lf 12819226791)) (node (lf 8634004080183119200394) (lf 7822284280641524072506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485287) (lf 7453277320681902964756) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 954862087519248516) (lf 1116978478823964700) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107957927) (lf 8412616103305648078876) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151171) (lf 8412724213885960978504) (lf 5839151171) (lf 5839151171)) (node (lf 17114710206) (lf 936831191234428950) (lf 17114710206) (lf 17114710206))) (node (node (lf 12819095703) (lf 94568469331996) (lf 12819095703) (lf 12819095703)) (node (lf 1417373) (lf 109958679560232) (lf 1417373) (lf 1417373)) (node (lf 123709622509769) (lf 1144042956669190250) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162407) (lf 8781587015776552484896) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3227993) (lf 8781478934883053535274) (lf 303109)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 9371783757939645825076) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911075) (lf 8781325800401094754324) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695919) (lf 12080701492) (lf 118753564753990) (lf 1695919)) (node (lf 106114751766673) (lf 136354475212896) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 9371900854828492554298) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583965233) (lf 7969876226739257507860) (lf 7583965233) (lf 7583965233))) (node (node (lf 50031738740763) (lf 1026919680415924276) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 9371972895929856196636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544182333624451366932) (lf 954875278705459276) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260675) (lf 6789140494130157486106) (lf 3260675) (lf 3260675))) (node (node (lf 1008894837821505680) (lf 139648446742556) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 96114251522628260181950494) (lf 123152819290152) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410684874907) (lf 666609716973174796) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 7231916400593078714404) (lf 3522861) (lf 3522861)))) (node (node (node (lf 145138219352068) (lf 3457381) (lf 7969876242132420296752) (lf 145138219352068)) (node (lf 1351106279510458404) (lf 128655746220096) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12027736546106405347394) (lf 8412724202890844700724) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16644882632) (lf 6789122476433113088020) (lf 16644882632) (lf 16644882632))) (node (node (lf 11879587985) (lf 14227767307) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 864776894657396764) (lf 12282388643) (lf 12282388643)) (node (lf 7449862223) (lf 9371846814931498893376) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7010456384819777716246) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236557) (lf 109960491827272) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288719541) (lf 94565516541992) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232641470535) (lf 1035944470044786772) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 7674674281662374150170) (lf 3211535) (lf 3211535))) (node (node (lf 15235080355) (lf 16643981352) (lf 15235080355) (lf 15235080355)) (node (lf 9371810785588751548574) (lf 6863008545114027376684) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 105785658228184424395685918) (lf 6125039685380314759180) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277113) (lf 7674728330355460833316) (lf 3277113) (lf 3277113)))) (node (node (node (lf 80999653353768227677749252) (lf 3309935) (lf 7674728341350577111096) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 117661435084876) (lf 3288719399) (lf 3288719399)) (node (lf 14027399365) (lf 900819988549009462) (lf 14027399365) (lf 14027399365)) (node (lf 129207784521898) (lf 738671709057744916) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12013756563) (lf 15704612970) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 7822230220953321111580) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573321) (lf 9150593972437638709312) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 6789194535126662774806) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 1117012563684425818) (lf 1302559) (lf 1302559)) (node (lf 12819325099) (lf 1144016568389681192) (lf 12819325099) (lf 12819325099)) (node (lf 66526426882133) (lf 1144034160576168026) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 765699902281170976) (lf 3195163) (lf 3195163))) (node (node (lf 810742502000967812) (lf 136350985551916) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953526433) (lf 9371810775139363586092) (lf 12953526433) (lf 12953526433)) (node (lf 123709555343520) (lf 6789167508031340363788) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162439) (lf 7453277330577507614758) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 828753595599355942) (lf 286725)) (node (lf 1026919682631049348) (lf 109963242962996) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4765294659) (lf 900814490990870572) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 7969786150348663422988) (lf 15504023779) (lf 15504023779))) (node (node (lf 6346382602072256233604) (lf 3391859) (lf 972878680487936056) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 117661971955796) (lf 7449468971) (lf 7449468971)) (node (lf 58829979623499) (lf 954863184077553718) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929871) (lf 747678906701889556) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10182836931262867980292) (lf 16643981323) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 828761849185206420) (lf 819740901605031964) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008921229322191048) (lf 1144019866925006912) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130777) (lf 7231952421693516349462) (lf 16712130777) (lf 16712130777))) (node (node (lf 2080595991) (lf 1117018059967332363) (lf 2080595991) (lf 2080595991)) (node (lf 102816351084699) (lf 1026926274868150312) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769429) (lf 8634112177562782056544) (lf 66526963769429) (lf 66526963769429)) (node (lf 3473693) (lf 828750297064472608) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597575) (lf 3260753) (lf 91265773912102) (lf 1597575)) (node (lf 1035927981531652230) (lf 116560447045686) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 55531042054213) (lf 1026915280557473836) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789637) (lf 5682272796012252938260) (lf 15369789637) (lf 15369789637))) (node (node (lf 1302673) (lf 112159246352395) (lf 936853182406590526) (lf 1302673)) (node (lf 35737416622121) (lf 139652339056726) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535388921925) (lf 7822320309438543102010) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452495) (lf 7231952420594004721684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10256777044239291965458) (lf 109960223064104) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 135802102669479) (lf 8634031075386093895708) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 1026930673720262728) (lf 14295916691) (lf 14295916691)) (node (lf 991345) (lf 6051252716781923729434) (lf 991345) (lf 991345))) (node (node (lf 10625612834976808796176) (lf 109961632350236) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956091) (lf 1026932871938015272) (lf 69823350956091) (lf 69823350956091)) (node (lf 136903762026697) (lf 6051198665889813790732) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326247) (lf 747687702794911780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 7231952435987167510576) (lf 4630683653)) (node (lf 129204227498147) (lf 12483166266) (lf 129204227498147) (lf 129204227498147)) (node (lf 8412670172896167502018) (lf 9371810779537410097204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 6789095454835348815892) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473613) (lf 12482723851) (lf 3288473613) (lf 3288473613)) (node (lf 105564995960976) (lf 15435956326) (lf 105564995960976) (lf 105564995960976)) (node (lf 114362968211596) (lf 1035930176393625658) (lf 114362968211596) (lf 114362968211596)) (node (lf 811091) (lf 81370169262100) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 100064618741814) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772813353) (lf 9371999917527620468764) (lf 31339772813353) (lf 31339772813353)) (node (lf 117112149942421) (lf 9150621000632472748108) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 7231871359099246788634) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 12885426216) (lf 2617548835) (lf 2617548835)) (node (lf 140200686117047) (lf 128650377510952) (lf 140200686117047) (lf 140200686117047)) (node (lf 120410617757850) (lf 675616914617319436) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309873) (lf 7010591500505180471332) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138699) (lf 3424615) (lf 1071953475719970864) (lf 1138699)) (node (lf 97318390292621) (lf 116561655005256) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 1116991671688364084) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 7969714097152671875092) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 85769423487004) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 9150539929242110165056) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986798679) (lf 720658408449245206) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 1117004867103031372) (lf 88521223397525) (lf 88521223397525)) (node (lf 1116998273120780468) (lf 981883680853491752) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 119311441748119) (lf 9372062998708729348180) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178773) (lf 909811792090808346) (lf 3178773) (lf 3178773))) (node (node (lf 55528357404707) (lf 105564659515436) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738356228145) (lf 819749697698054188) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510338129) (lf 720652910891106316) (lf 6510338129) (lf 6510338129)) (node (lf 3506491) (lf 1071946878650204196) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 828753597209968678) (lf 548875)) (node (lf 30239724199971) (lf 119858847760436) (lf 30239724199971) (lf 30239724199971)) (node (lf 6644359235) (lf 8412670155297269645356) (lf 6644359235) (lf 6644359235)) (node (lf 15772475619) (lf 7453313345080875483148) (lf 15772475619) (lf 15772475619))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 936849883871707192) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 126458065109076) (lf 11879702699) (lf 11879702699)) (node (lf 120410416455883) (lf 8634085132875273601078) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574767) (lf 6494019607249497178132) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283283) (lf 85764591550475) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 8043645193033766928412) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229322158224) (lf 954873079682203720) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2089087) (lf 828744801116946454) (lf 2089087) (lf 2089087))) (node (node (lf 6375596055) (lf 1144042957541720170) (lf 6375596055) (lf 6375596055)) (node (lf 1532077) (lf 1144019866924613672) (lf 1532077) (lf 1532077)) (node (lf 12691900407449987498068) (lf 9371999954911015813216) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3211553) (lf 882793492593016864) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3391829) (lf 972868785286086694) (lf 1335443)) (node (lf 31339370061863) (lf 125356540198966) (lf 31339370061863) (lf 31339370061863)) (node (lf 125907571876035) (lf 1144008871808729132) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909249589412) (lf 6272568606372032331796) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433739) (lf 10470121500) (lf 972885277557702724) (lf 1433739)) (node (lf 62125695672361) (lf 14630649946) (lf 62125695672361) (lf 62125695672361)) (node (lf 1495239061920104516) (lf 8486403096093294919738) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1076488969238724782) (lf 7969822183543728963604) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 819742003734659206) (lf 125353386082344) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 963856089681149980) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569923) (lf 9150620998433449492552) (lf 14698569923) (lf 14698569923)) (node (lf 925761) (lf 7010483408616565243930) (lf 925761) (lf 925761))) (node (node (lf 123705863954589) (lf 119857237147676) (lf 123705863954589) (lf 123705863954589)) (node (lf 34638576148511) (lf 1144030862041055272) (lf 34638576148511) (lf 34638576148511)) (node (lf 1117012018962530504) (lf 6789068428839538032652) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195179) (lf 6789167521225479897124) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3277151) (lf 7969822198936891752496) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 112163071557696) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670172895966150788) (lf 9371846808334429126708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023753) (lf 7453178241490100633620) (lf 15504023753) (lf 15504023753))) (node (node (lf 663569) (lf 12886040640) (lf 663569) (lf 663569)) (node (lf 3959857203) (lf 136355146301546) (lf 3959857203) (lf 3959857203)) (node (lf 6376005711) (lf 7896107289032050409536) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 936830092662407188) (lf 2023651) (lf 2023651))) (node (node (lf 6862900449933387776138) (lf 1053944576715079738) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 66524279136297) (lf 837764092583575592) (lf 66524279136297) (lf 66524279136297)) (node (lf 972894631594852500) (lf 9371909876321398472788) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326217) (lf 6789167515727921758234) (lf 3326217) (lf 3326217))) (node (node (lf 6644097059) (lf 14362001448) (lf 6644097059) (lf 6644097059)) (node (lf 140200551866551) (lf 6715425585324827770924) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690001951) (lf 6789095450437302304780) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424565) (lf 7969822192339821985828) (lf 3424565) (lf 3424565)))) (node (node (node (lf 614411) (lf 3441003) (lf 8781623053369664536624) (lf 614411)) (node (lf 11879686309) (lf 125357748158536) (lf 11879686309) (lf 11879686309)) (node (lf 5436416071) (lf 8264979114614571089974) (lf 5436416071) (lf 5436416071)) (node (lf 131407411962059) (lf 6493992585651732906004) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10134659219) (lf 15033171979) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869908) (lf 8264916049926136627228) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 62128917192777) (lf 963875880890449984) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130791) (lf 738672806958759958) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361557) (lf 1117009263874179083) (lf 10537361557) (lf 10537361557)) (node (lf 136352328261812) (lf 1026920777309929512) (lf 136352328261812) (lf 136352328261812)) (node (lf 1108004270019068054) (lf 8412724221582542372950) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162391) (lf 6125057710773940551712) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575609) (lf 8412553061706957799468) (lf 12953575609) (lf 12953575609)) (node (lf 6510288929) (lf 6125057699778824273932) (lf 6510288929) (lf 6510288929)) (node (lf 3277119) (lf 8781623046772594769956) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 9518817198302440800260) (lf 3342667) (lf 855775194974240806) (lf 9518817198302440800260)) (node (lf 10847144912193109418018) (lf 128654940913716) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14161633475) (lf 8412679162496524402732) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 855760899712466956) (lf 15772442787) (lf 15772442787))) (node (node (lf 253963) (lf 3539321) (lf 7969876249829001691198) (lf 253963)) (node (lf 11745452199) (lf 139652204838996) (lf 11745452199) (lf 11745452199)) (node (lf 129207314800843) (lf 1053942375879884854) (lf 129207314800843) (lf 129207314800843)) (node (lf 110621361578709332567638062) (lf 8781415872393642328084) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087519248530) (lf 85769423388683) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855654) (lf 7527172387765978988572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107603027) (lf 9371909869724328706120) (lf 6107603027) (lf 6107603027)) (node (lf 17114775790) (lf 855766398881218582) (lf 17114775790) (lf 17114775790))) (node (node (lf 12819112095) (lf 139646433361931) (lf 12819112095) (lf 12819112095)) (node (lf 1581213) (lf 1008916274136809512) (lf 1581213) (lf 1581213)) (node (lf 123709622509781) (lf 1053967664647323748) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195173) (lf 936836688792567840) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3539285) (lf 7969786166841337839658) (lf 1089541)) (node (lf 3825541157) (lf 139650191573046) (lf 3825541157) (lf 3825541157)) (node (lf 117111747322053) (lf 7084387492795500675124) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 7674521155976508391444) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695879) (lf 11543830572) (lf 972885277960503364) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 126458870415456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912724082885) (lf 9371846811632964010042) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211025) (lf 882786895523250196) (lf 7584211025) (lf 7584211025))) (node (node (lf 7896026205551422750854) (lf 94567329038380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 8634085118581622439964) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 9371999941716876279880) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 7969714100451206758426) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454621) (lf 128653330300956) (lf 123708011454621) (lf 123708011454621)) (node (lf 96114251527134608856891422) (lf 1026943867054456872) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 52232909840411) (lf 7453151215494289850380) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 7969759141945038684196) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1237127) (lf 3375461) (lf 8781505959779352690736) (lf 1237127)) (node (lf 26941055131661) (lf 123158187999296) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630151028807) (lf 963869283820683316) (lf 56630151028807) (lf 56630151028807)) (node (lf 16644882660) (lf 6051252713483388846100) (lf 16644882660) (lf 16644882660))) (node (node (lf 10805715085) (lf 13691314252) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 139654620758136) (lf 12148170915) (lf 12148170915)) (node (lf 7449731147) (lf 8633977051981774651456) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 6125012669280108625942) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 105560632983563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 66524816023593) (lf 981879282806915112) (lf 66524816023593) (lf 66524816023593)) (node (lf 52232775721031) (lf 1026937270790029396) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 8781442897289941483546) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 15435874344) (lf 15235063971) (lf 15235063971)) (node (lf 140200551833759) (lf 8264952087519248678956) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658228184424664186958) (lf 7674539165976971395084) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3359031) (lf 855774095462613028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1663115) (lf 3244399) (lf 8781505964177399201848) (lf 1663115)) (node (lf 792728653582860428) (lf 136352864600136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973352521) (lf 864791191529979958) (lf 5973352521) (lf 5973352521)) (node (lf 130857656139978) (lf 7453223277486374420500) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10403111059) (lf 15301959780) (lf 10403111059) (lf 10403111059)) (node (lf 12416622771) (lf 9371720694350722990108) (lf 12416622771) (lf 12416622771)) (node (lf 101553901350691461298454544) (lf 9371927879724791709760) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114783959) (lf 6789149499130388987926) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805813389) (lf 1144031961552699403) (lf 10805813389) (lf 10805813389)) (node (lf 1414164371814629418) (lf 954865381221548072) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777753) (lf 1053959968065929302) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 6789149504627947126816) (lf 3293463) (lf 3293463))) (node (node (lf 125905692565667) (lf 126455380754476) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691389089) (lf 8633941012189639344172) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101264032) (lf 6789149493632830849036) (lf 15101264032) (lf 15101264032)) (node (lf 3195205) (lf 6789194543922755797030) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 882796792738512934) (lf 1335429)) (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336097181763) (lf 8634085127377715462188) (lf 42336097181763) (lf 42336097181763)) (node (lf 195719848542244) (lf 76972122750988) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 647215) (lf 3383707) (lf 972881979022819390) (lf 647215)) (node (lf 16040452263) (lf 126458199326806) (lf 16040452263) (lf 16040452263)) (node (lf 8634058124478226456714) (lf 8043645209526441345082) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994831) (lf 7674638249566820237332) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 98965106622504) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 900805694897848348) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151123) (lf 8486511190180933402696) (lf 5839151123) (lf 5839151123)) (node (lf 1040505) (lf 972859988790263830) (lf 1040505) (lf 1040505))) (node (node (lf 1318945) (lf 98966515908636) (lf 1318945) (lf 1318945)) (node (lf 864793395117523100) (lf 1117002666804314152) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 136904298930391) (lf 1144050653250650224) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211559) (lf 6272640672762163413028) (lf 3211559) (lf 3211559)))) (node (node (node (lf 565253) (lf 3277145) (lf 7969849217236121141290) (lf 565253)) (node (lf 58827831877675) (lf 117660227125306) (lf 58827831877675) (lf 58827831877675)) (node (lf 125908377247941) (lf 8043645206227906461748) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 6051225691885624573972) (lf 15504007335) (lf 15504007335))) (node (node (lf 7600842271574581133446) (lf 12080734260) (lf 972888576495386698) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 139653010145376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114362968260804) (lf 1008908578629353530) (lf 114362968260804) (lf 114362968260804)) (node (lf 1657386792661942320) (lf 882786897133862932) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 85231410240267290920763402) (lf 98963563118603) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 8634112140179386712092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531270608053633044) (lf 8412724216084984234060) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3318163) (lf 738675005982015514) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453079196) (lf 11543085096) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691405495) (lf 1144037459110920232) (lf 106115691405495) (lf 106115691405495)) (node (lf 14698561738) (lf 8781316788803793485836) (lf 14698561738) (lf 14698561738)) (node (lf 3178801) (lf 792723699068698660) (lf 3178801) (lf 3178801)))) (node (node (node (lf 145140366835716) (lf 3506533) (lf 882802290296651824) (lf 145140366835716)) (node (lf 1351106279510458380) (lf 12885819456) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12027736550504451858498) (lf 1008905280094470196) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16644866248) (lf 7010483405318030360596) (lf 16644866248) (lf 16644866248))) (node (node (lf 14027071633) (lf 14228217940) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 954848888546983964) (lf 12282388627) (lf 12282388627)) (node (lf 14027448523) (lf 918839884616663104) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 693636810684973078) (lf 8523817079) (lf 8523817079))) (node (node (lf 15944730714125) (lf 1117002668079775816) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614297269) (lf 1116987273641295912) (lf 136901614297269) (lf 136901614297269)) (node (lf 47834326425623) (lf 1053958868554301524) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 7969822186842263846938) (lf 3244303) (lf 3244303))) (node (node (lf 12013887651) (lf 17046683688) (lf 12013887651) (lf 12013887651)) (node (lf 9371810785588751483038) (lf 7084369473998944649260) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 105785658223678075989245982) (lf 6272613637970259607564) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359035) (lf 882795693226885156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 81000833945388945089052676) (lf 3342703) (lf 7969876246530466807864) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 123158993305676) (lf 4228259887) (lf 4228259887)) (node (lf 14564270277) (lf 9150485880549023481910) (lf 14564270277) (lf 14564270277)) (node (lf 1071985919098699946) (lf 6272640663966070390804) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161240211) (lf 1106032) (lf 14161240211) (lf 14161240211)) (node (lf 12416622757) (lf 8412526031313100505116) (lf 12416622757) (lf 12416622757)) (node (lf 123709085556937) (lf 9371954901322555981888) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577650871) (lf 792716002487304214) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846491) (lf 1144034161448697946) (lf 2214846491) (lf 2214846491)) (node (lf 12819325083) (lf 900825483422728232) (lf 12819325083) (lf 12819325083)) (node (lf 53332287348809) (lf 9372063002007264231514) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 6789194540624220913696) (lf 3244315) (lf 3244315))) (node (node (lf 1026919682631049378) (lf 139649520484396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953460897) (lf 7822320301741961707564) (lf 12953460897) (lf 12953460897)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 7969786164642314584102) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3408201) (lf 7453313359374526644262) (lf 548869)) (node (lf 1368103) (lf 112162266251316) (lf 1368103) (lf 1368103)) (node (lf 5033730115) (lf 9150485875051465343020) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 7010591487311040937996) (lf 15772459235) (lf 15772459235))) (node (node (lf 7526974222789667537028) (lf 3424627) (lf 101161378562104) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (node (lf 99739700883462732043010058) (lf 8634040096878999814198) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574823) (lf 7674593213570546450452) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10182981046450943836164) (lf 16644137080) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 837755300114546716) (lf 1499191) (lf 1499191)) (node (lf 8265082710607389065360) (lf 9372062987713613070400) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130745) (lf 828744799506333718) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228112411) (lf 128652189499498) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 1053947873035026472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426865737) (lf 1035951067114553440) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 828750298675085344) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3293521) (lf 7969930279830390702118) (lf 1204363)) (node (lf 8486322024707295297670) (lf 117659958689846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042086981) (lf 9371972904725949218860) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789605) (lf 5903633724897170210836) (lf 15369789605) (lf 15369789605))) (node (node (lf 1433745) (lf 123154362793995) (lf 972881979425620030) (lf 1433745)) (node (lf 62125695688745) (lf 123159932829786) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535388921869) (lf 7896107285733515526202) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452463) (lf 828743699994705940) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488019) (lf 109960491499560) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 954848890426392604) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698602707) (lf 9150611991234194735176) (lf 14698602707) (lf 14698602707)) (node (lf 991329) (lf 6125039693076896153626) (lf 991329) (lf 991329))) (node (node (lf 10625756950164884652048) (lf 112160655638556) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823350956087) (lf 963886874261880872) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930377) (lf 6124985642184786214924) (lf 136904298930377) (lf 136904298930377)) (node (lf 3457321) (lf 7674593222366639472676) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10000375941) (lf 3162463) (lf 828759093157494832) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 136351925076026) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7822338331541218279556) (lf 7896107282434980642868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 7010456383720266088468) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957261) (lf 12483387450) (lf 5435957261) (lf 5435957261)) (node (lf 105564995944592) (lf 136354877866086) (lf 105564995944592) (lf 105564995944592)) (node (lf 1695823) (lf 1144016568390123578) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7674755343157132083220) (lf 811059) (lf 811059))) (node (node (lf 120409073885339) (lf 100063074762763) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136309) (lf 1144000075715706908) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311307415701) (lf 9150639015030982262860) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 747682205236772890) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 13422362664) (lf 2885984291) (lf 2885984291)) (node (lf 140200686117039) (lf 136347495825448) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034775) (lf 6051225687487578062860) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326257) (lf 7231952429390097743908) (lf 3326257) (lf 3326257)))) (node (node (node (lf 106507) (lf 3457383) (lf 7969930285327948841008) (lf 106507)) (node (lf 11611234469) (lf 117661166649416) (lf 11611234469) (lf 11611234469)) (node (lf 48933166964805) (lf 1144013269855240244) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098538) (lf 720657310548230164) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1812111379) (lf 14630469643) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579237) (lf 6641602571436743295004) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 9371900858127027437632) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 6125057705276382412822) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 1144026464867303500) (lf 88521223397517) (lf 88521223397517)) (node (lf 1116998273120780468) (lf 1008905279020367912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804250415255) (lf 8634058128869695373398) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195157) (lf 972862187813519386) (lf 3195157) (lf 3195157))) (node (node (lf 29140078370853) (lf 109962706092076) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356228129) (lf 9371765739143089799212) (lf 35738356228129) (lf 35738356228129)) (node (lf 53332689952801) (lf 7674566187574735667212) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 7969930278730879074340) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 8781478932684030279718) (lf 286739)) (node (lf 10846928735012546469922) (lf 123157382692916) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 13624713411) (lf 8634031084182186917932) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7674674273965792755724) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 3449251) (lf 972878680890736696) (lf 253969)) (node (lf 11879702695) (lf 128657088397396) (lf 11879702695) (lf 11879702695)) (node (lf 129206509478091) (lf 1008906379606097974) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438324327) (lf 6789167512429386874900) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136283269) (lf 819740897712504843) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 864776897878818844) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229187940496) (lf 8486466154184659615816) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523604031) (lf 7231979443291280621590) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375858207) (lf 136348502524016) (lf 6375858207) (lf 6375858207)) (node (lf 1532061) (lf 918844280247222312) (lf 1532061) (lf 1532061)) (node (lf 12691900403601495457864) (lf 1117015860944175200) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3244321) (lf 7674728328156437577760) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3424597) (lf 8781623047872106397734) (lf 1597587)) (node (lf 3288670247) (lf 126456051843126) (lf 3288670247) (lf 3288670247)) (node (lf 117111747289283) (lf 7896026217641687826484) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 6493929535256949604372) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 1105960) (lf 107758448328772) (lf 1695883)) (node (lf 62126769446957) (lf 136354072559706) (lf 62126769446957) (lf 62126769446957)) (node (lf 1495239061920104460) (lf 8633977048683239768122) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1144045712696787118) (lf 828743701605318676) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 963857191810515078) (lf 125353654517800) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642742935) (lf 9150566931048665137180) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 9371981927318366765128) (lf 14698569875) (lf 14698569875)) (node (lf 794689) (lf 7231844337501482516506) (lf 794689) (lf 794689))) (node (node (lf 123708011454623) (lf 123155772080156) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216705591) (lf 981902372551442472) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117015867454570696) (lf 7010429357724455305228) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244331) (lf 7010528450110397169700) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 8781478938181588418608) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 116561118134336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8412670172896167501956) (lf 918833287546896436) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16711999689) (lf 7674539170375017906196) (lf 16711999689) (lf 16711999689))) (node (node (lf 3288604689) (lf 13422878792) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 139653681234026) (lf 3959873587) (lf 3959873587)) (node (lf 7449747535) (lf 8265042170506912530496) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 972858889681436692) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 102262098051083) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35737953542185) (lf 864785690750451752) (lf 35737953542185) (lf 35737953542185)) (node (lf 117112082825364) (lf 1008922872280514644) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178765) (lf 7010528444612839030810) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 14630469672) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 6862999537914772619308) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701855) (lf 7010456379322219577356) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473717) (lf 8781478931584518651940) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155211) (lf 3457387) (lf 1071953475720167472) (lf 1155211)) (node (lf 97318390243469) (lf 126457259802696) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286983) (lf 837769593765707830) (lf 5973286983) (lf 5973286983)) (node (lf 131407411962027) (lf 6789140490831622602772) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10403094675) (lf 15033524320) (lf 10403094675) (lf 10403094675)) (node (lf 11363446580124630417428) (lf 8412490002516081475612) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 101553310987325458780586000) (lf 9371909865326282195008) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130775) (lf 7969732112650693017622) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537361549) (lf 1053959969877868630) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 1053942375476805672) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068054) (lf 1008923971792142422) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211543) (lf 6493992592248802672672) (lf 3211543) (lf 3211543))) (node (node (lf 55528357404677) (lf 119858310889516) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953575601) (lf 9371783753541599313964) (lf 12953575601) (lf 12953575601)) (node (lf 6510223393) (lf 6789140486433576091660) (lf 6510223393) (lf 6510223393)) (node (lf 3309887) (lf 1071946878650400804) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 882796791127900198) (lf 1106053)) (node (lf 100617059360931) (lf 12080513076) (lf 100617059360931) (lf 100617059360931)) (node (lf 15235375299) (lf 963864885774172204) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 909804095509413900) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 385035) (lf 3187075) (lf 882809986878046270) (lf 385035)) (node (lf 12819226795) (lf 119861129461846) (lf 12819226795) (lf 12819226795)) (node (lf 129207314768067) (lf 1144014369366868022) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332299202606) (lf 6789194534027151147028) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087049461892) (lf 85771236016156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 7822320292945868685340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704933395) (lf 8486484168583169130568) (lf 5704933395) (lf 5704933395)) (node (lf 140204243271870) (lf 882787995034877974) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10671579287) (lf 1144050653250650123) (lf 10671579287) (lf 10671579287)) (node (lf 1482925) (lf 1026930672914726952) (lf 1482925) (lf 1482925)) (node (lf 119311441764553) (lf 1144039658134306916) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227941) (lf 972865486348402720) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106501) (lf 3359063) (lf 7231952432688632627242) (lf 106501)) (node (lf 3825606697) (lf 105565599039546) (lf 3825606697) (lf 3825606697)) (node (lf 125907840344261) (lf 8633913994989921583156) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400238163494748198) (lf 7969669061156398088212) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433759) (lf 11543085067) (lf 972891874627551302) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 128657893703776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724082829) (lf 9150503897146556252218) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210993) (lf 7453367392674450538516) (lf 7584210993) (lf 7584210993))) (node (node (lf 1269787) (lf 1116987273641295883) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1008892085954936860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531272257522516036) (lf 1117002666804641864) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 6272631660065350516762) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454609) (lf 10469900316) (lf 123708011454609) (lf 123708011454609)) (node (lf 96114251527134608856825886) (lf 1035951066443415592) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1558297154224275482) (lf 7674512144379207122956) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440941) (lf 6789194542823244169252) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3391845) (lf 882802288686039088) (lf 1368199)) (node (lf 24741897609229) (lf 125357211287616) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687899719) (lf 8412697181293080428596) (lf 56630687899719) (lf 56630687899719)) (node (lf 15436906696) (lf 6125039689778361270292) (lf 15436906696) (lf 15436906696))) (node (node (lf 11879456909) (lf 13691347020) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 774704900767809564) (lf 12148170899) (lf 12148170899)) (node (lf 6375989319) (lf 900825486107148352) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 6272586621870053474326) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 105562445316160) (lf 1286173) (lf 1286173)) (node (lf 11511056563710617616424) (lf 1008900880973791272) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 52232775720983) (lf 9371972926716181774420) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 7231952423892539605018) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 15704342568) (lf 11476983971) (lf 11476983971)) (node (lf 7084410014100092207262) (lf 810742498443296812) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 105784551419033653416149022) (lf 7969687071156861091852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408183) (lf 8781505953182282924068) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1155085) (lf 3260783) (lf 882806686732550200) (lf 1155085)) (node (lf 1433647) (lf 139651399532616) (lf 1433647) (lf 1433647)) (node (lf 12101460473106039095364) (lf 7896107283534492270646) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130857656139946) (lf 7674584206371291693076) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 6862999529118679597084) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858317001) (lf 8634085138372831739968) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783927) (lf 747680006213517334) (lf 17114783927) (lf 17114783927))) (node (node (lf 10537312397) (lf 119854284357643) (lf 10537312397) (lf 10537312397)) (node (lf 1414164371814629402) (lf 1053944574500093992) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287348821) (lf 1144031961552912470) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 747685503771656224) (lf 3326231) (lf 3326231))) (node (node (lf 125906229436579) (lf 128654404042796) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691323553) (lf 864785693971841068) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101198496) (lf 747674508655378444) (lf 15101198496) (lf 15101198496)) (node (lf 3227973) (lf 7231916401692590342182) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 909818389160575014) (lf 1597573)) (node (lf 819750800901554310) (lf 105565330604086) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734143692867) (lf 1008900882047959084) (lf 46734143692867) (lf 46734143692867)) (node (lf 1603336999258325028) (lf 8781587004781436207116) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9961593105864873607178) (lf 1105931) (lf 104459913445438) (lf 9961593105864873607178)) (node (lf 16040583343) (lf 128657222615126) (lf 16040583343) (lf 16040583343)) (node (lf 8634058123378647646346) (lf 864793390553235514) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994799) (lf 7969786154746709934100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1252030385236402194) (lf 98965375057960) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105015777091751) (lf 9371846795140289593372) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150867) (lf 8634085142770878251080) (lf 14430150867) (lf 14430150867)) (node (lf 1040497) (lf 82469680889878) (lf 1040497) (lf 1040497))) (node (node (lf 35736342749213) (lf 100066027552796) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 1144024264971190312) (lf 1564735) (lf 1564735)) (node (lf 136903762043081) (lf 5534689831825006821388) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227943) (lf 6494001601647080685604) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 936842186350706730) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 123157785346106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747289221) (lf 8265006135112823734324) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 6125012668180596998164) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 12214919222) (lf 972891875030270032) (lf 1187857)) (node (lf 105564995961004) (lf 15301738596) (lf 105564995961004) (lf 105564995961004)) (node (lf 936861435992506508) (lf 9371954898024021098554) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 909808493555925012) (lf 974947) (lf 974947))) (node (node (lf 85232590831888008332066826) (lf 98965375549492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 1035913683719208988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531272257522401300) (lf 8486511192379956658252) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3350935) (lf 738675007592628250) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079184) (lf 12080021544) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117051) (lf 125351842578472) (lf 140200686117051) (lf 140200686117051)) (node (lf 14698561690) (lf 5682272791614206427148) (lf 14698561690) (lf 14698561690)) (node (lf 3211569) (lf 7453277329477995986980) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188989886728896516) (lf 3539301) (lf 936845484885590064) (lf 1188989886728896516)) (node (lf 1351104630041640972) (lf 136352327729216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12027736550504854519879) (lf 9371954894725486215220) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1925227) (lf 7231844334202947633172) (lf 1925227) (lf 1925227))) (node (node (lf 14027202705) (lf 14362402902) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1008892084880736284) (lf 12550824099) (lf 12550824099)) (node (lf 16040730831) (lf 7896161332227578953792) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 693636812295585814) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 1144024265575612488) (lf 18143888187405) (lf 18143888187405)) (node (lf 136902151184567) (lf 1144008871808172072) (lf 136902151184567) (lf 136902151184567)) (node (lf 65427317907527) (lf 9371999948313946046548) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260687) (lf 828747000140202010) (lf 3260687) (lf 3260687))) (node (node (lf 15235113123) (lf 98967589650476) (lf 15235113123) (lf 15235113123)) (node (lf 9371810785588483047582) (lf 7379517379178834346028) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843297) (lf 6789122472035066576908) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 936838887815823396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 882806688343162936) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 125358016593996) (lf 7449485359) (lf 7449485359)) (node (lf 14564335817) (lf 9371846809433940754486) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 6494001592850987663380) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 917515) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622741) (lf 810733702350274588) (lf 12416622741) (lf 12416622741)) (node (lf 114912724066449) (lf 1035933474928508992) (lf 114912724066449) (lf 114912724066449)) (node (lf 2039929) (lf 7969786155846221561878) (lf 2039929) (lf 2039929))) (node (node (lf 2214846487) (lf 123152819290123) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 954868679756480552) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769431) (lf 8634103170363527299168) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 792721500045443104) (lf 3277083) (lf 3277083))) (node (node (lf 1026915284114751620) (lf 100067638165556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115288670369) (lf 7896107278036934131756) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 7969759128750899150860) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 8781442903887011250214) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p36472 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e3af809e96832d0403f477185260b123b5c8790ed51d7604f875d11121dc48af522f88da48b635c84f0a457190411052298ff61d0a39fc06d0e7e47ea913c77b0ff948962518508a447221443151c3a38606aa8f4c40923d145b68b6809ea4430a0489b521f81be486290ec4630a19486e3fe880f9132203a90cc073051a02f224ec0750939485e06d81baa42b17942ec516f813e45bc09047ff813e1d643ae889711121d0c3ff921380ba48460038458a41f035c90544a180ea1282906cbc3178a1a3c5e4520b80ae0a3c05e520988e213ba903c063233e06aa900c18700d24802902c0a901760b02901c311001d48060748311233947fe01b807ea3fb02a416251fb899210248fcc46d08b547d68fa809ea3ef207c27846af85321aba8fac75d23e71d1c02f51f18be214323b1c763013d47be12882c0a3db02948f5c0b7058147a6330848aa1b3179c86c51b98e8e208a89cc759013d226e89c8210910b226c44286ca8f4701ec8dc87a2a3cf08ac01d805aa3cb0dcc1d951e38e8e1f0289ad13500c54786064822f04f6003a8efc72f034d47762f384f4a29305ec05280b70e220ee41f182c4801f45f442787a3041e003c0029148a2fb1d2c3ba917ca2db45b410951db8e220ee23f6c8790fd9453604f914d0355476605280b70589475e12882bc8f67213c3d951d5817614323fbc8890fed20163f88804a23b44748d64b419682027a8e9c04904d207440fd475b8eb6027a86cc09f09ea43643ac51d1a33e06928b1c1cf22c5473e060807b00ba47363a38752847f0dcc11f51cb8a32171c2db512b80ae44aa8e4c06b047d471e06d83ff236d1f2e44d87ca959f1c7456747df91361f7a8e2c0c902fe069408f91c3a2e61e3a3d8c8790f61470606d82c4a37f20a43f88756a37b029416251bb8f6646e64278754a36f0a3c162519380de035c13791928e7b1cf441451b5942a2a3e5478103136946ce147821e8f4f1f3c44087a6a2570a3c89551b18b3a17d23b0c761013d20b644d882ca35f0b3417650f5859a0dda3d5c7ab21ea0ad28d6c2cd05d544ce06a91328ecf1d9c44c8744a357137c05e51a981521aba89dc055033644ea8cdc2cd23351a4e3af87a1013e1a4c10a515784821eb604f91570f59469e44b87aaa34b07243188214a347027c8b69136a34322243cf519f8f1e1d1e4448746a2b708bc8ad519d813e45bc092519b85d644541bb47dd913a1f728ccc0dd0be206fa8cbc0b907c11f2e3e582ea8ea322643a851958c3a44fe365913f10a9464e0248084a32301ac0e491830482463e3ce918b91321eb28b6d16d0f3d2d063ac88970e9d1e6e3418b408e7f201439ec09f0e7e1d8a399c79b0f461ccc39e87431006462a8c6c75d013d1ce604f87590eba1ccc39c87430ffe462e8b4805ea313027c22d875d230f22243ff51858f46213c4015183839208428c0c4090ac211828bfc0cb046e027c3ac875d0e661ce43a1877122fb016c001811e8f7f01ec15a875111321efa8bdc18d023d45e603a917789ba02f28bad16f013d45ae8b5809ea2e722243b85171819e0fac3de516f8ee245b6444875ca2d71d7c876811e8f8b1cf43e25169800e116a899c06f02e244ca3b6c8970ed9459e01d80c922cb016c89ac09f226a1d0a8b1c29b00ae0c7c10f516190f21dfa174c2e9137d457e10f8307023d45168a2879aa2bb061408f515b8072016a8acc8970f351dee44c877a8ff7225c3fd515791321d6a8aac3f707b9454e3c581a6a2a306948a7c09f229b44d43c5415180e205428a5c0ed02591dce3b988790f41452608f805b228f1db48a2c8970e85450e3c6914191321d9a89fc89d110508160398204a27b1cf43d1486b913621aa89dc321025944e63d1809f0e7a1d82102c297049507f60fe801d040905560388154a26f0724107415581ea05523dec2b5013e1ef489ac8970eb144ce0238084a2630294897c0a707c144b602b829b2257073c10f512996b61c7c5af512780ae0a6c0e78220a24b007c01881faa24701c40aa43db8e3a1c9461643d987b602dc1ec47d9886a15223a0c7410fb1445688a87dca243166438541db83b2076c36c511f8272058288ec88d2237226c3e551198de20d7c3855117a1d600ca3eac89d0fa9445644e87c8a227145429c51118d0e115c85c48878596082c18a4841910e1b2a417c88f105d1e06420889d0f01443e3758716a21b22744204837913a20da885c7830f9b223c3e65109805a00bc30b5107852e091a882c2950491143e21e84bc8a0b1414054850ea20715e4880c5130a6d43fe00d802f088d43f60e88267048d43ee17d80f1022143e60768110a1ef04440168200a1eb225c3de47e9912e1fa2879c0a9017206ea878c0070006132c235855908b20484877c80121db21e43b950eb83a6075436c50e98e1216c2873c0f30a61439626484f2908f225c42341c181da044a0dec1c1014a06f2650cbf9071a3282871c6eb0e15438632e865721bf1bb438550dd81b60ffc16250db89de1fec86cc897103d435e14986b08ae315c4367856aa1ab01d420784b509ba1262869c1f903ee00ca868c2990495433e0eb824690af226c42b50cd890a16e2865c4fb0a0602f2864c0fd029d431e8638d4f0af635ba863c57f0b0a352a862c5230a4a00ca861c1d7052a089a1a5c34b06aa2dc2860c2af04b5) (ReplayFast.packedGroup 6 0x1bc06a80bca61f0b8c986c01b03f5488e9118634a617012c043530986e60eea983c49d0942103c2625305860201341004f619ec206149824f61a60e3b6c0c68f60a60f062c0c3818f1dbd4c160c481871e294c0e22d922900bd4c062b0888f21de049297fc15f00f54bf613e83e907654bee3068674a5f309f41f487610fde0eca97bc03d08d2116c97ad22900b9416e82d906108e6415a82dc46908de416a979c29325e3137c35652ef81ea4922976c19701ea0532975c6f50e2d4a3e03d928f034d4ba60cb812ca5cf062c188811ea5cb18ac224844d08fa152a971c5270b794b86077819102ca053296fc0c7008612ac03f52dd829a054407e85bca5b70b0496cc0bb0a114b5e0c983f7037d4b561389132a5a711fc8c852d181be0b02927c615249d4b3e13882c2a59b1bdc38a52cb900a1162964c39902251eb6035828306e61eb2963c5f10a094b1614883f325714b0e1fb92b8a583155c09052bf85220af295ec29101b60fdc15e52bb85261c5a8a2c1c523ce451410752b981be0b1295bc4cd10a54ad6013812ca56701540cd80bca56300b408852af8dea1c62956c03708e212ac955c05d2553473403e52a78d421c528a9c76d22a54a960cd829107e60c841eb52a385260af2950c293058148d602a9234a53f02dc0dc479f86121e7a94ec3f7252f036c94b529b850a463294cc0bb0a0d4a5e14882c48b2f165c28f87d8a52b101422c52938aa604ba928c19b00aa4942948c1a700fa4a3e3a8878ca51b4824225528b861a4572944c33306561b62943c6070cf54a16186915d0ee6084a941c7490e961e443e281ab0e560ae2940d19f034d46ee12b91baa4ff00dc02d527d859a0dd293dc0310401477e8ef81a485ef0bdc100527982421dcc10a4015824243b400a52778c561c2432e527580621122908c8530ec61d0c402921100bd49ce2b08124a4e3214c8a951f790a647da937c535020d1a564268694a4cb49941eb526d839245648d3820f04860c1c935c36f07ad49a61b7813ca4cf1b2c3e45265853e1c52931c40508b507560fd81d50cf5498640f84eea4bf012406a827324bb05d4042525b8c56112a92cc0d90976022292bc7b3048146ee02081c700f646ec12047ab80d6094c0e387aaa47f0adc39682b4a45f01ec8c0d1810ea5482620984110db148060c48852a3ff016c8a3915ca3f30f5c1ec829f23d31bd438a51e18faa1f223dfc27b0452031402082590f7d477606e8506867f0cfc09751cfa34248828c8c7090cb50cfe37e8338866f0cdc368833ea30b461422d51818e8e016a3aec0570eb9027e069809e8f5709e43d547bf80ce1efa3d1c0670f45457e033915e9683019c5a0469385121a4a8b3c0d3245d1cfe268873ea27305fc8b3477f85061dfa11fc06b047d43de0669208913b13348ee489980da47a244bc2872401223e26991809113019c8e74883809a43da440c17f247d21f60bf812090f705fc8f04879899647e2439c06723fd21be1409190827b01a409e407f80ce01fa120c06b048104fe034813e828301a40a0407b80ce01ea244c06d0911121e036848680fb019c03e424380d6090a245c06d09152106447884090cb223c4324809911e202242cc88f10b11cde44487369077222441d479791121e5a3b4c8890ed1214e44b91388e63225c398480d912e21ca3f9c89710191f9e3f987e68fa71fcc3e947bb8fe61eea3d4c7f30f511e263f987889067214c419481d90a620723c3c8530f0d21a6440886e90cf2204433481b9102206a405c8811015216e440885a8d9722743654861913a21a2428c89d10c11fc63f8887c909f1fc4428483f8fe220fa414c7f110511fe63f887f8909b213c43d4799909e1e6241ec87910991fd643c883c8fb721e43ed479190f21e4239ac8990e691e5644c87f48e7722643ca46cb91061b2a00ac73b00291cde39b80148e6b1cd400a47318e6200528e8c0c923a149561b9818705060eca8aec0e922b9494e0268110a367015c8d951218dde4482882c0732209441e0399106a1f7013487d50fd80e643f224cc07509310236037808c811301bc044421f80ae087a24dc0750935127e03a849e844f015c113422380ae088a110c0570441089602b8224849f01cc127424780e6091a124c0730491092e039824aa19f01cc867424d80e60932096c055025904ce02a8132826b015409a408780de021a042c06f0109022e037808a82630154098412f80aa04ba864c0712191053e038814e829b01c40a6415380e2054a861c0572185494614f91aa8f571eac12051d1a3a2016a8a5c19300aa452a903c5eb08ea481a927c6130065493612f924b8f9e1ee644087b8a2b7032c8ad4c37951e30da924c055032604b2923c27d019e0fa415a477f80d6061c1b9877f0279479639581aa8eb318ac224409f813e13342f38759112e1e2c40f81ab055e13ca89bc5f103791ec611791368eff090c3d8877e8fdf213c3f751378196003a3cfc287030e47943cf9136a48b0c34007479f8f3e22243f552438622032c0c5800e902b1fc440a4779912e1de23d1c27b018a44dc12a87a2a483019c0628259008201ea91fc0e5023d48f6017844ca4771cb40d55239839e48de14e922b80ae48aa91ac193017948ce018844ca463073c0ff47ad8f5a090a868c07321a1457e12c80c50f79027e06984cd013d)) (q (ReplayFast.packedGroup 6 0x23a69a6885e91af19847ff41d5918e230c47781d511720e5445688e3126a24c41ca92b5015a02ac03888e90272235c38586eb12720f8449f892f047a25bc2e9898c925f01cc0388f4d1e820c247a748d780e201bc9e98079004e00642d18113125e17c446b896580ea01bc2604939815e02b403a80730d9a1bb43758e4692371bac38c48e9a7ba23a20eac8ef072a230c0ea88e3256a24e448d8965130e24e41ca891b015a01cc0148071027225ec4c5823d1e9a3b5c186821f1e8125ee03a806f00e64a1c260867b09fa18343294965a56a02b4055807500de01cc014807112ca01e46e5823d13164f744bd813927a637346df8227061618346e7867d0d360f826e5c06f00e601c46e58139130f4f744bd498183d2188a497c07100de4f4c9e793c9061a24bc712497d8416488a4bcc65712cf167c9e149618722044249fcf5f1dbe0c347a54935815a00a410f49318b3a4f0a0eac1d50e4a25220eac8e3126a075449849178dea15b20eac395122e4f541c889670e4a258403a806f003201cc0388979127e261c09c834703aa373412b8f3a92c31c94039807112c1259e392807300e208f44b0c93f068e3d3409c8978926324d41ca89171302238c95a93dd0e3a24c44b0897d12ce04e49f249318e4a01cc0388ddd12f2261c09c823d1e9a0d3449849618e4a02b403a806f00e600a4038896112f201e409c8dcb27a608f411389870d3619e29f2c0ad00de00a4038807927c925ae392896aa7cb087c9e953e389fa17ea6eec07500e64a1c037802b003237729efc67f0e354f4e6e68dbf061a37227dcc8330a6d391e358867c9203396c722815b1b59238e4718901120d24d639289349bbb130c26084fd089524ee6ee8e4706e624ea480c72512013ebe2d085489f47216c3e74f9d85960bb2774c595267d396672a815b1b4924ee037807127a6391a497c15f1da1247e48f81e703da24ba48fc91f03d224ea720c1e91cb937760398e411bba056c0ae8e589bbb390403780731b5205646ee49178e4a245a76ac1e91da9238e1ca88e29dab01cc79b8ed306e63e8c1178fb89da73ebc77483111f3923e6300823d0ccd23be477872b1201238e0568029043e009c1b092b5003204449ef88ad27c6230c9ea802700320d8408880a1068202ac45e88c7116623a409c88e311f24f9c9f285a303764f3a47cc8b3003200a40388ed5041608ac47c8ed30c9608029f3c34100e24f947a485571e954f96188822b23354f8e2cc933ea7ab01d403893d4a7bf0d849f093df11854f8645688bd020623729efc8ad118e009c00c8361022202b4014821f06824ad49ee82cf00e222f447482ed02721f247128e3f0fba0c441bb53dd80ea01c42e053db890a19aa9ecc53927af0bb479cc7d310693cde037807300e2371c79b82551e714f5629085c2a7a74f3c1888e251da2057c6df52b581564ad29e8c63b0db14f3e03780711e4e38fc0af8dc8a79b08f41bc86671ebb21a43f14f2983d24d7a720c06f00e601c46e58f2902be390272ec6010c39391e03780711bc3378472349818e4e1c944c04de19eba39740ae8de0a7971f7c3eb4e479c8e3cb29e4c06f00e23cac6e6815f1c891d063a08894a78f143426053c5806e01748e68872a7871bbc3854dd582be05646ea4e479c8e057c6e74f5d82b2056c6d74de982ba37a2708cead1eba057470853c1852a075c11053bfa28e047a5d4c28f27710226025808897432ea45d0842317214ef60ee81df0db14eee03582790ec14ee60e78220a76f4d3c1cd80868e63071439853b58c62117a9d9c0e922dd4ec603684d310a54ebe143818f23194eb6195812ca757035c1328088a75306641c1814ca74f036c9d2c19501794e8e2df90d4a7430ffc15f539f851a0b029cec28d04c24e6e0e88246a7333e148239071272f065414883f707ad4e560179371218a044a9c9c7250e3a34e29c8d38f27221c7c3918d02a72336743968d06a71f1c9438e87291a094e3602a8570a717149c998538980a24a329c3c4a7094a36c29c2c38f03714bd697a8458a707037406a8db6a703013408b537f830a03a409e537d85220f5a937c04524dd4dee039829701791d9e23985350ece01729bcc0e501d236823b3c767020d4dde07d9122a6eb09540e491c8a6e7014401953718c1e4dbe37d86d8a6db09e40e3825304814dae35c82b8a6d3065c07a8134a2eb05fc8ba8122a6cf06641c1829707ad4d961c19106a6c71bc41ae870a858f035c04442bf858e029c15f5361a0160c2c77c535f8bfe18729aec5130aee14e29adc85110a946562ff9194a6b3149c2df411b81de053208ac11b003604529abc4350aa14d5629087d8a6a714842a45351853243f2436c5a32695216606c850a889f186c42c886c888b111400f844ea69f0364044534d8fa60baa9a5c5210a954d26290854ea68f1bf42b953458dfa0cea9a1c51f0a994d0621d8550a67f147c2a5533d85a20c1299dc43d0c594ce688a91aea66f20bc3f053358c0e19d2999c4930b794cc60a385bea65f01a403693170a2a210c4178538a65b0a5c1ee532b8a4216f2994c6cf0b7906b60d981ad01794c9e14f86aca64b040c0b15323859a0de2990c1d104914c7e036806b26354c761df8718a6371804335531989c21ab298bc5150b714c564019187227a46340058210a62701b426a8852a623) (q (ReplayFast.packedGroup 6 0x17d2a3dc0b3014651e695c8393058151dea3b8ec308ea3b02a3bc46f08da3b2aa38d471205251d61fc8836a8e3118c05a80b3014614342fa83fd2571517e2ab88dea117158446f5029a05211bc236908aa053421423a90829257008400b83972051072e49594070396517c23794710be951ce0e4889aa8e35174847546f83da0bcca35cfa30c455166a2c8fdea3070a048c1546984564512a2fd4071256072ca2f5181a8c6032c02b8fa51bee00ec12c918110e5518e150822f2859517e843941fa8ba17d285fd41f217d5176010801705fe05cc088544d871a053284bc27b038a096484b50b38146005ca265097968201fc22a87532342084282ec021002e0442814c39b0221407634d87169f230fe495c4f8f8042005ca2f870928b920de05980a30589158e05980a328c20af20e5d4071256072c23494190b2a168c2ba90871206237c3708703111a222c88d88370ac60bfc17688ba8397501ca3181cb12553c8e39488c89e333e342368f8e8397072c78c846d039a42cc2f88f909e3342bc0e6c5472831072e02b80550042005c06481cb215e421c8128f1f0a8e05fc08b81130602055ca008fe2839703242ba846300ae01542368f23283216542d1854711be227c4818f1920fe407422b84530dc21574381888b03960734143827b212e4b1482e4f238192015c02a8021002e42cc79190290a8e05fc92d81131fd2055ca00d28123cd4876231865a8f7f02c405181bb037e055c0b883e30f7e386a767c0a324393b3602b90231d9311d48104ec59fc211d47ef4ebda862015c7428463004a005c224862b28b239ca495c92b1d89399e7258e6102f251a46d9492ba8c6118c73393fd08d211b475c892b1cee3a2e31594009257015c743822b1255399e231846908de11b402b80551d9e3b347458e391d7a17c473380c928da128c25a946b1d92394c2688409287a16cc2de84870a82204492d874723ce39eaa36c0b501461422a35c0e902fe032425184b509763b246dd84d11e63056c798546982b622a20e6c17f0ebe1d843c8913d02fe0854183836b07c606aa0e5c1cd03961b2aa33c801230e43b48c680090241519623193fca8c7177ca0354618042005ca2fc391072a0442a2ec2ff06d9516e32e865b0c0a18b2a2cc22b115d515e1439202a60b18ac98254558e3a2422a29c0b1014606faa28d083289f11a483d525b804a005c92d540fa81a503aa26c1770109512e0588021002e05b4678838b0231512681c8255208d3cc6033803700fa1d4c3a7874722e6214c02d8209023d374e6e98f3102ba37926e9c15f02b2374a2b1c6c90d86158aa23c76d023d511684988971ec5510e4508852a883124c33a543f8812121a9d9c185276550f60588021029e0e3c891543b85fe0e541b3543983da188a4c7c727131d50de0098005260550d62ff861aa86711b42389076a86311b42388eb4a85f11b48434ee78ab23b9a97bc40525ed50b602b942b9f4a08cc7fc456f8dde15baa14d26705d5509e0f5942591d24d7aa11d1e3056d508616581eb0bfe4d7c373913e8adf015428f856e9dff502c77f541fa57241aaa0ec0550ae2237aa0dc6f10e15506601080170226505e1cc8116a82b02c40519413837e0e540dd54119e7246baa07c0571fea08cc7d0540d845e08ac7db540b845e22baa04c8bf115e0d1445d540791fa1cac475540584563f22a01c22f208d500600b802304024ffe1cb81fea7fb02d4051850ca7f7015c02a83c5066d484e3a4880108da484a97ec18125f91cce3998210a7f31b4c36b81e0a7ef10142338458a7eb07149f9c289042147ce27791f310454fc6306867ca7df26e44d1835113394fb605c80a9037d4fae25c93e9881e12628a8c18107ce45429f3c0e702ba04fa9f2c6f70e2d4f6613f80c523194f4e0ed821ea79f16d40a04125830a03a409253c9831a1d829a8c4170db14d3605180a1081e013c019523d8502085267fc443009a18b2678c16d0235255e0db895699db13843368417093533762ca8c958a3e15a24a9c1ad0bed252643087c8928b1b7c37086e30d861afc39387250e52251443887e712924abc1cf8953192a373c1df8c8b18de4d6409b8376992b4abc1cf8cf118ea4d641e6813706ee327a4a9d2af23d20e7c4a98cff18ea1a6c1e68d01193e0dd41bb823d02722fdc1cd8b0e92a74abc8f4839f1b9e0efc6498c6f0d360dd41bb8c95047a04e45f2839b160925164a28c8f1b9e33e24a2c945129332246e78cec928b4abc8f4867f053e48f44a98dcf0792324c4a489450d4a1a6c05e8c95036e19942428c8312af14042fb4953a47a4abc8f4829f0cfe254c67f895718ea1a9434d83d5079a02f46808c9f0cca199c2428483047a33745fb85010102130291ed1e90cfe4abc9a683c519fe33c434d92e3247a34029a6d1e90cfe324c645869b25c6325491ec4830cc93ffe3e988950e053d3e50889b102062a2a7a6c055025e009c05e4f4b80ae088401480bc9e831bcc38a4f3b8a3e3b7e37e86d89daf1094723c6010c351b0636086c327b1373e37b83c50e31372e29385729b7f14842f885bf25c24d2a4c6c19526f5262e303928726a219d24c3c4930985207640e885c889f1804227866492f71a04301866492df006c91e493f8096023249cd00308d2401249ac68111f524be7f990070cc2403a477c6010c3a) (ReplayFast.packedGroup 6 0x15c495853b2166158c45a8fa51bee09647fc409f813e00f40e687bf039602c447589930bbe17c471380c9030638ac7538e3520ba0c0c1c58397280a33c485988931eb2056c7054e358192005c011815707360e6444981fb280938ae06485df016602c402a8f8f1c6643a47158e6725723a64117887b1126480c758830702ae0f5c1c58e349ccf0fe41f68e9911ca3ac271ac0a3002e02146d980551c6643a406480b325720e7474c822f1126480c0ad8eb106fa392a715c0551c6643a406480b301620e4c1c692b91d3208bc43d9203060e0f5c7584e278166008400b80231cc23e14384853b1ee20bfc495822b022242cc2b18157071e50ec6f28f7f048e0c1c3d18f7a932702d476788eb813e11c40e687bf21063b0429d945891cb0c4443d4893a502016a29dc709060251841b6451784b201fa04fc1cd013e1efc0e590771d6a145c29d880b28ba3e32405c19d0bed14ee8558709099a033423185af0aa614ec78c85e711d514ee02b901700aa3c5c05880a3037e06ec1fa81652889145e04f81cd0f7e138c83b857508ee1c2440589031122264a0e6c46d08d2072c04f87bf08c602d40518e27039a5144286856109ae145a0e6c1cb08c61efc04f846908da389c2b084d7016a028c28b850d1d72027c234846303961efc713856111be224c0e6451791be06342ba85df0b3a165448188d913262234416853b0a2e145409085d7109e1dda449c57500aa1be42b985430e12239448188331126264a713c0551e0a25ce384897192061c9447e48e58aea008400b81170b5a236417c8e670df214ec28886d8839b1c2490e409f8f7e23943848463004a005c0e684470a8e072c04f80b501460154713846d0a1238d42b089730e4a25c2713c01708c600940e687bf11ca1c24223854100aa15cc37e836900aa1efc2318025002e073422385410ae61bf4472898f8e120e441b541cd8f7e07343df88e50396027c4c78f971c4e15840c684d700ae51d47158ebd097612e47438e9d260a3b1a75ec0571b6e369c6d584b5260a36d2715c4d70946389c0c6870928ea38ac25a80c100ce15840c684d708c6197432d862b0c5e3af402b94851cd208cc4574ebd80ae39fc74d8e6d111e48a48f34e2b9d7e3a72713c4a309ae02cc02a8e35097617c46cf8e27030638ac7c88e2e9c570154060803700ae38ac00b8023045e09ec84b8b411d7a38a27cbc98f013e118c0e580551f2e15849fe8e349f2f263c0e5809f09ae2394231805700aa4ff471a8e87031a3e5c6db84b91d8e4b3c74e930580da5212967c0b301460fe49674f9788c64ff42518ebf28ea3a7275fc0c1006e015c7438017004608bc13d9097168239dc75ec2511d5318ac0ff498f88da027a453c39b03711cf639e84f283e71c24231865c813f23943df81cb114e3aa47608709013e13b44c7409fa1d21c2402a8e33031a133406680571d0a118c04f8f97231a1e5c8d0865d0c3218ac739803b045607140f99139041e0b94730830706220d9c1fa8eb0813f118c9828e611d7a015471990e9031a033402b8e850946027c6d984b91d7e16f49d885210e86496c8f38e72813f015471990e9031a13340668067006e1d7c5a08791013e06ac74c83e3106d4c162d990e90e120154719818d099a033423180b101464c143b1884f0bae154c2d685410b7e0feca0ac16903714c16051801700ce01b40348db31d7e392c0b384b9010d43a602b8e8504f60a1c74c8eb107e620da7cbc0b500ce01b46d993eb1d7d3aa60e687be9ccf015436986cd0ae5229e47287bf0396118c75481cd0be202c405180250042005c73088a7276e111c6d985a31cce23547cb88a9029a01e41c688b49f2f0e541cc836c914f015471980c9031a015c74285df0162128c25a84bb1d7e36cc03684d3006e229c7258f9725ba055c9484f978192015471980571d0a02cc051836f07120e341be82c31d623a6418892f8914f03244534ea98f7e118c47280b50146141c0e684b521d215042de84bb287a505473348e588c61efc0e580b50146015401280171f2e4c1422384a3096a12ec4728ea71e0e4204705818d09a63aa42865419906a1f4c1794ea98182015c80280551e0e17c47c2944b114e3d62472c8e5260a5062472cf9708c6009400b9305088e12d40e580551c623aa42b088df25c650f447285b51c894c167cb84630f7e072c02a85471d4e38c42b09304a80717c49fe5305816a028c46f8ee90a1940a6753846d1d553e5e3df8f97039a3aaa7cbc46d0f7e073475349938e061c74392894513253cc636b86d10ae538de237847320ed229e0748f308f7f072ca388e3728ee40a49c6805528063b343df84751e36417c2ab94808f7f3b3402a8023216e418478e8471099a08bc13d90ad260a3b142f987bf1f2e179c4539138a8074e3402b805508de11b48138f212906419a71bc05528065194a43846f2912507c71b54898396521c2b09471280651942379489271a507ca408e9ea913015ca0f8e88a90f500ca328057290e507c7425487a806519402a9487283e38caa43d47128065194a43941f1d31521e11781cb280651949c6947f283e3b0aa42c0cb045e09ec429916f0e86000c02d5403a8e2072c9c6805700aa500c8428f0b20164134a41c561290308bc494540383964e3402b805508de3c1c802940328ff155c494547d87f6)))) (q (q (ReplayFast.packedGroup 6 0x3b847868183034e057c0ac8dc302de3b62084c09f113e1d0c3b6802501ca04247c3820d831a15840904109813e03943a1876d0e8a00e4012805710fa22040bf84510ac2114c39a900d041a214a012c463016a028c20e802509ca0424a1991f121050426272809f00aa009478380e500ae401420e803908c6005c0119403210603342b187430eca479c0848fc88ac7009404f80551e0e0394231841d09ca500c84180cd210e063426685d1073e067405180170eda1de408f83070e764e641b78563071e0e347ac808526fe0574705473b80ae4014117827b2885174602a8f0700ae401419b9071050e0c44451916a89cb01540128f07210a4e34a2f9086804b107404f810108c602d40518055004a005c3aa85d109ca1cec8308efd08ea417c3b48507088e1124774862b20c624aca3f47698eb2380c06080571ff2128c3b4874523ce3a2c7de47698182015477e80e500ae3fe401c80210ea2450403e807f1152055c0ae892b1f7a3d4c12b8993206645149d4831120a11cee27284630ba2107404f80390146009400b876901ca22943ac8ecd045e09ec8ad87430e8a45648a0873b11523b140e282110c5e3714225861903e2094492e4dc59b8a10f432b4dc58146009400b8087088e055c6fb48d5804a005c25a90d52696111a452c76901ca032c3aa803908c62354766822f22b61d0c3a2876d0ea2450439d88a91d8a229470c84751c3522960e28025002e229412c84a303e2186422448d5816a028c28488d51d1624aa46ac4b509460394065803900b61d0c3a2876d0ea24504454918104f62354452c02300fa01fc0ae851704a209544528f3d26ca3ec246ace1d1c2e06349d848a9802e008c084d25b0c56080429982e502111da6065803908c6015c02a801700463bdc78e822f08ea3c6c02d87450ea21d646e2946d094601fc12882591d523bb23acc0a3002e12ec9db44e5813e10743aa84630ba249dc495803900aa1d64066805b0e861db4272940b1dfa039497390510ed20c1c8bd906289cb118c93b87550072015c02a8ef71ff2039402a80571dee033444f892b00b61d0c3b688a9202209f40c5885309ca132446a91810972407a454c05500ae3bdc3b48307023e063481248a580aa3bb47e880e525cd1da605980b101460fd49c283d68eb3107423194030eaa015c810940b20bd174604f841d0ba2107c38489030202118c3ac83f50ed216b495794548ed3153c367871928a91d6620e809f0ba2107c3848f2312051746a328463280651f43aa80b30162015c02a875920b6032c3b48f1d204603948ad827b0e861db43bc92e7213a158c85d8f67031201a48ae885302420c1c2e883d706de05023b4c05700aa11cc78b901701ca456c3a1876d00aa3c5c02b901725ce424c2b190af1ec6062496047598be2514a3aac0b321b9107e20f847508e642aa20fd0ad08e242da20ec09f11523e1420f8f7f259e015477280e500ae3ddc01c8463004a005c6f2806701821d543ac875300f601f412884a30ed23dc48f381c50e8a1cd48a0841d020e3e3429984468ed3015477280571eee02cc0518017004607ec15e835b07e622fc1888f888eb31d546f280c100aa3b9407280571eee00e423187470ed245cc8f3810725ce3dc42998f8924b64b147c684711f291d566f280c100aa3b9407280571eee00e405980b1014600840ab8dd3029a0dbc3ac8f8903160a1c18892e724061dd411587ef1ee20ecc1f182bd04a209843aa8f7a8eb30084058814d06de02cc05183f327523dec8eb875580ae3ddc0e482810182019c2318025002e47243d787b30e8e1cdc3aa91e710e63dc4251841d0eb23e3220fc09f00aa22a477280e500ae3ddc058802122b609ec3a191a70eda4b9c7c4841f02ae22946f28dd3275205347bd836f26e9229604f88a9083e055c02b8f7722b61d2c3e2827b045e032c0518017010a094491f441f80aa3b9407280571eee456c3a187450e7645043a880cb0072118c08381050a660b9470a8f951c4e3e34210841f00fa22d46f28f7b23a63dc4398806d114a12dc7c94e27804a005c22384a3097601f46f24e1580ae3ddc11780cb08c602cc0518025002e008c27184711e32496c223844b1ee2128c30c81c500fa07c46f2825104a602147bd838f048d37de29981069327008413d8287050241449d49032915322a42fb940682df02c40518021002e05bca26808491530154454817f03063c7a454c463016a028c454850c9257518ca1688eb84563ef2454c09f019200e44c9878f0e8e016c49588eb115202cc051801700460e6c1cc82c103f63852495c09f019200e43c787470f1a1d4423180b5014624ac6fb922500f93856a31942d23ce3ef26fbc0b300ae382c6fb915b1f22380a495c0b30162028c02b802102ae057c6e98df7029a456c1c4838d1255264e2ef809f019202cc05880a30042069c0d5815702be0f8c4758dd3029a0e341be8e1507d224ae15e8e0291d7055c0518017010e12ec25b80a302ae005c0428159019200e4058805700aa00841358273071a05347b28f3d1ea23d8c7a38edd080e479c07288b50e89224e0af8892916b01ac0e487349127030c03e47bf807e05740834563816200840b4837d029914ee0af929085871b4c2a741cd8b6216bc28f854e839702cc05183ef04c60b0a04fc7bf00ae073404f90051d0a) (ReplayFast.packedGroup 6 0x1122980c6f90db14bfe29092e980a201342a752e785b21bc436c52e590b63ca276bc4251dae3ee67dc885c969f07b40f58b4ea5af0d1417552cf80a2112a723c4271c8e20c429b52c181aa0212956cdb3252315846dd528fa7ae14fa940c5611b3d49760f58b5ea4b71bc41af833887a3109c30d414982920f44923c5bf248b1b3c38c523d8f9e216c9af522f85961b9c365522585960baa5e5c6fb067920761a78bca8c431bac38a44b1896220743104e4790b6391a90ec0490119484e20a9350a40f07ac5ab520380f212c28fbc0df057947ce27080bca3c31b3c2df4b13862a47847ce4b1196221ca45894b4990ba217c3e9883316920bc28e9c4dd0be52d26364853c96232d243918b10a34b446c7d851818a5e052c2df517b83d64d7a8b3c4dd0935456e1e691538dee1c628a2c42722011e063c093169d7f1bd436c4d9d89ba14326cdc1a31565364e37c86489afb128426e84c49acb01d401981111d7d358607781109aa34b842fa4cf5886a04442a74cf399ea1c8c38e8cf299eb33d43948d7c9a9f353c39587251aa1353e6a787271ac1354e6a9871f0e3a35826a9cd630e4a3592673cce70e3e1c846a74ce79ac61cac6a94ce599ce1c8c6724ce799ce1ca46b24d8f9b36364c38f871d1b1d364e6cd8d910e4a364a6cdc7210e561c9c6ce4d8d8e3e363267dc7210e56366a62fccfb18ba1c7c62f4cfb8e421cac6334cf999f21cb4394872f1b1d33e667d87270e4a33e267dcd030e5633ea7bbd1450e523dda8a2cc690e46310a88ac02f003e045a882c01f040143a60169122a19f105c25050bf8dde15a285ed11524f942d6419885ca15f138414c90aea1670a6438d50af849e00c425050ad832e03d40a750ab83c618b284bc88d223620b417686c90a71422e06e850ca0e3180471a4d599aba1a1c6ac505d8d061a3c6ad5033820626ea816c52b0db12c4e38e8b12a04b040c4d1501f81a647da3c0c78126494046991911523593e5e7cb8ce70e3e338a7cbc7230e5a358a682c72d18a518ce22b863299fb33f4396872f1f2d33f667e87210e3e33e267ecd050e5633f2680c425220530fe61f872d0e5e317261fcc3f0e56310267bccf70e5e1cb46c54cf799ee1cac6804fd1886e18b27d8c3471f393e960c880bc98cb319438f872518d1360e6c1871f1b013e5e6c8872319f13e4e08189ae9f1f0d1c1a989c09f1b506429f4ce58e3a33927c4c1d7052a093a632cc670e3a31927c3c5830aee299a7bfc72b1ab93dee38e8a1a9eef1c746224f71832206ea7b3c0cd23e53d9602892e49ec7030c94747ad830e1eb27a8c0cd240d380e2348e028ed303243b44451818611427a3c0cd24253cf611892449e6b019c9ec4f2381a64daa790c0c9034d3c7e0c693009e370a0c98447b184f61ec278bc4cf22cd1cfe066873e9e13036c96b47bf81ce1efa28bc0410a2d3c1e118940c9e0b06249e74eff89b24ed277cc291274d3bb601f92fe9dcb031c956423f850608fa44ec0d11139226626888989dc30a148d24889806e22224c9c0511325224e01f88929dbb0a4c86e4ecf832604ba66ec6f519b93b3607a92e890e7030443947358c7a1cd22b7c5990add3b1614a90ce9d7f103c2a74ebd8c621cca75ac7490f2217a40d34eb1828e1702754c06900d64c8a74ec0a701520924018849a9d1707b412f4e87836a17da733c1cf043d38d60f5861c9c571bac713c5a30e1519a6036806b0d6e19a2710c72b127938761e293e49c370a3c11247ff8ffe000400692f49c33035492e4e17839e088a70ac0cb0e65380e202803d04620c3403087430ff6456422d809d042537de36b833c9bd31d0c02e4dd7a28e01726e2c40508b9370e06c808a9a6b094c9234d2f89c20a6433886ac8e6750dc3994d29839248f257ec6f50a4e15a2577c04d023105be0b78de91e692b9e5738d2f0d0234d2573c6870d0634a2570c427084a2e3a44fc037113d2b660e28287041d264e13089738c5624ae0e881fe91d714842df48d58c2200ca454c3e107120f7a452c1d72209228e315805104ce07fa44fc0c1245d1e5ea15822f11d51da60c2915322b91d96064805a8eb30f7496683d68eab184c24886748e771cec3aa8ae703d62bba3aac1e703d22bf239dcad715c207b456c46ab839e089a354c6a901761aaa39ac6cd0da6076c398c28f044117460258084816b0e4c0dc409f8c624fca012c055016a015c04f802508de3be42368f2128f63bfa2b1c74300b514ee3a9879703e113960b38086813f027c05ac9730169114e28a853688a300fc29d441da3921ecc9dd4109860e4d9a059c5310db1027ea03802508da11bc04f80b50bf602cc3aa90668167015ca059026813f501c04f802501ca0424059416f82be05646eb40b388c600942378469016a027c08090b511aa1d64a3e802508da027c01c846f08c602cc02b902d1c4242f485f80670812456c3a187450e6245044548fea82131584a0e40b5816a016445740b5804a11b402b80b50212514480491e71d163f2a084c09f016a009423480b30146015c084900322b651e48224109813e00e405a805b28f63a2ca0740b58e861db4012846d013e015405a8f0901ca083484640b5821200942378463016a028c02a816f23e23c2a0b7c463004a11bc05a80a323e200949c6908b211d0426a0387490f22027c02a85df0212)) (q (ReplayFast.packedGroup 6 0xc49ca51498516452297cc18125f149b6140926ca8030324a0051858c62461404f554b82fe547aaa4c471007a01723d0c7a10e92016c0028210a5eb3d1c23690ed10fa004400192f4aa8f013c87f8112aa8b1bac38a829f1235550e37986a70e2d550609c85b6aa7f040c8d7553d809e111aa9dc0dd235554e60db9534aa6f1c64a9ac3c9078e02f28d4c0a7235154ce33b8ec50c9154c60378075098554be094833caa5b134c2da943e85af540416b552b8d9e1b4407f55298ef61d12323c6470db1545628a853ca9eb0e9450e5471809e045a294c19502f110662948418a8a71bf4a38544ba8965454a2994f4aa43277439089d0864f0c9c36c425b847a096a616cc2d0af6161c66650e9809a07ea4a4c9490ccd40d61b68fb69f7f10f42624fb58866148c2a74fb39be23efc12a8fb29bf740c47d682591bf5381687482469bff01d4a904df39be640d470282571f8137ce6f9825304b237fa6f9cdf304aa3ed25edc3a7074a2f6aa71d5011dbd05160a294e2aa4f0a341254edf8a4e3b7aa3fc28d048d410e052947e9f8b065c0974e07a086381c12c8fc4aa4b40b495f55238e3a5472891c19922454c36016930caa43103c019551daa3a286a9dad3b5141d547e0728120aa3b0d4c4ee551b8cc2090220ac4150931544e19e8339033604ba81cd03708d240e2a3bd51305ae51daa8cd04d045e402aa8bc29b04415456a298a028d670a7c35953b38ac24ecaa89c2d11dbd42461b989c2867f0cfc19b5059a0b211a482f508fa0e6423c3889090aa23050c2df550f8df6540436c4c6b874a31aaa7cc03900b9507643086669e0f53e47838fa085c35074170550d83ce08e2a85c1e72359542619e950781f21b62816c0a7014a0f7216bc6fd20590b5616a82d70065540616d9500a4b3012c92c431d863a1b62a82c5670aca1b62a81c0a701521acaa7cc23329f1540616e8032924b009449254ff853a0882a7eca650b0a29aa634c6fd0a560b7436c4c458dae0ce240eca61188a20746344c4586a23112a31c3a1149117262e48aa70ba62a627c3cf8728c553ee55885c7154953e67838ff4a9ef0b8c36c544b9432512c52f54f586aa26faa79ca5f14660d244ed54f182564d1aa77c9c1137d53ae37894eaa9db03c407986d8a9d70b7419c54e9869e2982636c2cd059631b2a73c1bf02f153961a789d08f5b07243d654e38a5e16faa70c5190b71537e37f8cf8a9bb1c9486354db952a29dc2bc8aa4a9b3293c525857914a1535e543857b152d5356296849aa9a72a5438f8a909aef1c7c56a4c4b98aa16046254d399aee160469c54cfa99e1cb43918ad2a99f297438f8a60a997532c5494c0b8b0e2a125fecbfd0b0e15ec5ff4bfd981616045fe4c2d9996160466f4bf7985a1c8c38f8bf6985b30b43968bfa9f2f3e5ca67857929a32a943918a50a99f29cc38f8a76a99b344438f8d14a99729d42bc8aa2a99352a452f54c7a8d60baaa62c34513b51b864a287028dbb1b743708d76a9871b743718c96a98313f42f954bf8dfe197244fc259113d52f605380a507bd52ee392871d15a535a628a85131ad12ebe2898baea9730b2ca4854b78e4a1ca452e4ce98a2a144c6744b5383d62d4aa5ac72d14e518ce3408632a96706d42fa54b195aa52be38f8ad0a95b13f42d653e38b4e4f8aa55c425130152a63968ad0a94f140427c80bc96db2db450846c38d861872a52c6f90db2235630788d4a94710bc2a74d07806207fa40ec81d1a0d52862949370a92b44fc9af50c1a92a4302a4fd0b508a55276886945c883b09e420e542985960d1ca144d978e562afa6c1cd830e421cac6cb549b9e7214f292ec1ed24b9526621384251a114fce2128a7296ab502c9f9484183d62d52374c2cb0dd22102a07c73709aa2044243525da4ba2f622e4c5c90b962a5a4e0d40f06860d3c4e054978c02199aa4ace5d0f76217aa49c1e9137d52460f688eea91f180c3738681291b082c31a548b891a1702a44c4e124261282a43c0310a61520e85a8622a9031bcc98e4d7b808e045a6a4c72d1af133ee3968ab88b0735246bd8cfb0b0634e2a31d46314c95196a328a6aa8ff02e4283547b8cfe1882a3bc52921a551d607c8130a8e314a436c546da2821ff2a32c5791531518e2be8a84a5af0b2c0f392d6a8571c9ca155461a81a2aeaa2fc6f52639160e28a84850b0610842738537095a206c418545d8a2a16daa2cc01d0062111a9b7c60526dd51562c2858714d5514e1a883531389514655d8a750b062a4aa25c34f13b54f1e0378075014202bc9e35445804a233aa21ca770e3a29d2921cf0b201641348398287248550f60978336a8771bac98e5437893a50b62708620a8571c9462e541f8dc61b846174c45988a0d545b5541d8afe162453342e194d6160454c42df85be0b840195419850e51a2a07ca1f068a2712a06c72b15a1502e397872b14b935f66be84c2a80b130c06c850ca7fb0a3412453f395724f663968a54a7af1c9455c5143a286069a9e7c43d276f103c24d53b5868e28aa9d3c71f27331c8455c538583ce0baa888c4e922214dfe87581faa17f103c24f48e98a3e42fa361c6c311d14dd60238084a40f07b490350bf8b3242fa9b5c02f003e04429a8c6fb0c221b62991c0d701094c2636986cf26112db61a3835316d92d560f68b54a613086c3245305809e) (q (ReplayFast.packedGroup 6 0x2acc4e890c127b207ac1ad53d9a1824f641adca0f06ba0d6c67c53d99572573c55b869b1c3a4f62ae7d5c3156643041a08e5d10be1f4c8d68a3f15720e249ec50c1ab862acc4e890c1141e07acae78ab71cba217c3e995d11456574c1a78dcf14a9574e55989d1141e07ac55c91ad147e0e341c489f103fa0afc52a82af1f6d57460f58345059623baae6d5cd0c91573e9eb95af157557369e983290db143064e88ab92b862accae6869b156e0e4452a838b072e28fc4f881e9047a4302ae6d3d70c422aea9e9c29b27a53cee19c833d0336542479d812eab972ae41b093d8ab931bcc34d87149fbf11bc7ef5275803a49d2adfd5bf1571571e023808cab8b1a6c70e55c39572192cadfc725157556f621e854885af0b5c01955af8d361882ad2c527082948fe10582cf0629478e2f381a8a1f3032c13c875e97db38e411991e2979f2fb45e781eb16993cbe28f933f0a92013c87c4f2b9dd21654027854898633cbc618815d1e551f0612c80c523421f0491f555781de03cc2df555186123af28afc073053254ea797c15f186137260af81591b913af61438212988b1b3c6224ea18536087a74cc4d91d793996060805e9caf1c643544e538532093a728c6e7041655426f1c5f301ba17d26e8cdd102ba05646f14dd19ba2057c7974ddf9bbe36ca6e6cdcd1b4d38ee6dc8e5102b639926efce6102b6392a6e6ce3f02b6395a618cddf02b237325f1c467080a072426c9184977f1c945df453b8a7630c40f38be28a7707ac0f48bcc8083010412c853b0a2d38e601d95be9c6700ec02e43018602220a3e1c7910f8538be98681109c5b0894110832503b53896074812090fb21f44dd4a7ba9da044243ec71f136d202e9de82468e8306641c192dc841305fcaab40eb81d606741ca85f50b4656920f9d2d1080103ae0ce85f5101656bc23195bd1dd207cc1cf815b02be0f8c2ef85750b4615041048e4b1ca6060c26b87411c4a1584075474180aa066cac5812f06420cbc19583330782009c00d802f2a12529c31284488413057c7e28209030605fc71c42099f8a055c0af8741041238e426b8e328413066401b815f02ae030c1f181ab0f1e1d1c8b9805b041238bc2de887d096a038c53d814d00f20e344f647419f8a00dc06183e31c5a1d040d5878f0e8e016c717c199041216f425a840f07de3d9471785611d3208cc7394e2f9d4208cc73d474183320f8c10485bd096a103c9db83ef1eca38bc714823322be568c3a04e2d83323f141cf80c300ce0f8c0758e39041216cc2de85d7096a4edc41e83ef0ebe38bc13c874184fe38b43388e3a84130e240a840eb806e030c03381ab15461e3c3c5874722e6214c02d81210246082407586e3069a1c0c3a08314ab7b0674ade55898c565622ae0d3bd220d478e8f182b483e70674ade880b033a07cc20080df0726057c0ad80c300ee019c1f185df2b823784725818103561e2c72984d710a609dc16055c1833a17d40ce880b2b5e118c0f98389072610040ab85412b82570c0a681530b7a12d4ad955c381be118c00d802f089212d48f592dcab83055c40595af08c606740f98401071210f4ae095b325b9570606f8e4389ba14220f9c19d0bea177c40595af0a82151c721815707260e240f94e4d84fa45320f9c5410b4639340f953a38c7a1b62726c43d0c4a118cad992dd029a13749db802d01f6142436c80a7048e559c31f865a9c87056c0af80c300ee067472993a31bc239340c183e303561e2c9d8827d07f2390a76dc1811db556fe119805aab5f0674ad795bd8a8e17d2addc5590b1556e620484d108b556de01b805cab6356d453a55afab62152c2d095af2b6b1c9453955b3814a02e428455b1833a15042fa55af833a29d42d185f4a76f13749db55ad80f227eaad3c01b2b4d56ae1678376ab53014401984332b111eae6d58da50f5636a2ad3c02f089156964dc8725136d470e0bf91c3023d568e035827904a61ef2ad0c2790571567e0e2821096671fe43ab4b0396062b7c1058b32ab3b075c14a821eab3755ec11280f9016e04b27e2c0f51f89566600680131135565e52881a31355565639a8ba90c59564e26d8698ab23124c2e1558f81da04c2ac6c29d0449562e0cd8132a3a7474c2de46c382063e7235fc6bf0d85508e065942300bd48ce0289233040556260288202ab0f175c09f877b109149f633b823b24f956161e18400ab0701446ff4859896e2162ac0c5b51e85385613d8e14a2ef064403880dd22ed55fe0c8814ca45b034c9165155832a4552abec16b029d55ee0ed8222aaf307ec1c59106aaef00e40738159019255d609f952900b955ce186823124414fde26b93f6aae315649fb556f80e60a5405e556d89a2102422c556b81ce05f409f52ab88e612a495541df8496091c0ef86749e43178c0c18f208ecf00e43b35273831a49ca357c6710d5d55a606c84dd096e021c00f8498aacf181c33b4807905a201a839c31120e555969ae91aeaac73e749aecf3926b955861cf87189baf032c02f48818192220401c8dd6aabf0a1c1d9555d89b207148c2555b8ce2126aaacc1392395555e06481a5233e0172aaac6d50d9a0cf2aa9c56125e9554616783a10629553e161862c9e8f132c7a34f2384fe3c8a78dc1871e351ec618687b0a15f19c48574517818a145a776c0c31dd955360768ecea72b) (ReplayFast.packedGroup 6 0x34008916b051609fc1428daf1b5636a41e19630ad2702dc9154dc59b8a36c2848c38721215a2e69a968aad233694119968bad1636aab47c55527ee176c41e880090eb11f443a845aa29345246d5568d8ac2117a78dcf1b1b5147c623f91f0a2730c1cace8da9050a01ac05b821f039e3694b329138ad1303246d7817b016e5a24183830b1cce56741128dad1b4a36a432082331b6636f46d584d92c861d1c719846d1f2236dab44c0c91b5e5a146d282331b565a2c6de96891b655a2e05280b72c495a260bd828b09b24a44a33917500d65a1e0068da908c218bc9e05685819236bc05b8e67277236cc37d86411b7a0a2c26c8dbb0e2e1c442b0890b22e95a0e8ae8da0ad0338e46d2567fab3a01ac6d4567d84c20b023aec0e900d205ec05b875cacf70c1c10f43cba2560f2c9ce5679819a47d2b3bd2911b3d59d613c96551b5559ce13e828b1b5636f406f84df241559c61478ba9044a59046d255ed819a57b2203c4c9080e1222b37c009023d59b61499625a5424eee1c982c48fe318bc3f88db7052a36a41478dab053a36f413b80bb014e4eecb21884d230e599c34c86611b6a36cc22f846108c61014b128508acd70fa40d547f1852a36a4035828f1b560a746de827701a6133c35c87630fe259a634b96678e2236ea93cc009001649e2092c2150ee6049280fc6b9203d599626d8dbaab3f08acacf566384ea094c1198b50acc30fa4429878b0ec21fbc183832325fa49546cf836f1b4245acb1080e32c8d597e0bf81812cbb367cb2dc32f1b5d541e07b9506acb3037cb2bd6531b6d595606f8db72ca636cc06d8da301be36dc05f929125e9594e2668dbaaca304b46cf564f8aa61584b1a52ef831a06240c18d9f1b424bbc6d1564d8eda5934183832f0246367ab26c6412185436626690d8ac97197c12743b58e1a0c1c1b783cd1b5e0f9c1da564986de591e0ab814cac8b060413e8852a2a30f9c0c0806b05061d7c8a887ed02ae49541d98da106de0532b21c06b0506463290fc27b050236ac90f8da8ac8308d41158dad0646369ab1fc2370e6a36aa9b9d20926e558f602b8e3900b6369401a81cf007a00cc9048db0ac770f940c58dad0646367ab1ccdab0466034c13f86b927820adc1298da88bcb179427a5637a70611b4119803b101958d609a8d9eac67135c6dd55a186de0f8243ac4051b612036066805e8f8f58a46d381cf01a6203440f87f10f8e21d48c3884d09b211b427a85e50c5e4f049dc8da905364eec6d7818b1b3e568411183231b59568611b83e52b41179623684d910f2117c2f285cd1b7558c614a91bca8e701aca39562f860e58b66d493671b411e863d087911e7a06946cf81570ac60c246d7962b00d601a46d48da101ea4ea2b15c85311361d0c0028764a6f701ac0368da91b6a13749bd4563842645b48ac80010ac558a60698289045e589e2368e98a76f12d49db5625896a36c2b11c18f1b7553f6ace8da88bcb003413f86b901a6132c3b188290bca13d2a31d3c11b5117962f28dbaa6734ce46d1924928ab03d4a28cda127a306246dd533982fa3b346d050b1830636ea5fdd33921e92fbe31f93d097d311a423690b097cf51445eed4fd28aa16245444901986224025edcbdb17ba2fa41d78bfa97b72f6c5f383a117dd2986a7a946314c153d6a7a8a348c6f17fc31b562181920692b0fd03315295876b0e8e8d1b520964735561da83a36ac06587aaac3727ac4cd810313bd4e1e9c38eb89d8f586c76384a91b6d586e25584a51b694f1606093c48233011c08c5619860e3b82b0bc04f023158560c99198ac2726fc4e5810313315846066847509ea46e402e560fa2de519cb06c01108b153d6a7a8a1ea06740cc50d560b93a227140d18998ac1303ec0a64c6b874e31aa5c2cb63169e2e12b03c391072a0452b02c345138d580e00e8031089558064e2872313b94c0628f9300a8531b8ca144e3b8a2615ec29c416f82de38ea9a0c43d2a6123362d0934086a322f41a888ccabff00640148200aa171ab438a541d84ae095473653f180ea01cc9f847b584b608f4a0e87b4896701e4259544987260e240ea4f258c0614649174e599cb238f26eccdd91e4a057472a524baa16492c12d4ddb82ba376a6efd4491c15374e6e98ddeabfb02b405581d507ad57ee0ad81a6abf3151c2255227911e489c78255f7806200bc17142c3887a0b0c99d55f580e601d494355f38c1607d499d55f1a7821cd433b55ef8e4e1c9464755ed8bce060c0d54c418e4a3102af5c9ff2bd32894081899e98b70d4c4e94bd58e4e2742174c23505d12d9e5b38c5b03d22f5293dc05124f6112a903d2071832079c5da47d78d8e0baa3e5c7cb0fad579e3fd8838abcb48a4ab64e43896e036472155e3942e1c7c50d513fa27e186aaf0d2af23d217cc2fa83c7079254eaaefc725142d577613d8210abb720fc3c955d98bbe142aaebc4bb2615575606695489a471cac69155d3943207b456055cf8b0a2ae2ae5c10315bd53ee2e494fb1579570e166823d06f156fe3068676a91b1b9ca46550d8f4e54329ecc8510f9149f630690c18d3619da1add27d0d362adcadf835b1456570c55989d12182572cae88a0ea4fb56fc3798717073e0d6c5158ab92b862acc4e890c106821cb452a8361077e283c51f81eb2ba246b455b87c90c1a1f7493e435bab86))))) (q (q (q (ReplayFast.packedGroup 6 0x4a5c9fa87430e8e1fec3b6811f002236cc26588792c8618bca3153f5819a4e8602e846d1b654a5e0c58007000600ec08f8da50eee2ea4402862f24ef21e46d951ef899e0a2c8c651e7ac4636ba86ec06b019a08c41849221234243728e3cda900d636bc3a390dda75e36ea45ac7430ff61d1423192c508f636bc6d98db1050e10141ac8da9039222d407190dd052636f426c863108b543761ac8da9258a36bc3a487910e86469c02c92b925a243741f182511b46472411f818106de3684b2381a486b30a341ac4dd7845e375a8d5c2351b4939361f48e4c864f0b7407c8326a2d303342718db51d8e1324277514f852646aa8a4c40509b2119c317845b100a1d3401e8be31b4645246d3886f045e36aa8a4c03d080a1364233862f08b620143a691491b56032c02e514988ce00f45f191c71b452f8e064805c90df369c4378231045636b46d2826d274121be33f8da70c5e45246d690dd27420a3412895bf1b5221bc5f186611b624edc6da514988de136489c955127ea460c6d78da51b520a441ac51398f4a4564402874308b6001c030473989b20a140358739031e060c6d78da31e364a5a39cc46d019a1364142806b0ebe214c3b190ed0e86201489c87390c62369c5d48e1b1b4a0c1c01d805f2ce2367c2b0960d24e51ce6035828509b244e40668761227a1d8c402846d00b21ce4b46845f1b3e154cb388da72c3204ca89cc0cd0ec6201423680590c5e1ce4b46845f1b3e154c0978133005a006c16e80f92c824dbc6d2826d03fd3c6e1f180cd07ee368c0c1914f2bd92396142951a906f0a1c02a8d9f03160c4441b83e307721fac3f691732cde1d7a44bd3c11b4d21d6a3384588d271cb444e405980b236ca093c82909dd01660938db700b2369c0bd80b9016e132c3498d9f0336065c0c98daf1b4236ec6d1828700d2179c068918d0ebe214c8c387ed103e11b4277889711ca15546dc91391b7a21d431786b10e1a11f46d8803d1d8e47d4697820b1e3544e60938db708da01646d386931b3e064c6d180d10996065c6d0806902f6066c6d78287231a1d1c8c38631212345a402e48e580b2369c3498d9f033636bc143817b032e368403481271b6e064c6d180d108da132c8c6918711ca44e431890911b7944e6399845b045608c42028da51b5a49dc6d850918d26367c0cd80b9016e18bc358891b0cb534d601e8db0912f01646d386931b3e066c6d7828702f6065c6d08069024e36dc0c98da301a236ec23684cb0ebe20f48c691870bce02e405b88970bb52fb6232929491cb049c6db86931b3e064c6d18dbb0bce36e42fc846b14d5225e22f8eff0e1a18bc3588dbc8d274a440938db70d26368c3edc4cb01a24bd2349c1271b6e132c02c8da7032206546d08dbb1b5e03342b08896824f36cc0938daf0332368403481951b4603246dd819b1b3e4de402c8da702f602dc26b8561041a52149d990ed1b560a043a48da923ce0d646d2412780b2369c0bd80b9014a02dc14381271b3e065c0c98da11b76368c03480c90fb636ac5f686930f162392349c17b0d252fb61f192b88fb7049c6cf81931b4603246dd817b017202941f487db11cb06ac2ef85e30a1a11fc6dc47db824e367c0c98da30192065c6d080691b7601646d3828702f61e2c349c8530797135c6d9412780b2369c188828702f602dc1e581271b4603244728f3d1b56172e7c88dac879701646d38311050e05ec05c80b70eea43b43f7913d079608ac11782311b4a36ac6d692d12572437413083e31b4636a41dc80c900d60724694870d0d2618bc86b8dbc879701646d3831102f602dca2b8ad92442032c6d28da91b560d6613092d086af4ef412741d9819638e2093c19303225a0c6cf40b181960f9413e8bed076609441298da906de3b1202cc0b103b2064c6d180c9032e36840cd8daf00b2029405b805b0e861d243a591a70f221f6c3e28127043e56740e181cf1b52369469a823f23de36aa093c1d90326368c6dd819b1b5e01640bd830702560c8c4e68dad07ce0d641ab81ab138a0b942e58dcf2a3902c60ec80b7016202ac01d803d1b4a36c40e78221043e1bec196812726e507666cf83cb03b11d766d48da51b5609d41298b4c83b3368c0ca8daf1b7606446d080b703b2087cb4983071b7a457426d828b0eea1d743f780cb229107666d181951b5e06446d0805903b2075c8488da88797016406483cb1b7a5a4c0e781d71b4a36a401d805b0e861d2c3b687c522725a2c6d7513982f60664956937902410f2e064805902f6599489c96310002000c01d916b1b4a09fc14296851b560f2c6d4563180b244e4064817b2c62016c00493beac6301640bd80c9227247fc8b28da1051606646d741238076369202cc17b016e01649dc93c1044a3694b488da9060e08ccb2082351b7a01ac1428dab1b3e36b4091831f25725a246db8da32ca603340c8937922d501660bd80a5016e18bc32086431b7a36cc26c80591b3e066c0cb81931b5e36846dd8da305161c4403480c925ee1d6c3b08db12316213434b9631043e56740e18da9047e094415682c11b5558c605880ab04365904196812726e6369202cc6411b7a36cc26c963100b236eab18c0a5016e087c0e78da5046636ac1628123846a36b41198dab07fe0fccb448da280b336cc2b08dbd0c5e05ec18381230eee2014b46846100b2) (ReplayFast.packedGroup 6 0x368404b80e309a236ec034818922da1d7c183916107c20dbc78246cb857a009c0108059034202f405f80931b5e0b7c6d380f51b4201a407c80f7012e038c017802d0e261b646dd81890e6e36d426985b50ebe1d8c8b088151e0a0dbc365824f1b5251cc31786ac857b36cc013802100b2068405e80bf012636bc16f8da701ea3684034809701c600bc15e8dbd0c6208bc26c8dab1df2037c6d18db7046205f46d6875f0ec21cfc19092a507e645844268db506de52f40a0870d0b661a6432f84a0857b00bc07a80f701f20684013802100b202f45f7830f017e024c6d78da100d2025c32286d91b7606243b18815057a36d439bc66d08191916389833311510af620485b50916197c35641a1812636bc16f8da701520af40d044fb8e3e176215ec22f1b5608c46d692a507e60e3415e41a19b661cdc6db82df1b4e13ec0d08da9098e024c6d780f51b4201a404b80e300b219146de84e11b7636d40c485b50ebe1d848b0883d227a3c14910836f060e0f8438692148c8b131c07a8da1012e191239bc4fb034236a426380a9012636bc16f8da701ea368404b802724a236cc6de86459b7618c40c4947289f7024c6d782df1b4e03d46d080f900b2033410a8db71b7a13746d98dbb0b8a36d431885b5019603246d58da307ee46646dc846f10de345c27d8f08881708c49628dac834303d46d093d103410c4e19093388343131c05480931b5e0b7c6d380f51b4201a404b875f0ec246343b19161227a461c40a81a11b7a0c4c26e8db31b7636dc31888790026027c1178dab1e360b12189c0f51b4201a404b84c70ebe4584071802d1b6a0c4c127836f066b3c146dd43139b6a131c03480970ec6205432f83130b6a36ea189c4c70c89068626380e3005a13846d98dbb1b6a16d478284092385024e07a8da100d2025c071802d030e024c10a831322c20cd426384e10ec636cc6dd8db5102a16d4782840906e6068424543358126085407a8da100d2025c0c382df1b4e00bc07c830f0ec62054189916101c600b46dd840b1b6a16d478283731b520cd4365c65f0c8b122c2048db288173684205840d8b7e1282205c65f0ce21eb46d443138126085407a8da1030e01a404b875f061f0f2c6dd42158042009c02c80bf019a02f426f8db6812703d46d0818705be369c04b80e30042009c01680591b7a085405f80cd017a36dc26e8db31b7636d431887110b6a024c43b88132b2622640d0c65f066a36a2049c0cd1b6e36ec26e8db50b6a024c8b0883d027e17640ab85df034243cc6d142159b7a03d46d0818705be369c03480970c8a59943b0918d227a461c39b85531b6618c477f846100261034205821506120c4c1878dad0d96222c23787031b721c24563473781ea36840348097030e0b7c6d396650ec2213489e8dbb0e6e330e3188db28e6f1c4416f8da7012e00b402c95930cbe0cd46d48d29060e04ca322c0590c8a1be437d81328c8b18bc6de80f51b42061c1cf82df1b4e03e407b8097003600b436c860d0c0a0cd46d4838703920dcc322823f04a25994a3981ff1b4a07a46dd87170e22330a322c069012e462cb32875a866b093c1c6824885bf03d46d0806901f203dc04b8d67060e0cd419783230db236bc6d681871b660b7c322860d1b7a1cdc7c484d91b520dcc8fe87610fde49541f183e507ce36ac8e08da2a3fb3e246d48021004e016405f80cd017a36dc26e8db52c7e19845bb51c3891645561b7964a8c8f016409986f92745025e04b86471b790b7e0168220812f0b7c04b8277005a19fc8aa809704ee00b410f82df050a36a4339827f1b560a2c6d78db3012e027404c809104ee038c016830705ba0cbc19886d91b3e14bc110862f25ee047c6d890ed21aa264c3a48db71b4a11b47195155a5f608826b3c02d043d0b7e04b8277005a0b7c10f48a59e0a36d216fcdb3005e009c010801b012e191c6de82851b523e2416f828b1b5e0e0c19780ff0a5e0ef413f8dab04ee22946da91fd0941229601780270042006c04b86471b7a0a146d48f8905be0a2c6d78383065e03fc295852f1b3e0c1c6d080e31b7616d42b08f1f0d22359a39bc2dd01ea0cbc39b4647812e09dc016922a8c8b19143234737871a22941c340979b4e0a1c1408daf1b520dec6d3827b1b5601640138277012e0a1c6d780211df2368c05e95511b6e0a046d482891b7a0274048802d049e441c15d83d7265a0b74a8e8dbb01f2367caa98db2812f00846d395511b6e0a046d4827b1b560a1c6d782891b7a024413b80e3005a01646dd80970e6e0f848aa83dd049e0c1c16e8da307c60fcc33785e72a120ccc8e18d9e8e6f0a046d4828706f636ba04bc2891b7a13846da8db3081236ec1408da904f636ac1438daf012e09dc071802d0d420924127826106de0e0c6d28da1038a3c143be803b0e6d55461448dbd00b2137c90f551d8e2619bc36c551b8e2a1b3433a53798c420daa9a8c059025d4c260978d9ea1b3060c86c517d85b64c249a841258512158431881248fd71c346d1817f060e02fc0508dab053a0164070917d1b5a0c7c6d7967307d20ee43f586410e8e47469dc9680a2fb05fc183829d00b208dc1f5917d0fde0ed48e8811f21da1d2471c8da50c824ee28e8c17f01c6000c9bc964723a1519e0c58747019a590c6d487430012214c1438da70c824f02a31c18b019a)) (q (ReplayFast.packedGroup 6 0x6860498d9f03420c4415e8dae8343090c6d58db3034236f431882150126367c0c68561012e038c19a927923390af61218dab1b6606846de8631042a024c6cf8059060e0c346d683f326f20f7a10acdb30126367c071828d052236a46d78311057a49ca0d0c2431b560a4c0d0814b813e3684017802d00d601b46d4814b1b6906861218dab052608540d042978c6208bc09242438196024c6cf818d1b66158404f8da1012e00bc016822f024a18c46de81a100d601b46d48db50532052e2708671049e052c25041a18126367c04b818d1b661584071916e824b4c54acc8460813f36cc0498d9f012e01a40c281a11b4e027c6d58125019618bc6dd856109ae1d8c4028461002608bc44d409f813e36f40498d9f00d236cc04b8021004e01641498215048602f406f8db709964ecc6dd4243813e36f40498d9f030a01a46d98097098e138426f87631b6a36ec6db88050485049604f8dbd0126367c0c280691b66025c6d580cb061e1d8c402812509c2137c6da8dbb1b6e090e204856108da1162092cdab0196024c6cf8185012e01a41878763109e1d6c8c581a11b4e0a5c1868dad062236bc183812500b236ec26a8da9115206846d381c91b66024c6cf8561030a025c01780590e1a17742d985b51b6a128432f824306de0fb41eb44d59b66024c6cf8059013e36f46d58125052e0c1c0d08da7062236bc6dd8561004e008405e80cb030a025c034830f0ec6213c3ad877b01c600bc26a870d0bba16cc2da8db50ce2128226ac0592a060f84338836f11490a5e6d996331b56032c32241258196027c6de81a11b4e024c6cf8db3053e36bc18886b2813f06846d380931b3e06146d980970c62136404f81251b56032c26a8311052e36ba092c09f1b6606846d380931b3e0a341488da91b5e072418881251b75027e6d981a11b4e18c40498d9f01c6008401380590c8e027c05f80cd01960cd405e8db71b560c4418684dd1b5e36b46dd8db507e649ac913409f9b6613640d08da70126367c0c28069012e1d8489e86991b5608bc04f800522c91a660498d9f0342369c26a830d1b5a0c446d78db309b2061404b80690ec620143b0884d0eb61dec323863101c600bc02c83f307be0f5c386836f0d32050432f85b3058a4ae40548db7094247ec6da44d589aa36ca323cdb309b206846d386310126367c0c28069012e038c183916b066b36cc0498d9f01c600840138059017e033405e8db709ba36ec78f8db4834300b419a81a101961cc46d541a1866a0c3c01681a10c890cd66d9802d066a0a6c323821f060e1aceb1986448c8f18bc6d980931b3e038c0108027005a016405f80cd019602f46db8dab09ba46cc6dd8db5060e3c7a19ac093026e54ac0168335019a032c6db8dab23660a3c95c82dd06760ffc0648da2866b36bc31e8641066a36cc6de84d589b21352322cdb309ab024c6cf8069030a038c04b929123390cd66d98dbd09b2024c6cf818500d2025c071802f005a0c1c11f8dab0196087cace875b017636a43bd8373028216cc33b84a1066a36d214bc291052e36ac6d480cb045e51ca1c3c38700bd0ede1178dd7070f001410742df831a36ea15ec7731a5108fe147802d2cf506861838222812736cc04981a11b7a0a646d48097052636ac07a8da1053e36bc1b980cb28aa01a4071823f02824584b19875e847f024c0d08dbd053a369c1498dab045e0a646d482bd0392025c10880cb28aa03d46d080690b6608fc3a2875b09a2132c22a8db51b6e375c86a8d34847f16cc04981a11b7a0a4c14f80f701ea0a641c38da11b5e36a41b9801b1b560a746d3822f0eba072404b80bb005e00b48c58795047e090c128865f03fe128430c862b1b6a36c4204848508d200f421542bd812606846de829d1b4e03d46d0829f1b5e0a646d4837303920a4c6d580cb28aa02ec034809701c600bc3ce91a123161dec8c682430282134432f82bc8343515404980f51b4201a404b81a11b560a44146828f1b5e36a46d382df0f3a0edc3178d29061236b46d9805909b21d6c06680c91b6e368c1ff886f233236e21dbc093034236ac1478da701ea36841488daf051a36a41b980f7070e36cc3188a4285bf03d46d08093034236ac1488daf051a36a41b9828f1b4e0724a2a80bb012e038c017918b0ef6090c0a0865f0cc20af62d984a11b6906866d980f51b42024c0d08da7053636bc14a8da906e651540658069012e13643af87ed057a36b41f29667076d0af607b80f9005a0c8c3238222834308bc0658dbb09b6515407a8da100d2025c8c691870ec244f402c8db30c62027c8b68013060e11842a98132812736cc26a8db50c8a36f415e8027004201640d080bd017e024c6d782df1b4e03d46d0806901f2025c071802f0c6213643658da302fa1d7c3b0916d262a226c8b0884d1b76103418380130cbe118434c85d30e1a56840a044d58c8a36f415e8027004201640d080bd017e0b7c6d380f51b4201a404b80e3005a1354359870d1b6618c43658da302fa1d7c3b0947322c221346dd8da91e0a455434c46cb817e589c9c146b39b6619146de82df1b4e18c43d646458d960684358805901ee03e40498daf0d6619146da86cb0c5e1eb46d946458cda191436c46b38d9606840498daf01f203dc5f786b28f5b0af4013802100b2068405e80bf012636bc16f8da701ea) (q (ReplayFast.packedGroup 6 0x6766d58dad07d608dc0ce839f080227121e5ce1b1752369401d80db1b46037c6db80bf2cbe0cd46d6823500b61d1c9e096531b52590cb2a965c866b0c1c191831f1b3e518c6d7431d807602fc5f1805f1b4608cc06d8daa857b0c1c096412389b236e413f80cb08de048c6d4806b0486369c1178e98848736e423791631c2e36bc1918d9f0ab2062cb07412384fe032c09193c1066908fe303862c845b00ec13f80cb1d32017c6d3874300ae469c02c827f26da3a646d4956f1b4d048e2378e99112d02c6097812d0aca159c18e4061847e01846d584df0162048c15e8da7045e09ec06583cb0c5e36cc1168db908fe1c2432e830f0e6611a46d8862b1b4a071410891590e8638e2116cdb30c5e08fc0308dab09be02c409182bd1b4e08bc121822c879708fc0308dab09be02c409182bd1b4e08bc0538da30d621c342b192d31b72271c23d8db31b6236ec1e581830bc65a3a2b1c4630486196c3848db8857b029c32082250d620c8c3f58d9e847f137c02c82bd047d0f7e6d493a91b410af60308dab04f60af405881231b46032c049805907be36e423f87090cb618bc6dd8db30796060c09284d58aa6158498443df816201846d582bd04f6048c6d183410196137c02c824300c61d243c883df08f636c401e856309aa36bc45780bd0b9601c40be8da08b97137c02c80bd26f6025c8b2456381960a7c6d784d583020fa42f681aa87bf032c26f80590a1a249c49285df017a0a7c6d781812cd50af626f805905790cd61178da68247137c02c80dd02460af6117823f8396369a091c3b51b72037406584df02460cd46d48743234e0af46d3829d047d0ed606e84df23e10af6049805922b2460c910862f060e49246cf83111b5e0a7c1fa86ad0cbe49b2091c0dd0682137c02c80730532457c91a80251b3e36cc15e8db90ab2018c9148122857b11fca014123aada36d469786710c5e4edc6e240b180c236ac06584df00b236b4091846308fe11ec6d98db91b6208dc031840509aa1d0c8d387fb22b202c406e823f1b4e0ed46d4807322be48d415e8d9f013655c21dac0dd09be024c02c92212ae60c1c6cf8135246a154c04b8458847f016402b86412ade4ee43568da91b4a197c9b640b19b5a018426f83b51b4e02c411f43b5824611fc6d18dad00c236ac11b80cb1b72118c031874322b21fec26a847b1b6236cc20284df012601642e58d9f00aa04b409783070aa6488422c8da901360ed2091cdad00c236ac26f84e30246028c05393831b4602c46d383df1b52191485883b584f608dc1f580cb076a36c401e92830ec90ed613d80cb060e51a46d281d1046e0fac04980511bfe36d40368db309a2158c3de87610c5e09443f786b1076a091a322cdab1b5a368c6d385cb1b3e1776049805902590f7e0308dab1b5a138c09193831b46137c0588da70b96367c13d823701960f7a2e5c30d10f50f7e035809300b204b46dd83070796060c8d1422d861e3852058cdab046e368c1f580a7019619049dc86b10d5a369432f8e390f561d0c86187e9060e597c3f580b12cb9048e6d68dab09be01640918db909aa0f7c05e80731b5208b46d386410d621ab487185ca87bf36e46d9846f119d08b66d6822d1b72135426f83df1b5a460c910862f06120c3435886ad1b5e367c87192b30b9757d432943df845a032c1ef44d581960a7c14c829d1b5e36a46d38309045a48841efd1590e860cd6031824388de36ca091c4df0a1a14246d580cb00b217c46dd8da30796060c11f8da7045a048c31782bd04860a7c14c8daf1b520c248e7964284871ab412180bc857b01543d88d9e847f01640e5c29d0c823d2a091c3eb019609ec11687a080c3137c02c80df052608fc31786411b4e36cc19a85090a1a3e446d6823100c236e42f88dbb1b460f2c0c180c925ee36c425a8db5039601b46cf962b00aa487a030c23108de0af46d884b51b6a1344204845b227220148c1874d1b5201841ac8122866b36cc3208da70c5e118c23d8db1007a0af46d68edd258a368c6d780c917c60a1c3a188b522b2567c6d242bd807a101402c82311c0601846cf874300aa1fec04f809708b508fe14985cb00b2137c06f82931e96369c979823f08fe142428685f11b76368c0c181cb1b3e015404f8243abea37742d186528397016406482311e7a515c90f82811b5e072c6d4423f8682137c86b8db921c608fc3808902847f0d0426f90d721c64bcc02c809f2bea195210ac09300b24a4a0d0c28f1b66088431786411b7a599497b80cd019236dc9618da28297060c9d8409f81be453a04bc0751b6a13446d940939b6658cc6dd802d0342369c0a5829b2cf606846d3814b0536024c6cf818d1b66158404f8da101fa03ec04b80e3005a49cc3bb8805042a4674035806d001a36a46da8461070618bc7c482270ce60cc436c4215805a08fa0a5c1a11b4e00b46d782150296032c6d5828f047f0cd43178220829736bc11f8db301c6024c6cf821524e61ddc40291730342369c0c68561013e368407d8097005a4674b21800d1b52118414a862f0296089c6de833b268a1bdc3888974847f36cc07180931b3e08549398777100a45cc0d08da7031a158404b823f233a590cb43423f813e368407e80cb1b560a3c716862f066908560d08da7047e36ac06583070126367c0c68db30ac200b411187f1043d) (ReplayFast.packedGroup 6 0x7366d981f1052a36a4035829b1b5e0a746de82770046032c26c81cd043236d49db840f096a197cab384492c4601443b08da50f664db210cc1f1052a36a414e8dbd0cc2073410c829b1b5e02ec056802301960a84049821d05a636943d5822d07d20a246d142d380ae073c028862b1c2e00cc32c82010826104437882d10db1087602b8093046608dc6d28dad039e385c19282f6839b36c4234821903e20a546d480230542073470b96631b4907366d88469007a08640f8829d1b7a136414a8da900d60a6c6d782770046025c6d1821d046608dc6d28dad02461c242f881cc843b032c8fa85631b7508660f8829d1b7a136414a8da900d60a6c6d78277017602b402b8023019618bc321863d043a08641698db50bda36c401e840508d20d6498142d39b7a13646d4806b0542120c33084090cfa0d645b78b9908d236c41698da504ea094c5ac42d38196024c028862b26e60bdc10081ff05a636b41288b7707ca0eb43de43598c5e1364065809300b208cc11b8da51b5a0bdc6d884692292116c6dc9187016246340c58d9e85ef014431582f726e507c602b805903e236dc8bc8db51b6636ec0f88db70046024c02c80611b7a0d6413f840909a201b4065809300b246343b091870fde0dc444784611b3e593c191832f060e36b46d783e523b50dc613f80cb26261d0c31791d086b3158c0c6965083e3008c6d984cb03e218bc3208dbd04fe1ae414682b7046608dc6d28dad0f8e458c34b96671b5d0ade0658647006a001c01e803b10f236c46d288030c56073c3e281ff04a20ada146c6b9099611b406587430e9a1fec41485e483e336cc01182a100b24ee46d2803b0466191c3a587c52c7208841b88f4a827709e42af40239b5604ec0118da707260e54160828d1b520a446d783e3012601641fc83891b5a0534118879f1b41008e01180611b7a198c02c8057051e3d2c905921927e201d46d48db50cc223ea09dc6cb0046198c6d9813b1b6a17b46d884691b66198c011813b1b6a17b46d8840500c236f40f883588bdb11ec205c4b50a1107c611582bf04da369209dcdb3004601846de84d90cc607c4204813b0192368c144845b0ffa462c16282bf051a09446d481c911c90d6626c91852aba07246d283591b510a26231846f0a1a17c46dc413b80da008c0308dbd051236cc26c866303e2024c02c813b0e66118c237850d1b7217c46dd8da3030645b409283072c9d04ee036802300c236f41448db309b2102c16282bf051a09448f38da90ec219840e492568047198c6d981f100b236dc0118db5027636a403992192416369c33980551b3e47ec402874d08da03342f6873f050e36bc1f98dad0462018a2f6c17f031617b209dcdb303e236dc0118db523f6200c89e86af0276369c1408d290d661cfc0e5c3072672367a09dc6af047636cc0f88db7004636d48fd87fd101e198c02c87350396482c33e83891b7a01c414286611132368439f813b12991abe0118db51b6636dc35786cba36e369a357c1f123f61ff48c581c905021cfc3b88dbd23ce239414891d6804736cc6db84cb08da033433181f10126016403a920b1b4e008c3398da9058a1dc41488dbd1b5e479cb2191872342117c77085530d330c1c18896348047198c02c80752416369c6d984cb019a07c434c8dbd052602f401180551b3e1acc6d486710d5e093c38683bf106e36ba359c4cb08da03341408733046236b41f98daf23ce0c44b2191a11a511a66265846d019a07c41448699045608c46d28dad07fe0fcc6d18daf03021acc6d491c72c86461c84846b3851a59f234cc0cd2c4d198e05d82c101764eea323c46d101917b62f68dae83e3191c6d381f10ee2198a339c28d0589135630c865683e3191c6d381f12542198a0f8cdb30d32118c3238da70ce636dc06682510c5e024c02c8631099636f46dd81f10caa1acc6d48d2f04c236d46d2822b0076017c3a187fb09aa55b2359cdbb019a01ac14081c91e3636bc48d818f0d521d8432f925683e336dc2658463019a094404980590c3207c46d2862b04c2189c6d884811b52101403582811e3636bc9d790dd230e36b422c80b125011a663238da70ce636dc128862f0cb6195c30c8db30c6211b42658dbd1b7607c46d282611b5201ac1408f1b1236435c35484e1250d07c611581c5007620340f887990e9519ce0308663998636f2323c28f0c8e51e46db46478c5e4f046d486471b7a36cc39c8dba8c8f0a3cb12464583b608822f6c3f71b45157e12982b687d70fac0a6455b81264d42263c5e71b750e1e265846524c508566d98da704f60334263809300b258a46de84e11b6a36ec036840908da08543b08853231a44f43a1918708b2593c1838386842b024c02c818d1b3e0854ab68803100a44f43a682bd070d10760c18da286e336f42708db51b7611b4204806d03860334263809300b2081c0e781d71b4a36a413c82530bda1d848c6841d0f66461c9b6845908b6198cb27855f0ab615849118d9f06e2596a2f6d2ef0ac706340c7965c833b033414d8295053a36bc6d48dbd031601ac8f7409781920c1c0498059033a36ac2b18dad22a2025cb2b45cb846a36943208ba88ac706746d5828300d603241838323066a367c6db8097255a45d204bc0df00b2131c04b920a833b0a0c035965f01920164150819d061e59821f5c36f25f9)))) (q (q (ReplayFast.packedGroup 6 0x84c6d58db100be08cc6d293b9043336cc3178386842b025c6cf818b004602fc04980591b6e4e0c06f8da31b5645741f492f91b425924b104213812e367c0c58023017e214c3a183070146028404984e3033a36ac070917f1b5a0c6c19281cd1b4a58dc6d941cd839e4dca0cec0971b3e0c1ca314181860e025c6cf8daf0316008c05f945728d208bc6d28dab01be36dc09dc09b10a645ac3a180032741026e01180df1b6e025c6cf80bf00d600246d4811f132643b46d887492a91025e04b8da70bba08540ce80230136036c6d180bf027608ac1188da51b5a0c846d78181050e214c0358da9273a084c1f181cc842b008cb2c809a8427025c6d3813b0456369404d81f184c20afa09dc0971b4e1774183819d22b21fa4011809b01b6368c06f8db7017e04ec45892210e8e36a40f883e304260dbc10a8daf03023af414391ef077618bc4298dbd0e1a540c26486711b6908562ad80230136036c6d18321070636b41c58179289624c4b054213812e369c0ce91590bba0c1c9108da9108e008c04d80db1b46037c6db855b0aa602fc9ce8da528d22b64b2c80991b5e40b43868dbb0bce176a0f8c0971b4e06748ac85dd060e48846d4855b0dfa008c04d80db1b46037c6db80a7138a0aec0e6947f1016070c2b2820f1b7202647a841cd812e369c2ee8307033a1fa4011809b01b6368c1b783bd1b5e0604aaf40978bba0c1c0ce87e90046026c06d8da307960cbc191965f1b5e36b41f3809706de0ecc14586411b79025e011809b01b6368c2ee832f1b5e025c6d483231b5a0f9c1e5821b28fe4e7415d8da52c8227120cec0230136156c0ce8da707961be40e68db90aca076c8d980230136037c6db80db1b4636ec2f3819d1b4e1e2c05f832f0646597c6d78dad07ce06aa0e6c55b0046026c0ce8da707961be43a180df1b6e02fc05180a1012611d418e95491b4a36c489581cf065a4dca0cec81f0e86008c04d80df1b6e156c2a980bf027608ac1188da51b5a06746dc84752a9236c44c98da9050236cc26587ff0626479a0cec0230136036c6d180df1b6e156c05f80a90146028404980590aca159c38480b11b6643ac6dd862708da132c17b85e709de36c425191690caa105c306849a8277008c04d80df1b6e049605f81239b6611b4031409b9b6636ac0918da704f608bc2ad8553024a1d0c3fd9159013604ec0ce82110026117209dc55b0aa604943a187fb013636ac0918da704f608bc8ac809300b236dc265845900260af4107409b824a1d0c6d581231b4e09ec2ad855308da36dc0ce809a824b024c02c812d1b56048c6d3855b0aa60c1c6dd827b045e008c26b81250306368c9c1846d0c8e0edc00392cb0f49049601180bf024a06746db846d0275048e6d5855b004602fc050809300b204b437e8323065a36b411b81230e8658f209dd2110002191a091cdb31b560164049812d065e36bc13e855b0aa6048c317809b813636ea091c7e900b2024c09683231b5a08dc1978daf07ca09f41838023017e029c9dc8da51b76135c2b195a327620ee46d48db50e2234bc6de409b89ae1fec01180bf08be1184236800d27061074429405f807a11c440640239b66024c02c80230136048a011c09300b2008c183965105be04ea02ac4dd0bd9008e02f8da700aa36dc0ce8023045e09ec10991590e861e94402813b0196024c02c805b000e11842a9812f03970b7c6cf413b81260164091c123252604ea0cec63100c104eeb1980551b6e008c02f8da704f6032c14b8060824701546db812300c301846de41238046017c6d38d9f04f6032c26c9291052d0156011805f1b4e09ec11780cb00b258a410a846d099636f40918da900e60a6405e80551b3e0b7c45091348247017c6d38023045e58a46de8215024636bc14f813b05be367c959807128a104ee02f8da700d6132c236802304f608bc06591348247017c6d381c900d6132c236802304f608bc065809300b2048c8c692112342154c34c820e8247132c236802300be369c13d822f012601640c58d9f0246083c3d291590e86375c003812f0aa64b2a091c18b0395017e01180cb03e209dc14e8295053636f46d48daf024636dc26786b91b6611b402f8da50f8e04ec31796688277008c06581f104ee0a746de82951b520a6c6d781231b6e36cc236805f1b4a04ec267806b015a024c1698e171b6200f40ce82371b5a4644121419d88da133c0658218827707c414e8dbd0046048c6db82951b5201ac14d8daf04ee02b4065846300be369409d8db308c6133c065819d0c5e385c0e682198c8e47d43a5963b0f8a3c8a0e6c1cf00ae024c01a803d006636c421681c7a4620e5c100419d8d720a3415b413b8046032c0f88277053a36f414a8da9053636bc231805f1b4a073c0568057012608dc6d68db30276087432182f6827736c401182371b5a032c0f88277053a36f414a8da9053636bc231805f1b4a048c6db84cf080a120409d8e170646367c0ce91872522116209dc09300b218bc31e88790162461c0ce8d9e824707c414d8daf052a36a414e8dbd04ee008c06581cd08c6017c6d2813b046e36b423f847b1b6636e46d89149024504ee23182951b5201ac14d8daf053a36f413b80cb08f636cc6d884d9007a588c8fa405f80d600ec1198253038e017c3a1874b234e1f149b691c902760ad41d1868510a5) (ReplayFast.packedGroup 6 0x1ac8ab442d8be2477220ec04f2bf1104e9868aee8823013c2a390ff022d0fae16682f087cf48f417943e586760cf414d864487bf0a6c11343cb8d9e150c17f870a877b174caa043bb85a251da108c39f04210ee62939332876f132c27843b383da215c88d87d70c390eb62bb9144874f0d2450143a3a93234342118d3a86e34cdc87a43598dfe363a19ad39915a50cc623f8504865f52d4525432582fe069a191c2cd298d0c76320958c85bf1bcc352871482a716f40a942bd857a0b7c5d2431b80ee09546fd431394420d24525430f803a00b408942f7814e4a7a16fcba1057a10845cb42d3809e4a3215ecae117410aee4d98a8d0206284a15cc0d501150ade26b85e30aaa1164af3858a852f1bcc38c4295a4ca1c62146c3a1075e336a144c4731e42467c5f1426381ce1d9a130c6671eba0dd20a7c0ef029d090e0778191029d08b606a821d808e021a10cc031048e093414c8754841f07ac10782f2842b0854119822b1ee508567b7822f1ed9084e016801b03fd084611d8374841f3e8c30f41f183d623ba0e6c275071a42bc26041cb898a130420784a083630f14957405780ea015c14e91f2834313f4262419da9ba2aec54985771545060636786d7067504ee22b8638824b02dc1104123872a0e240a6411f80ae0732084c2cd03da570c11e8e8b02ba0bc2070c51f2b79028e08194110a7d0276249867a8137036404240978daa1b3419c40958d02180c3da4093899a063c4294061853e4e9202dc0ef2af90166a7a8a61074e0ebc51b4023833214a2007c0d1256d002e2b2856703b5002635486b109c219ea002c4b70115000e0028307001e369c04b8d9f0006008cb3a94fc800b00240018023000a36ac070827f00c1001600180971b3e008c00296751b51001602c8daf001e369c00280971b3e008c05f809303ae002c6d091ff006a00ec6d282612af1016601180df1b6e003c6d38005012e367c001809d013202fc14592971b7a016c3a19467288d003e0048da30006026401180a3012609ecaa88287050236ac6db8daf1b52003c6d0838327524e740ab8da5098e5002007c0971b3e003c6d6830d00060a046d4802304f636ac00280bf23fe00f401d8db113263692007c003050e36bc13d8dab07e60a046d48263057d001600180051b4e09ec1438281045608c46d58daf1b5236946d683f303e10016001809d0046028402c80051b5e09f4b39828b1b5636dc6de8181066a172c6d6400580060274007831f000a46ac6d640098006027401180db1b5609ec13e8da71b5e00240078233000a3692004c0030046036c6d5827d1b5e09e46d4827f1b7a09ec6d38099012e367c6d980090e864a44b264009804604949c14003861e000a002c023014e073c11086fb01460284049831f065236b49b982371b6206846d540038046028c0508093001200146d38003001e0c7c19483311b5a08dc11a8dab1b4a073c0e681a11b61003e04b8d9f004602fc8968da5046636ac06f80db1b6e368c6d9967725e9000e04a8009000a369c00780971b3e008c05f9165000600ec8b58da5060e047a007c09300d601a46d48da103ae002e9d4839b26c900160058009012e367c01180bf013636ac00783e3000a1d0c3a4874b02121e443e28da3057205fc8f240058016008c05f805b012a00040024109a2b21db404b8d9f0046024c1fa81b11b5a55cc94583de801f002c00480971b3e003c16f8004812b025c0e54005813636ac00580971b3e008c05f8853231a4594a42874323420014031821108ae36ca007c0971b3e008c05f806b00d202546d48da10212003a04dc00b0012025c6cf8023017e036c6d1817f1e7a003c6d6830707e6026c03580692c59026e04b8d9f0046036c6d1817f01be36dc05f88530e86048a005c009012e367c01180bf045e08ac1188dab1b4a36b406f80db07e636dc6d1817f0016214c8c68743230e4fd4003800322d6082c93b400b812e367c01180db1b4605fc03580692c5e026a004c0971b3e008c05f8daf0316002c6d580df1b6e00246d3831128d204ec6d24009801636ac0048daf030344ac6d2803b0046025c6cf80df1b6e062c05f959d1b52590c3a393f4801700240058233045e06746d281cf1b4d002e01180bf012e367c6d7818b0016515c6d3400b8012002c01d8da5023f073c01180a7043d002e04b8d9f1b5e062c01180bf22ca00246d780971b3e008c053806b0002002c6d4811f1b4a07440ce81810e8645641078e671b4d083e188820e833b008c053822f043e369a0c0c023017e016a08fc009012e367c6d78233023e369c1888922823f59fc004c0971b3e36bc0c58023017e028c04983070302369c0ce806b00da00246d48db503ae084c6d895831b4a08546db80df023d0856049806b1b52075c0368db50046028cac18da500120c1c04b8d9f031602fc10a811f9b56047c8a38e38842b0cd46d682351161084e0ce800900020c1c04b8d9f0316008c05f82131b56037c6db8471277e0172109c19d00d236840368db500d636a40048307012e367c0c580230126016410993831b460fa408f91c50eea055c3f783ea8427084c3fd82192781084e238802301521d0c40f805f046e4f046d686410c7a1bec18d8dbd0db248b42dd84a30829067618380971b3e062c01180bf014e214c8c687430f16461c8b98215033a)) (q (ReplayFast.packedGroup 6 0x37ba6d9c71507c1336631c8103109921d643a8cd70e4a336243ac7290e5a34da006d60f001a21d2621c5e7188536c63938d809b5f02ac1c583dc98570aac1588c2a9b5b132425384ef237e01fa448ce5d10b622443704dab8b4215426d4d0c50a9d368e2028da285af514c16b4da78ab2155c831479f80d21e7a6d2cda50ac2155c84e4da5a13e15648534da389b246226d0c51919c12f1e36c8b8b8a5e14b40194b5d807e3d8a0e3c1cf038d0abe5e38b5d055e2e2a267c4cf0d7213d26cfd2b901762c42577c0f315dd35be57796170c59359e2c08aa09a93115c6e94d3583920a041204d178f6a54a43b24187830e06140bf818b1e59061e68b817d030e3b8a68bcedb1da133ce7628205067133962bd8a9099871384aad4cbb80d24802650c5570eb9310e26480d102964982620c1990702582261fc46d1c2930ee06f966c9817029405c850c8c3f17fc0f5861e96d7447438147998f322dac5ecc1e903d62f625f6c71f16092fa64db8103142d2e967468e950d723a4a5d0c4cf203d2e66a0e8002972f43bc3ae476580721d925bbc06b04f24632588c0df0a192c3e1708a74961707b4a124b07819203046f248cf8fda486cab648078aaa155c78845d18982174425e47898af2440c40384768bdb138c2fb45e3815202e40dc45db89c24fa22dbc3d32a8515b636985210a46430425043a58a4a04421b8d5bd0da64cea143c4370cb5067e1b88b07033e2aec39785e2833f178c397828706e20e6c1c683970bc62c441288d490ada28fc5858a890272154c28a810329ca17b4a9f819f0f921f4488687dd0f0e20cc98b85b7074a4c9429e84d30952010c46785db108e1d3a2f1c371072629542f182870bd30e4c52945e387262c1c2f1872b1a05178e3958393072e0e6c2f1856d19c5178e588839b071a0e4c2f189a30206444c4158835221a1e2451b8139223e17a4a2e45e38e562c441cd838d072615d45bb93c306822c3c64f81390bda54fc2f1949d0f912dde5838b598726297a597cf39222522d661e8af9027230d22b6c6ef0a3e16642b647fd916a4f2c3fe40e18b320382594c72b11452c461c9839706e230fa585c72d166d2c2611d927c960f0dc41c994de960331ac65a4ae18d364bea108c69b27ca0844adf4ad9886e08fa530c4e10931268637a87190bea264e0ca829492eb01bc13a494d84424f0414782748adb3cbc2b649038bea064c447437186e215d42fa839b0726240a2f6c1392a7e442c2f6492783d60c8a3e1cc3b1616040c65d42b5819e0ad43e181aa924b030493f4923950e040c506489b913628021b8c39306e20e6c2fa8903911e064c2b848fb8a3e1522447cde3037217d240ec7150e1f1c642f986850be90dc638787230e1e16542ce8287072e0e3440e888f11f6040c3948ad50dea1c641cf8aaf148e444c09c837091f71ca4549488f8e52286240ec70f0b3a0e6c1cb881d0e522c0240ec3970b3a0e6c1c993ef0e1e1654143838d103a1ca4594481d903a1ca4597481d903a1ca4584481d903a1ca4472481da822444a387c5950b3a0a1c1cd8397071a0e4c38789a30b3a20746208c42903b16545278a5302061674889882b106a1f743e98a37059a04e48d78377103a0e7c957470f87360e5c1c982510e1a223c6728f7719e61c7408185151942444c09c882b221a1f742db870f21e9223e3868b10850f0e6c1c68393111e0a1c9c848e5952626e40818a18919f030c03f48b5874256aa143d3590dea0a1a447c39b071a0e4c377888f116a4d64143c71911420a1a447c6ef0a4e4d642ce888e916b0e4c67e48a98daa0f92452c2cd11dd204e4098a56914729744ec834f142d2286293935925da4d1a44dc9a1020628ea44cccb9160e040c61c48978a4e4d6437a888fa5da15b2143c19905290a0e14382831fe521ee55c8a5d034626da43bcced0b7921be3e983ea90b314fc79c83ea909b3ce41784837901a372a40ad3592afe17da409c9d3069e2842406d2ed26b10e961d290f490071c9c3928d6e82a7054c2e1476382fa1d8a342c0dd0d091ffe0be9576851300f414447fd869239423f8c06b21f11fbe2d094c08fdb1344a1f4407894a101a2e5c0df0b951fae2658bec8fd3037c95147d780de483a3e3c0c12b6d1f1601b8e648f83137442c47bd8aaa4fda3dac1592ad508b60b8822c8487059412147b18a3e3caa0aac19702a91eb606c95d68f5700ac9ca47a5aa32490a3d0c1d111451e7e26b93b28f3b0b74a84479985ca49723bac3c721650d461a88906898f131ca654773868e53123b8c0d52615139606a84e48ecf013488b4763818657ea3b0c111022a013c9a9475d830a38923aac30d046247fc048928488171374205474b87060294053839b1c091ce614c867126411cd63678df6883f107c2378be88e6750cc84146cb8b4617ca359c4fd086e12f21e8c29b04490eb62ff83ad216a0f42357c6e7247d078610d81e08d4b168c2a54699a6a64edc99546978bfe5232342c4df00c119ce957806123d1198e6f185090be5196618181148c73040c29f45ed820605822f2c1ed26bd177630e8fa307d5174e81d8e1304aa413a2e5c4df0a190b6616c80fb2afd159e11487c08ac7079c0f48c608abf03dc171455b84ea0e3472945298cf619d414c86b0898f131c2c08c0a898f29942bd8a6688bb3e1ca328a8888b7) (q (ReplayFast.packedGroup 6 0x2812084c60102121872471c2cb28490dd67ff82f2865f29cc7288e67060e0dd4197865d0b46438c1c488e31a41399e5398e5106ea0cbc32e85a32232288272bce570e2d399642a8861292d335628f8cd48e1f1c3c38a4d518a424d2c6a885be9cc7555c3b04e47814e4b6271cd5b305293836320863b1e7537fe0c981329b7b178c3564da987ee1c6233ec8f10cf935966b28da9094e12947044da9a0f212ac7064d659c1e4224254907a9a6f0f14afe8cae9a671ab438d4d2da2461c62691c2c504e93486375870f0c41347686882050e2d346e14a80230e31342e4a589a486eb0dd419783bf1236197200bc0171b51335e00b8dbc978f005c5e34b8b802e2e2a387c0170e1d0b5e00b82d68ecf005c3b34673802e19ca342c0170d09254e00b895291ab005c46a4cd5802e5292669c01722f1333e00b9582813f005c04f4061802e0182665c0172a1d332600b95369967005cad44caf802e54d2656c0172a7132ae00b953a994f005c8bb4ca5802e37fa63ec01729c50eee00b83ba85ab005c16a4c79802e529a624c0172a01301e00b8d64931b005c4c64c05802e48623d5c0170f55300600b8ef8972b005c98841ad802e06b258cc01721a502f600b80bc962b005c8654033802e00ca570c0172189299e33f839f25d5252e0818a04903b005c375859d103924762df94d50b8121d62138b14906f1bd441b45dda6521c52256c527255e54448fc4375923a21d425683751a1a17744b88d0a8bbb332c1baca73123a21d4256832f12e2299c4a58b950e560e4c6008b1906ea124c57083911a3a31242ff85dc972b21d448e84ad065e25c468d4a67872a0cba1bac6eb1802347c300823d0e320e7c1e28c79059e0dd413087e30d6e1ee412d81e9172925c69ee8cac92c317fc372949492bb124c2e049598642562a256c4ad14d61cac53944ad92b221d448e84ad14c9256e96e85c0895b328c2ba8a6d14c64f747318a67084e1bac38c83c9228a20c440d84ad0bdb17041ca92dc895b005c375871927ba120ca1684ad2a7217b24acc875123a25844ac8d0d0746335c6908d09194615d42ce8d110a264514418885b1c8e50d471c495992c221d448e8ccf194615d42ce89710e5a332466684270a264514418885b286a334cad78e4719a921d64a5891d12b232944ad88751a6e348c00b8dcf18fa0b3c4ae895712be34b465385ff09f254d4a9b83930e361b3c603867f0b7e4ccc09b93cd1a65256e43a8725194a25644a5891d1c06005c6e78c7b059e256c4ab895f1a56329c2ff84f92a6e54d41c986cf0e3630142df93330cfe04dc9e68d30995313342774ca79b9e23242f94ca5994a329c6918d36994f32943928e02994b247443a8ca31b9e2322651c8df0cc61b3c8e9495f802e1bcc16f9536929732cc6528cab12962474658895f194e328c6548cad802e1bacaa2891b12ae0f24a9b94a7285a170474392dc994f32a421386eb1296398c46f8ca70aea144c880883110b650d465695af1c8e32ba3fec1390ff93966525872f14d529c63069532923b24745324a39873e334248eca690cba0cbc7298a391cb229c48718575072a279c50289a5123a040c59783ea94e319741978e5314723964536839514e20fb4887869b0cad29c64f38a05134a29c44e3810920e1398e00b859d2bc139661c8832e9a371cac68d4e5387260cba728c72b14d532a63958ca89b7336e472e4e399a6256bc6954d218e5e3482667c72b199d38960258e189b7336e442f4e15884e1214a3d844e86ef0e7c1bb4ccf8e5a333a6e5c02d290d32ce6598cb09a4f1b3c95384148bbb07b408185dc9a171cac6854d258d421882668c6f3203932ce3928cb2999734344b8c72d19952586692872d19a1257e658872d1931256669387251a4924b62218cff0a9d24a6046893f009208fa3a0c493013a1d042e049218da61b342de866d0e29247650281ed14d9242637585a311bd23de0d18a6a91e3005c92748df802e4f7440e48d98d461c5a464c5ad0dea4d647668dca885f005c0378119006643142178548917f0e0c0a848bb81da04ba457d507025d1b2e23490188c67180c3194429880a10a22b7c23504623eaa176ce7f045639b2012c5a7223100862348f94802f242400b8341004223249fd88be804300841c888c880430c1ca04801792e2511400b8e2521c6242200bd4450042005c464836106be193c46f88d9117e144c32888f7004a22ba010d4070b3a4e3200bd407288a1694010870b0d9e1a9400b85488043511432788f711920d84a2286510b4a4464010856f0d9624b44948921123a17fc37282cb245e44fc3e4841b1c2a0bb2365c8c906c2511432885a52232008445f8025917650844784021804a232401089590e3e501c4af85a328fa438a010c511280e1b2c7d740179192008400b847b0bf606d44b046cb88f61b2a47ec22b1de5232646488fc921323f438f89089b4b369478a408f811e0172716d1470eb9232639688c89c4b169ca034e1582021542702cda51e25042642a885f0fba1eec3e9810890171b641c2880a9c071c9c6904df789c21c526f3cfb70e123f026f2d58b1235376625388729baf3d041ec4b67a40e2d9a6ddcdbb1cb1371e6e3815d02b6398a6e3c00302b2379a6e2c661209136f60388fa49b7737640af81591b8d36e63dd825a9b6f01e40014db584a6) (ReplayFast.packedGroup 6 0x40f655d81a314bd3bde2378ef68cc3428481e866121513e16851846d213923de2348f84892f23dc5254153805e125c0a951c588d242728e1c6410ced470637a92a6a37f091c0044491892219ea8dbc721159146ce39393d6a3571c7c51851a793e21c844fe51a394561cac5184a6394ca298c2138a6c9b8b24c432d48d79b8a235c11b892ea34348145884fa7846a08c47d3501b84623722365c6cb0e65406680c901a94fb29f43938a82a33f3b342b85057957e10945484ec78a8e551a760c46f1ba526ee1d789ba9a0f01446834e5f94621c945194e49841626ca6e8cdd308d237440018e5f02b6392275cd4311d7211a47604eb788e211b482b4e619d8e4e1c75b4e5f9cbe11a4730519d805e112a8ccd139157d465e4ec872b13a1419e833846d20c13b6e3028edaa32329cc53184eb14d546266dd822b1b9119f6ad9867c89cf139c55c84e914f94616ace831d2acd2c3e028844885c30b8458751838a924d04570517fa292100289fc7252039139e27384ed15010b86170913e9a971c7c6a55179acf247d40608e0e8cfb142426f8cd3015e19f280cc47508e640628bbd00508da4022004c0090ced0a6614c82468cf319dc33c807511e145d61058dc89ffb3ff4115822f1f813ff67fe82331f5145b60278f20a2d73f9c2368fe0a2d3013c225514d8c56107a3edc5610fb541ce3938b569f973f242368fcaa037406c2389026a06318ac683501381864532789cfa11bea095c7f94dc5845e08c48188dc5209d3b262378ec89e17546411882371ff90c26809830920e63c2a184c30d06123c4a809d3612025411e811846d204d4116823846920893fe67fb84691ff1458e5668ab78e4e2ada8afd12f0801341e683844aa2b300bc00f8112a2af17d46d494ba982f440460b51558e4a27628a8d05b045e453e80d8469204545260539148a25f44ac605912f0a19452605b81ba9ff7036c8f581ba9f3f08dc11a82311f3d1b2e11886cb08e211b480b46cb8d9640827f8c039006e000a46bcff111ae3fea8a3c0c90355451606f92da8e671ccca19944ea27f2aec2be8aa2a27b10f4282505d8a0a107a6b9cae714e51a0e341905d0d1e15e46b9507dab161c62698cd3120f944e638f8ac2a26b1c7c51a51338e3e2a523cdc6810f3544ae05d9196a24750bc8464f918de60b7c7c88719195a17ea698c4692109340621294831a01347e68f872b1a61447ea8b833ca23b43cc8454d8d8e56363288bc4e9221710843c451038842115c3c450f98dee237a7dac2c3268210f47da8d7d0092005caf9808501520364250850ea1eb3a6437b915b0e2a256c270849b123a43be017814ca1bb4dc446a8cca989b0cbc62650ab8bfa42aa869c1e304bd303e89980850a0217ea38bc29d0e2d2bc65788103181d245e2938916a1a31b1429e50cb8c061a3ca464d0d9a9616046864ce99ea21b6266fcce919bd431621e9348a18326a42bd89aaa16b07ac91250b38c0a4c02812ca570e5a2afa16ac43305a92f468128a4e970b088c7834b4f969e2e140f48bd097d32fa454850b19a6e02bc7934ef3a6764d0477982c29b3726c46cd8a56a15f0304857501fa7ba407a63ac6f518e90cb6368832c9a6f1bd43874971877e34da267c38912e1034e06984ce882f1b4c20b50a781a2429a7a8c6d11ea13bfe2a28efe917f066445f45678a46528a13dc27b0acd2e8613f8ba0a15f010c95547378312561a18dc2a10635033e0679644801f060c0074417882e1cda853c18323c518ce3728632a12328ec2bd8a3c9d0f3a1c24d80b9023623aa831c72519c93d4636b8f510b7d4126212842314f10d2e392834aa0771b6490485452a7936be63c85f69b4302b46d74cdf9b42337a816c5f71327264c38c501f85be3d043538952a03b28c41a689d8858f09bc1634c758b361c3a5c4c1312b1e14942a5434b86962e241a68c748bf34abc1fa85f89f4b1cb45bf4ce599ca2a827cac6f311bd16166478585190931fe3928c7e9c77040c71d4f918a06257a7c7c72718b93e2626f8db29e4f4abc99391e89bb70b2c6374dcd8c064f326e4cdcd1b92376c7934f879f1e26fa7bbc1151cdd3dce081928e90ef1b3443b4f6f9d0e4d2a7aec94529853d4662087188b13162455c4f3d9a5a050c14a4f39809e044a797c11500053cb69578957195d3cae166884c895b4e2c2564ed18c523b4243bc6d310ee1c5264fc729193d3c8eab392870d421262790d4ed02252e0e07c833a95b72b6c5b9813917053b8e2198ee29e3f2e2c2de4f1bab9e2a4278ac9dd1e131c7c4ec4f0589f217da77fc0f328e13be66c385851ab53bce304860b18e13b6e36686d50da60f94076812f016e066c76d4ee38c0a110c64c4ee1a78253fc33b4edd820626fa76dc60b0442025a768c5410db13af6097833a9d331bdc1ea871883ff00c400f81fe9d2706043224e878a42054c07785c29cff149ca784e6790822d9262dcc5b142136c629086d899332b84665432d8dae0cb42b947ab803e1eaa307c6d30c1e152c638c10f18e11b764a286dc98ff1c9c59b457f957215fc5504c71821a00ca635c7251b612c06076833c91f71e74a89484d8a26040c42685388d3f312436c459581de044a0b0c59511f503ae0b080eb02c51a76197939287431a7434f80bc851b0e8463883a1051a32621d0cb01074231ac63f4e51869e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23aa612d0ef22cd2f5638e961e80f30e5403c4bbfa3c21c52477c1eb2ba231bc4774079872601e25c2c5870bf101e6a5d8dcf00f252ec5df8c2517aa1bfc0f58c61073e0efc392872718fe57bc6a08cbd183e2e14191919b0aea106c21381391a9e4d4c6bc4c6183d61c9439395ef2ba20b2c55b942519a2361a612c6ff20b250aa5dfc38903aa32245df94bb0de601e439289f90766223437085750e1d2efe37f90592bbd238e1b484008ac707b44714079a976373c29e8c6119ca1bfc82c8389177e33043928c251b2a350c59c8c910ac64b5c11e807924993396a5d95c91911318637f90590e4a3182651c1eb17ad325e2348fc8991f57dc9094c898a7a320e37f865498cb1c945f44c2d8e5a30b21f2cca51e3d04a609483e498bb1c5497885f6989f031c6d6421783ae085a29ec53d296d14fe29f845317cb248c4d648a98da622a25a2c68716892eee7b7934b26a6103c7434ba78a4247e46d84b71a9da35ba5a3cdbb1bc250646e44b278c5a565404b4afd83260cda29ec53d1b9e52ea0f0c2db03c1085e10b800895cb56cc0a64acba96652da3d8c47b08fa17ca2c4c7250b1114f629e8395296d14f629e91cf1f0e1ec429e91cf1acd1ec629e8347239e0d344df46e3972216045d345f982061b0484b87028a7b1c9451887b10e4a14f4a5b91cf0bf22eac6298d3b07262c9c6ae8c1125ae01e40f387cf0f72097c11e8389197117e68e78725142e14f43928acb296e1ec429e87250bf226dc38e86e30d861f4c44a87030f924434572864d15f92cb6301942895fb15d456990b119c92b962c385750dfe3424a218d0d19463464a2f8515219a04e465845f98e4a14f4a5b91cf18fe3e3c36187270f9e2eec6a08d8b0f720e4c60f807903ce097c11e8389197914f68e78fcd296e0e4c392853d047e1ec48e78c33190a319438e8c97160a1c9c647810319062dc423e847b083652dc4948be503ce01e47c68def0af617e4644453d847e319423e841b0f62473c37f87270e4a14f46a78d8f18fe31748ff8ae5218e145457e8d788a7b52dc1c9853c95cb040ca4d86c28a7b319462787250e3a08fc23e864d08f6106c8c295f50f6252dc4948d530a7a2b945798b3f168e2e140f3820b0af63e842fc8b2c8a7b0b2c08186c31ee61f442bd88330a7a14446ad91d30bf62a8456981b70ce5356e28a8aac9aa7356c5d58d3b18222c9c10581e700f237b2627c7250f6252dc8e78393189e2bfc4948bd700f24802632c6ff0cb6319438e87252b92325a632c6ff0cb61ec48e786e32b921c9437f8d53288631942c391a48f631ec48d94bc58e4e2f825e1c7270e4a307a5c2c6e31ffe4b5a3d8d4b7239e1c943d8843b119a168411f8faf1eba040428886cf0a4a19345e191570dfe40741b48111003a2e125e1cb7116d22f0c5e282cb1f62180c93347b1a96e0e4c89f87b09f9b3e1c1a68d6786a627fa3d8c725239e479c3028f5d13b23f343e988950e06359c3d88ee90df229ea7e6c9f9142e4b5c5184e039f9a08cc8264c6f859a31ba2c4c5891c05469638e91fd168e325c44681032349480608a8be9000547feaf783470dc2223463f911b068e1bfc3618d4ea3fb1c743818c97068e319a8fcd6090b7d47d69de95c128fe10028f9c7251acf359c5394b658e4e4ed20b7c16f18fd0ad613e83e9056918e6229863916c947c624994410a52356426f85d08083071402051ef8456582a8f5c3912721479e37f865a9d07189481d4e719d0608ac73851e5aace4cd412380bb27d10d564e9835514ad2fe603780a129cd0abe5fc82ae8167181c05951e3a9fe47766e581da9b27183434d8d92a3b7439c9d148d991b20932691c07300de02840568d22963357d458c823ea31f57d478d4e658b42196a69acc7907a61c62681d18f1a6912165578485150530ae39289da97f330ac6818c2b17f139767328e5ca3af10c4a2d4f1b8d461a8405e42c780920b1a533c7251e351abe3578a670d2d25f6167897c97f30ab45fc423b86f24c5c11d8483250d47460db895ea39f0e44a5b4baf8a2a2eba8e4c7251b0d471e3928727197943163928abe99831c946604fb5a18a3ed28e2c2870c594646143823ea14b124c4c54d33816e02e41e48d32812b0ab404a47758eea4e6a82cc39119ab52dca64410f821e335275bceb720b1427e2938ebe816702cc3165095a57e1c6a849d5450d5929fe2108a7e964313b42748b208ceb19ec33a86a3273524ee791840f250d22b6396872b14a91c5e46188ad1276231a113c22707be1c5a81ec1950e312366123910711b13e0e89d87189e33256438c4f1182a2066438c44e789ce4642323cd7d008e026c04284bd0152433a01dc03b0c8d3c3e5cc8e6a8167482405946638cc602e444745b98a3216e2591c421084a2c8a686cd0d0af6161c6884c9fa2a63a6496683d32632256a649c725193d16e609c85b88e832484999874124891b7e36f86e30e4a324a010cf1908e200826cec04f008e06822bfc7250afd2c6e78784691e212c5e81e89b890eb2c5c43a8b1a9ae345648b44a23944611cc8e24a23a12611bc84a42d588860b5247bcd9d0985184ea7d909e892323dc7c143ad944e28945178a23145a0eb451542198c2608642484d59814e02a435846838d0635642bc8d710d0e35d2851c47508de42e284fd09f08da4292850c71f13f9) (ReplayFast.packedGroup 6 0x2bf659084c48bcb18640fe834122422bf42f28f9f179b0f1478a4afd8de206041c483412242186432b863d0c82387457e90f321162c840e58d38968f18645b3872117b12c8696082b901aa007c25085d095fb31845d34ab7846e3eea478c21710e9234e4068336857b106c26282bc90eb272c4cc8cd9137d1d5630c872116cd1cee37883a30442179657e8c28874700b416d8bcc83030e540c043a184623db210bcab70ea9060610b95c52232085c30683410de206042f28d530682085c88c860d0c9e234c0c085e522420e248f6814d242e4684a3f8d352b7e0e8405f80d711e2045430c81fd0aea0d041838337101a1cec6dd885d0836131415e83a310ea2c847d3485d8c46217467388330a7d1cee0fe8b470e7517968f6921707121bc41a085e51d8a2f0c8fa45e5a3da0d041f785e49ab7139c7d345e58c1a470c6144181842e183488c86f1068217940c08d5385b6086c58fd505067906061a085e52242446410b860d0c9e0e240c091071a6a23c63088735268d18462b2928883030454306862f0c3207f41f18341080245248798247211619dc3208181172a23c44428e6d1ce639dc3088e6891e3045432f861903fa0ba458f8755937a07ac4ef45e5a232085c30683410c9e234c378875505b617923aad1190682085c32785a90c1a234c1c486f111e20f0c88388af174e34d45e187549a7318640fe94fb1a7235062738fe88eab053488385a90c1a18bc30c81fd0cf6301c01a8d3929f63bc47d587551e7d34e662f8ab703d626f269ac60d238523c6306840122923b3c12391c3066d234e016801b005e31a464c85a8842f085c16ec3c51235085e88c86190cae169408a847d0682259c1c481fd05ba007400d8053042e48148f690d728fe1f5c09795550ced085e37888d32a261b5410b42dd8c32195c1a0896705ba48148f690d707de57c4614409787de19dcaf8809685bb0d0430c865712ce0b7447882178de234d416d82172a2534d61c488d3237e02dc69a4b1f83d2587233ec61903fa469c55b8f0e85bb0d0430c8657005a234c88c85a5110a0d041c482dd12ce1bc447d955525da44642d281150cf9234e110951722fd19f630c81fd178616fc8d394fb156e39ea101c619003200ac2258027022e028405680730052377433e8d3911a64f841cd88b9117a298c10181ed163d34e60508019015a009c0398ddd0cfa3ae44694d35878230a2699c4e71fb5331e16e952e830304ac0c09346997b22bc884812e98a746dc55a4c4b8e422b7a607cc0f174d159e9b58566985f0f1472b4c29a9d650f2246c48d12b5303e36995551f8a16fa247c0a9091e13e42e84bd78b4644625e6cecf06752f163958ac497871bc45cfc6d30dae23ea5cdc425089d04260f6810896c3144c2bc8ed6969f012404d4b1f9fb211b47ed4acfa5924cf255bc1ed292525d66808cb51e562c7a4afc04d04051b8e5cf8bad1a022eca2c3cbcb01da544a2bdc6e30af6161c5c948ef89fe1202448c619169d2216b0f871f17d121ae5cd842517551be674c86f71a691afe16880270156368475e4439835e5612041c0830872068234ecda10c7a025a333c6ff0ccb416467245e58436544a2c0c0190056112ca984563853e192228ec07312e90e963ec83a526ad146e0f294b687b71be429395cc87670ecc76c818d1ebd0ece0c281891e19050e24981430b8107961ca81e4864700c488241e5a39e3f340f294b683df0b3c4ff41e5a39e0e4c0f2832303de1c9439395ef2972307a0f7d42b03cb0e4c1c48725064607946a188ef29222d6a0f2c3891a821c7419183b31ef6337430c87ef189a1c941ed941f0c02128c49e8bd718aa312c61c86e1112208f4167888d03de0794442886b0a36147428c8667281e4c6a1edd41f179a30bc2c083da87670e241c983230766158c2f28bc52ba241ca2f2d4910e4e31b22b1d42b076707541d985631aa6359a2b1c3b31a82075419186010cbe356c3708c53111a21ac4ab895f1a66256c241848d0cca32bc9ef43db8e0622345b088571c810ece191871d1ef628d416595d129222d7a191c39306450d668e08f2c86470c8c1d98ab706b20e245e181ed0e4e32f4ae48562876750ac191cd411aba1864aef8323159e33743f7869d07661c9461443b387661c944468d750b021b82191c71d07120c8c1ed872513f10f6e0f687251a860bac3e795c910b61792191cd4107b60ecc0f686bf0e4a22346638703064615d420d81610aa234e46ce8c0f03411afe0f686be9abb35746ca86ff156e1c943938c7f1b1e353c2fc8563218e49f4ace8d929b2b50ac6aec38903aa35746a983db1acf356c3928c110bf22bca6a9c3b30e4a22347ae87030aea354ca5d4d5d83aa350450a8f7b0e82314c6adc5751aa734dc8314c538e4a1b846298c59111a14544168be90a71350630c86ff20b235026a1c2cd1bb53506a5b80791a770e4c0fe4d099d321bdc78d871499d307a412f47018a4221dc674407980f252da2b1c7010e4a57bc60f85631b0d32f63928cbd128a2d945b54079872201e4672d5df06a645522f2cac50bca27e2531d04914c5054e2908152998310f48c14c3f868a42d2308c22f187d078630881e0882f138420b4c918df63832217c047085d322606890d88c1f18443074c3f899630fa44dc15711351d2e3a588be98df398c9a54c618322)) (q (ReplayFast.packedGroup 6 0x2b4050807500de01cc69188a3058a2bf448f8f37055a3ecc2da8fc2877b373c19a41e991660606378861906820604498870b0b4607a416882e7087e4b341c894ce83d30ef40c083410de21c2c2d386190cae14fc31c839b03d1192638f88a283d306041a086f10e1607a42d386190cae14fc45189310e3e2dfc9668f51087d18e630c81fd057e3e7c32092cd299d14fe1c9853e889f534c2278a0b140a2d8450a444f83d6113a29fc34103021bc438585a70c32195c2f28389077a168c498839529a615d410b844f14163404502444f8a7e1c7c4ba8aa4877b0d0437881810e16169c49886190cae0ef4168843f259a0e44b00443f8de218ec32088fa877b06041a086f10e16169c30c865703d2168c49883bd1146272c4e384250e3e2dfc966867f0d3619045e185bd0e5a120c2278b86877b0e4c371818086f3394452542e7872e2e9a0f4c18105ce07a41cb818105ce0d04378870b0b4615d4498843f06f2228c6e78389072a19245f485391056443429f83bd18b114fe0f58bcc877b31546338c39077a2bfa1bcc181068224c417381e9087e1bc438585a70c32195c2d185750c720e6c32486190e3e2dfc197838d084a3b5c29f883110561cb442d87dd0c36188c36381eb116a285461a8b0906f118e60c082e7087e373c31c46498a2a144c54b463986821bc438585a70aea1c7c53b871f068224c432481eb143510fe0c083410de21c2c2d185fd1522373c89941e986821bc438585a70c32195c2d18575126210fc31c81e914e635a421285371062216c4c089f883d318641c583910f560cbc420872d19be3b5c5fa81e919d5210634d8a708f570e4430c871f0e5a2fdc6778bd303d307a4680463987222a443968a4e887f0d04378870b0b46169c2ba89310c3210fc1ca8afd1146303c0f485fd0a2a1c7c5bf832f1a0210945058fb9287117f6504834f149d10fe30c81fd06821bc438585a30b4e24c408a843f15fa228c15f88f103d20ab473685fd1412282c680894a8bfb0d3c5e8443f86821bc438585a70c32195c2d1857512620e242f2843f10822fa45488d690a7220c442d93f30c4510fe30c91330e3e2ac481987992226192441a8cb510de3132173c18106820b9c378870b0b4e186432b89d90de21c2c2d182d10c3224c41cc85a7072215d47d28baf06ee0cbc21285371062216c311861b03c617f499e86d929da1eac29843778e3e1cb45c642e783021b8c1cd81810dc60d04378870b0b4e186432b85a30aea10fc4518bd9181e272c4e38515084a3b5c31c88311056216c3ee872d0c462d8c5c382e70e3e2dfc1c68cd116e62b6c1bb46e386821bc438585a30b4e24c437183951146271c396889116b51b8e1a086f10e16168c2d389310c321b8c45189cb0e3e1cb45e9889116411b8e378870b0b4e186432b85a30aea24c41c485e50dc621045b48bab16f221ac5f488588bcb24c474c85e48dc71c7c3cc86e2981f273c506834f14a529361a78a4c97b323c44cc4bd3865e336a0c0c181072e2e025e6caa1148a3cac4db4bc98e562f225c0c3351b9e298a5bfc9dd29d2286a19ac3350e3e1cac55e4b5b96fe2c866808b80908321046518b5a908307a40f68b688faf399c42081e917a506060c087d71642193c1a086f114c618644b38ba785a20e643ed8305168f084c594d513224e4ee419d80b7025d2c8637883410b4a1c2a580c38b10191f5e0c086190fae195ca05835a95fb27941a789de94c72ca447bc9d114aa0d3c50748f193460d3c4ce485d8e5e27121e5c2d10de21c2c2d48125824a04341e581db2a251f6e1878125824a545c5809512824b0cec19c812511751f5e0c08cfc8eab23dc282467d8de20cec19c863d2a0919262128d010c46527c6b5418187220e540c0443f9b9e3c52174c6f1005a08843ce424b8de23a4c19b400b801608820c0c34104963fec88c81810c3207f437891ed05d2045410b843f0c9e259c23f8c2f197a22147148e551cf639dc3ed8e72887f373c88c82e90b52092c0c083890de2228421f456f8c3211145318d32887f481458886190cae085c2ba885d0836298c8f69205039612f406b87d7219e4a8432442e98cfa092c8f692050c32060488c83892a4e07f437883412242169432b81e10bca0ba45a38b1129f61d542b785670c7a1f5c2508c99087e12fa33ec181071226644df89c3137a04244eb45e59c3a0f143208c288497092c33e88f10c32085c08a834108020f140fe85e491e30d0420083c52a4119f630c83890682092c20083c52b0a07f488c86f12242169432b82e90cfa2d1ca7d82371f851d56a7d8d408cfb0d041258bcd08010ba6607863d174d0b6608a82e9057b000c5cc82591d19092e0c083892292092c87991190de20d0415e864f12ce1694617873b07862e5416c81150c3207f45a385e5910a106611b8e6c85b304544e5867d1dba266215ec5e5057a373c88c83410b5218640fe83890aea3e7c32b8755101a2f2c16c9358857b44642f285a90c3207f40c083892292092c32b81e121e6422c320863d1c3a0af411a84191cfe2e54478841b098a298a478c62318be339c5a48f930e562fa220cd0f3223215d442e841b18d204545908afd00a6127420c8032857b186432b86411c3a18f488c85a921e6422c8a485750eaa39fc76f8b9505920af4478475593ba1d5442e871f10d5) (q (ReplayFast.packedGroup 6 0x204a1680bc85d3048c1a784570dca0d045c086450166228c378870b0aea106c31291010f1220c427488670c4255141d1867f05d214fc09d82072a25092e12584c18726002a22dc1c90502116a227d0930c4110e66e38f331b8e375472743c3aa2e53fc88741298da6182409442b997aa2392094c6fd189204a401941f58c1607d431641818dfa331a04bcb830db1002e00586ff2896373ca91800b80160ae437b80970bca0d04a2589310e1638ac1a785a70c9602cc45183790246115c0c082d9a22e0e8a0c0c2b90016025ca2582d90df206042fb954502d2522c0d6418186820ae437b800b012e512c38585e50df2169c1bc8931069e192c09184570302228c15f8e2b05b20e3c39686591a1234741e1905f1d6e1ad429f862520ca478c47d43c3855a1aec5c38b73047a40fa1d1c9c9149a281a1a7c9cd14160d3c52842d98572025c8ad839c8573025c125c64916fd048e4ea8a59069e284a04bcdcf2962373c1ca800b17ae04541c485e50c960d04498812304960ae416c844f261a48741e19127029a025a16ccbd7004a0d0449883a323da0fbc16c43c1936e374453943a397ae10e215cc12300162f5c88c8575004a1794325834112621bc415c81e30f560b2443a89c7139210844e542b98246002c01285e50c960d0449882b9240a435c8a289d5139a271c4ee89c92222276216cc64b164e30a4a2c87308573048c2f2824b00162f5c08a80250c960e241a08401078217dc6e191290572081416c88851e1d0ae630384c1047d092e091800b0712446401285e50c962f5c1a089310de206bc15c85f107fa0e8c21c930d0c4e18ac3d58ecf2afe0fc436b82db049630a42df8ee129fe02ec13b93070d7e2fa4b0d961f05760ab434390691e063d54832906f019a1e7a35fc1151cc227a454082ad1d463adc5734439822a221420c43a3a23217c415c81af17ae04541c480250c960d0449886f107464c34313862b0f563b3cabf83f10dae0b6c894824b185216fc77080bb053a4f0498388850e76000c73082551d6e2e3a1d1c2b90c961bc41a083f118520e8c9e094ff22521e7416c8be92c3e0aec34389cd138e115c7f24123801617941a086bf024610e420083c11b5d1eae9868b28824724c48f6920512ae482c091473b974a483474a46bfa23224c437885f107e21afc1d181fb00a2497c26246bfa23217c40d7864b12621bc41f886bf18521cec1d184c5278253fc05d84410a7e1894ab38bc703951e7608a864b0de20d041f88c2927821afc5cc82d91cd51afe71292c10c5a006c76788a88bcb1afc34f802b1582002c01583410bca4662371c71f17811afe00586570d3e00ac0128ac08d3f00ac4094659814e02a428089528c8b1bc4713458798a232dc6a28c091a8e0b346e6408b811627ea005c5870c8a002a2c3c7270015022e541811511ca022c6db89b88017002c55d872b0b0d1916507835313a118e630380088c23464c20045fd84362e2a2c3c00b15a1160e02492c08017002c53140b38bfa272a04ec6070ade1bc4a898b2927823b84059823f013a51620e7c1cf1dc115be378802d1dc21e721decb1f11f50de61bc89c683032bf44de41538a42181c6d88153125a3122005c2dd0016192c0c0412387de47b461440958c1a3b148e1400b877a002c0fe86510c56189c986912522321bc41a0839505ba15bc32c85a9012a449c1e1861102460cf462495210092025e80d887c812b07f432891190682189c315856f0b520e5416e83890802025c8c98ba923420cdc262880d012915be1ca91190de2166422791271e762f0c87d854e889f10048f68ba918510ef600581fd0ca218ac313838906820e5416e83f124be0ef41fe914921e6113c87e93b921161ac446984c5093a548436588d71a3d0e8611a83a0898351648df4095a74e0252110c4c104410cd659d833518c513066e58644883308d420c400b85ba002a04ac4c118be339c04a85831b2102566c6872b184232fc6c481e7012913065e48bbc80170d040c084c100160fbc88c85992c0e0e54a9093a72c3e286c4fe81e708310cb69d3961e801744641a081810982002c3288401164e189419686f12a0a0cea196d1a1065a14fc6ad95208a7f10c42208c488983194488c85a90982553c76d862c8983446431284c080170e5488c83411ff645241f883bd0496002c7cf9520812f0e243788401240a435caf88097188a47d2260c6f108861504219869e889f0e241ca91190de245241f883bd049600248df856527790ef61ca914907e21cea19ac1031aad06060158d82821f3294260402b805641640c0410d821a043a101c6fb0b0d07a65a48622830300aca258dcf0cce52c4015c1810c320d0401581e9004e006401493ff159d07a6890802907220b4405680270de21afca89922b0c4100ae0c0801900561bc430c834103d20cd438585a70b46112c46e820306f21094aff80a1015a348c1628afd123e2ada101c181066a0d04378870b0b460e541c489310b4e15d40f486190406195c2f2844e866b07a430c81812bfe028400c80ab00de009c03883bd022e0cd40df8bf911e208d46dd4335830201d430c83bd003200ac1a0833512ce112c03780a1015e143425f81e92bfe08d42b74335a23206041de80ad015600a41a085a90c9e088461483c506690ef60c093d5077a303c0f486192bfe) (ReplayFast.packedGroup 6 0x10fe60882ab19c510e615682ab14b90f763cb855911fa3baa1ecc72d17550eee38f8aa086b7201c6d243558e3e2eca19fc33f13f10a469be829123790d3e55082f58e5a2942020c39907220dac384804085ab55fc2df42c58e56276210ac72d1389010617e804081571cac43d404185ea0e4402080ab063a3d04a6740ab87220dac02082ff058a192c3768391015604c409980f90036302c2a58e59251a107a055c391072e0e2c37680ab05aa0cbc1ad934b0c1e0d3c3768391072e0afc1c582970ac60f5c0528dd70d3652242e8821506a90d6e15f845d1ffa21741ad42c5872e0e441b5804107161bb448182c5052e57f438742c5872e0e2c1c883d900b20afc16b8ffd0776201ca6840ad85560ac44fc40ab805202b410f80ab07ae028469182c50c96230c46388b311ea3b5445c421585ae06f410a835b0afa565a1edc0ad01420b12020c399008202ac1c58391015a0f5c01381310052088c05081b905fe1c5a1e9d21322cd0f2e724899e87773f5411590148083010432b43a1ab3a386c13a43778036467217cd21309310b561c88cfc851b4fb4845404187320e441b58709072e0e843158391057e01048c2860707420be41b58707051a0e2c1ec82d5037a11747fe960b00b23e2a16ac6070722198c24791f10a5243542f9428d85aa10f481d83ba80830e5c1d0862b07420e4417c82ff07960e2c15f828d07a64edc3d686a90c320f6c1ee84a308723ff41bb8fed205e41b40208e2288730e441c583d92b3a37cc5ed866113ed0dde1bb920c87bb0afca2c8223049a3ff46f9912887b70e447cb43d387b20f4c02c8f8487a71aa4851868329b50a361ec86a91ae60a347eb90550466271a1e5c43d07774d2c1c8838b07b2198c28280590c2639621d0c39106d61c241d043a3814e4a621d0c2fd05fe0e5c17c8391047e0e2c2a883d9057e0e8435483d91ae60a3485490551d663f5c84c853504662e421d0c05914450be617f82f886f30a44887433f8e5a279217cc2f907220dac4c782fd067d0d3e6058294867f0e5c1c882bf05d2154416b8ffd29b252d43968a910af22a8217cc39106d61bac312862b067e0be4027903b29da3bcc964433f87220dac4c78397072218ac1c5834f067e0e6415f86eb11be0ba416b8ffd07420de452543a19d920e843968a1f041629621d0ca3104162b121bcc72d163a34ac63d8cb10ffa346219fc397067d0d560de84e7204e3f9c8f78f98867f0ba41cc8391057e18ac31286eb067e0e440de82bf07160b54221843d1b62023478884e706a210e47fe89af134a15f44d5434f85d234841a74351938e27344ea8d4913310d3e31583910a0a0e5c77982bf067f11747fe82d685d30f44ac6910e85b310e42368dd285af271414dc72d13b10a0671b8d308497382c2348e0883f33d6c2368f5883eb382c2368e0e838f3a9c2348ea4830329dc5648457154904a62e586208247325c7e3410d89be1882057c2792375025e26f86b080a70b0c29e401780a6005a04ad5d313f501ce3678b9e8057401426b900c80432fa4b0f86870575002e015807320b2002c325802080170b4400580212bea02bc05680ab0142009c1a08f4b067e3684227905880e700ac005802106a2192c015800b06a20084afa80af015a02ac050806f00ca01cc03883410d5a3d2c09182c511460254498865111ee06fc286837909da24d485c902b20823dac8348e1f1f361154140823102fa09548b840958056002c1a880a1015e02ac0568f4b004257d435683411e9a30a45e180b325ce18841ee402b80160084015864b07220252015c39100550256459890706a622f2015c00b0142006405780ab015a3d2c01488b307260b040fd8f9e8043002c01588f4801704a404b86fd00160b441a080210c0a42cc1dd933d0c9a192c16c945a804304340058129005607d41258341012e24c416894a10dfa0e641cb8d9b037a084c32791210e1629b4967867d0042141404a8bcb1602541430682e911a902561c581c70c7a190404a804907b635f2086c00b025200ac0fa824b0682025c49886fd05a20e2c99e8399021a366c0de864f0e1629b4169867d06aa008414d864118161d62094c34100160d3c04b818103f20134094418180164164005834107320e2c04b834f07220e5c15f81f90dfa0b44498865122421c2c0de915905ae060419e8f9f02265414406960b009e181c32383310042271a16bc00b0682025c1a781f907324484187893107220f0c67e412983ee04a41dd41f985a20c140fb81f902520b5a1aac341012e002c015824b12620e646cd81bd0742274a1a7c1f5012e00ac1a0897904950b661cc916c812f0b6404b800b0c96416216cc2d90056002c0fa824b0682025c168843f1e810b660fa94ce812f002c1cc800b20b20b64005809706821bc41a782d10fb5025e37882d900160b441a083050c4e2ca447d9127012d0d3e322865107961bc4168830503ee07e400b8ed10e150ba60248d7c85b3002c0fa802b06820494125c3551581049616886f105ce04941688305072e2d1a0fac391001502ce36688a88017002c260802b10261944a25400b8166002c0fa8393289507d6015864b0d3e2afc6e7913881672e041a08dc50cb60d045c086570c8a002c260834f0246228c1bc80b308ae092c74c82e903ea0f0c61483d305b23a6437c84c5097a)))) (q (q (ReplayFast.packedGroup 6 0x3140c4818d1e8603d477a441da30e11642a985611eca553477a4415894612ac661840f2005101e0c181d9201213340ff80bf01520ccc411884b09de13d425184a70956401c80193e90b6613ea02fc1d9201213340ff80bf00be401c25380cf882a13ba02fd00f00be3fd406d8f7503fe076480480cf080e227420ac3331045101e02f8ff501b63dd40c181d9201213340ff80bf01521a2c34685e520060ccc411884b09de176425185b327d10cce0ff87a0819f3dd403381d9083a402202fc06703b2402426681ff017e02a405282a104fe034c4118821103e1d1c3a88853012632ec01d818d20023d0c1c18ef5006e401c07a84d9094612ac0968fc520060cccad290eb199d001e802900d03fe076480480d701aa3fd47ba8007200e01b402f900f04fe1ae4644405fa00e102406a8f7501ae3fd40ec9009201a07fc33f80cf00be400a067c4cd007a158c2528f671046208462182330fee203c13c842b1cba101a02fd007081203547ba818301ae3fd40ec9009099a07fc05f80a9014e017c7f9827916ee1cfc8c3862f08b235643568555250e402c23e832e80bf012c80380d51eea035c7fa81d92012017c01d826912e500ee330803b1f41017e204806d03b2402426681ff0152029405387430ff6033c8fd8459200218bc2a985611ab21ab477a87130cde22ba003c0d51eea060c06b8ff503b2402426681ff017e001c3a1874d0e8e1fec4148b77082a13bc0698ff30806128c661900e800f03547ba818301ae3fd40ec9009099a07fc05f805f09de034c251900f0c7e3fcc5bb8007230e105231fccc31a5e18fc909400781aa3dd40ff800717c510560ff81d92012035c7fa80d3201e133405f84ef094633b406a8f75030602a4052845910f2154c2b0862f1dea34bc6ac8ff30e1a1fc441e85d90b66105424c86d9005e1bdc09a405f81aa3dd40ec900903fe02fc02f800084d7154c7e2405f81ae3fd413f8279201e3fcc338805f04d63a7202fc0d71fea09e47f9827f201e0764804808109721ce4801866100bd1e863a387c689b71f1c6fa40019046207c3a3800f000201721c1c0371fea019c0ec9009099a07fc05f80a7094e313c2778f6704a2095440f86611fe632ec049939b1e860e0c800441d801e07fc05f87432b6d07fe8bb81d9817e037c06c80dd1fea37d47ba8067006e10740ec805d124a3e84231844911fa3c2c802893903fe18ac3d087510cba3fcc4368279200e13443ad441d81ba3dd406c8df501be3fd405f87430e8a1d1c3a8841d089223f480584db1d02118c01b8067127200ac2a3804f019e03148008ff312563e8428b92410946055c0ad90ff27523d0a495c8b50c56128c495825100fd247e4958ff291fb11bc80248fb8f7a403247bc7391fe523d6ab688f18aaa403220ec0bf01b237d406e8f750892136c20e8e8089b71d243c8815f23bd1076802841d201e03646fa80df1fea029401587430ff61d1c0628ff309b6154c80684c111763bd226dc459252a55b42019003200e12d4661441da01a03747ba818301b237d426d80df1fea107479a88938e8e24e43e344d980fe01f412a815727523fca20ec0df1fea09fc06c8df5006e019c06e8f75017e401426c841d201611bc5f187430892214a20ed00509b2037c7fa827f01b237d403380dd1eea02fc23c88930eb61d4447881ff80a200dc315841d03fe094403f8eed09463a042a388b491e3019c01b866122c9224e06e8f750893060c806441d8892107425188931d01237600581e516d90b9e378835d12f20b9a17bc02f2b4e4d2424c40ff8bc60bdc66b923501fd235e358918f0d59235641990d091a7002c51948918016289c4e6889106920e44528486d896a4354205850524ea1114ad3934d10d9230e064927090bb21747c248b99a16299245ac62b088907a608181e891530f747fe435b86b63812451c5a71a4122464e68345141521f62a3947090eb1cb450b42bd857a3c3a437c01d256121ae035929a90bb11d4237909a90b33b24823484187e217da415cfcf209e096470948138dfe475c29e431386260e44502960500162882189d4b500160c4c5be47aba17a46ba3cec79d188e0e443d58ccc8f3f0d74020479d8f563334a66879d1b9e31da3cecd1110562ffc3cf879d1026343a415c7ab07263332409cb93100f0ab4105950d25ad1ff611e8949235d1eae3968d108f130ab43c4479f9726002c1a28c768f3b344438f8d15065e192c3928d128f13079c925476188da1aea3acd16b08ea3f7a1d3c9c113fe0e9c4df473b85be3a642db80bc8e6314849a58d5123024cc43b0471797be300c574917516a11afe33089da8d773fc402e46a9801627022afc55f0db11a7e3908a2a8d0f04bc63e812c8d0751d42df455f83a6157a1b5c36b07220da233ec0c900c50d2e03582851b4509ee03684d1231908a6005834b29e507160e2827b04525772331c31d0c4119867cf8f068cb302b416b464986ba4cf20cdc19b1175191651283431411184e21d823e8c1f27ec11e8a468c1b523c9ec8f9c8bcb12ac86d83868b97029c05283d6818b03145bb45638992129487b43b788ca0eda1c0c38126ed13063b687fb0ac2135cb06820c891f372c8754439891e41aa056c439015a2792247cda71e02155477e43dd87ba1e5c119822f1dcd11560ca891a887f10fc15882ad17e1) (ReplayFast.packedGroup 6 0x3b407790ff1dea3d0c12385530eba43b415a900b0e9211bc7a387c7201212ec6fa42b5848e02841bb85b10dde09f631294ec848f02840768ef5200a091c2d4900a848f1564237879c845b013ca0b41ffa82e3ce2062c55720190286050900b018a402423a80a12016031480481ff201a178453541ff8142402c80288f1014208b4801846320160314804853303fe5752116c24708c6028480580c5201214cc21a900504f237d41168f750bd623c454c427991e21f1c0ffc1ff0e91091e23180a12016031480485330aa640147a381ff8fea162c2f0900c8143031480485330a8e400c0ff84a308e200f405095d483ff031480481ff0b4a29f42a39003000e12ac6fa822d043a3dd40ab816b1e8605f406895d50e921e442f781a683ff03142739008818b031428280c5048e11fc299900b08c6401c80281ff201909ae23f900a84d353ec8064247818a090e00384dd0a1507fe2048555056e08047ba822d1be903ceaf3858e818b4014062900b0a6603cc7ba81ff2006119c20280fa840311bc0e941ff896a401c0798f75018a402c299846f081203ee15b900c81e7031407984350a8a10f407d41d988de15640e9d5e50f8d03ee805800708de504c1978191032629dc475900d0ad61722079d00b200615249a9851f048655348068f431dea155c5cb87bc818b128c2998547200600f40629005127210a43fc874d019f1f1c02e8df501964b547fa40c5a0063dd449c80c9007a0174050d0050e8a1e542144099822a0444079854880ff11fc804407b8526138491a405f9d9e3bd2009c54722d9001e03d8df501ae3fd4806805f1eea060c0ec90090bce004c266800703fe02fc05280991fe601fc12882690cc219f415a87430e921d34800879110520e040d5889d1e860aa465d40998306179c266806b04f21fc45bb8c890f221d1c0d582b10cf901fe03d8df501ae3fd4806805f1eea060c0ec90090bce133400386d50da21b5c05f80a703ba091c405837f1e8640040348e4c80f7403402f8f7503b240242f384cd03fe02fc06781d9201212ac801801303b2402405484a3094e4fa4803405fa01a001c05480a5014e2e5406d8df51fea017c740807b0efa01fc1288255018a3fcc7a1818903ba091c0ae80e724d101fe03d8753014a029c0548b951bea00dc00981d9201202fc96f8dd900fe400c80384a327d101ee05280a701522e541998df480bf029405380a9172a37d401b8013201a001c36886d703fe076480480a101e2090c7a1818900be01ec0e982fb0ece100c10081fb0c3218ac128900309564b7c599842a80f7029405380a9172a37d4033803701b63fd40ec9009201a13340ff80bf0cc23e843e2917904b21d1413f82790ea2403c7f98dd900fe1054803405f81b63fd405280a701522e546fa81ff03b24024026804f0cc23e8480187c504b2473496f4013800e1b5c2d985bf0026055c0ec9009201a133400380a501f631040a69001070a063c7f9805f1bea035c06a8ff51eea1fc42f383e90f22451a02fc0070026055c620900101f602940a683851fe640340c781d92012133405f83332c85004e009827d1eea036c1358df5201a01ec04c8383200a017c803407b817e076480481ff201a13341358df504fa3dd406d8ff500f6001c2eb8553054e3bd407b8ece80f700dc4258849107a1d1c3a888250f8a01ec15684f484fb0764804900d099a001c05f80a50bce060c13e9001083a3bd415385d7109e101a153d00d05071584802427da01a060c0ec90090bce09ac6fa80bf034e40340c181d92012179c03384cd03fe02fc3c58793108e20a42ec84ef0e1a1c44253900f2352401c338828310a509ae0ec9009201a133400380bf014a035c06a8ff51eea179c0c182a7083a40041f4827d214e1e2c4238cbb0bae09ac7a1441d81ee4eb2203c793034d0a9e0ec9009201a03547ba85e703fe02fc77a83250f160a8e260900484831ffc7a140c5800e1b5436886d7014e094412a880b1fe500ee2649006800f001c009d005014a029c05481d9201240342f38f75172a37d401b80db1fea178480581ff018a401c01d84a309d612ac0099003201e103c13f824128461984315847d161d090680484ab20063fd4128825904aa3e847f9805112e500ee0629007014a029c05481d92012179c7ba8b951bea019c06d8ff5099a07fc01d825104b209547d08ff30e724c84807865f04fe1ae45d08f170b9e1a54413403b814a029c05481d92012179c7ba8b951bea00dc06d8ff50bc2402c26681ff017e21cc3a98757230e1d1c41487c5007613c41538b410b9a1fac22f90030c5e18ac23e8656818b076480485e71eea036c7fa80a5014e02a45ca8df5099a07fc20484a7018a37643a9874f230e1fccab685c7090d03160ec9009094e07fc05f80a704a2096412a8fa11fe64c8432f848910221fcc3a3881f0f8a0ab4278400783b2402480684cd03fe40140038df5080e3dd406d8ff5006e017c80384a70706313c1518f6680bf00dc06d8ff500be076480484cd03fe02fc00984ef1ece2084330875110e6094412a88f68027036c7fa806703b2402426681ff017e02a405280a1094612ac20a8ced20063fcc20793e904f2126c32f80130f5e462c3d987470eb64f2401d81891dea01447a180f50d0d004e12a8279081e09049b681c300263e84667852f083a)) (q (ReplayFast.packedGroup 6 0x18413b80932001034e80284cb00763a0401f80c700ba1d0c033900f01a64004145809281a700ec740803f018e01743a688290e8e4a749448ff50c4a034c79a832f0b9e29da093cf4721da0486106900c823b138c8bb411980763a047a1815d0182400c77282632012402c26e80fb88fe10b2067c18920190316067900500763a0406480fb0e861d243c880c502ae057c6fa87ad1b8624e480684c11dea0e3497640c589ba001c062847f0a0d03162ef80c481f7032401d8e8100721374003805d08c61422067c03b1d023d0c073815902fa00e406480fb0f1e1e343a3877b00ba04fc067893881f7032401d8e811e8605f40ac91de819f16cc86a407f80763a0407384d70aaa1cdc2d990d520061ef4a36926e80c757548dc8562807700ec802405b8716045201dc03b200600f4805805b0bbe119c031853300fe3bd4add883901431304806407f80b6018c01d803d02c214cc80184052016119caa680fb1ee9018e01b800700c637d49ba807f1dea03b41cb811880ff01fc02d803d201600ec80184670ab202843ce84fd0901028601e811d0ae101fe0038037043a37d4031c03d201600ec80184670f8e1d0c3fd88fa807700f48058037200a00ec80487ad1bea018c80388f10401018e802803d201611bc01d9009081e12d401b87ad1bea40143e387490fea018c299847b2a79018e01e900b00b6177c478858a8077401401e900b006e001c235803b10461d1c03f900709b612e410e403ba00a018c050803d201611ac265804f00b6177c066803b09de37d425187c7089a1d243fa862b00f223c42c840a1806e456203fc03d201611ac8c388f480c714cc802803d201611ac01b805b0bbe001c066806310461d1c41d87c71c66164c6fa8fa10dfe087431584350cb9018e01e900b08d600ec13c8df4807700dc3d69009000e087401e900b00b6177c0668475007500f6003805b006e177c802807f007a40248bb84cb019a018c80185470142128c27788230e8e1f1c7198df51f4209cc9ba40a180c6400c066803700b6177c003930b2a7a37d420787c7200e1d342538126807b01fc01e9003006e1eb46fa8547009e016c80685f11eea3b1c2ca8113096a3d0caab900702b616d44d6403d80b617c47ba900d03060324015807f200a177c234803d00ba1d0c3a487470ff613043c892951dea451c2a980ed2b1e04bc0cd88d11d3240048c683a914ed01fe802807f09960504031c03700b6177c1c095d5237243da01bc03702ee37d201dc4a3097200ec277404381821f1c0678748806f08b40b98f75006e0304021900300b6055c2ef87630f1e1e341cc87470ea21f1c03e8463094610442fa40438182010c805841b00b6055c2ef900d1dca40242f88f750306069c449878e8087055c0318ef501423d0c2ba804300b6177c23981ff1dca42bc3e384a32012401c3a484dd0f221d8c7ba914b2a9a1bf4ad28568819f1e44062c449034d018e0628063100223ec80240a182ae05940e0406382ae016c2ef90ed0f221d741928f4302ca3dd202dc0cf08c6018c090900300b602840ab8171094612dc6fa804303fd08b60b68f4283ff1f1c06092a882e3018c121805a8143016c0318007014212dc10e40a1819e018c2318df50f8e1d143a8805b09ba001c0508fa10a16128c0b840a180c6016c26e80070a16033c23180a109464f141288303082505c69e2851704a23c4c7fa91ed1809016e03180cf04d6401c0678463200a016c6fa88f103a5016e090900300b6055c0b881c19eea0a24806405b808e02840e090070242400c03180cf08c6001c77a847f201640142ac803d03fe074cab68df51002201410e90ed0e9a128c3ae8be3119e3d0c7ba85b30322016a0ffc121200600f4067846302ae42bc6fa817102d63dd47a18e2d17c50486031847b019d018e031900c81d31fec3b6845900220482031c0a100c63bd407682b503fe08b48014063a01203a48058063019d0ad680480e9201607fc801804f019e02840e08ef500c7118c80280cd031a43c42608de88003060c0688823104a00043a387910f8e018c71991471bea0a947d091931fe907fe074900b201240342f084cd03fe3dd4aea82890e9a055c414838121ed07fe00381ff201a03a48059009056a3bd465090ed0e92575215ac00703260ad40dd40e9a01203a417d90031eea034406784632baa1d344148333070240342f38ca88703001c25184ab043a37d2199c2fb200657543a487911eea03440ab8ee51bea05ac7a1817d034e179c80642fb88fa033a074d009019e03a40a0c47d200503a60508007019a57543a1876d0ef20ad408a81bb201a05ec0c98191032a133477a8f43071640043ae80e922ba32ec1d58a3f0b8e050215ac15702e20cca123c7fb0fd640120ffcf4302ca3dc2067c2b50142091c17d8f750b52154c0ff9003007a4014067837f8e861fec015929485f70ad417d837f0722125c4d2437f85f6028408a42fb83fe400c0ab82fb201205dc199cee51be90bee06483331e860bec1bf87430fe614143e0900d200e4014251952c86ff07fc801803d056a017217dc1ff200600f40ab82fa866707fc801803d02ae05ac17dcdf505f601f43a98747056a1f1a17dc007094612a482183a319a6401a15ac1ff1271091e80580a117ce4f0c80580a108b907fe12380a1009e07fa123d0050142) (q (ReplayFast.packedGroup 6 0x1bc80690090bce03440c18001200e00ec74080070f1e208c0d381ab21ca055c0ac82a9010a3d0c7fa826504de03d485683e527f216f202ac02b201a40242f380d10306015403191730f1e48ea031c03b1d020394031900c80ab00ec74080e50056403480485e701a2000480384d309e601544114063841a401202ad00522e60832022c001200e403401590090bce018a015c02b200a24e402a803b1d0200ac8018045201a060c0009007019209ec3a3805c80ab01548068087200a15541354087805624e40159003201a401401d8e81008a024402e874304ee000480384d3000e4bdc260862f1dea021c05084df012e235c19740a1a01e1a2c53940878002401c0cb958101a50156048803b1d0200ac80180450002401c8028939008500ae806818300763a0401580551dea0a0caa5917321da1e3c3a480a104ee02440d283e3010e1d92050d00d00aa3bd4141803b1d020394000900709a6060c03680c922dd01560508f4300aa16cc856838f02a9015680280a11e860314000900700aa0324231802b201a134c0c1806d11861d6c2ef880f0fda128c28240c581ea065c038800704ee02f426f900f04fe0a2c1428ff520023fcc95c839527510286064803b1d0200ac0009007201a134c0c1806d0b6a345c3da91610ef21d7c3c58277034a0f8c043c2a525723fd202ac02b00aa3d0c0388087032e0004803900d09a6060c01d8e81000e00e4064805d0e861d243fd87f302961e4413b81a7017a137c8079005081255b4adc85c70d22122a043d00d00763a0477a803901920174151874280ab4034000900700763a042da87fe805700ec740815702be1eb46fa401180763a040af803e800300046fa802b1eea00ec740815f007e0044801804500aa0314251893903fd00060158f75201a060c04384b72012031c0ab8087096e40240158f75201a179c26680d10946028400084ee818f00ac7ba80d1201a031c2f381a6810f00ac7ba8087201203440089003201a060c2f380c7034e06ac0ab847100021a4a063c01120061e3c3a395d48143004480184652009021e0158f75018a0152015c055005637d404384dd096e03ea043d009010e4012049c5b30941021e00890032baa1d3441487430ff61d1c0668087005637d41c380931dea3b3c044819300363d0c03480cf099600448018075000e463413b80bd09c2403c435868b04fe3fcc1db8ff509464eaa049c08700be004480195d50e861db4090405f80763a0407180e500bd021e0089003010e1d0caea40878aa600441239002805700ac03b80c10aa60044801803b200a24e41bf86ba8057004449c803b00223a040158f4302ba400c02281ff09460462015c06700763a040448ef501ca40340c68087194e09dc802802b0ac203048b7408781123bd4806803b1d02039400890032012401423284cb00ff08342b08777100a4a52008c05500763a0403f8df5002240140439009007e031c0af815d1eea3d0c8bb86bb0e8602240508ef4811303d4767408780aa137423c809280ff012c00384b9010e01ee1cd808880ab40340838f4300f637d48058483000e015408e80cb20123fd426e84b7058e401423780f302ae576403f40f38aaa00ec74087ad00f2400c29a80f30f79049e0f68b52820f40340839009090604760668054820f01ec6fa8483096e403408381571b86015406582711fe9041e08385bb00f637d4806900b023a54440c887ad1eea0a24801411d800e01ec6fa84b7023a021c6e1801b2899047603d8df5201a120c0b38f7501920152083c07b1bea403425b84dd201600ec740956927d612640b39003200a100c7ba853508ce0ada03dc483201a030402ad00b200e00ec740803900aa402423a85e1099a0174b0887430ff60474083807a823b401c27086b5201d041e80580552012178423a84cd00763a0401c805d0e9a20a427784a327d216cc805900908ea00ec740803900ba1d0c42385e1099a584480285550e3e1752069c03b1d02064c0cb82411ee901ee03d900280ab001c02a900b00763a0401c900308e601743a187fb00f71ef48024043abca017201fc03f1fea050408e80510c5645dc444825104aa247a01fd177020e09440a0811d00a200ec740804301ce3d0c03880e51dea038c80480c7007e001c0ff87c7094e1d1c8038ca503a240347f984cd01a63dd403d92bd201e40040c7886a823b0474083d1771111010e0a0900900763a0401f80432016049c0ff87c71112128c3a282512282041c082853305ca04743159232823b094403b8007023a4e7c789412788d64012021d00900763a0401f8043200e129c8bb81fe8087050480480c700763a0401f8077002240148bb876103fe22243a18745094609443b687792282041c29980431eea40341068ef51d9e3f14016896f01f23d0c0c4813d0b7e0dbc09390be808740242f78042828340247729002823b3e847fa8661113d004623e801120121374049c4b5018a10b47ba4011818e047480284cb00763a0401f85531e8e01743b591610e861d143fd875108b2004480680d31eea024c7a1818902ba1efc9f3807d111204f429985b3094609441b790bf28b21114093c5db23c9034e01d8e8102be179c02140938aa6401408e80c700763a0401f805d09961d0c3fd84590022049c77a8197201a15940338075000e3b3406984e1017a) (ReplayFast.packedGroup 6 0x1cc449d829923c901ee21d84330aea2eec24f824d00f614f43148ebf23e501fe2ba85510a9202643698cfe80f72b3406880fb0c1e37f202fc371072a10f4313855119fe0262012c08700be0094508839500e610f403d857506e204f42a8407b80be021c0128a112bc601cc1c989df142e577c50c89bf055a192c50980e114161944502845700f6168c71583f920c101ce02f95e3018a1934039807e818b031402f8a1702b626fa062ca1300be021caf18395022a267450b88bd00fe1bac062872b141e207426783930712282c5068f11140204e43288a0508ae3d4c7b48c3b1b520a4c16080d705b10316a3d95e2810f021c5088025abc6577c0128a18810f285c3928a19010e578c375931d018904ee1b182e90001021e0438a070e4a28643288a0509d2192caf1816b027603140a095e3078a0ba41e483c7142628144df86eb1416115c6d9902118761e5a09dca070e4a28640b58651140a13a43258a13137e578c887867f02e2282c372813b10ca21fc39686bd1406056e156815a82e34abcaf1416b8c96284c4df95e3041627fc6e780c4810f03143928a192bc650ec3928a190c96578c3288a050c56373c70b89bf142627fc1058a0709d21bac043807b0b46167450491031415021e5008a052bc64064282839511be26745068f1102723d142398f4880c714842df934925fe3582012c02500bd01564c385212692021cac84025937e015450980250cfe018c1af89ff0d2e218c42b8f2902b70e4c4ef4063804a19fc30c8063140a26fc02a8a130bfe50ec8718979140216945058a090dca144c4be8dcf13fd009630c8063140a00945038a1702b6438c2d3807a82b7443c1fa93e300f5015602a8063917a118c0ad8a1300c601ca0adc62f08c61352012c389004a05661c9803a80bb18bc32b402580fe28044df8a1102b2056c1c98a0913be109c02e86230cfe215443088f9142a1a6c50b8a130e56052c507802513fd056603f815900e6195a0adc07f0dd628044df8a111b9e169432789ff0e16284c16783410dce082c9af919510aa1f5442886af062e18dc2ae8a0a82b301fc45e806380c6283c0aac5a31a41052e34b935b28690506392872b1432283c090c59d024104fe21d88cd0b4204f602680988243438c37592af0ae244ec07c8568823b00742ad4119984a4b72083c30315dd03fe36786d70a4a2ca2060cb07019203046f585611b8103ee2428acc81eb373c1b440f3809a38ba074c6090c5903960fa81f902ba40a2069c68f1055034654195ad1371033e3cc8bc1184e079c631403b842e00ea066d44b296e0d9404a866102462e72065c19d1d59031e38f8c84818b1cb450140a191ca3cba04bc00b1f9a28643b98a328123210c3f0823a811f1bfc8c8853c81132b6429e4087808e03bc0b5811080ff577c50c407b8e56283a039ca090c96284403d8073141501ee5028393042e3402039c8bd103a283c031c72b142d017602e8a09142647a4505806314021b942898251142e1cb410b8a03232a38740f74063a21e0efc02fc8751405017650491e91416094410b8d0100ab193c502404b82062cc2007d205001d010e38f8c32807f3b34341403b93e628440f389d2805752dc15f82af03fa0254a259034804f06b400ac715053e1c62007c2c1195e4aea003c4191cde08cc74b40018076003c7ba801103264014003800108de402c2f894128003009c00a8001200e40140078f7503a600aa01dc027001e3dd40ab803f005705d46fa4027802a4014000900700763a04013900922ee00e40668042804f00440078f75005617c48068027001e3dd40c98001200e00ec7408007037204cc766933f25c63d0c1c885b517c9009e0078f75005617c40088027001e3dd401580070022064c0dc8dcf00760e442f8941b1d024cfc15c402b801e3dd40088193000e06ea00ac0150055009e039803b0a96402c0078f75032600047408007037204cc7e2838922320e447a185c311ca4304a6b81392121005600a8553001e3dd400881930002401c01d8e81000e3b3c044802701f203dc07f81bb1e860e4480685c50be216d48bb8a69135a168449140158aa6003c7ba801103260004803803b1d02055c01c802b1d9e017c04480f902663d0c00a85f1201a40248bb81890b6a0334aba4015801e3dd40038015037d00ae80288f1201500566e785bf04d1004677a90050002401c01d8e810072012c008802b2ad90046025803b1d0200e40088ef501ca00048039005081213440078f7500da45dc237900b076a403c806818d041a00543b787770386203c402848908c2197c497869122de032c0608ff51bea09949fe404b854e3bd2008c03b1d023bd40728001200e40142688011200624e403f900c8057200440290ed0e9a023ca8f40119dea004480484a3200a00ac6fa8001200e012c0ec900a8097003c0258f7480573bd40089009001e00ac7ba404b88f24b1a022c46f0ab201740748742805705d43d6401189460004803800f1eea129c2528df52006012c3b884e502ae3d0c0c2803b1d020394000900700c61dbc3bd813f0b6a4032007c02b002237d40229003000e003c251807b2615003e806802b2012179c0688001200e134c0c1806d00aa003c39e878b2475015602a8ef5010e00ac8bb874700564024068803b29f23a02043c02b002237d402290030096))))) (q (q (q (ReplayFast.packedGroup 6 0x56ca00ac03f0bee015436689210029021633082d680c700fc2fb85f508fe196a02dc05b0c4200fc2fb85f508fe194a02dc621259a015c38d87150d9e16fc9b385bd007e17dc02a802b0bea559c042847f1191015626e84df0bb900ae01f85f7010e137c01f85f50bee555c02a805700c61d04015805b22b204540899059009e169c48d8b190a120b9c2e5405b8b422b94475402b80aa00ac290805a8057018c49080551ea200ac37586d88057021c031838b00aa00fc2fb93dd02920e343518b1522b6015c4909557027a0444496802a810f015c0318921259a1c5438d86cf0b7e4d9c33b406380aa00fc2fb808709f2005436785bf00c61c6c0cc837d0235018e01f85f7010e13e400a86cf0b7a4edc2df86cd09fa113c82c85f527ba1be402a955700ae4bcc0ad80b7053a046c1c688c90222018c49680cc810f015401f85f7010e1c5426f8014810f17dc36786eb0b7a4164030d36b22cd005600a950a80ab0154367806080ab0154030c16d0b7d01560b686d70a4e1484369803f0bee1c5400a871902ae555c2fa80570bbe170462e8d2f071e124c1cc839b02ee1fa402a80a50a06172c81d800b115e045c9c085ad006a08fc197870907661244822824b06363d8a02ac399002a00fc2fb85c119a6148436985f52aae21f49c0839b0c5a1c5402b803f0bee137c00a93dd18ba050c28488a3005500fe9ee803f00aa05942df85c10d9e37dc0134055807e555c02b806100aa264c36782d480ab00fc030808720b2555c9ee814900aa1b3c36685bd0b7e03142f98de3194e0f3c38d8f1b0d3235bc32a40c580aa1b3401f8061010e4164aab80570be208a41b3811510fa168403187330ca601fc53a4055807e018404390592aae015c46f80150e2a178c08a887d0e020154356408780ae1bac484845500b60a52030cf51007e555c74c90f90dee456c08d85f1102a23ac08a82ff0fb500fe9ee803f21f21bdc8ad8061018a009c7a88087114216b429087011b620b543a08fb52211021e01f915b1d324f7437b80c5004e3d448a98015172a3004030905900ae021c976957f005a03c2043d3dd18ea456c74c895b1ea241648a992cd0dee015c2df84170a5e22bc1b680f12a262ca40eb808681e30db488f40c5807e018482c92cd0cfe43e42f8915b0dee002c02b84e1018a1a842f192e30b8216f40a285ad026e059c36b87b1097e0db432a8b291aca0e6c29e858680c300fc37b801521f2454c966915b1d32015c9ee881d00c22484350802718022e547a8895b0db234bc29780e58e12544c9dc8305010f09d41ce4061807e1bdc00a92cd22b6327c35684e102d2170201fc061123600fc32a4061807e015c0308de30b96021c2d38656810f015c82c838d005501860ca805727ba021c030829f09c20f5c75881b8810f065401f805703720e6c02b862120b200aa01fc057007e036c072838d272e1c6c149839b0bc6021a072d2a3212900fe02b803f0b8216f40c886cf0e320a5400a871526ce051c9438dbc807f015c01f862119a902169e79348807f015c9ee84e11a5e02140d686ad1ea2197c303909f007e021c05280bf1bc6037406a80f10dd624242d3891b052a0df41c58709074e0ecc09d814117d222e4072872d17a22be2078c6071ea2427c01f8de3017e1d0432f805720b208a41b380f10a7a1aac000817320b2399463241739c623abc0c6814180063aac7478e971d5e133412a845a81e3416402b8367045203c473280f591ca0abc74b40f18c0e09d40e7800101e2399447240f19d2e08bc4ed4087a7ba335c0309246810b029c00a86cf0b7e02dca0a8057a7ba0e241c980f1010e06d40d78cad23a206dc339895b017a246c38c871b0d461b3c2df92e12afe006c01780850936015c2f980f50caa10dc26240f5836a16b47da865280af03c404381b5071206bc4ad93dd195a1c6c0db80bd0d461c6436785bf2afe00bc24d80571236373c339803f0be236fc27e947d098e0c2472f408781e20e4c1c485f50bee0e54043862123d21c545df871b0d9e0f244b885bd029a046c4ab8503005a04649b2956705ee16b2043c3950bee03c41c480f5014a255c04395c902322472043c5f701ea140c1ca8389106e255c0a085f51b9e021c2d687010e2605c61b58400810f373c2fb80f50a060e541c48837014a256c697839112ae21dc06c81411ea2138c1c986eb1212246c36c811507da0ba429785bb004a05aca2c8ccf010e1984b0982bc82d70f040b9817102d637444d4417393663744537416b878205c46e8816b135505c638b89c70626201c510416b9ba2115c88589a681eb0e4c0788971123641640a080f50801056e3a086ac828317dc1c9829325a104f646485f481e30e2405c80f10bee13742f640f185be02e41c98dcf071206d4246895b09c250b46fb871b20b21b3c16a83f507ee00b41ef930d00f21afa062c4e1265501ee03d85a50b42518204cc2f305e2002c1658a3280ff4cec29e407b8e4e1c942d08ab880bf0e541c9857500be01fc21d807b0a964cfc36780990aea0b848f989070e1d02662ba805f072601fc03d854b0d9e4cfc9a5893f0876438c88c864b05d218ac78c83f907123c441fd835123120f744d54087933646244de407b8876110c08880f1071201ec3758e8280f7110c08880f1005a151421d85752b8e01ec3038ebf05c2) (ReplayFast.packedGroup 6 0xb4c9c486488293052411b82311fed0526822822f0001016623180590f3e167482d405980b23eec2348fbc826319840724059926241140058391112203941188149042604c47fc838b225a198c02c8b1b20a21584829414983ee192c1118ff8828f0b2c5894145805200640fd4143884204720a0c07b0b5d015e0a4814301e2015c0a08a4880af051c5208391004a05140aa81eb1476290c327811d1a0228f4522812100ad05560a38a41004a07ac9af885f0fa630fc6e78a1c828f29140a38a470e5a1c7c3958a37149228fc3288121023a0e4451e8025028a28ec2bc864b1b9e194408e8a3d1486115c07886eb143a41f4174813d041600443849022828b05140a4ca47028f1c945224145828a28fc3958a44828b050452488c702a9050e51b872d1489050638f8a44827b0d14078405d80ba0e3407881eb02820e4c1cd86a902861cb409e41438d5203c4396801503d628dc4d18a53059a04e4a13919b147229620a0c393299d04f651b88a514b5017602e89f501e227e409e907113ee1c7cae489fc827b01744fa80f105ca085c4fc885f214204f43e991ad13c61cb4a4089e480bb186402e413d80160d144f0413b820604960f582f3041e23543e8411d823a28840788a731ca6279cad8871f0e5a29dc525832f07220094062864b14dd0476539871f0e5a29dc6e78a4a82370dc429e41198e562a22089c66101e1041e027936b022209f498240f58d9e147c3cf870a81e30b5c0788393137903c68aa89db1e12277437580f1263a270a078d15513b63c244ee8395232e039401282cd01b6274c0f689991166005440e89cf139a14644b0810913aa57244eb40e585360e444e240db93b230ac06d864b13a9036e4ec80db0722085206dd1971e12277400a88b301b619444e38155139a276422b86eb042a273c1ca83892c0e2664b0989c31e2204e472540db93b230ac8cb89d90e3e04844ee40cd86ba0492062c345100d02f670b83a0810f02e404340a5802a34b2002c0d9000902760339012810f02ec7c4408580a240c2041c103027255845fd40638b4e438a030cb851511016e1e2925a80af1cac51f40558be20a3201bc1eb0c463e8c177402b9d561c247654027884607aca358c3e802b00547a080611ea201540138057296d009e01380151e8201847a88bee804f009c00a8f950a4e021401585ad00c60e342978527002a1bcc02b93dd09fa020c2fb902d1d9e00da015c08500c200ac0139059002a3d0435382df00ae4f7402d8149017a00fc11480f480b70184013905900b50216013905900ae0db2031c01505be572448e82970de6018487a805703320df414a40618056009c00a8f410d4e572414b8f950de6015c9ee8145203e0e3c03086d70b7a16fca8893b71e7a2c549a4832b1e6216b2030c02b002a1bcc9ee838f203e015c03080630df212dc68d406380c2005480f95c90de60f4a030c0151f2a4b8c9958027203e3d0435393dd052e17040cc8b150b5900ae0139059002a3d040158f51022a01562908bee805701840158027002a57247ca86f300ae12b480f80550dae1484a5683d280c300acaab802720b2005437980572656170408a81471e7901560139059002a3d0435395c9052e1bcc02b93dd0b7e066414a8c792662018201bc5fd0e6900ae00a95c91e821a9c74c93dd22b600ac63c82df19e22472015c02720b200542fb901f25c223ac08a4027802a3d0414b8f9505be1bcc9ee89090b4e015401386850056002c325832f006e35c408a835d0e6500de00a86f31e820b7cae489091f2a169c9ee86a7006e02f401f829700aa1a145ca80271ea200ac87a864b010a0cbc005806306ba19249c48732810b131494693890239018e015801527ba1bcc16f8055004e456c02dc057073900ae00a8f9500ae3d0448485a727ba0b7c3538037017a00fc02a86f3004e0a5c3428f51103a40b4015864b071619045f7832f0a5a016c967808480b71ccc36594ee80ab4f7400a82df1e821a9c01b95c9052e17dc63c891d00aa0df408c4055802a3e543258f410c821c2401b93dd103a1bcc35385f718f221dc45782df2b92247405e803f00ae05140a38f3d17860cf42de82d122ce0c8c042403f81b6037c2fb4037802a0a5c02b8e9902920a4400a8f950b4e029422a85f7052e06642e0840b0c960cbc72184830b7e14bcae48e9912123d0433f8057007e01541cc938106c618bc320866129de00dc822824b038a048a02ac057002a3e5414b95c91e8219fc48485a7033216fc2e084550bee120c72180a5081600fc08a810705fe1904042403f8c960cbc0cc8455004637444d889a9173626d2015c04106c500560318909007e17d42d385f727ba246c02a844f010e015c015881d002a016c04f80c50cae1bac457891b0b4e0df414a830700161c242b7809d029a0b4416d832907360b5c33080ad2b123df474b8efb208a2202062c03f0bee17d403185a712360154227808727ba207448486eb00ae16fc36b80c507160a541ae809d05cd031602d8063007e17dc02a844f00564f74aa285f50b4e246c04380bd01b205e463c881d013e24242718057018a456c1c68709004a0ba40b582d7116a1982062c06300b600fc2fb8055089e170469785bf0a5e1b5c01593dd2a8a17d42d3891b010e02f406c8179103a1bac04f805701ca0a52043c19912ba)) (q (ReplayFast.packedGroup 6 0x6520c4ca2705d20622083c04306820d8401283952232289c05e8f9d0f9e219c42d8a9d0dce082c0a3841b0c3e2a6c08382e9230a2a948658a9e820f010c88c8a270f3a0d84083818b08de3a120c5c11500be062655283af02f70e2402b41079d120454383843d020d02f654e91190086289c105839513560d84012810102062a140cb817b0aa21eb405e8df902be05747bc8f490322062205ed0c31c2e386c05e8df313d905ee02183950f3a26ac1b0802502062a7488c8a2704161bfc0cb817b03160fd46ff891b1ec22a940cc818f1ded06660219119044a51f48a44197a232289c3ce885905d20f44552838910ba0ebc02b418b80861e744d5810106c200940818a8502f6062c3d6855082f7010c3ce89ab02020d840128103150a446437f9369031202dc0bd8199044a246c77b8aa5031f547c3bb883f0e4216320c5c1011d8106269a590c90a9506060f58d8282cf07ac0b3400d84160b2c37385ff03d638d442a885f0faa21443d48315062e18d431b823903160a2c34482b3001905d602183610049010e1c880430049044610583450001033e0678b66808706040ba82e50312010c86f911913b2082c1a280010446385c70d8395003a00b40888006830305d488c8a30819f1c8406741758e3e06240c086512232437c38586cd008605d40788345033506068718181157a4f0c871818f030204740c4870b0d9e13b455284570afa42dc28284b50b7a53ec85d4181832e52cc9e190df031e05d4172804321c644640d1804f2b1e044401681811e3a4214185830d213a0f7c81141a383023b0a0cbc18f032e18ac8704197831e0b9487094b30e161b3c86f90e327864464a6d8393088656f43528111005a088c0cb83fd0225065e08991450bf5063e0c790e3223244d20c7c18900861c2c36690df21c644640c78651027a065c0cdc2cb04160314000831d21860e4c30694270cee308a0cbc2cb0e3e2f04585839316bd063e88c90df0e161b340c4818f01e106568a7847308de405a0c7c20b068a195c0008e170c59062686f90e31592437c38f8ac480870624021839121be438c15d94b318a50626080870b0d9e010c86f90e30d4a06246c4872b1b310626080870b0d9e010c86f86a50e3e1c846c340d39a963532021c0d30312010c4e5418982020624021c1970085062638586cf0d4a438ca9040438e160404367854b0312055c06980430722437c8719119031e2eb41058001063a430c1e88e170446386c1c4801d005a10041c987c31c3219e46098dfb047a357a0c7c18902ae034c02190df2232063c1c8831d21860f4470b82231c360e2400e802d08020e4c70c8679032a1a3c83a882b075e2faa0caca15186e2bc41d78e068313034c021870b02020e4436790df223206241ca819b063a430c1e882231c36007401684010726386433c854b15d62c940ca868f0ba5066e0c4839501a6010c38581010d9e437c88c819b0002082c56e86a50e422c0a0cdc0d300861c2c08083910d9e06543528c4b032f010c1c883450049065657d834515b9063e000820b13950626069870b02021b3c871854b1529034e1c890e30a66034c0ca8189031d065687193c31549063e06990e3031e15dc55e418f831e034c02190e313ba437c88c820b068a000470b8e1b1c05063e1c890e318be034c1c890e30a660626a59961e81a70e440128189296614cc021839121be446408180f104160d14000831d21860f4470b82231c36007401684010cf20e4c70c89b501a6586a0c6c103135506260c493c30775062638f80c70086144c29990df278644640c4845d01e2082c1a28001063a0f4484741898ca203c4a108abe818f0e44012404382ea44640c68043018e040c5f640c7831205d488c80c6831b52cc0ba91190d3d062638586cf02024464352869f02e9010e88c8391008605d68719119146905ce09f86e1111a446c17995de82cf079c60a413fa97615fc8f9813f02ce431209fd063008215d408d8acb027d059e392871d15a6146c6e794b682cb46bc51f41318ace191a02cd03d0bed010602c82fd008102b61768233045e39a2055caad00c71cb45294041a0b20164384804120b201641b0835d01560e2c4d0404180b241641ae86eb072e0d8415f870920fa010407888a9069d010682c805906ba0ba418e864f23d2010202cc0ab002a41643758e2b1262018c1688059073219248ac87db23b6080a031c391031201641cb82bf0261016682c80ab00c60e4471581e301ca04741cb82bf015a021402c40aba0b2059c38480aa819b0a4c1bc40ab831a05cc066839102ea0e2c1cc81bd01560624000822f02ca3df20c6c2c502e905ce066839102ea1cac0b941898cc641620b9c9d914620d2452e416d872627ca0aac22f046e0002066c16720b21bac005835d05a203341c8839702da192c32882bf07324cf40de817306720cf433083d5117654144e3960b0c4a1242066d05906ba002c3758391019a193c197818902aa1ccc1468d9f092241141cb839902d705acb054189a0b20b441ae80cd19221882066c35d12f203320c2c20b0e1200020baccfb072229520b9d0590dd60f0c0ed8543061d05b682c835d0c960b4437581f70c4e0f0c1de4165a0b247640b2416b90f60ab40ad41698e5a295a0b3d05921c60d845aa41658dd60a520adc99b13ca068c4f8415585a2) (q (ReplayFast.packedGroup 6 0x1ac1b78ea90fc61f943dc87871d164c9447988db1182192c0a98c2e81ef50ec4628ea90fc21f3496b88b081c7038c1c4891081c73aa416687e10f9a24349c292d70016243a060c393116d02f61cb8212817305f40c18f5e816f15d40028096815b44c4200409b804a46bc02b404582ca0092021c1e518d5009e0188615048a009a01bc2eb142d009e33b8a610cf50086175802480370d7482c40199b9e194467c400f9b9e245c7669358800b0e5400c864f0086446400280210c96003c0788361003500660108019001e00142a980270ca211742828045023a139c01b8ab4808b001400780190042009c328855308ba1cac539850509ce2b1401bc457216d009e0218361004a446400280f1001e00640108045004e44640218361000a03c400780190042365c01b4045a232010c1b0800501e2003c00c8021178a00de0128ab51566009e2a9917b10be1f4c61f83ac80430e54010804306c2009c3158d3a804f010c1b08021004e19444418550804f0064007809a8043010c1b08c6f0032003c07880050aa64464010802729f61544ac78045006e194404dd05d023901167788feb0ab23f8a01bc1810049009e02183f90042010c1b08c6f0032003c88c8037004e567438380450c96193c2829275043e029c98582750159011688c8043000a154c00c800f01e20d84abd822507a20e2477f80a7016e45241ad8151261653ec02b8439028e08cc6dd4037800a154c88c8b88804f03c4002855322322e24454402180860fb448d401b888a0454012811d0036009c0108a24804f15e475d904914fd008653c80271515006e0128f4f2bd607ac680802714f1003e0218361004a010ca3e800e803351f4021400f80860d841c98045001e19440fe400f808a193c1c98395006e003c32880192232010c70d83f306c20014078803b0aa60d048f68133003639e47e98fa91dde0c44af54019808a19443278393072a00dc007911900860d8400280f100760d0400c801b803657ac010401b803648942bb87cf151627ac9728a8c803303c4002804306c20d0405c81e72c3619441c48018808b0e4c1ca8037001e03c4002855300860d8422e8045013602f40608e79057622e422b8fe08183079cb0d82331d3d02f6325803b017339e47e0961b055a2fa204dc00f0726011402183610136192c8d080ad823a00ec3ac409b8726003c02280f12232386c08e91a10eb208ac42c404580860d840fe8045023a46848a64045800a154c021836103fa192c88c8e1701e2021422e9151023900de00796068033079c0f59207179e5594606400f80860d841ca801910de003c660804d06e1003e021839500320c04007836102b2010c08e836110de010c00285532232563c078875907f222a410f802d814e475200cc3890aa20e4c21e841b000a010c9a5839506c20d0402b803b235a1f3c3e4885b221a188c4d88ab32ab22aa2007c395008619441b087d907261494367911926ae04049aa84350c9e03c41a083a510de10bc00c88ef001e14ec010ca2d07ce28ba007c043000a154c88c958f06c207f44378223004204041a0803b1f3a1e9c007402181e2001402183ff1151003e002804322320d8443782230aa6563c23180f11152154c1a082a107e648148f682c1001e30141498239029e53ec7698fef0182082c0c38fdd06963f8a00dcab5157203144f8400d810628fa002c0f102ea0034002801b0c962afc395871f15660484561401b800a00341ca864f023a1bb464a804306c20d0488c81eb0036188c42f87d305e64894af4401b8c9611a4239819f03d607f47f0400d800a193c021834122321e740ba800d003607ac51382cb05d61f3c42d8623083610942a88a84803700143258a9a801b010c1ca80050c960c04327810102ea1e741a09119001a289c54d82cb006e11a42398fe0801b00140ba864b03d62a6a002c0b90ca2010c00280b906c20d0488c8463004a289c54e8a9b001a2a82002c6ef192a010c88c80051d9a02f41c48361072a045401080b90ca21bbcacd819f03fa02b41f991ed1ce204b4016801b005e038c29580f728fe1b6404d8617008a197c0e481070efe4c8c8c44107845638f204dce3f1cfa0dcc02b4005817a44640218361072a045401080b90ca21bfc1f1819f000901161158e6a800b118c0fe803b1cf2395471480c902fe041c0028e770bd61644aed9146800b026c0028e73006a39d42688044820f39542318ff10412467c6dd40bd87f6010a010c0b90ca2118c1ca804306c20d0488c810100424d0c15d95eb17d23d3c0068174804302e43288463072a010c1b083412232106c47482bb2bd62fa47a7800d0bfe186c0a588550cfe00843ea885125d61abc1df889b15ed02e61ca80bd0172067c021810106c2446499f82bb2c360094af480c517d102e605e91190172088c112802d016e04b42b840b9817a1bbc1ca80b9031615a4024804306c21bbc08386d70a3e06241c9809b1d7204720c5c0430dde0d84083818b015902e605c818b87f2010a05cc04306c21bbc08380ad0ae215a436b86ef2232010c1b081070ad2147c0c4852b00063b3409692491f0602dc05c8389072646c487e81fd18161ac431c841f1ae61c5c75182551d2906263159388828f26ec4cf4107992a045205ed11900860d045138a9d0dce0d84012820b017a051c0c4879d020e) (ReplayFast.packedGroup 6 0x18e0318ab1008200142d180d100e6315a068c0051562018c554864b1b9e2aac4e78a2905d204f40c24063955a1cb403185e901a22a1c558804101e21f5c06584250c46217c3e98025156227bc96b8dcf145103462f48ab10082018c07887d70196338461e8bf3084a52ac068885f0fa60e3c61f8c9d18e6002c49340d183d22c32060c5a30009018e5568063000a168c06040cb81962ab2010c727111a446c010408980160d1c645407b811201ec29e86d50d9a1acca4487148197032c392801e81971cb45348a53000a169c060c72b154d02de6fd831b04ae3eda050c04901ed0266061815f03063ad43b240958b56032a048d1c50ca900860128c6d004100de6a18036811b4d74179408b8e4e472203dcfd10a7901de375801e80db010448d809680bf01041b1402f8a8216b200fd46100be416403d80770242026407d812d13f6034400f88e5022a022c05080a70152023406b849d003a3a6c73a824904a63a4200fc12100ee04b4068805f013203ec5578a8313722b34a548a5f005e2b4400f86c50c062b1c326811d09d212bc40b910d219a04e40bd401f95a204b44fd805f00ee026407d8aaf024226e45418acd2952297c00f841b2406205c38f886115aa4f6c4bd806d0c1d007e0178ad1024201dc09680d100be026407d8aaf150652a452f9059004a05845518d770a32007c466811d09d212bc40c86e91b9e28ca00fd059013201dc02f8121003e04b406889fb01f601ec01295c71be2079c4ed402fa0b2017c03b81210132007c09680d101f62a0c03d8acd1582025430084b11be2571c048401f893e00c4017801f0a46301a03bd4a914be0e54a548a5f02f601dc04cc015296101de82c8099025a27ec05b8567004a26e402f8acd2952297c55781392b861f943c3816301d601dc6be40b79372017c56694a914be41640128a932962005455781392b861f843e6882f235e02dc8894099937252a452f805f159a4164012810111ca3ed4560809900ae04241c989fa8133017c566810120b223947da8ac10c023ba45518069023a52a452f838d012a2b4430e885510a218cc56394811aed024620d84231b5629d203dc1e32952297c03d80910f9e1f243dc87dd02f652a452f839320b200941b7805f159a52a452f89fb0c1e570c12f815d072a26e2048c1e320b200940608057012e46b203dc1e320b2009403d87cd013101eea548a5f072652a452f817b13f61edc02f8acd15a2078c12d82ad13b5017e82c802500f62b0406080570242017c0f1814711ca0fac3e4910d025a04cc04890a5155d051e02f81e320b200940608057059a051c3e6809705d5051e03d8ac115a2017c09089b90182015c30388430e3e2b543958abb025a005466e8675155e2a8c24185b8812304844dc80c100ae04e402f807b1582181c56894a914be241c38f872b15aa2aec33a835909065384551405fa81a2aec09689fb00f62b0411f841b024226e482c8ad12952297c0488613087a047454184e909661c7c40c8ad51012572402f8cdd08ee2b1c22b8aa28123503455d807b158208fc20d81211372416401280c100ae0b345688a9311ca024455780151aed024609c9515105e0242099c12100f62b0482c80d112520282096d4a916b10486a54839514bd0306a54838914bd01eea578ad52b924164012807b14660b2c56380f1012e509a03dd4af15aa52a452f9059004a002cae28389158e015c166942713b501b6a408ac680d700542ba819d17ce245c9ac80191d9901a603d935680cf1c9450b86dd06e90196032872900ce048403289830e3a2654020893d00d207ac4ec40698242019403680671306079438e8995008224f4005806900d6052a033c12d02660194060871d00da473c090814712ee24f44ca83950dc224542ba8067023625a2060c133024201b4034806b03c60304020893d02970e24808894e826704840058132828f0194060801502421c9c4bf413380ca27641a68946825b01b444687df02420e244a78ea90722285a090c72500c901b6032872512a90196032806d1195041e02094ce80db1cb447f406780d201b4033878081ef12dc9a740e3802a50da060c90b0e3e23fa032c065018200142d188db000a15d42ce839101c60e5445540e381c61e0c4178025020614e428988e081c701a40339325004903061ca891901ee26244c88393126e03044b6810700d2019c03593250f0a1ee4434866904b903061ca8919072624dc07b898901c62614034806d00ce01ac1c8838912822544ae187e30f72206c43480c104be42ac33540e381ee2624071931f10e21eec499806700d633a207bc0f7072a24641c9893700d2019c035838912a23aa43f187e50f72206c3c38e8b264a26144b680c121a608fa083c391128103de4a08041132e1c7c4c8406580ca23b448280f70082041a07bc00500d2239c07b8e2111b6166447091cb108a1f9c7548389118903de012806d00d24c5c42287e7000a15d499781031d5223141c788aa80cb019407b41078e42242a07bc8ed0e562654390897e80cb01a4033804111da01944a0838912a23aa43f187e50f72206c3c3839512324c940b1896d02024d2406080e3872624da060c41b00da019c0358e8b130a480c21e896280cb01940208e2080cb1bac06080f700ca4c746e7894280cb03041ca80e301ee1bac032806900ce)))) (q (q (ReplayFast.packedGroup 6 0x458caf78b2d011500be247802f29ed022698e8079872a01e2033c13f0e4a285c6a18067012a02241a380f71909019e50b813f00ce2dac44c4079808601e429e81e30dea1b3c02080b90c56153c080866702e502e602180790dea1bfc02080970a7a078c020813f18ca019a048c3cb01b501e602180790de61b3437f839501220a1c37f862d0b06068432d40918dee01e40219449072a1bcc36686ff0082024405c862d0cb606841b4861081731bcc021843723cd025650b8347160902461e383c91b5d01e602080430de601e404786f70122003c1c487752ace463c8928f230e261bfc04a83690802037c06b862b0989025602080430de601e4047930d0dea1bdc0488135001e0e243ba9567231e4494791871300da1a8c70b83952bea1b3c37f921707f6035465580951f7e16aa048c0430de601e40078041011e44941c487751e46559c389806d261a1bdc70b83950dea1b3c37f91ed0122064c1fd80950b5616bc9748cf4812b56f453387a4812301e402183890de6023c3ba956723da010438986f70dfe238a03cc6f700822d94020800f0dea1bcc37b813f0db61c0c44586ff0e4e1c94a1591632bde022c4018f251af1010e1ca8c83012a52fc0208297078a079402180b9027e01e43f788dd012102e62cd8571256a166c7c8404380860a5a04ad481190502463928b39142e17e46aa4079808204fc62d807903c601ae02086e1111a1c9488d803680c3010464784a080870f14021400f9b9e0794007801518d500de01b8a16808b04fc02086670dc2223463f882d0dfe200c6a78e3b285500e6af787270e4a50ac63f834700c229ca016c041128a00e2014c04116c9003e1ca80290172005437f800f0b56149ca2f8dcf0dea0104313855f0ae5003e02080b9022a005437f800f00d633947568369005a456c022406b81720054035400f802a1bfc007819c80d70104393942b1f262a22014c53d072a02e400a86ff017a10dc2d880290c4a01ac3678091012a0fc438c40918a7a004e37f80130121025605c853d0dfe01041ca8115017a10dc00a85b1005201ac36780c301ca0fb404a804118c9030e1f7871880d71bfc29e80bd0c4a030c03540e58dfe05c2061c6f3012101ae29e83950172005437f80bd086e16c4020811500d61b6438c83f11882170c25c816e817b18b4366860b0c0a02f438c40958cca025205ec3c507da0fbc1ef81128173005437f80b902360e541c48837028102e697f8393008218ac1ca8e2f269102c65b28021808200843704045911a446c393804480cb03ac07840559a0634a2027c0eb110d011e026804126fd00e60128b6b238d00be892930d0a61004e0098389271e0f3414b4013827e1814009800b005a223488d8047235a078c316841b00720e6c017882d009e1c9460b8c10809f079c8aa404780720e546494039805e004c172802d111a446c00580470a7a078c01c4047805e19340098047009e34342bd81e717fa0e4c616404f805a2234009802f008e1f7c027896b00ca02c416687251756079c608839319c61c8c6b1801505be3a642db80550e7502c665c8b7503ce2fac1c9872d1935019637f804f005e353a027c605008e078c3168441083619344098013005a2234416800b0bf2013a02acc79010208440e5404f8c0a14dc88085111226332a023c02f00260b94005802d111a446c01cd1ad05e61c9444c402f8026181403f802d111a446c0f1800b235a015a009d5df0c9a004a016d4b70e4a002c38e802d0dba04fc381402d8e4a06c45694029a8be225a00dc0651185004e08e801b00520c0c009800b05021ccc014839105ca071c1c58399072e2d3c1258039226e12440af804f25da011c0ad802d04961ccc87e91f7005e11a46ef404782be177c05c8046809f002c3998399072e0e2c02080e51336268c15590452a4a47dc1478336808f114402380c32285011e08581050842039c7ab402f8e6647dc9cd904504aa40da014c0290cba0b4437880290026002c14081230e660e5c99e83990722195c15f8055208a12440b580f51262080c31e8f21008e092c12c8233137900a6009800b05021ccc1cb838b267a0e641c8823f0c5a181476d860901665854406864728b646c428240138052004c37d81070722013c8e78605064e0b449b7835d072e0afc1578399016204ac017890318160b8483340b1817a02c44579301111e2f9c58b8f80817b06f40c980b11205013e168936f01f2013c3158304809f013c2a2862b159d00a600986fb020e0b441c88041005203ec99e804f01da0b4c2a286d90d3a4372014c0fb00a21bec16892090312324405e917d005200ca009c6570cb618ac31286f1073219240099362820f0104083835d23d500a6028802927fd041e16883910082041c37d8bcb0676086c6d0811f24120c141cc804f18e23c84019860506ed047e10d86fb05a2047c0c48ee30179041e168810706761bc432d41078cb602cc16886f1067a545c8938399003a0c149b185471e4103ee1ae865c81ef040c59782f081d703ac0128391020e03da075c35301d503d62d180f50a9103de672802501d703ac354800b01ee0d04871857512360d141df8a1d059a03ec7158931144a289c1ca899f046a213207dc00b234503de1a2800b146a0d1400591aa81d70d1446940d18e121cca04fc3571b96093a039c09f0c41) (q (ReplayFast.packedGroup 6 0x9c384862109be1c642d185a70022005402090d500620214019844708961404325862512e2113c33d837b073900ce01387090c42007401940318c4201040189589006730ec91b8112804f018448d90e3063e00fc4ac8027000a004415f80f111520bd4019403fa55e0c842b84033857e22a455040278022001402081fd057e194408e862b0cb2416a008c621004e00442fa4027802200cc26f80270082115406e95451a4257fc32588d6806717cc008c027002a167437585a3091e169c08e82510082177c02885f10e321884aa2827309be0e6c08a803307260e3403282671e22004474c864b089e235c94386070a020be486a803f063237441d9824b09222d740e34011808201942d181150b3a3794750864b06c6004448080908067168c020802700a217c4139839b022a00542d3859d0dd6188426f848f023a01643849239006656cc28480df072600e41c68f111ba20a540058b23049612440e3804f02920262019c051004e168c2f8827307361bac2d380150b3a123c02c838d072600cc0214059808211141bb9389071a00cc37c82e280871be4788804280a3009c1398027002a167437585a3091e169c08e805900d211140288377021d016601385a7023a019431580d0807f16743758de51d3222ba013c027007e009c06693ba808701042d181150b4e04741288dd10e1201740e3802513460d0c4cf4027802a1bac28e805904ea2074013870f0c4255142d180631a4a137c04f85f7263a010a031c51d00b21bac13a80270e32228c664898d0bee01ac28440278a3a348402c801500e6169c08e806500b209d400a800d0dd6009c2f881b30e32188445f80770e12448c0fc85b5211211b484040278b4602a402c8275002a1bac38c874b07361c24020811500ca00344808027089e192c0314027ab5e009c4a6811280ef19c407140398b4600e452740738a0207343104063936a26c44d48e15134d017601285a30b4e3d3c02e8be880b31474375839b00c602041c9806b00b202d42fb406b80821be41b186630225018e03185a70b46019c035844528b2192c1e18709022501ae08e806980ca0342033c5a701b2043428440638a3a3482030d0e3000a017a016c02d2975002687e8008801b00340554053884a0472027d07f08d2421a017c02f26390036029801f001a013a029caad00a61c7c0314053954e1cac556404f8e3a2ac2024ca891f260092023cc6511c901165a28b428087115445340398082010c2d3832f07c62a2c1ec803903d60114024804705622a42024c5a7065e47641ed807304da3f2a023c5751bce0c8c9679044808b10fc0fe82bf1f6d010e005864480730104682403780ca00dc30c8039065e010c2128041142a01145718a8f024901160208a1502762762021c425008228543958b3502762ee201cc02d003e00dc67b8041142a001403285750b3e46d416e803900862cd4ab18b2a80871b0c3e888330a72144c54f4039991a2dbc64381eb011900de7bf8a888067160427e8964805f01dc016c00d296d00a68ee8226804318ac33080da803303c427380eb02aa412a009c6411c39003e6fd80b71b6a3802006c393002606c4020800f008600641ca8021002602240ea802d005e0034014402f9f6a03cc017400d80660064009808903aa00b4007839500f2118c2cb84ff09ee032c4b8806d001900ce0218019002602240ea802d001e00841ca804100f200cc030850f006e118c0658ce5001b010437f872718fe353c006942a806f010c00c80890042003c03c803300c2143c0208019002602240ea802d072a00e2019c01900260e5405491e909c21742016cf2d255e0fc47824029808200e2009c041001e010c00c8395004200b401780890066004c7e8813f19ca1b84446911b2b6a1c9450b89d91a864e14014403380861814020800f00320e54010802d005e1bfc022807b0cb500be03f8053087a04c2016c021008600641ca8041261a00b49298fb4805b02240218079001e373c313802e8043373c03c931d00860084ae4808e805330445c28af28043572436f804119ca01e438c839f0032010cafa8021001e00a42478359008257240f1942b00821c944ec80371a861f4c3e588950dc23be402785848053010c01086072b92006403c801d072a010437f865b14f601a2010c01900865724afa86ff0052008421e8ae1009a012432d855108fe3efa010c0430c0e01e4007802f0086181c00c8395008201e45b880292b92089c0f18219001e3c44afa83590a5600cc02480210dfe0da404b800114ce465c70883ca80431bfc0208575012e0082014c0430c0e01e4020930f0db1006603c8043001e010429e80891b9e006430386751a4e323c87588d91e45006600c802919ba04fc02180891b9e14f40f1866700d500a600c80891b9e01e40148719010e2102014c0891b9e010c29e81e3001e00b47938395005100b60168043003202246e781d50a7a078c0208d370aea3394035402d808618140448dcf0a7a01e4007802e805301044a280668033003c0168089008614f43ba8041224a3c8c0f180190052025423180cb0c9a022c28a8727151100b604480430a7a01040f18079003202c4020930d028a15d409f851f21d6011c659854c8033010c29e808903c6002c01680190b1100be020930d005d02565ee802c811714f40f186ff2856) (ReplayFast.packedGroup 6 0x28ca9f87d1106614e42898bb1004a00f40a18ba280530e4c00f8011002e00bc51f80c7072a2a2401480370c9600e45768c1f183a2d5c60d81030082373c5f04039803e0e54008802f147e031c01480370c961bac68e80391b1636145dc80c51b9e323201cc01f0022005c0178a3f018e0e545448391047a00e459b89d9020603ac0f38e8f08263eb201cc01f047a0b34008804f176e2b7c3408603020609843fe839f00d900de0638d81183235fc0278bb48053007c06382cd002e004401b805116ae08f40f681091b72397435b8b36804701ac75340198e56012200bc01f000a1c2400f8005005200641ca8393127e10f42d280170cad00661c98019002f005c00f4019803e00a400280190b4a030403b86568033007c00280290a8216940328705002e195c312843308861b6400c8c4900e201d403c80228033007c01480050b4a005c32b843d0e0a1504060957b0032007c00285a500ca00a43828541002e55ec00086570c4a1b641c48547072a47b41fe960912020f2c07840318e3e2bd2014c01f000a1c242d2806500d2007c06080050b4a0e5488e801f000a1c240188017005200e4021854e8073007c00285a50062005c01d4029803e00142d28393002e00a401880390077553c32b4039803e00142d28709072a03045a791a10712100489887548053007c00285a500ca00c401c80170e0a1c241ca80c1263a373c32b806900f60ba40148393223a302c000854f1f6a0b0c03180f10da619d40508c31079500c600f8017000a1c241ca85a507220304437803100ca0f0c0348393007643a4089403b8252007a018c01f072a030400280310b4a1c24032911d00d100c600f80050b4a1c24060806500d200c41c983892342457a018c01f000a1c242d2806500d2007c0028543002e1c142d283910182195c2828031072601349bf4033a80a141200ac01500de022a014c01f0ca21412011c07100bd007607589d8802f03043278029000a0cc41c991a10e121bb4325839103fa02041ca83890802302c03280170a8e150443684bb003a570496e8661001e240456b40178722001406080290662193c1c991a10e121bb43258081072a159c1c48401181600ec05380a901b2130c00b91311b6656bc68e863b012615b436c8c410065005e00287090182193c014833107264684376864b072207f40408389072a00ec06c84c30152159c200839f278e302c032807f0c5e0c1c011800f03c2005c080854319e2007420680010cc2197c02a8b4d0f562d2a01dcc0b03fa019428684dd25ba00cc01d801500de3f22040cc0b01ba504a00ec01d06524f4a014c64f07220014384864b072600a2034c069010101e603c806b0117421c7ac85b5210101a6034806b20ed01ee03d8ea48113017425e408799e607741264081a0f601bc841407f91d2007a02fc07500bd00fe892803e80f301e48444045808a2cf203dc06f1d4d011e03d8391072a011c008888480f7030400f4079a11a16d47ad4077887644f2039d5b3025d00d602e803480b31a8402c951a80df11a408e406b88da0472034c4710239019e22b811c80c716cc0a8400d8b7e0032030c5c10019017e2e1800c80bb124c0064059892a0032028c0eb03e1013e07587888087147c07f404181d61832016c0eb284d00a60fe80650052047200fc02d003d00fe21880e8807b0ee40064039a692003201ac5bd001900ce475800c80634cec16180e12b7a1c2476d40278b4e0012012c59f000900860758926803b18f432186d8802b41fc83c85b51ead00460138031003a169c08e85a3002201040328025002a341c0108363005300ec7e54021803a009401385a70b46005422285f712ca474432b40158dd61c6400e8841002a009c2d186eb006216743258029004a01040088363057e0082012c02700ca00742d380248063009c2d3859d0dd61c6431083c52a8a168c008801500621c2404282bf022619041104031804e169c005801d004b034408e40239d8a2f0cae0401d804e169c08e859d0b46004400a86eb00821c64310803f0046045488a815721ce0094ae0801d060e002c01894ed0db251c49c08d7b022e0c6419480350496411481c803d0cc21e8a018c6210c76009c2d380230b46010488a862109be00542ce90e7004a0074018916900161bac38c80112b8204540ab803f023a113c32f86150cda257c0bb84c30a1202fc384824b02464114057903880631b549b78607089d009601180270b4601041c78114803b005401180270b3a168c020911521ce169c31084df0dd61c6400895c1003a1b5401282d321aa192c943844e804b010408a84df0e3200940778417072a05dc2e584c30a1100960208115014a35ec20b8395098638e200ed4ed0db2045c00e82e28047008c018839500220cfa011c031004e1bac38c839f0be2010401280230066002c8ad805700ce05e409b919b03ce03c2019c6eb004e00c41ca80670065008e01385a30dd6188426f8031072a1c64aa285f10b4e0474008802300de496472186f9071e017c0278039008610940b49056809f192c227898b047d010e0208027004a15d400a800d0072114c418885b28724092011c179004601c463c4033871e346a018c0270c42168c2d3801100821c240188032807f137c06f89710fd100ce08e8065187641140e38be92c260ab4b0d40318dd6))) (q (ReplayFast.packedGroup 5 0x400f80050be20e5488e4001803e004c1ca80c70722005c1f180010bbe24c4023811500ca396c7578183000e0c1c753807b09ae1eb40018009026e4bb47188057013a15845fd83b11549002600f83950722005c08a8065008e1eb47f880031cb6032475781831262177c1f18e4512021da40d48e310f1a1d4403e84a321fe01ca003c001072201941ca8017022a011c03d8013000e391cad983e1072607ca003c001072201940238395002e04541c9802f001247b400380f080130e440328395002e0454023839303aa12d47578ea709ae1eb472d81830bbe31e496e82771202006a000c013000244bc1c9801c8003007c2828001278e12d425d8c0b00260e5400586f10726003c58884010012192c312853f0a521b64102800d01fa0532004c401072a005c1bb9603029a441c004400f803e0e54282800107261bc400584b50976302c05d84df03be4b748d0800d80260e541c88017001218ac312800f16e22404018400980260e541c8801706ee580cb0b95891202003c018400180020e4c8d04001803e0004325801307220e4c20081fd225e002c067802c8003007c00a801300021bc43aa80df0159000600a8c0b0a0a004c1ca83910cae130c3aa84dd014e037c6ac8393080200fc1f0800b0012021c04980010c5a1b4c05992ed001900062008391072a0e4c009801708264c34893807b029a000461880288013181c004823e805300a4018c03115e500a66ef85d3008a18c43cd8b3e802b302c00983950f8200cc96e8061002a0e4c005912b003b4684200401380520074009402d9f9201bc7e34013803e00a44ec802d00260e4c00883950722005c08a8be91d564684003802f810a01ea016c01f072600a400b83950722193c03282dd0ca204545f482e913b207f4000822b1cdd004e01484e3006a004c00b8a908027007c01480c7005a00bc002857502061b0401b86c70d920b241668d430a72387402d88310cfe081c00988670c6a331201bc01f018e00b400285751ee6106c034403581d600a44ec402d805a00a63958028805b0e544db4029803e00441ca8029135d008602980208053007c01b80eb018e004400b802f147e0b3454480050aea040ca9f87d1106614e42898029004a193c01d802d153900a600f801700222a240638103000a15d401b80eb005e28fca9f87d1106614e428880a308361bac04180290072050c325823f1b9e181c01a81cf1902044469f403b803e004401286511ad900e600f8011002e2a2437580c7000a15d404180a30836014c0a18d3d0112017402c8032806f007c0148011002e00bc51f80c7072a2a2437580050aea2b7c08180650106) (q (ReplayFast.packedGroup 4 0x40038be88003007c00080030a260e4403280050aea14e441a87d30712026a001c01f00020e440328395002e04540018a8d0012009c0338ea68013005c0098ce68003005c009800901a6007c01280010722005c0098395008e0cb2004c01f072a031c0058025031a007c00586510726007c005802500120e440328395002e045406381fd02ce39ba005c01300160eec552400b803e0e4400b8013072a00142ce832d003e0006002839100ca0e5400b81150aea002c01583890001002e1ca8391002e045403280228013276400f8013000a00242ce95208013004c1aa4003803e000c3258abf003e00241c88017072a000c5f4811513b203ac325864f018e07ac0298e6f24f63a92004c0171522000e395801f072a031c00483890c9e000c005801300ca003c029800d28de0e4c56b400f8012000c0058393003e0e440328395002e045432580c703fa049c737400d803e031c002857500a6028c38f8b7a8017007c004864b00261b8a004c01f0c96004c1ca8391002e002400583350e42011c063801700962a22005c01f002e002402383890c9e004c1ca80c707221c7c3e180210231002600f800901d6192c1c88d3b072a0e4400b8f768013007c32580c703ce07ac0b64007872a0e4400b80470031000e0238395018e005cae58a888003) (ReplayFast.packedGroup 1 0xc003800115721cbc00240078022007a000c001115900160008a5c8007533c000c01f000a1c241ca8391002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36472 : (runProg 6 (evenMask 217) (s36472,get4 s36472 0) p36472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h4 h12 h64 h68 h76 h84 h94 h99 h111 h116 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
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
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s36472 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7588,(R u1 Z4 1)⟩,⟨(R Z914 u84 84),(R (R Z4785 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1657 u128 128),Z5251,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2512 57),Z6982,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z289,Z3830,(R Z7748 u99 99),Z289⟩,⟨(R u7 Z1141 7),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1866 u68 68) u99 99),Z5457,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨Z2826,Z7097,Z2826,Z2826⟩⟩,⟨⟨Z440,(R (R (R Z4040 u12 12) u76 76) u120 120),Z440,Z440⟩,⟨Z1328,Z4950,Z1328,Z1328⟩,⟨Z2071,(R Z5647 u120 120),Z2071,Z2071⟩,⟨(R u64 Z3090 64),(R Z7245 u111 111),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4664 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,(R Z5118 u84 84),Z1485,Z1485⟩,⟨Z2250,(R Z5840 u120 120),Z2250,Z2250⟩,⟨Z3451,Z7440,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7613 u99 99),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R (R Z4801 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1723,Z5297,Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7031 u111 111),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3903 u84 84),Z7783,(R u71 Z318 71)⟩,⟨Z1182,(R (R (R Z4873 u12 12) u76 76) u120 120),Z1182,Z1182⟩,⟨Z1923,Z5519,Z1923,Z1923⟩,⟨Z2865,(R Z7125 u111 111),Z2865,Z2865⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4130 u84 84),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1373,Z5005,Z1373,Z1373⟩,⟨(R u121 Z2115 121),(R Z5690 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7283,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z773,(R (R Z4737 u12 12) u76 76),Z773,Z773⟩,⟨Z1554,(R Z5138 u84 84),Z1554,Z1554⟩,⟨Z2279,Z6885,Z2279,Z2279⟩,⟨Z3503,Z7491,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z7681,(R u1 Z41 1)⟩,⟨Z1046,(R (R Z4820 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1757,(R Z5349 u120 120),Z1757,Z1757⟩,⟨(R u116 Z2646 116),Z7056,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z3991 u12 12) u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4892 u12 12) u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5574 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7153 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z625,Z4307,Z625,Z625⟩,⟨Z1394,Z5050,Z1394,Z1394⟩,⟨Z2164,(R Z5735 u120 120),Z2164,Z2164⟩,⟨Z3339,Z7320,Z3339,Z3339⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1584,(R Z5182 u84 84),Z1584,Z1584⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6902,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3547,Z7518,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z3784,(R Z7714 u99 99),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨Z1103,(R (R Z4837 u12 12) u76 76),Z1103,Z1103⟩,⟨(R Z1791 u3 3),(R Z5405 u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2735,(R Z7075 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4015 u12 12) u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1280 121),(R Z4915 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2019 71),Z5609,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z7192,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4544 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1433,(R Z5073 u84 84),Z1433,Z1433⟩,⟨Z2207,(R Z5786 u120 120),Z2207,Z2207⟩,⟨Z3388,(R Z7367 u111 111),Z3388,Z3388⟩⟩,⟨⟨Z859,(R (R Z4769 u12 12) u76 76),Z859,Z859⟩,⟨Z1605,Z5215,Z1605,Z1605⟩,⟨Z2459,Z6937,Z2459,Z2459⟩,⟨Z3593,(R Z7548 u99 99),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,Z7592,(R u1 Z12 1)⟩,⟨Z922,(R (R Z4789 u12 12) u76 76),Z922,Z922⟩,⟨(R u1 Z1672 1),Z5266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6993,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z296,Z3854,Z7754,Z296⟩,⟨(R u7 Z1148 7),(R (R Z4861 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1894,(R Z5478 u120 120),Z1894,Z1894⟩,⟨Z2831,Z7103,Z2831,Z2831⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4046 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1346,Z4977,Z1346,Z1346⟩,⟨(R Z2079 u120 120),(R Z5660 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u116 Z3117 116),Z7252,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z720 7),Z4715,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5124 u84 84) u120 120),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2259,Z5846,Z2259,Z2259⟩,⟨Z3458,(R Z7454 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R Z7624 u111 111),(R u65 Z29 65)⟩,⟨Z971,(R (R Z4805 u12 12) u76 76),Z971,Z971⟩,⟨Z1734,(R Z5307 u120 120),Z1734,Z1734⟩,⟨Z2596,Z7039,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3974 u12 12) u76 76),Z7793,(R u71 Z322 71)⟩,⟨Z1191,(R (R Z4877 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1931,Z5525,Z1931,Z1931⟩,⟨(R Z2872 u120 120),Z7131,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z535,(R Z4154 u84 84),Z535,Z535⟩,⟨Z1378,Z5019,Z1378,Z1378⟩,⟨(R u121 Z2123 121),Z5698,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7295,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z782,(R (R Z4741 u12 12) u76 76),Z782,Z782⟩,⟨Z1562,(R Z5151 u84 84),Z1562,Z1562⟩,⟨(R Z2290 u76 76),Z6889,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3515,Z7497,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,Z7691,(R u65 Z67 65)⟩,⟨Z1072,(R (R Z4825 u12 12) u76 76),Z1072,Z1072⟩,⟨Z1761,Z5356,Z1761,Z1761⟩,⟨(R Z2665 u99 99),Z7060,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z3998 u12 12) u76 76),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1235,(R (R Z4897 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u7 Z1981 7),Z5587,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7160 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z641,(R Z4360 u120 120),Z641,Z641⟩,⟨Z1399,Z5056,Z1399,Z1399⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5751 u120 120),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3355,Z7328,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1589,(R (R Z5191 u84 84) u120 120),Z1589,Z1589⟩,⟨Z2404,Z6919,Z2404,Z2404⟩,⟨Z3563,(R Z7524 u99 99),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,Z7726,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z4841 u12 12) u76 76),Z1108,Z1108⟩,⟨(R u4 Z1822 4),Z5417,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7082,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4020 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z4925,Z1302,Z1302⟩,⟨Z2042,Z5617,Z2042,Z2042⟩,⟨(R u57 Z3034 57),Z7203,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u94 Z681 94),(R Z4579 u120 120),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5085 u84 84) u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2236 u99 99) u111 111),(R Z5793 u120 120),(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,⟨Z3415,(R Z7382 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z877,(R (R Z4773 u12 12) u76 76),Z877,Z877⟩,⟨Z1614,Z5222,Z1614,Z1614⟩,⟨(R u64 Z2464 64),Z6942,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3606,(R Z7558 u111 111),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R Z7598 u99 99),(R u1 Z16 1)⟩,⟨(R Z940 u3 3),(R (R Z4793 u12 12) u76 76),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u65 Z1694 65),(R Z5274 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6997,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3862,Z7765,(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1903,(R Z5496 u120 120),Z1903,Z1903⟩,⟨Z2838,Z7112,Z2838,Z2838⟩⟩,⟨⟨(R Z487 u76 76),Z4067,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1358,Z4989,Z1358,Z1358⟩,⟨Z2083,(R Z5677 u120 120),Z2083,Z2083⟩,⟨Z3231,(R Z7258 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z733 71),(R Z4723 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5128 u84 84),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R Z2267 u12 12),(R Z5851 u120 120),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3472,(R Z7465 u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,Z7633,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1744,Z5321,Z1744,Z1744⟩,⟨Z2632,Z7043,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7808,(R u71 Z327 71)⟩,⟨Z1200,(R (R Z4882 u12 12) u76 76),Z1200,Z1200⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5529 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2876 u120 120),(R Z7138 u99 99),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4180 u84 84) u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1385,Z5036,Z1385,Z1385⟩,⟨Z2131,(R Z5702 u120 120),Z2131,Z2131⟩,⟨Z3317,(R Z7300 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z798,(R (R Z4745 u12 12) u76 76),Z798,Z798⟩,⟨Z1568,(R Z5158 u84 84),Z1568,Z1568⟩,⟨(R Z2294 u76 76),Z6893,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3522,(R Z7505 u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R Z7698 u99 99),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z4829 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1767,Z5371,Z1767,Z1767⟩,⟨(R u116 Z2706 116),Z7064,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4003 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z4901 u12 12) u76 76) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1990 7),Z5592,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z7173,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z649,Z4415,Z649,Z649⟩,⟨Z1407,(R Z5061 u84 84),Z1407,Z1407⟩,⟨(R (R Z2188 u110 110) u122 122),Z5772,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3373,(R Z7336 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1595,Z5195,Z1595,Z1595⟩,⟨Z2412,Z6924,Z2412,Z2412⟩,⟨Z3569,(R Z7532 u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3809,(R Z7734 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u94 Z1116 94),(R (R Z4845 u12 12) u76 76),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u4 Z1831 4),Z5431,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2761,Z7086,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4026 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z4933,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2053,(R Z5629 u120 120),Z2053,Z2053⟩,⟨(R u121 Z3048 121),(R Z7212 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z689,(R Z4610 u120 120),Z689,Z689⟩,⟨Z1458,(R (R Z5099 u84 84) u120 120),Z1458,Z1458⟩,⟨(R (R Z2240 u99 99) u111 111),Z5807,(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,⟨Z3425,(R Z7404 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z887,(R (R Z4777 u12 12) u76 76),Z887,Z887⟩,⟨(R u94 Z1635 94),Z5237,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2498,Z6953,Z2498,Z2498⟩,⟨Z3613,Z7567,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,Z7607,(R u65 Z20 65)⟩,⟨Z956,(R (R Z4797 u12 12) u76 76),Z956,Z956⟩,⟨(R Z1706 u99 99),Z5292,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2560,(R Z7017 u99 99),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3868,Z7775,(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R Z4869 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1919,Z5509,Z1919,Z1919⟩,⟨Z2851,(R Z7121 u99 99),Z2851,Z2851⟩⟩,⟨⟨Z491,Z4115,Z491,Z491⟩,⟨Z1368,Z4995,Z1368,Z1368⟩,⟨(R u57 Z2095 57),(R Z5684 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7269 u111 111),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5134 u84 84),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2271,(R Z5867 u120 120),Z2271,Z2271⟩,⟨Z3495,Z7479,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3725,(R Z7645 u99 99),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z992 u52 52),(R (R Z4814 u12 12) u76 76),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1751,(R Z5337 u120 120),Z1751,Z1751⟩,⟨(R Z2638 u52 52),(R Z7050 u111 111),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3984 u12 12) u76 76),(R Z7826 u99 99),(R u71 Z331 71)⟩,⟨Z1207,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1207,Z1207⟩,⟨Z1957,(R Z5548 u120 120),Z1957,Z1957⟩,⟨Z2888,Z7147,Z2888,Z2888⟩⟩,⟨⟨Z609,Z4248,Z609,Z609⟩,⟨Z1389,(R Z5044 u120 120),Z1389,Z1389⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5706 u120 120),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3322,Z7309,Z3322,Z3322⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4749 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1578,(R Z5174 u84 84),Z1578,Z1578⟩,⟨(R (R Z2320 u46 46) u61 61),Z6897,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,Z7513,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3778,Z7707,(R u4 Z160 4)⟩,⟨Z1088,(R (R Z4833 u12 12) u76 76),Z1088,Z1088⟩,⟨(R Z1787 u3 3),(R Z5394 u120 120),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7070,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4010 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R Z4905 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1996 7),Z5596,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7178,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z653,(R Z4502 u120 120),Z653,Z653⟩,⟨(R Z1419 u12 12),(R Z5069 u84 84),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2198,Z5779,Z2198,Z2198⟩,⟨Z3382,(R Z7355 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1601,Z5207,Z1601,Z1601⟩,⟨Z2425,Z6932,Z2425,Z2425⟩,⟨Z3579,(R Z7539 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z267,Z3823,Z7742,Z267⟩,⟨(R u7 Z1132 7),(R (R Z4849 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1855,Z5447,Z1855,Z1855⟩,⟨(R (R Z2769 u118 118) u125 125),Z7091,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4032 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z4939,Z1317,Z1317⟩,⟨Z2058,(R Z5635 u120 120),Z2058,Z2058⟩,⟨(R u121 Z3058 121),Z7223,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4640 u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5112 u84 84) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2244,(R Z5820 u120 120),Z2244,Z2244⟩,⟨Z3441,Z7419,Z3441,Z3441⟩⟩,⟨⟨Z910,(R (R (R Z4781 u12 12) u76 76) u120 120),Z910,Z910⟩,⟨(R u94 Z1643 94),Z5245,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6967,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3641,(R Z7581 u99 99),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7589,(R u1 Z5 1)⟩,⟨Z915,(R (R Z4786 u12 12) u76 76),Z915,Z915⟩,⟨Z1659,Z5253,Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R Z6985 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z292,Z3833,(R Z7749 u99 99),Z292⟩,⟨(R u7 Z1143 7),(R (R Z4857 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1871,(R Z5461 u120 120),Z1871,Z1871⟩,⟨Z2827,Z7098,Z2827,Z2827⟩⟩,⟨⟨Z459,(R (R Z4042 u12 12) u76 76),Z459,Z459⟩,⟨(R u94 Z1331 94),Z4959,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2074,(R Z5650 u120 120),Z2074,Z2074⟩,⟨(R (R Z3095 u52 52) u58 58),Z7247,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4683 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,(R Z5119 u84 84),Z1487,Z1487⟩,⟨Z2253,Z5842,Z2253,Z2253⟩,⟨Z3454,Z7445,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,(R Z7614 u99 99),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R Z4802 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1724,Z5299,Z1724,Z1724⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7033,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3915,Z7787,(R u71 Z319 71)⟩,⟨Z1183,(R (R Z4874 u12 12) u76 76),Z1183,Z1183⟩,⟨Z1924,Z5521,Z1924,Z1924⟩,⟨Z2866,Z7127,Z2866,Z2866⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4131 u84 84),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1375,Z5006,Z1375,Z1375⟩,⟨(R u121 Z2117 121),Z5691,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7284 u111 111),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z774,(R (R Z4738 u12 12) u76 76),Z774,Z774⟩,⟨Z1556,(R Z5141 u84 84),Z1556,Z1556⟩,⟨Z2280,Z6886,Z2280,Z2280⟩,⟨Z3505,Z7492,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,Z7688,(R u1 Z42 1)⟩,⟨Z1049,(R (R Z4821 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1758,Z5350,Z1758,Z1758⟩,⟨(R u116 Z2648 116),Z7057,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3992 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),(R (R Z4893 u12 12) u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5576,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),(R Z7154 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z629,Z4315,Z629,Z629⟩,⟨Z1395,(R Z5051 u120 120),Z1395,Z1395⟩,⟨Z2166,(R Z5740 u120 120),Z2166,Z2166⟩,⟨Z3351,Z7322,Z3351,Z3351⟩⟩,⟨⟨Z811,(R (R (R Z4754 u12 12) u76 76) u84 84),Z811,Z811⟩,⟨Z1585,(R (R Z5184 u84 84) u120 120),Z1585,Z1585⟩,⟨(R (R Z2346 u110 110) u125 125),Z6907,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3548,(R Z7519 u111 111),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z3786,(R (R Z7715 u99 99) u111 111),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨(R u94 Z1104 94),(R (R Z4838 u12 12) u76 76),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1818,Z5407,Z1818,Z1818⟩,⟨Z2738,Z7077,Z2738,Z2738⟩⟩,⟨⟨Z387,(R (R Z4016 u12 12) u76 76),Z387,Z387⟩,⟨Z1282,(R Z4917 u84 84),Z1282,Z1282⟩,⟨Z2030,(R Z5614 u120 120),Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z7193,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4547,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5075 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2210,(R Z5787 u120 120),Z2210,Z2210⟩,⟨Z3390,(R Z7370 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z864,(R (R Z4770 u12 12) u76 76),Z864,Z864⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨Z2461,Z6938,Z2461,Z2461⟩,⟨Z3594,(R (R Z7549 u99 99) u111 111),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,Z7593,(R u1 Z13 1)⟩,⟨Z926,(R (R Z4790 u12 12) u76 76),Z926,Z926⟩,⟨(R u1 Z1674 1),Z5268,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2542 121),(R Z6994 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z297,Z3858,Z7759,Z297⟩,⟨(R u7 Z1149 7),(R (R Z4862 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1897,(R Z5485 u120 120),Z1897,Z1897⟩,⟨Z2832,(R Z7104 u111 111),Z2832,Z2832⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4047 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1347,Z4978,Z1347,Z1347⟩,⟨(R Z2080 u120 120),Z5665,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7253,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4716,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5125 u84 84),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2264 u12 12),(R Z5847 u120 120),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3469,Z7457,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,Z7626,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z4806 u12 12) u76 76),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,(R Z5310 u120 120),Z1735,Z1735⟩,⟨(R u116 Z2602 116),Z7040,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3975 u12 12) u76 76),(R Z7798 u99 99),(R u71 Z324 71)⟩,⟨Z1193,(R (R Z4878 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1937,Z5526,Z1937,Z1937⟩,⟨(R Z2873 u120 120),Z7132,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z538,(R Z4162 u84 84),Z538,Z538⟩,⟨Z1379,Z5025,Z1379,Z1379⟩,⟨(R u121 Z2125 121),(R Z5699 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7297,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4742 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1564,(R (R Z5154 u84 84) u120 120),Z1564,Z1564⟩,⟨(R Z2291 u76 76),Z6890,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3517,(R Z7498 u111 111),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3753,Z7692,(R u65 Z68 65)⟩,⟨Z1073,(R (R Z4826 u12 12) u76 76),Z1073,Z1073⟩,⟨Z1762,(R Z5360 u120 120),Z1762,Z1762⟩,⟨(R u116 Z2694 116),(R Z7061 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z3999 u12 12) u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1984 7),Z5588,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7163,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z644,Z4376,Z644,Z644⟩,⟨Z1401,(R Z5057 u84 84),Z1401,Z1401⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5758 u120 120),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3357,(R Z7329 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1591,(R Z5192 u84 84),Z1591,Z1591⟩,⟨Z2407,Z6920,Z2407,Z2407⟩,⟨Z3564,Z7526,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,(R Z7727 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1110 94),(R (R Z4842 u12 12) u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1823,Z5419,Z1823,Z1823⟩,⟨(R (R Z2744 u54 54) u61 61),Z7083,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4022 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z4927,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2044,Z5621,Z2044,Z2044⟩,⟨(R u121 Z3045 121),Z7204,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z683,(R Z4580 u120 120),Z683,Z683⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5087 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2237 u99 99) u111 111),Z5795,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,⟨Z3417,Z7391,Z3417,Z3417⟩⟩,⟨⟨Z879,(R (R Z4774 u12 12) u76 76),Z879,Z879⟩,⟨Z1623,Z5225,Z1623,Z1623⟩,⟨Z2472,(R Z6943 u111 111),Z2472,Z2472⟩,⟨Z3609,(R Z7561 u111 111),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,Z7601,(R u1 Z17 1)⟩,⟨(R Z942 u3 3),(R (R Z4794 u12 12) u76 76),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u65 Z1695 65),Z5276,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z7000,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3863,(R Z7769 u99 99),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z4866 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1905,(R Z5500 u120 120),Z1905,Z1905⟩,⟨Z2842,Z7113,Z2842,Z2842⟩⟩,⟨⟨(R Z488 u76 76),Z4088,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1359,Z4990,Z1359,Z1359⟩,⟨(R u57 Z2086 57),Z5678,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3255,Z7261,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z736 71),(R Z4726 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5129 u84 84),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R Z2268 u12 12),Z5852,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3475,(R Z7468 u99 99),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7636 u99 99),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R Z4811 u12 12) u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1746,(R Z5324 u120 120),Z1746,Z1746⟩,⟨(R Z2634 u52 52),(R Z7046 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7809 u111 111),(R u71 Z328 71)⟩,⟨Z1201,(R (R Z4883 u12 12) u76 76),Z1201,Z1201⟩,⟨(R (R Z1950 u46 46) u54 54),Z5530,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2877,Z7144,Z2877,Z2877⟩⟩,⟨⟨(R Z544 u76 76),(R Z4183 u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1386,Z5037,Z1386,Z1386⟩,⟨Z2136,Z5703,Z2136,Z2136⟩,⟨Z3318,Z7302,Z3318,Z3318⟩⟩,⟨⟨Z799,(R (R Z4746 u12 12) u76 76),Z799,Z799⟩,⟨Z1574,(R Z5164 u84 84),Z1574,Z1574⟩,⟨Z2295,(R Z6894 u99 99),Z2295,Z2295⟩,⟨Z3524,Z7506,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3763,(R Z7702 u111 111),(R Z87 u68 68)⟩,⟨Z1077,(R (R Z4830 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1770,(R Z5379 u120 120),Z1770,Z1770⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z7065 u111 111),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4004 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z4902 u12 12) u76 76) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1992 7),Z5593,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7174,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z650,(R Z4458 u120 120),Z650,Z650⟩,⟨Z1409,(R Z5063 u84 84),Z1409,Z1409⟩,⟨Z2189,Z5773,Z2189,Z2189⟩,⟨Z3375,(R Z7346 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1597,Z5200,Z1597,Z1597⟩,⟨Z2413,(R Z6925 u99 99),Z2413,Z2413⟩,⟨Z3570,Z7535,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3818,Z7737,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1119 94),(R (R (R Z4846 u12 12) u76 76) u120 120),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u4 Z1833 4),Z5435,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2764,(R Z7088 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4027 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z4934 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2054,Z5630,Z2054,Z2054⟩,⟨(R u121 Z3055 121),Z7216,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u94 Z690 94),Z4614,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1461,(R Z5102 u84 84),Z1461,Z1461⟩,⟨(R (R Z2241 u99 99) u111 111),(R Z5808 u120 120),(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3427,Z7412,Z3427,Z3427⟩⟩,⟨⟨Z888,(R (R Z4778 u12 12) u76 76),Z888,Z888⟩,⟨Z1637,Z5239,Z1637,Z1637⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6955,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3620,Z7568,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7608,(R u65 Z21 65)⟩,⟨Z958,(R (R Z4798 u12 12) u76 76),Z958,Z958⟩,⟨Z1712,Z5293,Z1712,Z1712⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7018 u99 99),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R Z7777 u99 99),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R Z4870 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1920,Z5511,Z1920,Z1920⟩,⟨Z2862,Z7122,Z2862,Z2862⟩⟩,⟨⟨(R Z492 u76 76),Z4116,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1369,Z4996,Z1369,Z1369⟩,⟨(R u57 Z2097 57),Z5687,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7273 u99 99),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4734 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5135 u84 84) u120 120),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2273,(R Z5870 u120 120),Z2273,Z2273⟩,⟨Z3498,Z7482,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,Z7651,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R (R Z4816 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1752,Z5339,Z1752,Z1752⟩,⟨(R u116 Z2640 116),Z7052,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3986 u12 12) u76 76),(R (R Z7827 u99 99) u111 111),(R u71 Z332 71)⟩,⟨Z1222,(R (R Z4887 u12 12) u76 76),Z1222,Z1222⟩,⟨Z1963,Z5550,Z1963,Z1963⟩,⟨(R u64 Z2898 64),Z7148,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z615,Z4292,Z615,Z615⟩,⟨Z1390,Z5046,Z1390,Z1390⟩,⟨(R Z2160 u58 58),(R Z5714 u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3323,Z7310,Z3323,Z3323⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4750 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1579,(R (R Z5175 u84 84) u120 120),Z1579,Z1579⟩,⟨Z2339,(R Z6898 u111 111),Z2339,Z2339⟩,⟨Z3534,Z7514,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3780,Z7708,(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4834 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1788 u3 3),Z5397,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),Z7072,(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4011 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z4908 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1997 7),Z5597,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7179,Z3018,Z3018⟩⟩,⟨⟨Z654,(R Z4504 u120 120),Z654,Z654⟩,⟨Z1421,(R (R Z5070 u84 84) u120 120),Z1421,Z1421⟩,⟨Z2200,(R Z5780 u120 120),Z2200,Z2200⟩,⟨Z3384,Z7357,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1602,Z5208,Z1602,Z1602⟩,⟨Z2426,Z6933,Z2426,Z2426⟩,⟨Z3585,Z7541,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z268,Z3824,Z7743,Z268⟩,⟨(R u7 Z1135 7),(R (R Z4850 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u116 Z1856 116),(R Z5451 u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7092 u111 111),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4036 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z4942,Z1322,Z1322⟩,⟨Z2061,Z5636,Z2061,Z2061⟩,⟨(R u121 Z3059 121),Z7238,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z705,Z4644,Z705,Z705⟩,⟨(R u94 Z1475 94),(R Z5114 u84 84),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2245,(R Z5836 u120 120),Z2245,Z2245⟩,⟨Z3443,(R Z7427 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4782 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u94 Z1644 94),Z5246,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6972,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3642,Z7582,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z7590 u99 99),(R u1 Z6 1)⟩,⟨(R Z916 u84 84),(R (R Z4787 u12 12) u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u1 Z1663 1),(R Z5255 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6988,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z294,Z3835,(R Z7750 u99 99),Z294⟩,⟨(R u7 Z1145 7),(R (R Z4859 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1879,(R Z5470 u120 120),Z1879,Z1879⟩,⟨Z2828,(R Z7100 u99 99),Z2828,Z2828⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4043 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1338 u122 122),(R Z4963 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2077 u120 120),(R Z5651 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u116 Z3105 116),Z7249,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4687,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1490,(R Z5121 u84 84),Z1490,Z1490⟩,⟨Z2254,Z5843,Z2254,Z2254⟩,⟨Z3455,(R Z7446 u99 99),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R (R Z7615 u99 99) u111 111),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R Z4803 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1726,(R Z5300 u120 120),Z1726,Z1726⟩,⟨(R u116 Z2589 116),Z7037,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3931,(R Z7788 u111 111),(R u71 Z320 71)⟩,⟨Z1187,(R (R Z4875 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1925,Z5522,Z1925,Z1925⟩,⟨Z2868,Z7129,Z2868,Z2868⟩⟩,⟨⟨(R Z519 u3 3),(R Z4142 u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1376,Z5017,Z1376,Z1376⟩,⟨(R u121 Z2119 121),(R Z5695 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7293,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4739 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1557,(R Z5142 u84 84),Z1557,Z1557⟩,⟨Z2282,Z6887,Z2282,Z2282⟩,⟨Z3506,(R Z7494 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,Z7689,(R u1 Z44 1)⟩,⟨Z1056,(R (R (R Z4823 u12 12) u76 76) u120 120),Z1056,Z1056⟩,⟨Z1759,Z5351,Z1759,Z1759⟩,⟨Z2652,Z7058,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3995 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4895 u12 12) u76 76) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5578 u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R (R Z7155 u99 99) u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,(R Z4358 u120 120),Z632,Z632⟩,⟨Z1396,Z5053,Z1396,Z1396⟩,⟨Z2171,Z5745,Z2171,Z2171⟩,⟨Z3352,Z7324,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1586,(R (R Z5187 u84 84) u120 120),Z1586,Z1586⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6910 u99 99),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3550,Z7522,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z194,Z3787,(R Z7717 u99 99),Z194⟩,⟨Z1105,(R (R Z4839 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1819,(R Z5415 u120 120),Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),Z7078,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4018 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R (R Z4918 u84 84) u120 120),Z1288,Z1288⟩,⟨Z2031,Z5615,Z2031,Z2031⟩,⟨(R u57 Z3032 57),(R Z7195 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,Z4548,Z679,Z679⟩,⟨(R Z1442 u84 84),(R Z5080 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2219,Z5788,Z2219,Z2219⟩,⟨Z3412,(R Z7377 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z871,(R (R Z4771 u12 12) u76 76),Z871,Z871⟩,⟨Z1611,(R Z5219 u120 120),Z1611,Z1611⟩,⟨(R u64 Z2462 64),(R Z6939 u99 99),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3595,(R Z7551 u99 99),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R Z7594 u111 111),(R u1 Z14 1)⟩,⟨Z928,(R (R Z4791 u12 12) u76 76),Z928,Z928⟩,⟨(R u1 Z1675 1),Z5271,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2544 121),Z6995,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z298,Z3859,(R Z7760 u111 111),Z298⟩,⟨(R u71 Z1158 71),(R (R Z4863 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1899,Z5490,Z1899,Z1899⟩,⟨Z2834,Z7107,Z2834,Z2834⟩⟩,⟨⟨Z476,(R Z4051 u84 84),Z476,Z476⟩,⟨Z1349,Z4983,Z1349,Z1349⟩,⟨(R Z2081 u120 120),(R Z5669 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3211,(R Z7254 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z723 7),Z4720,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5126 u84 84),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2265 u12 12),Z5849,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3470,(R Z7461 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7627 u111 111),(R u65 Z31 65)⟩,⟨Z975,(R (R Z4807 u12 12) u76 76),Z975,Z975⟩,⟨Z1741,(R Z5311 u120 120),Z1741,Z1741⟩,⟨(R (R Z2611 u118 118) u122 122),Z7041,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3976 u12 12) u76 76),(R Z7799 u99 99),(R u71 Z325 71)⟩,⟨Z1195,(R (R (R Z4880 u12 12) u76 76) u120 120),Z1195,Z1195⟩,⟨(R (R Z1945 u46 46) u54 54),Z5527,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2874 u120 120),Z7133,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4166 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1381,(R Z5026 u120 120),Z1381,Z1381⟩,⟨(R u121 Z2126 121),Z5700,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7298,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z788,(R (R Z4743 u12 12) u76 76),Z788,Z788⟩,⟨Z1565,(R Z5156 u84 84),Z1565,Z1565⟩,⟨(R Z2292 u76 76),Z6891,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3519,Z7502,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,Z7693,(R u65 Z69 65)⟩,⟨Z1074,(R (R Z4827 u12 12) u76 76),Z1074,Z1074⟩,⟨Z1763,Z5362,Z1763,Z1763⟩,⟨(R u116 Z2695 116),Z7062,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4000 u12 12) u76 76),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u57 Z1242 57),(R (R Z4899 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1986 7),Z5589,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7164 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z646,Z4408,Z646,Z646⟩,⟨Z1403,(R Z5059 u84 84),Z1403,Z1403⟩,⟨(R Z2186 u122 122),Z5760,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3359,Z7333,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4759 u12 12) u76 76) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1592,Z5193,Z1592,Z1592⟩,⟨Z2408,Z6922,Z2408,Z2408⟩,⟨Z3566,Z7527,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,Z7729,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1113 94),(R (R Z4843 u12 12) u76 76),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u4 Z1825 4),Z5424,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2757,Z7084,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4023 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z4930,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2047,(R Z5622 u120 120),Z2047,Z2047⟩,⟨(R u121 Z3046 121),(R Z7208 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u94 Z684 94),Z4583,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5096 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2238 u111 111),Z5796,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3422,Z7398,Z3422,Z3422⟩⟩,⟨⟨Z882,(R (R Z4775 u12 12) u76 76),Z882,Z882⟩,⟨(R u94 Z1633 94),Z5229,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u64 Z2473 64),Z6946,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3610,Z7563,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3670,(R Z7602 u111 111),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z943 u3 3),(R (R Z4795 u12 12) u76 76),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u65 Z1703 65),Z5279,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R Z7002 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3864,Z7772,(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R Z4867 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1911,(R Z5503 u120 120),Z1911,Z1911⟩,⟨Z2849,Z7117,Z2849,Z2849⟩⟩,⟨⟨(R Z489 u76 76),(R Z4111 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1363,Z4991,Z1363,Z1363⟩,⟨(R u57 Z2089 57),Z5679,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7262 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4727 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5131 u84 84),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2269,(R Z5857 u120 120),Z2269,Z2269⟩,⟨Z3489,(R Z7469 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7639,Z35⟩,⟨(R u4 Z984 4),(R (R Z4812 u12 12) u76 76),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1749,Z5327,Z1749,Z1749⟩,⟨(R Z2635 u52 52),Z7048,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3982 u12 12) u76 76),(R Z7812 u111 111),(R u71 Z329 71)⟩,⟨Z1203,(R (R Z4884 u12 12) u76 76),Z1203,Z1203⟩,⟨Z1951,Z5531,Z1951,Z1951⟩,⟨(R u64 Z2886 64),(R Z7145 u99 99),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z545,(R Z4244 u120 120),Z545,Z545⟩,⟨Z1387,Z5038,Z1387,Z1387⟩,⟨Z2151,Z5704,Z2151,Z2151⟩,⟨Z3319,Z7303,Z3319,Z3319⟩⟩,⟨⟨Z800,(R (R Z4747 u12 12) u76 76),Z800,Z800⟩,⟨Z1576,(R Z5172 u84 84),Z1576,Z1576⟩,⟨Z2310,Z6895,Z2310,Z2310⟩,⟨Z3527,Z7508,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,Z7704,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R (R Z4831 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1771,(R Z5387 u120 120),Z1771,Z1771⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7068,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4006 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R (R Z4903 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1993 7),Z5594,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7175,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z651,(R Z4459 u120 120),Z651,Z651⟩,⟨Z1412,(R Z5065 u84 84),Z1412,Z1412⟩,⟨Z2194,(R Z5776 u120 120),Z2194,Z2194⟩,⟨Z3378,Z7352,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1598,Z5201,Z1598,Z1598⟩,⟨Z2422,Z6927,Z2422,Z2422⟩,⟨Z3572,(R Z7536 u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,Z7740,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z4847 u12 12) u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u4 Z1836 4),(R Z5440 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7089,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4028 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1315 94),Z4936,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2055,Z5631,Z2055,Z2055⟩,⟨(R u121 Z3056 121),Z7217,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u94 Z692 94),Z4619,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5105 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2242,(R Z5811 u120 120),Z2242,Z2242⟩,⟨Z3428,Z7413,Z3428,Z3428⟩⟩,⟨⟨Z897,(R (R Z4779 u12 12) u76 76),Z897,Z897⟩,⟨Z1638,Z5243,Z1638,Z1638⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6961,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3633,Z7578,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R Z7609 u111 111),(R u65 Z22 65)⟩,⟨Z961,(R (R Z4799 u12 12) u76 76),Z961,Z961⟩,⟨Z1713,Z5294,Z1713,Z1713⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7019 u99 99) u111 111),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R Z7778 u99 99),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R Z4871 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1921,Z5513,Z1921,Z1921⟩,⟨Z2863,Z7123,Z2863,Z2863⟩⟩,⟨⟨Z493,(R Z4126 u84 84),Z493,Z493⟩,⟨Z1370,(R Z4999 u120 120),Z1370,Z1370⟩,⟨(R u57 Z2099 57),Z5688,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7274 u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z758,(R (R Z4735 u12 12) u76 76),Z758,Z758⟩,⟨(R u94 Z1547 94),(R Z5136 u84 84),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2274,(R Z5872 u120 120),Z2274,Z2274⟩,⟨Z3500,Z7489,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,Z7656,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1032,(R (R Z4817 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1755,Z5344,Z1755,Z1755⟩,⟨(R u116 Z2643 116),Z7054,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3988 u12 12) u76 76),(R Z7837 u111 111),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),(R (R Z4888 u12 12) u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5569 u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z7149 u111 111),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z620,(R Z4303 u120 120),Z620,Z620⟩,⟨Z1391,Z5047,Z1391,Z1391⟩,⟨(R (R Z2161 u46 46) u58 58),Z5732,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3326,(R Z7313 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1580,(R Z5177 u84 84),Z1580,Z1580⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6900,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3545,(R Z7515 u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3782,(R Z7709 u111 111),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4835 u12 12) u76 76) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1789 u3 3),(R Z5400 u120 120),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),Z7073,(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4012 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z4911 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2007 71),(R Z5605 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),(R Z7181 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z657,Z4508,Z657,Z657⟩,⟨Z1424,(R Z5071 u84 84),Z1424,Z1424⟩,⟨Z2204,(R Z5783 u120 120),Z2204,Z2204⟩,⟨Z3385,Z7358,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4767 u12 12) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1603,Z5209,Z1603,Z1603⟩,⟨Z2427,Z6934,Z2427,Z2427⟩,⟨Z3589,(R Z7543 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z269,Z3825,Z7744,Z269⟩,⟨(R u7 Z1137 7),(R (R Z4852 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u116 Z1858 116),Z5452,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2771 u125 125),Z7095,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4038 u12 12) u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1325 94),Z4946,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2067,Z5637,Z2067,Z2067⟩,⟨(R u121 Z3060 121),(R Z7241 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4648,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1476 94),(R Z5115 u84 84),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2247,Z5837,Z2247,Z2247⟩,⟨Z3445,Z7434,Z3445,Z3445⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4783 u12 12) u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u94 Z1646 94),Z5248,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2507,Z6976,Z2507,Z2507⟩,⟨Z3644,Z7584,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3653,Z7591,(R u1 Z7 1)⟩,⟨Z917,(R (R Z4788 u12 12) u76 76),Z917,Z917⟩,⟨(R u1 Z1666 1),Z5256,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),Z6992,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z295,Z3837,(R (R Z7751 u99 99) u111 111),Z295⟩,⟨(R u7 Z1146 7),(R (R Z4860 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1893,Z5477,Z1893,Z1893⟩,⟨Z2830,Z7102,Z2830,Z2830⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4044 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,(R Z4976 u120 120),Z1341,Z1341⟩,⟨Z2078,Z5652,Z2078,Z2078⟩,⟨(R u116 Z3106 116),(R Z7250 u99 99),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4712 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),(R Z5123 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2256,(R Z5844 u120 120),Z2256,Z2256⟩,⟨Z3456,(R Z7450 u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,Z7623,(R u65 Z28 65)⟩,⟨Z969,(R (R Z4804 u12 12) u76 76),Z969,Z969⟩,⟨Z1729,Z5302,Z1729,Z1729⟩,⟨(R u116 Z2590 116),Z7038,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3947,(R Z7791 u111 111),(R u71 Z321 71)⟩,⟨Z1189,(R (R Z4876 u12 12) u76 76),Z1189,Z1189⟩,⟨Z1928,Z5523,Z1928,Z1928⟩,⟨Z2869,(R Z7130 u99 99),Z2869,Z2869⟩⟩,⟨⟨Z531,(R Z4144 u84 84),Z531,Z531⟩,⟨Z1377,(R Z5018 u120 120),Z1377,Z1377⟩,⟨(R u121 Z2121 121),Z5696,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7294,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4740 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1560,(R Z5148 u84 84),Z1560,Z1560⟩,⟨Z2285,Z6888,Z2285,Z2285⟩,⟨Z3512,Z7496,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3750,(R Z7690 u99 99),(R u65 Z66 65)⟩,⟨Z1070,(R (R Z4824 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1760,Z5354,Z1760,Z1760⟩,⟨Z2657,Z7059,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3996 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4896 u12 12) u76 76),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z1977,(R Z5585 u120 120),Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7158,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z635,(R Z4359 u120 120),Z635,Z635⟩,⟨Z1398,(R Z5055 u120 120),Z1398,Z1398⟩,⟨Z2177,Z5748,Z2177,Z2177⟩,⟨Z3353,(R Z7325 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1588,(R (R Z5190 u84 84) u120 120),Z1588,Z1588⟩,⟨Z2402,Z6918,Z2402,Z2402⟩,⟨Z3551,Z7523,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,Z7723,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1107 94),(R (R Z4840 u12 12) u76 76),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1820,(R Z5416 u120 120),Z1820,Z1820⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7079 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4019 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1290,Z4921,Z1290,Z1290⟩,⟨Z2041,Z5616,Z2041,Z2041⟩,⟨(R u57 Z3033 57),Z7202,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,Z4552,Z680,Z680⟩,⟨(R Z1443 u76 76),(R Z5081 u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2225,Z5792,Z2225,Z2225⟩,⟨Z3413,(R Z7379 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z875,(R (R Z4772 u12 12) u76 76),Z875,Z875⟩,⟨Z1612,Z5221,Z1612,Z1612⟩,⟨Z2463,Z6941,Z2463,Z2463⟩,⟨Z3596,Z7557,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7596,(R u1 Z15 1)⟩,⟨(R Z938 u3 3),(R (R Z4792 u12 12) u76 76),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u65 Z1692 65),Z5273,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6996,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R Z7763 u111 111),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z4864 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1900,(R Z5491 u120 120),Z1900,Z1900⟩,⟨Z2836,Z7108,Z2836,Z2836⟩⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,⟨Z1352,(R Z4988 u120 120),Z1352,Z1352⟩,⟨(R Z2082 u120 120),Z5675,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u64 Z3221 64),Z7257,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4722 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5127 u84 84),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R Z2266 u12 12),(R Z5850 u120 120),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3471,Z7463,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7629,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z4808 u12 12) u76 76),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1743,Z5318,Z1743,Z1743⟩,⟨Z2613,Z7042,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z7800 u99 99) u111 111),(R u71 Z326 71)⟩,⟨Z1197,(R (R Z4881 u12 12) u76 76),Z1197,Z1197⟩,⟨(R (R Z1948 u46 46) u54 54),Z5528,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2875 u120 120),(R Z7134 u111 111),(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4168 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1384,Z5034,Z1384,Z1384⟩,⟨(R u121 Z2128 121),Z5701,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7299,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z794,(R (R Z4744 u12 12) u76 76),Z794,Z794⟩,⟨Z1566,(R Z5157 u84 84),Z1566,Z1566⟩,⟨(R Z2293 u76 76),Z6892,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3521,Z7503,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7696,(R u65 Z70 65)⟩,⟨Z1075,(R (R Z4828 u12 12) u76 76),Z1075,Z1075⟩,⟨Z1764,(R Z5370 u120 120),Z1764,Z1764⟩,⟨(R u116 Z2700 116),Z7063,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4002 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z4900 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1987 7),Z5591,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z7167 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z647,(R Z4411 u120 120),Z647,Z647⟩,⟨Z1405,(R Z5060 u84 84),Z1405,Z1405⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5771 u120 120),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3372,Z7334,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,Z5194,Z1594,Z1594⟩,⟨Z2411,Z6923,Z2411,Z2411⟩,⟨Z3568,Z7530,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,(R Z7731 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R Z4844 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u4 Z1827 4),(R Z5428 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2758,Z7085,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4024 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1312 u58 58),Z4931,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2052,Z5624,Z2052,Z2052⟩,⟨(R u121 Z3047 121),Z7211,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u94 Z686 94),Z4608,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1447,(R Z5098 u84 84),Z1447,Z1447⟩,⟨(R Z2239 u99 99),(R Z5799 u120 120),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3424,Z7400,Z3424,Z3424⟩⟩,⟨⟨Z883,(R (R Z4776 u12 12) u76 76),Z883,Z883⟩,⟨(R u94 Z1634 94),Z5234,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u64 Z2474 64),Z6949,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3611,(R Z7565 u111 111),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R Z7605 u99 99),(R u65 Z19 65)⟩,⟨Z954,(R (R (R Z4796 u12 12) u76 76) u120 120),Z954,Z954⟩,⟨(R u65 Z1704 65),(R Z5282 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,(R Z7016 u99 99),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z309 7),Z3866,(R Z7773 u111 111),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z4868 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1914,(R Z5507 u120 120),Z1914,Z1914⟩,⟨Z2850,Z7118,Z2850,Z2850⟩⟩,⟨⟨(R Z490 u76 76),(R Z4112 u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1365,Z4992,Z1365,Z1365⟩,⟨(R u57 Z2093 57),Z5682,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7265 u99 99),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4731,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5132 u84 84),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2270,(R Z5861 u120 120),Z2270,Z2270⟩,⟨Z3491,(R Z7470 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,Z7644,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4813 u12 12) u76 76),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1750,Z5336,Z1750,Z1750⟩,⟨(R Z2637 u52 52),Z7049,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3983 u12 12) u76 76),(R Z7823 u99 99),(R u71 Z330 71)⟩,⟨Z1205,(R (R Z4885 u12 12) u76 76),Z1205,Z1205⟩,⟨Z1954,Z5540,Z1954,Z1954⟩,⟨(R u64 Z2887 64),Z7146,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z599,Z4247,Z599,Z599⟩,⟨Z1388,(R Z5039 u120 120),Z1388,Z1388⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5705 u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,Z7308,Z3321,Z3321⟩⟩,⟨⟨Z804,(R (R (R Z4748 u12 12) u76 76) u120 120),Z804,Z804⟩,⟨Z1577,(R Z5173 u84 84),Z1577,Z1577⟩,⟨(R (R Z2318 u46 46) u61 61),Z6896,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3530,Z7512,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R Z7705 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z4832 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1773,Z5391,Z1773,Z1773⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),Z7069,(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4008 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),(R Z4904 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1995 7),(R Z5595 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7176,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,(R Z4460 u120 120),Z652,Z652⟩,⟨(R Z1415 u12 12),(R Z5066 u84 84),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2196,Z5778,Z2196,Z2196⟩,⟨Z3380,Z7354,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1600,(R Z5205 u120 120),Z1600,Z1600⟩,⟨Z2423,Z6928,Z2423,Z2423⟩,⟨Z3574,Z7538,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z247,Z3822,(R Z7741 u99 99),Z247⟩,⟨Z1129,(R (R Z4848 u12 12) u76 76),Z1129,Z1129⟩,⟨(R Z1839 u52 52),Z5445,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7090,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4030 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,Z4938,Z1316,Z1316⟩,⟨Z2057,Z5634,Z2057,Z2057⟩,⟨(R u121 Z3057 121),(R Z7220 u99 99),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u94 Z695 94),(R Z4639 u120 120),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5111 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2243,(R Z5815 u120 120),Z2243,Z2243⟩,⟨Z3430,(R Z7416 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z899,(R (R Z4780 u12 12) u76 76),Z899,Z899⟩,⟨Z1640,(R Z5244 u120 120),Z1640,Z1640⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z6964 u99 99),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3635,Z7580,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7612 u99 99),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z4800 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1714,(R Z5295 u120 120),Z1714,Z1714⟩,⟨(R (R Z2584 u52 52) u58 58),Z7030,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z3895 u12 12) u76 76),(R (R Z7779 u99 99) u111 111),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1175 71),(R (R Z4872 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1922,(R Z5518 u120 120),Z1922,Z1922⟩,⟨Z2864,Z7124,Z2864,Z2864⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4128 u84 84),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1372,Z5001,Z1372,Z1372⟩,⟨(R u121 Z2112 121),Z5689,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7275 u99 99) u111 111),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z761,(R (R Z4736 u12 12) u76 76),Z761,Z761⟩,⟨Z1553,(R Z5137 u84 84),Z1553,Z1553⟩,⟨Z2276,Z6884,Z2276,Z2276⟩,⟨Z3501,Z7490,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,(R Z7668 u99 99),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z4819 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1756,Z5345,Z1756,Z1756⟩,⟨(R u116 Z2644 116),Z7055,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z334,(R (R Z3990 u12 12) u76 76),(R Z7843 u111 111),Z334⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4891 u12 12) u76 76) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z1973 u118 118),Z5571,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2939 57),(R Z7152 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z621,(R Z4304 u120 120),Z621,Z621⟩,⟨Z1392,(R Z5048 u120 120),Z1392,Z1392⟩,⟨(R (R Z2162 u46 46) u58 58),Z5733,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3328,(R Z7317 u111 111),Z3328,Z3328⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1583,(R (R Z5180 u84 84) u120 120),Z1583,Z1583⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6901,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3546,Z7516,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3783,(R Z7713 u99 99),(R u4 (R Z164 u3 3) 4)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4836 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1790 u3 3),Z5402,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2719,Z7074,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4014 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z4914 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2013 71),Z5608,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z7185 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z663,Z4510,Z663,Z663⟩,⟨Z1427,(R Z5072 u84 84),Z1427,Z1427⟩,⟨Z2206,Z5785,Z2206,Z2206⟩,⟨Z3386,(R Z7359 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4768 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1604,Z5210,Z1604,Z1604⟩,⟨Z2454,Z6936,Z2454,Z2454⟩,⟨Z3591,(R Z7547 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z270,Z3828,(R Z7745 u111 111),Z270⟩,⟨(R u7 Z1139 7),(R (R Z4853 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u116 Z1861 116),Z5453,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2825,Z7096,Z2825,Z2825⟩⟩,⟨⟨Z436,(R (R (R Z4039 u12 12) u76 76) u120 120),Z436,Z436⟩,⟨(R u94 Z1326 94),(R Z4949 u120 120),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2069,(R Z5644 u120 120),Z2069,Z2069⟩,⟨Z3071,Z7244,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z710 7),(R Z4663 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,(R Z5117 u84 84),Z1484,Z1484⟩,⟨Z2248,Z5839,Z2248,Z2248⟩,⟨Z3446,(R Z7437 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4784 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1649,Z5249,Z1649,Z1649⟩,⟨(R u57 Z2509 57),Z6978,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7587,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36472 ok36472)
